"""Independent examples, calibration failures and mutation tests for the clocks."""
import copy
from fractions import Fraction as Q
from pathlib import Path
from struct import pack, unpack
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools.atlas import sources as src, timebase as t
from tools.towpath import Invalid, sha


class Time(unittest.TestCase):
    def test_ties(self):
        step = Q(1, 2**23)
        for sign in (-1, 1):
            for i in range(8):
                x = 1 + i*step
                self.assertEqual(t.binary32(sign*(x+step/2)), sign*(x + (i % 2)*step))
        with self.assertRaises(Invalid):
            t.binary32(Q(1, 2**127))

    def test_independent_host_float(self):
        def f(x):
            return unpack("<f", pack("<f", x))[0]
        for d in ("0.1", "0.16", "0.2", "0.4", "0.5", "0.6", "0.65", "1.5"):
            for down in (False, True):
                for norm in (False, True):
                    h = f(.0166667)
                    x = f(float(d))
                    delta, goal = (f(h/x), 1) if norm else (h, x)
                    a = [goal if down else 0]
                    while a[-1] > 0 if down else a[-1] < goal:
                        a.append(f(a[-1]-delta if down else a[-1]+delta))
                    self.assertEqual(t.count(Q(d), down=down, divide=norm), a)

    def test_threshold_not_yield(self):
        active, h = t.cassette()
        self.assertEqual((sum(active), h), (292, 278))
        for down, i in ((False, 3), (True, 5)):
            v = t.count(t.HALF, down=down, divide=True)
            self.assertEqual(len(v)-1, 30)
            self.assertEqual(active[i], 29)
        with self.assertRaises(Invalid):
            t.cassette(t.binary32(Q(1, 60)))

    def test_clock_wrong_even_when_integer_count_matches(self):
        other = t.binary32(Q(1, 60))
        self.assertEqual(len(t.count(t.CAMERA, divide=True, dt=other)), 40)
        with self.assertRaises(Invalid):
            t.camera(other)
        self.assertEqual(t.check()["sample"], 59)

    def test_camera_separate_ticks(self):
        c = t.camera()
        self.assertEqual((c["camera"], c["broad"], c["rebuild"]), (40, 37, 26))
        with self.assertRaises(Invalid):
            t.examples({**c, "camera": 39})
        changed = copy.deepcopy(t.certificate("isthmus"))
        # Give back three units, steal them in transition: same sum, wrong clock.
        door = changed["films"]["examples"][0]["doors"][0]
        door[2] -= 3
        door[3] += 3
        with patch.object(t, "certificate", return_value=changed), self.assertRaises(Invalid):
            t.examples(c)

    def test_early_stop(self):
        old = copy.deepcopy(t.certificate("knot9"))
        old["timing"]["trace"][3][0] += 1
        lookup = t.certificate
        with patch.object(t, "certificate", side_effect=lambda k: old if k == "knot9" else lookup(k)):
            with self.assertRaises(Invalid):
                t.cassette()


class Materials(unittest.TestCase):
    def test_index(self):
        self.assertEqual(src.check(), (79, 90, 808))
        changed = src.index()
        changed["Celeste/Level.cs"][1].pop()
        with self.assertRaises(Invalid):
            src.references(changed)

    def test_separate_directories(self):
        table = {"Monocle/Test.cs": [sha(b"x"), []], "Patches/Test.cs": [sha(b"y"), []]}
        with TemporaryDirectory() as name:
            p = Path(name)
            (p/"Monocle").mkdir()
            (p/"Monocle"/"Test.cs").write_bytes(b"x")
            self.assertEqual(list(src.local(table, game=p)), ["Monocle/Test.cs"])
            with self.assertRaises(Invalid):
                src.local(table, p, p)
            (p/"Test.cs").write_bytes(b"y")
            self.assertEqual(len(src.local(table, p, p)), 2)
            (p/"Test.cs").write_bytes(b"y\n")
            with self.assertRaises(Invalid):
                src.local(table, p, p)
            with self.assertRaises(Invalid):
                src.stoppers(p)


if __name__ == "__main__":
    unittest.main()
