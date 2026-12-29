import copy
from dataclasses import replace
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

from tools.atlas import arch, sill
from tools.atlas.network import order
from tools.atlas.store import raw
from tools.towpath import Invalid


class Arch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ip = arch.assemble("pillar")
        cls.near = arch.assemble("edge")
        cls.late = arch.assemble("width")
        cls.foil = arch.assemble("foil")

    def test_date_ownership(self):
        self.assertEqual(order(self.ip, ["deck2"]),
                         ["lineA", "lineB", "lineC", "deck0", "deck1", "deck2"])
        self.assertEqual(order(self.near, ["edge1"]),
                         ["top3b"]+list(arch.WAVES["upper"].names)+["edge0", "edge1"])
        self.assertEqual(self.late["loose0"]["parents"]["guide"],
                         self.late["atop3b"]["outputs"]["bank"])
        self.assertEqual(self.near["edge0"]["parents"], self.foil["wider0"]["parents"])
        self.assertNotEqual(self.near["edge1"]["parents"], self.foil["wider1"]["parents"])

    def test_receipt_cannot_move(self):
        k = self.ip["deck2"]
        w = arch.WAVES["pillar"]
        with self.assertRaises(Invalid):
            arch.inspect(replace(w, days=104), 2, k)
        broken = copy.deepcopy(k)
        broken["outputs"]["bank"]["size"] -= 32
        with self.assertRaisesRegex(Invalid, "wire"):
            arch.inspect(w, 2, broken)
        self.assertIn(b"shaft pages", k["programs"]["audit"]["kernel"])

    @staticmethod
    def sample(x, y=15, speed=780, tag=0, timer=None):
        a = [0]*16
        if timer is not None:
            a[timer] = 1
        return arch.WIRE.pack(x+(y<<9)+(tag<<17)+(13<<24), speed, 0, 0, 0, 0, 0, *a)

    def test_keep_right_price_and_height_together(self):
        p = self.sample(276)+self.sample(300, 12, 1080)+self.sample(299, 13, 790)
        q = self.sample(298, 18, 830)
        self.assertEqual(arch.columns(p), (3, 12, 15, 99))
        self.assertEqual(arch.columns(p+q), (4, 12, 18, 18))
        self.assertEqual(arch.columns(p+self.sample(298, 12, 781))[-1], 12)
        for opt in [{"tag": 1}, {"tag": 73}]+[{"timer": i} for i in (5, 6, 11, 12, 14)]:
            with self.subTest(opt=opt), self.assertRaisesRegex(Invalid, "controller"):
                arch.columns(p+self.sample(297, **opt))
        with self.assertRaisesRegex(Invalid, "range"):
            arch.columns(p+self.sample(281, speed=1081))
        with self.assertRaisesRegex(Invalid, "layout"):
            arch.columns((p+q)[:-1])

    def test_calendar_decoder(self):
        blob = bytearray(4*98)
        for n, lo, hi, fast in arch.BAND:
            triple = self.sample(276, lo)+self.sample(300, hi, 1080)
            extra = self.sample(298, fast, 781) if fast != 99 else self.sample(298, lo)
            blob.extend(n.to_bytes(4, "little")+triple+extra+self.sample(290, hi)*(n-3))
        blob.extend(bytes(4))
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"witness"
            p.write_bytes(blob)
            arch.open_band(p)
            for change in (blob[4:], blob[:-4], blob+bytes(1), blob[:400]+blob[432:]):
                p.write_bytes(change)
                with self.assertRaises(Invalid):
                    arch.open_band(p)

    def test_weighted_vertical_slack(self):
        self.assertEqual(arch.margins(), (2326, 2077, 1828))
        old = list(arch.BAND)
        old[2] = (*old[2][:3], 13)
        with patch.object(arch, "BAND", tuple(old)), self.assertRaisesRegex(Invalid, "dated price"):
            arch.margins()

    def test_bare_shaft_and_release(self):
        two, three = [raw(t[k]["inputs"]["cells"])
                      for t, k in ((self.ip, "deck2"), (self.near, "edge1"))]
        self.assertEqual(arch.corridor(two, three), 2432)

        def flip(data, x, f):
            rows = data.splitlines(keepends=True)
            i, j = 1+int(rows[0])+(24+f)//8, (24+x)//8
            q = rows[i]
            rows[i] = q[:j]+bytes([q[j] ^ 1])+q[j+1:]
            return b"".join(rows)
        with self.assertRaisesRegex(Invalid, "seal"):
            arch.corridor(flip(two, 304, 10), three)
        with self.assertRaisesRegex(Invalid, "lip"):
            arch.corridor(two, flip(three, 48, 166))

    def test_foils_still_have_an_exit(self):
        for k, node, name, n in (("edge", self.near, "edge1", 0),
                                 ("foil", self.foil, "wider1", 89)):
            self.assertEqual(arch.inspect(arch.WAVES[k], 1, node[name])[1], n)
        with self.assertRaises(Invalid):
            arch.inspect(arch.WAVES["edge"], 1, self.foil["wider1"])

    def test_three_parallel_tolls(self):
        self.assertEqual(arch.price(), (399, 399, 399, 403, 413))
        for label in ("width", "edge"):
            w = arch.WAVES[label]
            with patch.dict(arch.WAVES, {label: replace(w, days=w.days-1)}):
                self.assertEqual(min(arch.price()), 398)
                self.assertEqual(arch.bill()["lower"], 2678)
                with self.assertRaises(Invalid):
                    arch.check()
        self.assertEqual(arch.bill(sill.bill(use_east=False))["lower"], 2678)
        self.assertEqual(arch.bill(), dict(first3=265, first4=399, first5=635, firstK=954,
                                           first9=1729, lower=2679, ms=45543, west=2734,
                                           westMs=46478, upper=2887, gap=208, optimal=False))
