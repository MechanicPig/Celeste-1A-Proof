import copy
from fractions import Fraction as F
import unittest

from tools import towpath as t
from tools.atlas import jib as j, jib_terms as p


def alter(data, i, field, value):
    """Add only one offending alternative at the end. Keep the original intact."""
    w = dict(data)
    v = list(w[i][-1])
    v[field] = value
    w[i] = (*w[i], tuple(v))
    return w


class Jib(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.info = j.index()
        cls.s = j.check()
        cls.A = j.frontier("a3", cls.info["a3"])
        cls.C = j.frontier("cv5", cls.info["cv5"])

    def test_inventory(self):
        self.assertEqual(self.s, (32, 2908902612, (82, 81, 80, 76), 237))
        self.assertEqual(len(j.choose([], self.info)), 64)
        self.assertEqual(sum(map(len, self.A.values())), 1064)
        self.assertEqual(sum(map(len, self.C.values())), 405)

    def test_step_options(self):
        self.assertEqual(j.choose(["z3:source", "roof:audit"], self.info),
                         [("z3", "source"), ("roof", "audit")])
        for names in (["z4:source"], ["r2"], ["v1:audit"]*2, ["a3:offer"]):
            with self.assertRaises(t.Invalid):
                j.choose(names, self.info)

    def test_one_more_tick_and_parent(self):
        for key, field, value in (("surf", "horizon", 84), ("a1", "east6", 1336),
                                  ("a0", "parent", "v0"), ("r7", "parent", "g75"),
                                  ("v2", "horizon", 79), ("z8", "east6", 3300)):
            q = copy.deepcopy(self.info)
            q[key][field] = value
            with self.assertRaises(t.Invalid):
                j.ordered(q)

    def test_reuse_full_input(self):
        self.assertEqual(j.command(self.info["roof"], "source")[0][-2:], ["-", "-"])
        self.assertEqual(j.command(self.info["z1"], "source")[0][-2:], ["cut", "-"])
        self.assertEqual(j.command(self.info["z8"], "audit")[0][-2:], ["-", "guide"])
        self.assertEqual(j.command(self.info["z8"], "audit")[1], [])
        self.assertIn("x==60?2640:(x>=54?2640:0)", j.app(self.info["z8"], "audit").decode())
        self.assertIn("x==60?1294:(x>=57?1294:0)", j.app(self.info["a3"], "audit").decode())

    def test_no_codec_in_audit(self):
        for v in self.info.values():
            source = j.app(v, "source")
            audit = j.app(v, "audit")
            self.assertEqual(b"ZSTD_" in source, v["layout"] != "normal")
            self.assertNotIn(b"ZSTD_", audit)
            self.assertIn(b"pushed+exits==probed", audit)
            self.assertIn(b"!warrant.includes", audit)

    def test_no_moving_cut(self):
        q = copy.deepcopy(self.info["r11"])
        q["programs"]["audit"]["args"][-1] = "-"
        with self.assertRaises(t.Invalid):
            j.counts("r11", q)

    def test_modified_receipt(self):
        q = copy.deepcopy(self.info["a3"])
        q["outputs"]["bank"]["id"] = "0"*64
        with self.assertRaises(t.Invalid):
            j.frontier("a3", q)

    def test_nonempty_sources(self):
        for k, expected in (("a3", 1), ("cv5", 1), ("z8", 0), ("v2", 0)):
            self.assertEqual(j.counts(k, self.info[k])[1], expected)

    def test_exact_miss(self):
        self.assertGreater(p.cm(self.C), F(22500013, 1000000))
        y, r = p.trajectory()
        self.assertEqual(y, 152)
        self.assertTrue(0.499963 < r < 0.499965)
        # Replacing the native dt with 1/60 would not prove this strict inequality.
        self.assertEqual(F(14*105+3*40-16*15, 60), F(45, 2))

    def test_every_vertical_variant(self):
        for i, field, value in ((14, 1, 152), (8, 7, -5399), (3, 2, 1),
                                 (2, 6, 6300), (2, 17, 1), (1, 0, 63)):
            with self.assertRaises(t.Invalid):
                p.cm(alter(self.C, i, field, value))

    def test_every_turn_variant(self):
        for i, field, value in ((47, 8, 1), (47, 4, -623), (17, 15, 1), (42, 20, 1),
                                 (59, 6, 6300), (60, 0, 142), (61, 22, 1),
                                 (62, 21, 1), (63, 2, 2), (67, 0, 159)):
            with self.assertRaises(t.Invalid):
                p.reserve(alter(self.A, i, field, value))

    def test_both_sides_of_the_gap(self):
        self.assertLess(p.reserve(self.A), 19)
        self.assertGreater(1 + 6*(177+40)*p.DT, 20)  # giving a fifth boost breaks this test
        self.assertGreater(p.shaft(), 25)
        self.assertEqual(p.rectangles(j.raw(j.base()[0]["inputs"]["cells"])), 5178)

    def test_ties(self):
        self.assertEqual(j.fees(self.s[2]), [237, 237, 237, 237, 237, 237, 238, 237, 237, 243])
        with self.assertRaises(t.Invalid):
            j.fees((82, 80, 80, 76))

    def test_chapter(self):
        prior = dict(first4=400, first5=636, firstK=956, first9=1733,
                     lower=2693, upper=2887, west=2741)
        new = j.bill(prior, self.s[3])
        self.assertEqual([new[k] for k in ("first4", "first5", "firstK", "first9",
                                           "lower", "west", "ms", "gap")],
                         [400, 637, 957, 1734, 2694, 2742, 45798, 193])
        self.assertEqual(prior["lower"], 2693)
        with self.assertRaises(t.Invalid):
            j.bill(new, self.s[3])
