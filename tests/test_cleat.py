import copy
from fractions import Fraction as F
import unittest

from tools import towpath as t
from tools.atlas import cleat as c, cleat_terms as p, escrow, jib


class Cleat(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.info = c.index()
        cls.terms = c.check()
        cls.pages = c.pages("gasA", cls.info["gasA"])

    def test_inventory(self):
        self.assertEqual(self.terms, (16, 2625088455, (83, 82, 81, 77), 238))
        self.assertEqual(sum(map(len, self.pages.values())), 10057)
        self.assertEqual(len(c.choose([], self.info)), 32)
        self.assertEqual(len(c.dependencies()), 34)
        self.assertEqual(p.narrow(self.pages), 828)

    def test_replay_order(self):
        required = {k for k, _ in c.dependencies()}
        self.assertTrue(c.PRIOR <= required)
        self.assertFalse({"z1", "v2", "a3"} & required)
        self.assertEqual(c.choose(["rin0:source", "rin0:audit"], self.info),
                         [("rin0", "source"), ("rin0", "audit")])
        for bad in (["r11:source"], ["rin9:audit"], ["gasA:source"]*2):
            with self.assertRaises(t.Invalid):
                c.choose(bad, self.info)

    def test_horizon_and_debt(self):
        for k, key, value in (("gasA", "horizon", 83), ("gasB", "east6", 1340),
                              ("gasC", "parent", "gasB"), ("gasC", "model", ""),
                              ("rin0", "parent", "a1"), ("rin1", "roots", 50),
                              ("harp6", "east6", 2053), ("cabC1", "parent", "cabC2")):
            data = copy.deepcopy(self.info)
            data[k][key] = value
            with self.assertRaises(t.Invalid):
                c.ordered(data)

    def test_both_programs_change(self):
        e = self.info["gasA"]
        for role in c.ROLES:
            a = c.app(e, role)
            self.assertIn(b"key=(key&~(K(15)<<53))|(K(a.kick)<<53);", a)
            self.assertNotIn(b"kick--", a)
            self.assertIn(b"b.kick=255;", a)
            self.assertEqual(a.count(b"if(!z.ground)z.kick-=2;"), 2)
            self.assertIn(b"p.ground&&!fromGrip", a)
            old = jib.app(e, role)
            self.assertNotEqual(a, old)
            dirty = dict(e, model="plain")
            self.assertEqual(c.app(dirty, role), old)
            with self.assertRaises(t.Invalid):
                c.counts("gasA", dirty)

    def test_wrong_level(self):
        with self.assertRaises(t.Invalid):
            escrow.transform("levelId=2;")

    def test_mutations(self):
        # Add one more alternative, leaving every original row in place.
        for day, col, change in ((54, 8, 781), (54, 4, 781), (56, 21, 1),
                                 (57, 16, 1), (61, 1, 48), (62, 0, 141),
                                 (63, 2, 73), (64, 15, 1), (64, 17, 2),
                                 (65, 8, 800), (67, 7, -6200), (72, 2, 1),
                                 (75, 0, 174), (76, 2, 0), (77, 6, 14401),
                                 (78, 1, 22)):
            q = list(self.pages[day][-1])
            q[col] = change
            d = {**self.pages, day: self.pages[day]+[tuple(q)]}
            with self.assertRaises(t.Invalid):
                p.narrow(d)
        with self.assertRaises(t.Invalid):
            p.narrow({**self.pages, 67: []})

    def test_geometry(self):
        data = c.raw(c.base()[0]["inputs"]["cells"])
        self.assertEqual(p.geometry(data), 47840)
        for number, x, y in ((0, 144, 48), (11, 136, 56), (15, 168, 32)):
            # Even the obstacle choices in the last subset are material.
            a = data.split()
            i = number*34 + 1 + (y+24)//8
            j = (x+24)//8
            a[i] = a[i][:j] + (b"1" if a[i][j] == 48 else b"0") + a[i][j+1:]
            with self.assertRaises(t.Invalid):
                p.geometry(b" ".join(a))

    def test_timing(self):
        height, reach = p.times()
        self.assertLess(F(53, 2), height)
        self.assertLess(height, 27)
        self.assertLess(33, reach)
        self.assertLess(reach, 34)
        self.assertGreater(height+105*p.DT, 27)
        self.assertGreater(reach + 13*10*p.DT, 35)
        self.assertLess(4*301*p.DT, 25)
        p.shaft()

    def test_receipts_not_a_representative(self):
        a = self.info["gasA"]
        self.assertEqual(c.counts("gasA", a), (22706564, 1))
        for k in set(c.ENDS) - c.ARCHIVES:
            self.assertEqual(c.counts(k, self.info[k])[1], 0)
        b = copy.deepcopy(a)
        b["outputs"]["bank"]["size"] += 32
        with self.assertRaises(t.Invalid):
            c.pages("gasA", b)
        b = copy.deepcopy(a)
        b["programs"]["audit"]["ledger"]["id"] = "0"*64
        with self.assertRaises(t.Invalid):
            c.counts("gasA", b)

    def test_claim(self):
        self.assertEqual(c.fees(self.terms[2]), [238,238,238,238,238,238,239,238,238,243])
        prior = dict(first4=400, first5=637, firstK=957, first9=1734,
                     lower=2694, west=2742, upper=2887)
        bill = c.bill(prior, 238)
        self.assertEqual(tuple(bill[k] for k in ("first4", "first5", "firstK", "first9",
                                                "lower", "ms", "west", "westMs", "gap")),
                         (400, 638, 958, 1735, 2695, 45815, 2743, 46631, 192))
        for n in (237,239):
            with self.assertRaises(t.Invalid):
                c.bill(prior, n)
        with self.assertRaises(t.Invalid):
            c.bill(bill, 238)


if __name__ == "__main__":
    unittest.main()
