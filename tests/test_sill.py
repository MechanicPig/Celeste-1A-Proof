import copy
from dataclasses import replace
from fractions import Fraction
import unittest
from unittest.mock import patch

from tools.atlas import sill
from tools.atlas.network import order
from tools.atlas.store import raw
from tools.towpath import Invalid


class Sill(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a = sill.assemble("apex")
        cls.c = sill.assemble("cap")
        cls.e = sill.assemble("east")
        cls.u = sill.assemble("free")

    def test_physical_ancestors(self):
        self.assertEqual(order(self.a, ["apex7"]), ["capv230b"]+sill.keys("apex"))
        self.assertEqual(self.c["cap0"]["inputs"]["cut"], self.c["capv230b"]["inputs"]["cut"])
        self.assertEqual(self.e["east0"]["inputs"]["cut"], self.e["t75x"]["inputs"]["cut"])
        self.assertEqual(self.u["free0"]["inputs"]["cut"], self.u["t75x"]["inputs"]["cut"])
        self.assertEqual([self.u[k]["programs"]["source"]["args"][1] for k in sill.keys("free")],
                         ["75", "73", "73"])

    def test_placement(self):
        board = raw(self.a["trunk4b"]["inputs"]["cells"])
        self.assertEqual(sill.roof(board), 9150)
        rows = board.splitlines(keepends=True)
        y = 2+(552-540-1+24)//8
        x = (932-712)//8
        self.assertEqual(rows[y][x:x+1], b"0")
        rows[y] = rows[y][:x]+b"1"+rows[y][x+1:]
        with self.assertRaisesRegex(Invalid, "shaft"):
            sill.roof(b"".join(rows))
        self.assertGreater(sill.margins(), Fraction(11, 25))

    def test_one_more_column_matters(self):
        # Both directions of the numerical comparison are deliberate.
        dt = Fraction(4473933, 2**28)
        self.assertLess(25, 3*509*dt)
        self.assertLess(3*509*dt, 26)
        self.assertLess(2*550*dt, 25)
        self.assertLess(482000+12*4001+4*4001, 547000)
        self.assertGreater(482000+13*4001+4*4001, 547000)

    def test_worse_suppliers(self):
        prices = [1294, 1336, 1416, 1429, 1429, 1429]
        sill.controls(prices)
        for i, n in enumerate((1295, 1337, 1431, 1431, 1431, 1431)):
            with self.subTest(i=i), self.assertRaisesRegex(Invalid, "origin"):
                sill.controls(prices[:i]+[n]+prices[i+1:])

    def test_no_cover_by_weaker_case(self):
        with patch.dict(sill.GROUPS, {"east": replace(sill.GROUPS["east"], amount=3299)}):
            with self.assertRaisesRegex(Invalid, "contrast"):
                sill.controls([1294, 1336, 1416, 1429, 1429, 1429])
        self.assertEqual(sill.dues(), [236, 236, 236, 236, 236, 236, 237])
        self.assertEqual(sill.dues(False), [236, 236, 236, 235, 236, 236, 237])
        self.assertEqual(sill.bill(use_east=False)["lower"], 2677)
        self.assertEqual(sill.bill(), dict(first3=265, first4=398, first5=634, firstK=953,
                                          first9=1728, lower=2678, ms=45526, west=2733,
                                          westMs=46461, upper=2887, gap=209, optimal=False))

    def test_colour_is_not_emptiness(self):
        # A complete negative pass may still have a positive taint count.
        leaf = self.e["east1"]
        text = raw(leaf["programs"]["audit"]["ledger"]).splitlines()
        r = text[-1].split()
        self.assertTrue(int(r[5]) > 0 and int(r[9]) == 0)
        self.assertEqual(sill.inspect(sill.GROUPS["east"], 1, leaf), 122776223)
        clone = copy.deepcopy(leaf)
        clone["outputs"]["bank"]["size"] += 1
        with self.assertRaisesRegex(Invalid, "delivery"):
            sill.inspect(sill.GROUPS["east"], 1, clone)

    def test_all(self):
        self.assertEqual(sill.check(), {"apex": 274917709, "brim": 168560153, "cap": 281768396,
                                        "east": 238296786, "free": 528199025, "foil": 731768606})
