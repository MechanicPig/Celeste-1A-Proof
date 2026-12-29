import copy
import unittest
from unittest.mock import patch

from tools.atlas import skew
from tools.atlas.network import order
from tools.atlas.store import raw
from tools.towpath import Invalid


class Skew(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.early = skew.assemble("early")
        cls.along = skew.assemble("along")
        cls.late = skew.assemble("late")

    def test_unpaid_line(self):
        board = raw(self.early["ink0"]["inputs"]["cells"])
        self.assertEqual(skew.ceiling(board), 726)
        rows = board.splitlines(keepends=True)
        a = 5+(8+24)//8
        b = (256+24)//8
        self.assertEqual(rows[a][b:b+1], b"0")
        rows[a] = rows[a][:b]+b"1"+rows[a][b+1:]
        with self.assertRaisesRegex(Invalid, "R1 support"):
            skew.ceiling(b"".join(rows))

    def test_no_mix(self):
        q = skew.bill()
        self.assertEqual(q, dict(first3=265, first4=398, first5=631, firstK=950,
                                 first9=1725, lower=2675, ms=45475, west=2730,
                                 westMs=46410, upper=2887, gap=212, optimal=False))
        costs = [(a+b, a+b+(133 if b <= 148 else 129))
                 for a in range(120, 126) for b in range(143, 157)
                 if a > 122 or b >= 145]
        self.assertEqual(min(x for x, _ in costs), q["first3"])
        self.assertEqual(min(y for _, y in costs), q["first4"])
        self.assertEqual(120+149+129, q["first4"])
        self.assertEqual(120+145+133, q["first4"])
        with self.assertRaisesRegex(Invalid, "wrong base"):
            skew.bill(dict(q))

    def test_no_expired_cut(self):
        self.assertEqual(order(self.along, ["leanRay"]), [*skew.BANKS, "leanRay"])
        self.assertEqual(order(self.late, ["longWay"])[-2:], ["atop3b", "longWay"])
        self.assertEqual([skew.date(k) for k in skew.BANKS],
                         [(105, 99)]*3 + [(104, 99)]*3 + [(104, 66)]*7)
        for k in ("loose", "leanRay"):
            self.assertEqual(self.along[k]["parents"]["guide"]["key"], "lineM")
        self.assertEqual(skew.inspect("loose", self.along["loose"]), 0)

    def test_band_without_holes(self):
        # Integer endpoints only; the continuum is by the interval
        # inequalities (Skew.spread), not this finite enumeration.
        for cap in range(1019, 30001):
            last = 1018
            for i in range(38):
                top = cap if last >= 3000 else min(cap, last+54)
                self.assertGreater(top, last)
                last = top
                if last == cap:
                    break
            self.assertEqual(last, cap)

    def test_tampering(self):
        j = copy.deepcopy(self.along["lineJ"])
        j["outputs"]["bank"]["size"] -= 32
        with self.assertRaisesRegex(Invalid, "Skew projected returns"):
            skew.inspect("lineJ", j)
        wrong = skew.ray
        with patch.object(skew, "ray", side_effect=lambda s: wrong(s).replace("low=top;", "low=top+1;")):
            with self.assertRaisesRegex(Invalid, "Skew source: leanRay"):
                skew.assemble("along")

    def test_reconstruction(self):
        self.assertEqual(skew.check(), {"early": 1102829053, "along": 5235558824, "late": 160824469})
