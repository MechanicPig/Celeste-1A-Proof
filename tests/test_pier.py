import copy
import unittest
from unittest.mock import patch

from tools.atlas import pier
from tools.atlas.network import order
from tools.atlas.store import raw
from tools.towpath import Invalid


class Pier(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = pier.assemble()

    def test_calendars(self):
        self.assertEqual(pier.check(), {
            "body placements": 210, "jobs": 8,
            "forward contributions": 1432130249, "direct control": 899066066})
        self.assertEqual(pier.receipt("foil", self.jobs["foil"]), 0)

    def test_different_calendars(self):
        for k, days, guide in (("lip", 102, "tow2b"), ("wake", 103, "wing2b"),
                               ("turn", 103, "wind"), ("bare", 103, "wing2b")):
            j = self.jobs[k]
            self.assertEqual(j["parents"]["guide"]["key"], guide)
            self.assertEqual({p["args"][1] for p in j["programs"].values()}, {str(days)})
        # The all-root and the 66-root proofs both stand without pass2.
        for k in ("lip", "turn", "bare"):
            self.assertNotIn("pass2", order(self.jobs, (k,)))
        self.assertNotIn("wind", order(self.jobs, ("bare",)))
        self.assertIn("ink0", order(self.jobs, ("ink1",)))

    def test_identical_branch_programs(self):
        for role in ("source", "audit"):
            turn = self.jobs["turn"]["programs"][role]
            bare = self.jobs["bare"]["programs"][role]
            self.assertEqual(turn["kernel"], bare["kernel"])
            self.assertNotEqual(turn["ledger"]["id"], bare["ledger"]["id"])
            self.assertIn(b"if(y<=10)req(ww[0]<=1295", self.jobs["raw"]["programs"][role]["kernel"])
        self.assertIn(b"pushed+exits==probed", self.jobs["raw"]["programs"]["audit"]["kernel"])

    def test_altered_rule(self):
        with patch.dict(pier.PARTS, {"wind": [(29, 57, "r/78")]}):
            with self.assertRaisesRegex(Invalid, "wind source reconstruction"):
                pier.assemble()

    def test_spring_pocket(self):
        board = raw(self.jobs["lip"]["inputs"]["cells"])
        rows = board.splitlines(keepends=True)
        # remove the east wall at world-local x=112, y=144
        i = 4 + (144+24)//8
        j = (112+24)//8
        self.assertEqual(rows[i][j:j+1], b"1")
        rows[i] = rows[i][:j] + b"0" + rows[i][j+1:]
        with self.assertRaisesRegex(Invalid, "east wall"):
            pier.geometry(b"".join(rows))

    def test_wrong_projection(self):
        job = copy.deepcopy(self.jobs["wake"])
        job["outputs"]["bank"]["size"] += 32
        with self.assertRaisesRegex(Invalid, "StampL length"):
            pier.receipt("wake", job)

    def test_early_mark(self):
        job = copy.deepcopy(self.jobs["ink1"])
        job["programs"] = self.jobs["ink0"]["programs"]
        with self.assertRaisesRegex(Invalid, "Pier admissions"):
            pier.receipt("ink1", job)

    def test_omit_fresh_geometry(self):
        # Same 66 starts and 103 dates, different intermediate restrictions.
        job = copy.deepcopy(self.jobs["turn"])
        job["programs"]["audit"] = self.jobs["bare"]["programs"]["audit"]
        with self.assertRaisesRegex(Invalid, "stage mismatch"):
            pier.receipt("turn", job)

    def test_same_history_prices(self):
        # The two diagonals tie. Cross-pairing 120 and 143 loses one.
        paid = [a+b+(132 if b <= 148 else 128)
                for a in range(120, 129) for b in range(143, 154)
                if a > 120 or b >= 144]
        z = pier.bill()
        self.assertEqual(min(paid), 396)
        self.assertEqual(z, dict(first3=264, first4=396, first5=629,
                                 firstK=948, first9=1723, lower=2673, ms=45441,
                                 west=2728, westMs=46376, upper=2887, gap=214, optimal=False))
        self.assertLess(120+143+132, z["first4"])
