import copy
import unittest
from unittest.mock import patch

from tools.atlas import rise
from tools.atlas.network import order
from tools.atlas.store import raw
from tools.towpath import Invalid


class Rise(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = rise.assemble()

    def test_same_price_two_histories(self):
        self.assertEqual(rise.check(), {"jobs": 9, "contributions": 2846073799, "end": 4602658})
        self.assertEqual(rise.bill(), dict(first3=264, first4=397, first5=630,
                         firstK=949, first9=1724, lower=2674, ms=45458,
                         west=2729, westMs=46393, gap=213, upper=2887, optimal=False))
        # Taking either side of the minimum as a universal premise loses an admission.
        self.assertEqual(264+133, 120+149+128)
        self.assertLess(120+149+128, 398)
        self.assertLess(264+133, 398)

    def test_nothing_expires_at_91(self):
        names = order(self.jobs, ["rise"])
        self.assertEqual(names, ["top3b", "tilt3b", *rise.STEPS, "rise"])
        self.assertEqual([int(self.jobs[n]["programs"]["source"]["args"][1])
                          for n in names], [96]+[92]*8)
        for name in rise.STEPS:
            self.assertEqual(self.jobs[name]["outputs"]["bank"]["size"] % 32, (92*4) % 32)

    def test_drop_last_day(self):
        job = self.jobs["rise"]
        a = job["programs"]["source"]["ledger"]
        # Historical source stopped after an empty frontier on day 91.
        # It is not the complete 92-day transcript.
        lines = raw(a).splitlines(keepends=True)
        self.assertTrue(lines[-2].startswith(b"92 0 0 0 0 "))
        old = b"".join(lines[:-2]+lines[-1:])
        with patch.object(rise.pier, "raw", side_effect=lambda f: old if f is a else raw(f)):
            with self.assertRaisesRegex(Invalid, "Pier calendar"):
                rise.inspect("rise", job)

    def test_wrong_width(self):
        job = copy.deepcopy(self.jobs["upF"])
        job["outputs"]["bank"]["size"] -= 32
        with self.assertRaisesRegex(Invalid, "Rise packet shape"):
            rise.inspect("upF", job)

    def test_both_rules_matter(self):
        programs = {k: self.jobs[k]["programs"]["source"] for k in rise.LEAVES}
        for k in rise.LEAVES[:2]:
            self.assertEqual(rise.inspect(k, self.jobs[k]), 0)
            self.assertTrue(raw(programs[k]["ledger"]).splitlines()[-1].startswith(b"Goal 92 "))
        with self.assertRaisesRegex(Invalid, "Rise counts"):
            job = copy.deepcopy(self.jobs["rise"])
            job["programs"]["source"] = programs["noLock"]
            rise.inspect("rise", job)

    def test_reject_relaxing_climb_window(self):
        old = self.jobs["signed3"]["programs"]["source"]["kernel"]
        code = rise.build("rise", "source", raw(old))
        later = rise.build("rise", "source", raw(old), latest=39)
        self.assertEqual(code.replace(b"day>=36&&day<=38", b"day>=36&&day<=39"), later)
        self.assertNotEqual(later, code)
        self.assertTrue(b"pre-existing climb" in code)

    def test_erroneous_spool(self):
        with patch.object(rise, "stream", side_effect=lambda s: s):
            with self.assertRaisesRegex(Invalid, "upBsource"):
                rise.assemble()
