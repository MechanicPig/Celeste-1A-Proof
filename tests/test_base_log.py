"""Check the historical log; do not start a compiler or rely on a user's cache."""
import tempfile
from pathlib import Path
import unittest

from tools import base_log as b
from tools.towpath import Invalid, sha


def base():
    return b.read("base.json", b.HISTORY)


def extra():
    return b.read("repeat.json", b.EXTRA)


class HistoricalRun(unittest.TestCase):
    def test_all_commands_and_anomalies(self):
        self.assertEqual(b.check(), (774, 651, 123, 5979347))

    def test_same_id_but_changed_environment(self):
        run = base()
        run["environment"]["cxx_environment"]["OMP_NUM_THREADS"] = "7"
        with self.assertRaisesRegex(Invalid, "job graph or environment"):
            b.inspect(run, extra())

    def test_unreported_replacement(self):
        first = b.plan.select()[0]
        row = base()["rows"][0]
        with tempfile.TemporaryDirectory() as d:
            target = Path(d)/"log"
            row[-1] = "\n"+row[-1]
            with self.assertRaisesRegex(Invalid, "base log digest"):
                b.record(row, first, target)
            # Even an internally consistent digest does not supply a missing final mark.
            row[-1] = row[-1].replace(first.last, "continued later")
            row[-2] = sha(row[-1].encode("ascii"))
            with self.assertRaisesRegex(Invalid, "final marker"):
                b.record(row, first, target)

    def test_unfinished_is_not_a_receipt(self):
        run = base()
        name, digest, part = run["incomplete"]
        job = next(j for j in b.plan.select() if j.name == name)
        row = next(r for r in run["rows"] if r[0] == name)
        row[-2:] = [digest, part]
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(Invalid, "final marker"):
                b.record(row, job, Path(d)/"log")

    def test_cannot_substitute_check_on_a_different_job(self):
        run = base()
        repeated = extra()
        repeated[1] = run["rows"][0]
        with self.assertRaisesRegex(Invalid, "cross-check scope"):
            b.inspect(run, repeated)

    def test_old_elapsed_honestly_exposes_gap(self):
        row = next(r for r in base()["rows"] if r[0] == b.GAP)
        job = next(j for j in b.plan.select() if j.name == b.GAP)
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(b.record(row, job, Path(d)/"log"), 2654829)
            self.assertNotEqual(row[-2], extra()[0][-2])
            self.assertEqual(b.normal(row[-1]), b.normal(extra()[0][-1]))

    def test_frontier_deduplication(self):
        counts = b.manifest(b.plan.select())
        self.assertEqual(counts, [296, 15317929279])
        self.assertEqual(b.manifest(b.plan.select()*2), counts)

    def test_log_tamper(self):
        with self.assertRaisesRegex(Invalid, "archive changed"):
            b.read("repeat.json", b.HISTORY)


if __name__ == "__main__":
    unittest.main()
