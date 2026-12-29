import unittest
from unittest.mock import patch

from tools.atlas import arch, relay as r, sill
from tools.atlas.network import order
from tools.atlas.store import raw
from tools.towpath import Invalid


class Relay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.groups = {k: r.assemble(k) for k in r.WAVES}

    def test_mark_and_return(self):
        t = raw(self.groups["mark"]["owed0"]["inputs"]["cells"])
        self.assertEqual(r.headroom(t), (625, 429))
        # Early proposed narrow-column invariant is false at 14.
        grid = t.decode().splitlines()
        w = grid[int(grid[0])+1:]
        def open_at(x, f):
            return all(w[(j+24)//8][(i+24)//8] == "0"
                       for i in range(x-4, x+4) for j in range(f-6, f))
        self.assertFalse(open_at(251, 13))
        self.assertTrue(open_at(251, 14))
        self.assertTrue(any(open_at(x, 16) and not open_at(x, 17) for x in range(4, 317)))
        m = raw(self.groups["date"]["beam7"]["inputs"]["cells"])
        self.assertEqual(r.revisit(m), 2442)
        self.assertEqual(r.lift(m, 276, 300, -1, 71), 3942)

    def test_full_date_not_earlier_shortcut(self):
        z = self.groups["date"]
        self.assertEqual(order(z, ["beam7"]), list(r.WAVES["date"].names))
        self.assertEqual(len(z["beam0"]["parents"]), 0)
        self.assertEqual(r.strip(106, z, "beam7"), (3870, 0, 0))
        deck = arch.assemble("pillar")
        self.assertEqual(r.strip(105, deck, "deck2"), (15721, 702, 937))
        with self.assertRaisesRegex(Invalid, "provenance"):
            r.strip(106, deck, "deck2")
        with self.assertRaisesRegex(Invalid, "date coverage"):
            pg = r.prices()["105"]["pages"]
            r.certify(105, pg[:-1], raw(deck["deck2"]["programs"]["source"]["ledger"])
                      .decode().splitlines())

    @staticmethod
    def sample(x, f, speed=780, east=0, attack=0, phase=0):
        t = [0]*16
        t[6] = attack
        return arch.WIRE.pack(x+(f<<9)+(phase<<17)+(145<<24),
                              speed, 0, 0, 0, east, 0, *t)

    def test_no_help_from_other_coordinate(self):
        p = self.sample(299, 6, 1080)+self.sample(298, 12, 780)+self.sample(298, 14, 781)
        got = r.observe(106, 102, p)
        self.assertEqual((got["east"], got["pre"], got["fast_f"]), (1080, 781, 14))
        got = r.observe(105, 96, self.sample(282, 25, 750)+self.sample(282, 26, 980))
        self.assertEqual((got["lead"], got["tail"]), (750, 1))

    def test_west_corner_must_be_bare(self):
        for unsafe in (dict(east=1), dict(attack=1), dict(phase=3)):
            with self.subTest(unsafe=unsafe), self.assertRaisesRegex(Invalid, "west kick"):
                r.observe(105, 92, self.sample(278, 26, **unsafe))
        self.assertEqual(r.observe(105, 92, self.sample(278, 29, east=1))["release"], 0)
        with self.assertRaisesRegex(Invalid, "shaft state"):
            r.observe(105, 93, self.sample(280, 32, phase=3))

    def test_paid_refund(self):
        self.assertEqual(r.arithmetic(), (42, 11312))
        self.assertEqual(r.invoice(8, 3), 11312)
        with self.assertRaisesRegex(Invalid, "delayed release"):
            r.invoice(9, 3)
        with patch.object(r, "invoice", return_value=11400), self.assertRaises(Invalid):
            r.arithmetic()

    def test_explicit_last_movement(self):
        j = self.groups["last"]["rightmost0"]
        for p in j["programs"].values():
            self.assertIn(b"if(day!=109||a.wr[0]<=1440)return;", p["kernel"])
            self.assertIn(b"d&&day>4&&day!=109", p["kernel"])
            self.assertIn(b"for(int m=0;m<1;m++)", p["kernel"])
        self.assertEqual(r.inspect(r.WAVES["last"], 0, j), (1023287276, 0))

    def test_compare_admissions(self):
        z = self.groups["climb"]
        self.assertEqual(z["pilaster0"]["parents"]["guide"], z["flight7"]["outputs"]["bank"])
        self.assertEqual(self.groups["width"]["bay0"]["parents"]["guide"],
                         self.groups["width"]["rim3b"]["outputs"]["bank"])
        final = r.WAVES["climb"]
        self.assertEqual([r.inspect(final, i, z[k])[1] for i, k in enumerate(final.names)],
                         [129, 89, 0])
        for p in z["pilaster2"]["programs"].values():
            self.assertIn(b"if(x>=41)a.wr[i]=1110;", p["kernel"])
            self.assertIn(b"a.r=cl(a.r,1326);", p["kernel"])

    def test_entire_schedule(self):
        rows = r.check()
        self.assertEqual(sum(n for n, _ in rows.values()), 7991053667)
        self.assertEqual([k for k, (_, n) in rows.items() if n], ["date"])
        self.assertEqual(rows["date"][1], 16098)
        self.assertEqual(r.schedule(), (400, 400, 400, 400, 400, 403, 413))
        for i in range(5):
            due = list(r.schedule())
            due[i] -= 1
            with patch.object(r, "schedule", return_value=due):
                self.assertEqual(r.bill()["lower"], 2679)
        self.assertEqual(r.bill()["lower"], 2680)
        self.assertEqual(r.bill()["west"], 2735)
        self.assertEqual(r.bill(arch.bill(sill.bill(use_east=False)))["lower"], 2679)


if __name__ == "__main__":
    unittest.main()
