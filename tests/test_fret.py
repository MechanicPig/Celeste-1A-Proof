import copy
from fractions import Fraction
from unittest import TestCase
from unittest.mock import patch

from tools.atlas import fret as f, needle, relay, sill, arch
from tools.atlas.store import raw
from tools.towpath import Invalid


class Fret(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = f.index()
        cls.parent = dict(limits=[120,135,143], prices=(305,331,337))

    def test_price_requires_all_three_cutoffs(self):
        self.assertEqual(f.price(self.parent, (93,85)), 308)
        for lower in ((92,85),(93,84)):
            with self.assertRaisesRegex(Invalid, "joint price"):
                f.price(self.parent, lower)
        for i in range(3):
            z = copy.deepcopy(self.parent)
            z["limits"][i] -= 1
            with self.assertRaisesRegex(Invalid, "prefix"):
                f.price(z, (93,85))

    def test_split_dates_cover_once(self):
        self.assertEqual(f.calendar(self.rows), 112)
        for amend in ([], [9,9], [8,10], [8,9]):
            trial = copy.deepcopy(self.rows)
            trial["c08x9"][2] = amend
            with self.subTest(amend=amend), self.assertRaises(Invalid):
                f.calendar(trial)
        trial = copy.deepcopy(self.rows)
        trial.pop("n10")
        with self.assertRaisesRegex(Invalid, "payment"):
            f.calendar(trial)

    def test_heat_is_limited_by_real_time(self):
        s, n = f.build("c08", "gC119:226", [8,8])
        self.assertEqual(n, 74)
        self.assertIn(b"heat=98*YS", s)
        self.assertIn(b"if(!press||day<8||day>8)return;", s)
        self.assertIn(b"day<=20+14", s)
        self.assertEqual(f.heat("c08", [9,10]), (10,116))
        with self.assertRaisesRegex(Invalid, "date"):
            f.build("c08", "-", [7,9])

    def test_early_rejection_must_still_be_safe(self):
        b, n = f.build("c08", "-", [8,8])
        # A false per-layer floor near the end would discard a possible exit.
        bad = b.replace(b"3014999,3019000", b"3018000,3019000")
        self.assertNotEqual(b, bad)
        with self.assertRaisesRegex(Invalid, "unsafe"):
            f.budgets("c08", [8,8], bad, n)
        self.assertEqual(f.budgets("c08", [8,8], b, n), 3018006)

    def test_stale_clock_or_low_count(self):
        for name in ("ridgeQ","shaft7","n10","c08x9"):
            k, mask, dates, kernel, ledger = self.rows[name]
            export, n = f.build(k, mask, dates)
            self.assertEqual(f.sha(export), kernel)
            self.assertEqual(n+1, f.expense(k))
            self.assertIn(b"int grip=5;", export)
            self.assertIn(b"if(locked&&y<=127&&oldLift()==0)return;", export)
            if k in needle.hotN:
                self.assertIn(b"grip=5;locked=false;incoming()", export)
            data = (f.FOLDER/(name+".out")).read_bytes()
            self.assertEqual(f.sha(data), ledger)
            with self.assertRaisesRegex(Invalid, "alarm"):
                f.columns(data.replace(b"terminal 0", b"terminal 1"), n,
                          dates[0] if dates else (10 if k=="n10" else 1))
            with self.assertRaisesRegex(Invalid, "missing day"):
                f.columns(data, n-1, 1)

    def test_high_and_low_return_are_not_interchangeable(self):
        hot = raw(f.manifests()["needle12a"]["tasks"]["ridgeFresh"]["kernel"])
        late, n = f.build("ridgeAge", "gC110:180")
        self.assertEqual(n, 38)
        self.assertIn(b"a.u=11100;", hot)
        self.assertIn(b"a.u=7200;", late)
        self.assertIn(b"y=127;y<=129", late)
        self.assertIn(b"a.high=0;", late)
        self.assertEqual(f.descent(), 2120)
        # Deliberately allow 3 integer pixels: with the engine's dt,
        # 120 is not an unconditional 2-pixel upper bound.
        self.assertGreater(120*needle.DT, Fraction(2))

    def test_vehicle_clocks(self):
        self.assertEqual(f.interference(), (77,86,29,2906))
        self.assertEqual(f.return_prices(), (85,85,85,86,87,89,85))
        self.assertEqual(f.anchors(), (93,85))
        with patch.object(needle, "DX", [*needle.DX[:-1],69]), self.assertRaises(Invalid):
            f.interference()

    def test_shadow_is_not_a_charged_ride(self):
        code, n = f.build("shadow", "gC122:211")
        self.assertEqual(n, 74)
        self.assertIn(b"day<16||day>28", code)
        self.assertIn(b"a.attack=a.extra=a.i2=18", code)
        self.assertIn(b"a.l=2340", code)
        self.assertIn(b"u.vx(0);u.vy(240*YS);put(U,u)", code)
        self.assertIn(b"d.charged=1;", code)
        self.assertNotIn(b"if(!press||", code)

    def test_controller_population(self):
        report = f.check(self.parent)
        self.assertEqual(report["amount"], 308)
        self.assertEqual((report["checks"],report["slots"]), (42,112))
        self.assertEqual(report["edges"], 18490323972)
        self.assertEqual(report["peak"], 7381074)
        self.assertEqual(report["rejected"], 3018006)

    def test_billing_does_not_upgrade_all_branches(self):
        self.assertEqual(f.tail(308), [
            [953,1131,1077,1135,1239,1259,1122],
            [1008,1186,1132,1061,1165,1185,1048]])
        self.assertEqual([b-a for a,b in zip(f.tail(305)[0], f.tail(308)[0])],
                         [3,0,0,3,0,0,0])
        fees = f.bill()
        self.assertEqual((fees["lower"],fees["west"],fees["gap"]), (2683,2738,204))
        relaxed = relay.bill(arch.bill(sill.bill(use_east=False)))
        self.assertEqual(f.bill(relaxed)["lower"], 2682)
        with self.assertRaisesRegex(Invalid, "history split"):
            f.bill(fees)
