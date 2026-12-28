"""Regression and adversarial tests for 12 -> 12a -> end."""
import copy
from unittest import TestCase

from tools.towpath import Invalid
from tools.atlas import arch12,needle,stone12,return12 as r,tariffs
from tools.atlas.chain import certificate
from tools.atlas.network import networks,order
from tools.atlas.store import manifests


class Cuts(TestCase):
    def test_drift_is_mandatory(self):
        self.assertEqual(r.pulseFA()["days"][-1][1],0)
        # Control: remove any one of the last six mandatory boosts.
        for age in range(1,7):
            self.assertTrue(r.pulseFA(1<<age)["partial"])
        self.assertEqual(r.forcedFA()["margin"],489)

    def test_entire_lip(self):
        self.assertEqual(r.shelfFA()["checks"]["stone"],3886)
        with self.assertRaisesRegex(Invalid,"uncovered cell"):
            r.atW(3540,2950,11)
        self.assertEqual(r.freshFA()["reach"],[2768,11])

    def test_one_more_pixel(self):
        probes,arms,price=r.sealT()
        self.assertEqual((probes,price),(10044,82))
        self.assertEqual(arms[0],arms[5])
        self.assertFalse(arms[5][1])
        self.assertTrue(arms[6][1])
        with self.assertRaisesRegex(Invalid,"unprotected shelf"):
            r.sealT(trigger=60)

    def test_rebuild_clock(self):
        x=r.birthFA()
        self.assertEqual(x["absolute"],131)
        self.assertEqual(x["front"][-1],4089687)
        self.assertGreaterEqual(x["early"][-1],4095000)
        self.assertEqual(x["early"],stone12.expandC(325,21,delay=7))

    def test_reentry_words(self):
        self.assertEqual(sum(map(len,r.enumerateT().values())),111)
        self.assertEqual(len(r.component()["drop"]),17)
        self.assertEqual(r.returns(dict(late=21,cold=62),82),337)
        with self.assertRaisesRegex(Invalid,"renewal prices"):
            r.returns(dict(late=21,cold=62),81)

    def test_coupling(self):
        self.assertEqual(r.pair([120,135,143],[90,82],131,337),(305,331,337))
        for g in ([119,135,143],[120,134,143],[120,135,142]):
            with self.assertRaisesRegex(Invalid,"joint window"):
                r.pair(g,[90,82],131,337)


class Calendars(TestCase):
    def test_early_west_cap(self):
        # Previously the uncapped phase-15 motor speed 141 produced
        # 2921420. The credited boost is at most 130, not the raw speed.
        self.assertEqual((arch12.VX[15],arch12.ramp(21)),(141,(15,2861000,130)))
        self.assertEqual(dict(arch12.cuts()["limit33"])[15],2921000)
        h=2861000
        for _ in range(12):
            h=needle.bonus(h)+needle.height(160+141)
        self.assertEqual(h,2921420)

    def test_narrow_suppliers(self):
        cover=arch12.find()
        self.assertEqual(len(cover["suppliers"]),624)
        self.assertEqual(len(arch12.phases()["cover"]),101)
        self.assertEqual(cover["use"]["G70_30_-6"],42)
        with self.assertRaisesRegex(Invalid,"missing cold supplier"):
            arch12.find(arch12.tops)
        with self.assertRaisesRegex(Invalid,"missing cold supplier"):
            arch12.find(target=63)

    def test_arch_up_mode_is_not_zero(self):
        group=copy.deepcopy(manifests()["oriel12"]["tasks"])
        self.assertEqual(needle.predecessor(group),(9825840861,112))
        self.assertEqual(group["archUp"]["args"][2],"1")
        group["archUp"]["args"][2]="0"
        with self.assertRaisesRegex(Invalid,"offer archUp"):
            needle.predecessor(group)

    def test_last_west_read(self):
        a,b=stone12.brakeSL(82),stone12.brakeSL(83)
        self.assertEqual(a["drop"][0],229)
        self.assertGreaterEqual(b["drop"][0],230)

    def test_joint_release(self):
        self.assertEqual(needle.timecheck(manifests()["needle12a"]["tasks"]),
                         (11352932019,90,82))
        a=needle.coldClockN()
        self.assertEqual(min(d+f for k,j,d,f in a["price"]),90)
        self.assertEqual(a["price"][8],["shaft5",5,25,65])

    def test_last_contact_removed(self):
        tasks=copy.deepcopy(manifests()["needle12a"]["tasks"])
        del tasks["shadow"]
        with self.assertRaisesRegex(Invalid,"second-room family"):
            needle.levy(tasks,needle.clocksN())

    def test_two_independent_fronts(self):
        self.assertEqual(len(stone12.tunnel()["curves"]),37)
        x=stone12.tunnelY(325,21,-6,False)
        self.assertEqual(x,stone12.expandC(325,21,delay=14))
        # The first 23 projected maxima actually coincide for delays 13
        # and 14. A one-step perturbation is not automatically visible
        # before the chosen cutoff. Continue the model, not the player.
        a,b=(stone12.expandC(325,24,delay=d) for d in (13,14))
        self.assertEqual(a[:23],b[:23])
        self.assertEqual((a[-1],b[-1]),(4135156,4134211))
        self.assertEqual(a,stone12.tunnelY(325,24,-5,False))
        self.assertEqual(b,stone12.tunnelY(325,24,-6,False))
        self.assertEqual(stone12.expandC(325,21,delay=11)[-1],4089965)


class LastOffer(TestCase):
    def test_last_front(self):
        legs=networks()["slalom12"]["jobs"]
        self.assertEqual(order(legs,["left2"]),["left1","left2"])
        self.assertEqual(tariffs.slalom(legs),(93751958138,120))
        # Correct old hand-off digest but an incomplete page is not enough.
        legs["left2"]["parents"]["old"]["size"]-=64
        with self.assertRaisesRegex(Invalid,"unsupported restart"):
            tariffs.slalom(legs)

    def test_reprice_all(self):
        self.assertEqual(r.check(networks(),manifests())["prices"],(305,331,337))


class Controls(TestCase):
    def test_end_signatures(self):
        from tools.atlas.perturb12 import plans
        rows=list(plans())
        self.assertEqual([p[0] for p in rows[:5]],["dwon","renew","short","push","divide"])
        self.assertEqual(len(rows),13)
        self.assertEqual(rows[3][-1],"failed clearance 66 0 1")
        self.assertEqual([p[0] for p in rows[5:] if p[-1].startswith("failed")],
                         ["broadc08","broadc11","broadc14"])

    def test_trigger_loss(self):
        from tools.atlas.perturb12 import gate,plans,pressure
        _,t,_,_,gold=next(plans())
        with self.assertRaisesRegex(Invalid,"non-unique mutation"):
            gate(t)
        with self.assertRaisesRegex(Invalid,"changed before cutoff"):
            pressure(gold,gold)


class HeadLink(TestCase):
    def test_current_east_does_not_use_the_old_413(self):
        from tools.prices import read_ledger
        d=copy.deepcopy(read_ledger())
        fees=d["payments"]
        self.assertEqual((fees["upstream"]["first"][0],fees["cascade"]),(413,419))
        self.assertEqual(list(map(min,r.chapters(d,305))),[950,989])
        fees["cascade"]=413
        with self.assertRaisesRegex(Invalid,"current days"):
            r.chapters(d,305)

    def test_carry_the_charge_to_every_applicable_history(self):
        from tools.prices import read_ledger
        d=copy.deepcopy(read_ledger())
        d["payments"]["knot"][1][3]-=1
        with self.assertRaisesRegex(Invalid,"12 offer not used"):
            r.chapters(d,305)
