"""Regression tests on entries, time slots, dispatch, and desk charges."""
from copy import deepcopy
from struct import pack
import unittest

from tools.towpath import Invalid
from tools.atlas import upper8,beam8,crane7,cable,perturb7,tariffs
from tools.atlas.store import manifests
from tools.atlas.network import networks
from tools.atlas.chain import certificate,doc
from tools.prices import read_ledger


class LastVisit(unittest.TestCase):
    def test_geometry_gaps(self):
        # This tile was outside the first draft's s0 window. Missing
        # material is not an empty space.
        self.assertEqual(crane7.solid(253,-199),1)
        with self.assertRaisesRegex(Invalid,"untested cell"):
            crane7.solid(0,0)
        self.assertEqual(crane7.slotsD()["rows"],[[2612]]*48)
        self.assertEqual(crane7.rims7()[:3],[1582000,1587000,1590000])

    def test_inverse(self):
        clock=crane7.inverseD()
        self.assertEqual(clock["edges"],1617)
        self.assertGreaterEqual(clock["bounds"]["92"][51],1527)
        self.assertGreaterEqual(clock["bounds"]["92"][73],1602)
        self.assertEqual(crane7.phaseD()["representatives"],[10400,44544])

    def test_controllers(self):
        d=manifests()["derrick7"]["tasks"]
        self.assertEqual(crane7.receipt(d),(5873848565,90))
        d["shutter"]["inputs"]["keep"]=d["phaseW"]["inputs"]["keep"]
        with self.assertRaisesRegex(Invalid,"wrong ancestor"):
            crane7.receipt(d)

    def test_debit(self):
        a=crane7.returnD(crane7.slotsD())
        self.assertEqual(a["tail"][-1],[17,11,1847,1853])
        self.assertEqual(a["total"],65)
        self.assertEqual(crane7.red8()["price"],58)
        self.assertEqual(max(r[-1]for r in crane7.brick8()),1577014)

    def test_adverse_signatures(self):
        self.assertEqual([item[-1] for item in perturb7.controls()],
                         ["failed clearance 89 1 842","failed clearance 89 0 1","failed clearance 88 0 1"])


class Portal(unittest.TestCase):
    def test_separate_north(self):
        a=beam8.dimsVT()
        self.assertEqual(a["probes"],540)
        self.assertEqual(a["north"][:13],[[[2908,2908]]]*13)
        self.assertNotEqual(a["north"][13],a["north"][12])
        self.assertEqual(beam8.roofVT()["W"],[55,1824,1814,1814])

    def test_elbows(self):
        q=beam8.checkImpactVT()["squeeze"]
        self.assertEqual([q[k]for k in ("cases","dead","shift","early")],[690,220,240,30])
        self.assertEqual(q["sweep"][45:47],[0,1])

    def test_tunnel(self):
        f=beam8.tunnelGD()["strip"]
        # The bottom of the interval is a different chamber.
        self.assertEqual(f[0],[6,2997,1808,1834,[[1640,1650]]])
        self.assertEqual(f[-1],[11,3035,1808,1829,[]])
        self.assertEqual(beam8.pointsGD(),certificate("gondola8")["cover"]["spikes"])

    def test_byte_order(self):
        a=bytes(range(64))
        b=bytes(64)
        self.assertEqual(cable.reorder(a+b+a,pack("<III",2,1,0)),a+a+b)
        with self.assertRaisesRegex(Invalid,"duplicate"):
            cable.reorder(a+b+a,pack("<III",2,1,1))
        with self.assertRaisesRegex(Invalid,"rank length"):
            cable.reorder(a+b+a,pack("<II",0,1))

    def test_late_cut(self):
        t=cable.calendar(79,40)
        self.assertEqual(t["cap"],1898000)
        self.assertEqual(t["relaxed"],1903000)
        with self.assertRaisesRegex(Invalid,"late permit"):
            cable.calendar(80,40)

    def test_columns(self):
        d=certificate("gondola8")["layers"]
        jobs=networks()["gondola8"]["jobs"]
        self.assertEqual(sum(len(z)for _,rows in beam8.clocks(jobs) for z in rows),36956)
        parts=deepcopy(d["calendar"])
        parts["parts"]["fast"]["key"]="0_50_50_1_8_39"
        with self.assertRaises(Invalid):
            cable.partition(jobs,d["core"],parts)

    def test_price_books(self):
        groups=networks()
        offers=upper8.check(groups,manifests(),read_ledger())
        self.assertEqual(offers["body"],[90,89,80])
        self.assertEqual(offers["charge"],379)
        self.assertEqual(offers["dates"][-1],[94,74,41316])
        self.assertEqual(sum(t[-1]for t in offers["dates"]),221116)

    def test_no_overlapping_amortization(self):
        monitor=read_ledger()["monitor"]
        v=monitor["proof"]
        g=(v["states"],v["edges"],v["term"])
        a=monitor["orders"]
        self.assertEqual(upper8.resettle(a,g,89,169,{"south":17}),379)
        for edge in g[1]:
            if edge[:2]==[52,75]:
                edge[2]+=1
        with self.assertRaisesRegex(Invalid,"second debit"):
            upper8.resettle(a,g,89,169,{"south":17})

    def test_truncated_first_schedule(self):
        jobs=networks()["viaduct8"]["jobs"]
        del jobs["neckA"]
        with self.assertRaisesRegex(Invalid,"missing check"):
            tariffs.viaduct(jobs)
