"""Changing the resource date, packet layout or sensor debt must fail."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from tools.atlas import bell11 as b, frozen11,chain
from tools.atlas.store import raw, manifests
from tools.atlas.chain import certificate,doc
from tools.towpath import Invalid


class Geometry(TestCase):
    def test_terrain(self):
        cells=b.stage(manifests())
        c=b.clear(cells)
        self.assertEqual(b.placements(c),2210)
        self.assertEqual(b.corners(cells,c),5135)
        self.assertEqual(b.trigger(c),[94,62])

    def test_gap(self):
        cells=b.stage(manifests())
        for y in (-314,-315):
            for x in (456,457):
                cells[x,y]=0
        with self.assertRaisesRegex(Invalid,"lower gap"):
            b.placements(b.clear(cells))

    def test_different_hidden_state(self):
        b.evidence()
        example=certificate("vernier11")["counterexample"]
        p,q=example["samples"][:2]
        self.assertNotEqual(p["card"]["climbNoMoveTimer"],q["card"]["climbNoMoveTimer"])
        self.assertEqual(p["car"],q["car"])

    def test_ages(self):
        curve=b.motor()
        self.assertEqual(curve["high"][:5],[0,0,0,1,1])
        self.assertEqual((b.margin()[85],b.margin()[80]),(4791,18480))

    def test_revisit(self):
        adj=deepcopy(doc("data/doors.json")["chambers"])
        self.assertEqual(b.back(adj,b.motor()),[139,139,142])
        adj["1"].append("12")
        with self.assertRaisesRegex(Invalid,"uncovered return"):
            b.back(adj,b.motor())

    def test_mover_too_early(self):
        curve=deepcopy(b.motor())
        curve["high"][11]=14
        with self.assertRaisesRegex(Invalid,"early credit"):
            b.back(doc("data/doors.json")["chambers"],curve)

    def test_first_contact(self):
        for key in ("wide","respawn"):
            d=frozen11.data(key)[1]
            self.assertEqual(frozen11.dates(key,d),41)
            d["rows"][39][1]=40
            with self.assertRaisesRegex(Invalid,"early heat or exit"):
                frozen11.dates(key,d)


class Ledger(TestCase):
    def setUp(self):
        self.jobs=manifests()["vernier11"]["tasks"]
        self.old=deepcopy(certificate("vernier11"))

    def test_exact(self):
        q=b.check(manifests())
        self.assertEqual(q["charge"],179)
        self.assertEqual(q["aligned"][1],[3083,1047])
        self.assertEqual(q["submitted"],101277686)

    def test_root_does_not_close(self):
        cases=self.old["runs"]["cases"]
        self.assertEqual((cases["root"]["n"],cases["attic"]["n"]),(138,138))
        self.assertEqual(cases["root"]["summary"]["terminal"],47730)
        cases["attic"]["summary"]["terminal"]=1
        with self.assertRaisesRegex(Invalid,"static alarm attic"):
            b.static(self.jobs,cases)
        with patch.object(chain,"certificate",return_value=self.old):
            with self.assertRaisesRegex(Invalid,"colour hint"):
                chain.chamber()

    def test_split_last(self):
        rec=self.old["runs"]["cases"]
        self.assertEqual(self.jobs["cam"]["days"],80)
        self.assertEqual(self.jobs["last"]["days"],77)
        rec["last"]["extra"]["window"]=[62,67]
        with self.assertRaisesRegex(Invalid,"first-event totals"):
            b.firsts(self.jobs,rec,self.old["first"],b.motor(),b.margin())

    def test_late_has_one_spare(self):
        runs=self.old["runs"]["cases"]
        self.assertEqual(110+runs["newborn"]["n"]+1,140)
        runs["newborn"]["n"]-=1
        self.jobs["newborn"]["days"]-=1
        with self.assertRaisesRegex(Invalid,"any late starter"):
            b.firsts(self.jobs,runs,self.old["first"],b.motor(),b.margin())

    def test_hot_join_is_not_a_cold_join(self):
        self.jobs["early"]["kernel"]=self.jobs["rebate"]["kernel"]
        with self.assertRaisesRegex(Invalid,"premature subsumption early"):
            b.settled(self.jobs)

    def test_spurious_recipient(self):
        data=raw(self.jobs["ordered"]["outputs"]["g.arm"])
        row=list(b.PACKET.unpack_from(data))
        row[1]=(row[1]&~511)|323
        with self.assertRaisesRegex(Invalid,"sensor position"):
            b.count_envelopes(b.PACKET.pack(*row),b.SLICES["ordered"])
