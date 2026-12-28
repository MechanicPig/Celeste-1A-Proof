"""Adversarial tests for moving-day and projected-state certificates."""
from collections import Counter
from copy import deepcopy
import unittest

from tools.towpath import Invalid
from tools.atlas import apex, iris, shaft
from tools.atlas.chain import certificate
from tools.atlas.store import manifests, raw
from tools.atlas.layers import parse
from tools.atlas.physical import canonical
from tools.atlas.transfer import dates, links, pressure_days, supplied


class Handoffs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=manifests()

    def task(self,group,key):
        return self.data[group]["tasks"][key]

    def test_aperture_constants_come_from_programs(self):
        self.assertEqual(shaft.check(self.data),(69,43,12,36,41,33,63))

    def test_inverted_edge(self):
        graph=apex.graph()
        goal=[apex.GO]*apex.WIDTH
        prior=apex.before_row(graph,goal,0)
        movable=next(i for i,t in enumerate(prior) if t<apex.GO)
        prior[movable]+=1
        with self.assertRaisesRegex(Invalid,"predecessor"):
            apex.checkrow(graph,prior,goal,0)

    def test_aperture_no_replacement(self):
        jobs=deepcopy(self.data["cam9"]["tasks"])
        del jobs["max35"]
        with self.assertRaisesRegex(Invalid,"aperture results"):
            shaft.reserve(jobs,apex.barriers())

    def test_non_cumulative_pressure(self):
        # The old uniform receipt parser incorrectly treated all last five
        # columns as cumulative, rejecting the valid day 92 in XA.
        job=self.task("harp11","XA")
        out=raw(job["ledger"])
        counts=pressure_days(job)
        self.assertEqual([counts[91],counts[92]],[7781,7768])
        parse(out,109,sensors=counts)
        counts[91]-=1
        counts[92]+=1
        with self.assertRaisesRegex(Invalid,"unfunded sensor day"):
            parse(out,109,sensors=counts)
        with self.assertRaisesRegex(Invalid,"reversed counters"):
            parse(out,109)

    def test_posts_are_not_births(self):
        # g1 records height probes even with static entry. A one-time launch
        # must still obey its remaining budget and the exact probe class.
        j=self.task("harbor9","g1")
        data=raw(j["ledger"])
        self.assertEqual(data.count(b"Post "),6)
        supplied("g1",j,data)
        with self.assertRaisesRegex(Invalid,"invalid Post"):
            supplied("g1",j,data.replace(b"Post 25 0",b"Post 26 0",1))

    def test_timed_seeds(self):
        j=self.task("harbor9","claim23")
        b=raw(j["inputs"]["g.arm"])
        ds=dates("claim23",b,j["days"])
        self.assertEqual((min(ds),max(ds),sum(ds.values())),(3,9,1370))
        with self.assertRaisesRegex(Invalid,"unscheduled arrival"):
            dates("claim23",bytes(4)+b[4:],j["days"])
        with self.assertRaisesRegex(Invalid,"unfunded daily arrival"):
            supplied("claim23",j,raw(j["ledger"]).replace(b"1 0 ",b"1 1 ",1))

    def test_other_age(self):
        job=deepcopy(self.task("harbor9","g10"))
        job["supplier"][1]="bridge"
        with self.assertRaisesRegex(Invalid,"missing seller"):
            links("harbor9","g10",job,certificate("harbor9")["jobs"]["g10"],self.data)

    def test_ledger_order(self):
        b=b"ABCXAB"
        self.assertEqual(canonical(b,2),b"ABABCX")
        with self.assertRaisesRegex(Invalid,"split record"):
            canonical(b,5)

    def test_lip_margin_and_seam(self):
        jobs=self.data["iris1"]["tasks"]
        self.assertEqual(iris.check(jobs),(1362568371,509))
        wrong=deepcopy(jobs)
        wrong["before13"]["inputs"]["parent"]=jobs["after11"]["outputs"]["next"]
        with self.assertRaisesRegex(Invalid,"Iris handoff"):
            iris.check(wrong)

    def test_mask_not_free(self):
        job=self.task("iris1","after13")
        x=raw(job["inputs"]["labels"])
        iris.labels(x)
        with self.assertRaises(Invalid):
            iris.labels(x[:-1])
        with self.assertRaisesRegex(Invalid,"flag suffix"):
            iris.labels(x+b"\x00")
