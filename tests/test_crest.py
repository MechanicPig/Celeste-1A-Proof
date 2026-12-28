"""Regression tests at the last shaft: contracts, re-entry and apertures."""
from copy import deepcopy
import unittest

from tools.atlas import crest as c, chain
from tools.atlas.store import manifests,raw
from tools.atlas.network import networks
from tools.towpath import Invalid


class Terminal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=c.doc("data/crest.json")
        cls.ns=networks()
        cls.p=manifests()

    def test_real_total(self):
        q=c.check(self.ns,self.p)
        self.assertEqual(q["due"],47)
        self.assertEqual(q["wider"],[41,43,44,0])
        self.assertEqual(q["checks"]["hot"],[41,45,46,0])
        self.assertEqual(q["checks"]["pure15"],[41,46,46,46,0])
        self.assertEqual(q["checks"]["pure23"],[41,45,46,46,0])
        self.assertEqual(q["checks"]["gap6"],[41,0])
        self.assertEqual(chain.hill(),47)

    def test_curtains(self):
        self.assertEqual(c.passage(),(5952,408))
        self.assertEqual(c.geometry(self.data)["terrain"],107120)
        self.assertEqual(c.shelf(self.data),(103008,50))

    def test_grant(self):
        self.assertEqual(c.lift(self.data),[208,0,7,43,135,10])
        self.assertGreater(135,2*11*6)

    def test_missing_plate(self):
        wrong=deepcopy(self.data)
        wrong["boards"].pop(1)
        with self.assertRaisesRegex(Invalid,"board intersection"):
            c.shelf(wrong)

    def test_gold_is_not_goal(self):
        a=deepcopy(self.data)
        a["goal"][0],a["goal"][1]=a["goal"][1],a["goal"][0]
        with self.assertRaisesRegex(Invalid,"not the city trigger"):
            c.geometry(a)

    def test_changed_western_seal(self):
        b=deepcopy(self.data)
        b["predecessors"]["12z"].append("spring")
        with self.assertRaisesRegex(Invalid,"western side"):
            c.lift(b)

    def test_open_column(self):
        d=deepcopy(self.data)
        d["obstacles"]["rows"][19]^=1<<(499-476)
        with self.assertRaisesRegex(Invalid,"high stone"):
            c.geometry(d)

    def test_never_clip_to_one_rounding(self):
        self.assertEqual(c.precision(),[[210,166,202],[390,240,280]])
        n=c.f(.65)
        self.assertLess(c.f(1000*n*c.DT),c.f(c.f(1000*n)*c.DT))

    def test_lost_signed_life(self):
        x=c.certificate("mull")["profiles"]
        z={k:deepcopy(x[k]["origins"]) for k in ("pure15","pure23","gap6")}
        for kind in z:
            old=z[kind].pop()
            with self.assertRaisesRegex(Invalid,"lost inlet"):
                c.intake(range(3892,3909),z)
            z[kind].append(old)
        z["pure23"].append(z["pure23"][0])
        with self.assertRaisesRegex(Invalid,"duplicate old tag"):
            c.intake(range(3892,3909),z)

    def test_no_final_failure_layer(self):
        raw_data=raw(self.p["mull"]["tasks"]["hot"]["ledger"])
        with self.assertRaisesRegex(Invalid,"no zero layer"):
            c.closure(b"\n".join(raw_data.splitlines()[:-1]),46,6)

    def test_capacity_does_not_count_as_refusal(self):
        raw_data=raw(self.p["mull"]["tasks"]["hot"]["ledger"])
        violation=raw_data.replace(b"cells 498209",b"cells 48000001")
        with self.assertRaisesRegex(Invalid,"coverage profile"):
            c.closure(violation,46,6)

    def test_do_not_substitute_the_old_seed(self):
        g=deepcopy(self.ns["passage"])
        g["jobs"]["extended"]["programs"]["source"]["args"][2]="0"
        with self.assertRaisesRegex(Invalid,"extended invocation"):
            c.extras(g,self.p["mull"]["tasks"])

    def test_extra_trigger_width(self):
        p=raw(self.p["mull"]["tasks"]["hot"]["kernel"])
        with self.assertRaisesRegex(Invalid,"end terrain law"):
            c.body(p.replace(b"GO=4077",b"GO=4078"))

    def test_reentry(self):
        self.assertEqual(c.refunds(31),(59,65,74))
        with self.assertRaisesRegex(Invalid,"interruption guard"):
            c.refunds(30)
