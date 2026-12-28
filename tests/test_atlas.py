import copy
import struct
import unittest

from tools.towpath import Invalid
from tools.prices import read_ledger
from tools.atlas.chain import check, doc, rates, certificate
from tools.atlas.layers import parse, intervals
from tools.atlas.monitor import (minimal_support, check_graph, distances, weakened,
                                 verify_word, expand, tariff)
from tools.atlas.store import manifests, raw, undelta
from tools.atlas.validate import check as audit, cold_roots, scalar, sockets


class Reduced(unittest.TestCase):
    def setUp(self):
        self.proof=doc("data/minimum.json")

    def test_reprice(self):
        self.assertEqual(minimal_support(self.proof),48)
        rules,model=check_graph()
        fees=self.proof["sufficient"]
        self.assertEqual(sum(0<y<r[2] for r,y in zip(rules,fees)),24)
        cost,p=distances(weakened(rules,fees),model,set(range(97)))
        self.assertEqual((cost,[p[i] for i,_ in model[2]]),(775,[775,775]))
        self.assertEqual([p[i] for i,_ in model[2]], [self.proof["potential"][i] for i,_ in model[2]])

    def test_missing_clause(self):
        self.proof["witnesses"].pop()
        with self.assertRaisesRegex(Invalid,"unjustified"):
            minimal_support(self.proof)

    def test_changed_word(self):
        item=self.proof["witnesses"][0]
        item["edges"]=item["edges"][1:]
        with self.assertRaisesRegex(Invalid,"broken walk"):
            verify_word(*check_graph(),item)

    def test_overlap(self):
        self.proof["four"][1]=self.proof["single"][0]
        with self.assertRaisesRegex(Invalid,"overlap"):
            minimal_support(self.proof)

    def test_one_less(self):
        self.proof["sufficient"][0]-=1
        with self.assertRaisesRegex(Invalid,"unpaid"):
            minimal_support(self.proof)

    def test_raise_forbidden(self):
        self.proof["sufficient"][0]+=1
        with self.assertRaisesRegex(Invalid,"unproved surcharge"):
            minimal_support(self.proof)

    def test_change_same_bill(self):
        ledger=read_ledger()
        ledger["monitor"]["orders"][10][2]+=1
        with self.assertRaisesRegex(Invalid,"tariff link 10"):
            rates(ledger,doc("data/rate-links.json"),self.proof)

    def test_overlap_takes_max(self):
        rules=[[["@", "7"],"price",10],[["@", "7"],"second",12]]
        model=expand(rules,{"6c":["7"],"7":["9"],"1":[]})
        arc=next(a for a in model[1] if len(a[-1])==2)
        self.assertEqual(tariff(rules,arc,{0,1})[-1],52)


class Upstream(unittest.TestCase):
    def test_chain(self):
        self.assertEqual(check()["fees"],[627,319,396,379,209,210,179,305,47])
        self.assertGreaterEqual(audit()["jobs"],138)

    def test_roots(self):
        for t in ("pure15","pure23","gap6"):
            v=cold_roots(t)
            self.assertEqual(len(v),24 if t=="gap6" else 49)
            self.assertEqual(v,certificate("mull")["profiles"][t]["origins"])

    def test_not_a_proof(self):
        j=manifests()["archway10"]["tasks"]["irisbb"]
        r=certificate("archway10")["jobs"]["irisbb"]
        self.assertGreater(r["summary"]["terminal"],0)
        j["role"]="closed"
        with self.assertRaisesRegex(Invalid,"unsupported red"):
            scalar("irisbb",j,r)

    def test_broken_delivery(self):
        packs=manifests()
        name="archway10"
        j=packs[name]["tasks"]["dew"]
        j["inputs"]["keep"]["id"]="0"*64
        with self.assertRaisesRegex(Invalid,"wrong inherited"):
            sockets(name,j,packs,False,{})

    def test_shifted_clock(self):
        r=raw(manifests()["archway10"]["tasks"]["dew"]["ledger"])
        with self.assertRaisesRegex(Invalid,"bad daily"):
            parse(r[r.index(b"\n")+1:],168)

    def test_misjoined_legs(self):
        j=manifests()["linchpin6"]["tasks"]["tinl"]
        j["split"][1]["source"]="0"*64
        with self.assertRaisesRegex(Invalid,"bad restart chain"):
            intervals(j,raw(j["ledger"]))

    def test_uint(self):
        # Delta overflow and duplicate are representable in the container.
        raw_data=struct.pack("<I4BI",4,255,0,4,5,0xfffffffe)+bytes(4)
        x,y=undelta(raw_data)
        self.assertEqual(struct.unpack("<4I",x[2]),(0xfffffffe,0xfffffffe,2,7))
        self.assertEqual(y,(0,bytes(4),b""))
        with self.assertRaisesRegex(Invalid,"payload"):
            list(undelta(raw_data[:-5]))
