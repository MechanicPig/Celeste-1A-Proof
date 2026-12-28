"""Adversarial checks for the moving / plate handoffs."""
import copy
import gzip
from pathlib import Path
import struct
import tempfile
import unittest

from tools.towpath import Invalid
from tools.atlas import dove,quotes
from tools.atlas.store import sha,raw
from tools.atlas.chain import certificate
from tools.atlas.network import networks,order,pathkey,save_frontier,load_frontier,shorten
from tools.atlas.flight_steps import trial
from tools.atlas.pigment import history


class Transport(unittest.TestCase):
    def test_chain(self):
        jobs=networks()["casement6"]["jobs"]
        self.assertEqual(order(jobs,["specW"]),["night","rateW","hotW","specW"])
        self.assertEqual(order(jobs,["hotA"]),["awake","rateA","hotA"])

    def test_cycle(self):
        a=networks()["casement6"]["jobs"]
        a["awake"]["parents"]["self"]=a["awake"]["outputs"]["42"]
        with self.assertRaisesRegex(Invalid,"cycle"):
            order(a,["rateA"])

    def test_same_size_different_source(self):
        jobs=networks()["casement6"]["jobs"]
        jobs["specW"]["parents"]["42"]["id"]="1"*64
        with self.assertRaisesRegex(Invalid,"nonmatching"):
            order(jobs,["specW"])

    def test_mutated_cache(self):
        data=b"actual table"
        ref={"id":sha(data),"size":len(data),"key":"producer"}
        with tempfile.TemporaryDirectory() as folder:
            d=Path(folder)
            (d/"x").write_bytes(data)
            save_frontier(d,ref,d/"x")
            load_frontier(d,ref,d/"b")
            self.assertEqual((d/"b").read_bytes(),data)
            (d/pathkey(ref)).write_bytes(gzip.compress(b"X"+data[1:]))
            with self.assertRaisesRegex(Invalid,"altered"):
                load_frontier(d,ref,d/"y")

    def test_expiry(self):
        with tempfile.TemporaryDirectory() as folder:
            d=Path(folder)
            (d/"long").write_bytes(struct.pack("<IIIII",1,12,1,14,0))
            shorten(d/"long",d/"short",2)
            self.assertEqual((d/"short").read_bytes(),struct.pack("<III",1,12,0))
            with self.assertRaisesRegex(Invalid,"final"):
                shorten(d/"long",d/"extra",4)


class Vertical(unittest.TestCase):
    def test_ignition(self):
        dates,_=history(networks()["escapement5"]["jobs"],"escapement5",
                        certificate("escapement5"))
        self.assertEqual(dates[:5],[15,15,16,17,19])

    def test_late_transfer(self):
        z=dove.calendar(certificate("dovetail5"))
        self.assertEqual(z,[[116,42,12940,50,43255],[90,16,12940,24,43255]])
        cases=certificate("stair5")["profiles"]["left"]
        result=trial(cases)
        self.assertEqual(result["counts"],[1207,2272,35])
        self.assertEqual(result["margins"],[253,1,949])
        self.assertEqual(len(result["withoutHop"]),15)

    def test_a_missed_body_is_rejected(self):
        x=networks()["dovetail5"]["jobs"]["hot1"]
        b=raw(x["inputs"]["test"])
        cut=dove.puncture(b)
        self.assertEqual(len(cut)+4,len(b))
        self.assertEqual(sha(cut),certificate("dovetail5")["broken"]["adverse"])
        with self.assertRaisesRegex(Invalid,"cut"):
            dove.puncture(cut)

    def test_body_collision_not_a_point(self):
        d=certificate("casement6")
        data=networks()["casement6"]["logic"]
        top=quotes.platform(data,d["geometry"])
        self.assertIn(1666,top)
        self.assertNotIn(1668,top)
        clock=quotes.gravity(top,d["prices"][0]["plate"]["envelope"])
        self.assertLess(clock["cap"]+18,240000)
        self.assertGreater(clock["unpaid"],240000)
        with self.assertRaisesRegex(Invalid,"ordering"):
            quotes.gravity(top[:-2],d["prices"][0]["plate"]["envelope"])

    def test_wrong_board(self):
        d=networks()["casement6"]["logic"]
        d["6a"]["cells"][2]=3
        with self.assertRaisesRegex(Invalid,"lip"):
            quotes.platform(d,certificate("casement6")["geometry"])

    def test_dated_cell(self):
        self.assertNotEqual(quotes.stamp(0,0,1),quotes.stamp(0,0,0))
        self.assertNotEqual(quotes.stamp(3<<17,2,0),quotes.stamp(3<<17,1,0))
        stream=quotes.PAIR.pack(42,2)+quotes.BOX.pack(7,0,0,0,0)+quotes.BOX.pack(7,1,0,0,0)
        self.assertEqual(len(list(quotes.body(stream,42,[7]))),1)
        self.assertEqual(len(list(quotes.body(stream,42,[7],[]))),0)
        with self.assertRaisesRegex(Invalid,"snapshot"):
            list(quotes.body(stream,51,[7]))

    def test_bid_order(self):
        def check(x,y):
            return quotes.book(bytes([3])+struct.pack("<III",2,3<<24|x,3<<24|y),1,3,1)
        self.assertEqual(len(check(1,2)[1][2]),2)
        with self.assertRaisesRegex(Invalid,"tariff"):
            check(2,1)
        with self.assertRaisesRegex(Invalid,"fee"):
            quotes.book(bytes([1]),1,3,1)

    def test_bound_requires_both_inputs(self):
        for i in range(2):
            d=certificate("casement6")["prices"][i]
            k="spec"+"AW"[i]
            info=d["plate"]
            raw_price=raw(networks()["casement6"]["jobs"][k]["inputs"]["price"])
            _,rows=quotes.book(raw_price,info["pre"],info["n"],42)
            narrow=copy.deepcopy(info["envelope"])
            narrow[3][1]=1665
            with self.assertRaisesRegex(Invalid,"band"):
                quotes.envelope(rows,narrow,info["n"])


if __name__=="__main__":
    unittest.main()
