"""Tests of the entrance domains, cut placement, byte calendars and returns."""
from copy import deepcopy
import unittest
from tools.towpath import Invalid
from tools.atlas import crystal10 as a, spool10 as b, key10 as w
from tools.atlas.store import manifests
from tools.atlas.chain import certificate,doc


def graph():
    return deepcopy(doc("data/doors.json")["chambers"])


class Passage(unittest.TestCase):
    def test_charge(self):
        data=a.check(manifests())
        self.assertEqual((data["price"],data["viaWest"],data["recut"]),(210,174,102))
        self.assertEqual(data["lastFeed"],(28,2185006))
        self.assertEqual(data["levels"],[170,144])

    def test_gate(self):
        free=a.field(b.terrain()[0])
        self.assertTrue(free(3735,2266))
        self.assertFalse(free(3735,2267))
        self.assertFalse(free(3735,2266,11))
        self.assertTrue(free(3735,2261,11))
        with self.assertRaisesRegex(Invalid,"unknown 10a tile"):
            free(3200,2424)

    def test_vertical_pins(self):
        self.assertEqual(a.reverse(),(936,33))
        self.assertEqual(a.plate(2140999,[2160]),2140999)
        self.assertEqual(a.plate(2141000,[2160]),2142000)
        self.assertEqual(a.plate(2154000,[2160]),2161000)

    def test_no_visit_charge_from_unknown_port(self):
        adj=graph()
        adj["9c"].append("10a")
        with self.assertRaisesRegex(Invalid,"last cluster"):
            a.feeder(adj,certificate("archway10")["witness"]["arrival"])

    def test_paid_cameras(self):
        adj=graph()
        adj["1"].append("10a")
        with self.assertRaisesRegex(Invalid,"reentry graph"):
            a.return_price(adj,[170,144],b.prices())

    def test_mandatory_column(self):
        adj=graph()
        adj["9b"].append("11:E")
        with self.assertRaisesRegex(Invalid,"reentry graph"):
            a.return_price(adj,[170,144],b.prices())

    def test_reuse_too_soon(self):
        q=deepcopy(certificate("archway10")["witness"])
        stamp=q["devices"]["clock"]["terrain"]
        self.assertEqual(a.lease(q,stamp,47),122)
        q["devices"]["clock"]["duration"][149]=0
        with self.assertRaisesRegex(Invalid,"reusable crystal"):
            a.lease(q,stamp,47)

    def test_missing_credit(self):
        tasks=manifests()["archway10"]["tasks"]
        hist=certificate("archway10")
        tasks["dew"]["inputs"]["keep"]=tasks["rimeb"]["inputs"]["test"]
        with self.assertRaisesRegex(Invalid,"wrong lens"):
            a.ladder(tasks,hist,9375)

    def test_low_root_count(self):
        tasks=manifests()["archway10"]["tasks"]
        hist=certificate("archway10")
        with self.assertRaisesRegex(Invalid,"insufficient shaft"):
            a.ladder(tasks,hist,9374)

    def test_colour_coordinates(self):
        z={"days":[1,2,3]}
        def word(x,y,q):return x+(y<<9)+(q<<17)
        self.assertEqual(a.verify_pages([word(69,157,0)],1,z,0),0)
        self.assertEqual(a.verify_pages([word(68,157,74),word(69,157,0)],2,z,0),2)
        for p in (word(3,157,0),word(68,157,75),word(68,13,1)):
            with self.subTest(p=p),self.assertRaisesRegex(Invalid,"unmapped colour"):
                a.verify_pages([p],1,z,0)
        with self.assertRaisesRegex(Invalid,"wrong paint count"):
            a.verify_pages([],2,z,0)


class West(unittest.TestCase):
    def test_fares(self):
        self.assertEqual(w.check(manifests()["cam9"]["tasks"]),(3,121))
        self.assertEqual((w.fall10(),w.delay()),(15,17))
        self.assertEqual((w.rise(4001)[12],w.rise(5000)[10]),(2186006,2186001))

    def test_missing_ceiling(self):
        blocks=w.free_cells(manifests()["cam9"]["tasks"])
        del blocks[443,-278]
        with self.assertRaisesRegex(Invalid,"incomplete west support"):
            w.western(blocks)

    def test_unsealed_divider(self):
        blocks=w.free_cells(manifests()["cam9"]["tasks"])
        blocks[444,-277]=0
        with self.assertRaisesRegex(Invalid,"broken vertical screen"):
            w.western(blocks)

    def test_lost_detour(self):
        d=graph()
        d["10"].append("10a")
        with self.assertRaisesRegex(Invalid,"west diversion"):
            w.routes(d)

    def test_mixed_header(self):
        aw=b.load("W")[1]
        with self.assertRaisesRegex(Invalid,"window"):
            b.claim("I",aw)

    def test_prior_alarm(self):
        for origin in b.TAGS:
            h=b.load(origin)[1]
            h["rows"][-2][-1]=1
            with self.subTest(origin=origin),self.assertRaisesRegex(Invalid,"daily signals"):
                b.claim(origin,h)
