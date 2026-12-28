"""Boundary probes for early/late cassette histories and fractional envelopes."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from tools.atlas import broad as b, detours as d
from tools.towpath import Invalid


class Ledger(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p = d.manifests()
        cls.g = b.Board(cls.p)
        cls.c = d.camera()
        cls.room = d.doc("data/doors.json")["chambers"]
        cls.terms = d.legs(cls.p,cls.c)

    def test_records(self):
        result = d.histories(self.room, self.terms, self.c, 179, self.p)
        self.assertEqual(result["classes"],54)
        self.assertEqual(result["beforeA"],[185,135])
        self.assertEqual(result["west"],[1005,1186,1132,1058,1165,1185,1048])

    def test_price_early_only(self):
        incorrect = deepcopy(self.terms)
        incorrect["late"]["finish"] = 47
        with self.assertRaises(Invalid):
            d.histories(self.room, incorrect, self.c, 179, self.p)

    def test_early_one_way(self):
        original = deepcopy(self.room)
        self.assertEqual(d.cuts(self.room),[1,3,5,2,7])
        self.assertEqual(self.room,original)
        self.assertIn(d.Z,self.room[d.A])
        self.assertIn(d.W,self.room[d.E])

    def test_unexpected_post_flight(self):
        for a,q in ((d.Z,d.A),(d.A,"12a"),(d.B,d.D)):
            graph = deepcopy(self.room)
            graph[a].append(q)
            with self.subTest(added=(a,q)), self.assertRaises(Invalid):
                d.cuts(graph)

    def test_refund_needs_full_trip(self):
        graph=deepcopy(self.room)
        graph["1"].append(d.Z)
        with self.assertRaises(Invalid):
            d.cheap(graph,d.W,d.Z,3)

    def test_hidden_spawn(self):
        h = d.entries()
        with self.assertRaises(Invalid):
            d.partition(self.g,{**h,"11":{"spawns":[[3568,-2432],[3720,-2432]]}})

    def test_moving_contact(self):
        self.assertIsNone(d.west_gate(self.g,23))
        self.assertEqual(d.west_gate(self.g,26),(3382,2480))
        self.assertEqual(d.short_west(self.g,self.c),135)

    def test_old_cut_not_unconditional(self):
        self.assertEqual(d.west9.distance(self.room,d.A,(d.Z,)),1)
        self.assertEqual(d.west9.distance(self.room,d.E,(d.Z,)),2)
        self.assertEqual(d.west9.distance(self.room,d.Z,(d.E,)),3)

    def test_damaged_left_edge(self):
        altered = deepcopy(self.g)
        for x in (458,459,460):
            for y in (-278,-279):
                altered.data[x,y] = 0
        with self.assertRaises(Invalid):
            d.curtain(altered)

    def test_entrance_and_wall(self):
        altered = deepcopy(self.g)
        del altered.data[454,-322]
        with self.assertRaises(Invalid):
            b.passages(altered)

    def test_end(self):
        self.assertEqual(b.ending(self.g),18)
        q = deepcopy(b.certificate("returngate"))
        q["terminal"]["afterWB"][3]["upper"][0][2] += 1
        get = b.certificate
        with patch.object(b,"certificate",side_effect=lambda k:q if k=="returngate" else get(k)):
            with self.assertRaises(Invalid):
                b.ending(self.g)


class Ridge(unittest.TestCase):
    def test_double_charge(self):
        first,pair,record,delta = b.paired(b.clocks())
        self.assertEqual((first,pair,delta),(46,65,984))
        self.assertEqual(record["independent"],53)
        self.assertEqual(len(record["priceBands"]),28)
        self.assertEqual(record["argmin"],list(range(-2735,-2679)))
        self.assertLess(record["independent"],pair)

    def test_both_thresholds(self):
        rail = b.clocks()
        for east,h in ((True,2434000),(False,2744000),(False,2793000)):
            k,n,rows = b.ascent(east,h,rail)
            self.assertEqual(n,len(rows))
            self.assertGreater(b.reverse(east,rail,k,n-1)[0],h)
            self.assertLessEqual(b.reverse(east,rail,k,n)[0],h)

    def test_true_but_unrelated_maxima(self):
        rail = b.clocks()
        a = b.ascent(False,2744000,rail)
        z = b.ascent(False,2793000,rail)
        self.assertEqual((a[:2],z[:2]),((14,43),(1,31)))
        self.assertLess(22+z[1],65)
        self.assertEqual(22+a[1],65)

    def test_extra_bonus(self):
        self.assertEqual(b.returns(b.clocks(),d.camera()),(57,104,2984000))
        premature = tuple([0]+[64]*30)
        with self.assertRaises(Invalid):
            b.returns(premature,d.camera())

    def test_no_mask_no_reentry_bound(self):
        c = d.camera()
        with self.assertRaises(Invalid):
            b.returns(b.clocks(),{**c,"mask":18})


if __name__ == "__main__":
    unittest.main()
