from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tools.atlas import vault as w, cabin
from tools.atlas.store import manifests
from tools.towpath import Invalid


class Vault(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.v=manifests()["vernier11"]["tasks"]
        cls.ref=w.index()
        cls.stats=w.check()

    def test_chamber(self):
        self.assertEqual((self.stats["stages"],self.stats["pairs"]),(24,15))
        self.assertEqual(len(list(w.legs())),39)
        self.assertEqual(self.stats["transfers"],38172541972)
        self.assertEqual(self.stats["terms"],1541335)
        self.assertEqual(self.stats["slots"],160807123)
        self.assertEqual(self.stats["peak"],15296341)
        self.assertEqual(self.stats["body"],141)

    def test_handoff(self):
        a=self.stats["issued"]
        self.assertEqual(a["poor"],[1853,0])
        self.assertEqual(a["few"],[3083,1047])
        self.assertEqual(a["many"],[16635,8491])
        self.assertEqual(a["aboard"],[28501,13763])
        self.assertEqual(a["heated"],[48219,23301])
        self.assertEqual(a["shaft"],[19718,9538])
        self.assertEqual(a["again"],[127062,29605])
        self.assertEqual(a["few"][0]+a["many"][0]+a["aboard"][0],a["heated"][0])

    def test_wire_cut_at_date(self):
        data=w.original(self.v)
        with self.assertRaises(Invalid):
            w.deliveries(self.v,data)
        obj=deepcopy(self.ref)
        obj["long"]["shape"][0][2]+=1
        obj["long"]["shape"][0][1]-=1
        with self.assertRaises(Invalid):
            w.calendars(self.v,obj)

    def test_row_count_and_union_are_different(self):
        log=(w.FOLDER/"many-close.out").read_bytes()
        data=log.split(b"\n",1)[1]
        (days,mass,term,slots),n=w.readlog(log,"many","close")
        self.assertEqual([n,days[0][1],mass,term,slots],[16635,1243,35217,0,0])
        # The old check would allow at most 30,557. All 16,635 submitted
        # wires, including the 15,392 coalesced ones, called put.
        self.assertEqual(1243+2*days[-1][15]+sum(days[-1][16:18]),30557)
        self.assertEqual(days[0][4],0)
        with self.assertRaises(Invalid):
            w.p.measure(data,"close",79,1243)
        with self.assertRaises(Invalid):
            w.passengers(data,"close",79,1243,1243)
        with self.assertRaises(Invalid):
            w.passengers(data,"close",79,16635,16635)

    def test_hot_window_must_shrink(self):
        with patch.dict(w.PASSES,{"shaft":("cam",86,"heated",57,67,"pair")}):
            with self.assertRaises(Invalid):
                w.itinerary(["heated","shaft"])
        with patch.dict(w.PASSES,{"many":("last",87,"shaft",61,67,"single")}):
            with self.assertRaises(Invalid):
                w.itinerary(["heated","shaft","many"])

    def test_slice_order(self):
        with self.assertRaises(Invalid):
            w.itinerary(["facet","attic"])
        with self.assertRaises(Invalid):
            w.itinerary(["root","heated","few"])
        self.assertEqual(w.choose(["shaft:check","few:close"]),
                         [("shaft","check"),("few","close")])
        with self.assertRaises(Invalid):
            w.choose(["many:offer"])

    def test_no_unreplayed_cache(self):
        with TemporaryDirectory() as d:
            with self.assertRaisesRegex(Invalid,"producer first"):
                w.run_one(self.v,"facet","check",self.ref,Path(d))

    def test_distinct_addresses(self):
        self.assertEqual(323*284*2*75,13759800)
        self.assertLess(13759800,1<<24)
        s=w.prepare(self.v,"terrace")["check"]
        self.assertIn(b"b.score==sector",s)
        self.assertIn(b"b.a.charged==a.charged",s)
        self.assertNotIn(b"seen.settled(",s)
        self.assertNotEqual(s,w.prepare(self.v,"facet")["check"])

    def test_pass_is_not_terminal(self):
        with self.assertRaises(Invalid):
            w.close("shaft")
        h=(w.FOLDER/"shaft-check.out").read_bytes()
        self.assertIn(b"terminal 9974",h)
        with self.assertRaises(Invalid):
            w.readlog(h.replace(b"terminal 9974",b"terminal 0"),"shaft","check")

    def test_modified_receipt(self):
        q=deepcopy(self.ref)
        q["jobs"]["ordered"]["apps"]["close"]["args"][1]="67"
        with self.assertRaises(Invalid):
            w.inspect(self.v,q,w.FOLDER)

    def test_first_movement(self):
        self.assertEqual(cabin.delay()[-1],[195,199])
        self.assertEqual([cabin.late(n,c)for n,c in
                          ((91,4791),(86,18480),(83,29999))],[8,3,0])
        with self.assertRaises(Invalid):
            cabin.late(92,4791)
        with self.assertRaises(Invalid):
            cabin.late(86,18481)

    def test_free_reset(self):
        self.assertEqual(self.stats["neck"],[620,8,374])
        self.assertEqual(self.stats["returns"],[145,145,148,148])
        adj=deepcopy(cabin.bell11.doc("data/doors.json")["chambers"])
        adj["1"].append("12")
        with self.assertRaises(Invalid):
            cabin.words(adj)

    def test_limits(self):
        bank=dict(direct=[139,139],charge=179,aligned=[None]*3+[[311437,69932]])
        home=self.stats["returns"]
        for days in [(139,82,79),(140,81,79),(140,82,78)]:
            self.assertEqual(w.payment(bank,days,home)[-1],140)
        for days in [(141,82,79),(140,83,79),(140,82,80)]:
            with self.assertRaisesRegex(Invalid,"unverified deadline"):
                w.payment(bank,days,home)

    def test_one_of_fourteen(self):
        inv=self.stats["tails"]
        self.assertEqual(inv[0][0],957)
        self.assertEqual(inv[0][1:],w.span.tail(212)[0][1:])
        self.assertEqual(inv[1],w.span.tail(212)[1])
        for n in (1730,1731):
            prev=dict(upper=2887,ordinary=308,first9=n,gate10=212,lower=n+955,west=n+1008)
            q=w.settlement(prev,141)
            self.assertEqual((q["lower"],q["west"],q["gap"]),(n+957,n+1008,1930-n))
