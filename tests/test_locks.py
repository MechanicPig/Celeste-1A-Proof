"""Payment and coverage breakpoints at K, A/B, C, and the first reversal."""
from copy import deepcopy
import unittest
from struct import pack

from tools.atlas import account6, clock6, dock, leases, lockwall6, tide6, toll6, upper, valley
from tools.atlas.chain import certificate, doc
from tools.atlas.network import networks
from tools.towpath import Invalid


class Lock(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.groups=networks()

    def test_account(self):
        p=account6.account(self.groups["strake6a"]["jobs"])
        self.assertEqual(p,dict(register=633678,checks=23300209850,dates=231,
                                changed={"quay":81233,"aft":1486}))

    def test_late_ancestor(self):
        plan=deepcopy(dock.books())
        plan["jetty"]["cfg"][9]="panel6b"
        with self.assertRaisesRegex(Invalid,"scope jetty panel6b"):
            account6.windows(plan)

    def test_demand_calendar(self):
        data=dock.BODY.pack(117,2013,1131,5,*([0]*16),8,0,1,*([0]*13))
        self.assertEqual(list(dock.collect(data,115,120,3)),[])
        r,=list(dock.collect(data,115,120,1))
        self.assertEqual((r[0],r[20],r[22]),(116,8,1))

    def test_no_silent_empty_page(self):
        # Empty pages are represented by a length. Deletion is NOT empty.
        p=bytes(116*4)
        self.assertEqual(len(dock.pages("panel6b",p,{})),116)
        with self.assertRaisesRegex(Invalid,"missing date"):
            dock.pages("panel6b",p[4:],{})

    def test_lost_motor(self):
        g=self.groups["strake6a"]["jobs"]
        j={k:v for k,v in g.items() if k!="floatquay"}
        m=deepcopy(certificate("strake6a"))
        del m["motion"]["h"]["quay"]
        with self.assertRaisesRegex(Invalid,"first H range"):
            account6.motion(j,m["motion"],m["passage"]["prices"])

    def test_upper(self):
        self.assertEqual(upper.check(self.groups),dict(previous=(14837182549,1288773),
            verification=37738244766,pressure=(29,70,10),direct=356,bypass=356))

    def test_clocks(self):
        self.assertEqual(clock6.check(),((28,29,31),1306040))
        self.assertEqual(clock6.horizontal(),[203,53])
        self.assertEqual(tide6.check()[0],[260,344,261,304])
        self.assertEqual(toll6.station(),2092)
        self.assertEqual(leases.timersAR()["wrongDT"][3],13)

    def test_separate_jump_expiry(self):
        z=certificate("watershed6")
        bad=deepcopy(z["physics"])
        bad["doors"]["M"]["plan"][1][3]=0
        with self.assertRaisesRegex(Invalid,"hot schedule"):
            upper.charge(self.groups["watershed6"],bad,z["costs"])

    def test_exhaustive_permutation(self):
        a,b=bytes(64),bytes([2])*64
        self.assertEqual(valley.ordered(b+a,pack("<II",1,0)),b+a)
        with self.assertRaisesRegex(Invalid,"rank bijection"):
            valley.ordered(b+a,pack("<II",0,0))

    def test_complement(self):
        data=pack("<i",178)+bytes(60)+pack("<i",179)+bytes(60)
        v=valley.inject("M",[["coolH",0,178,2,1],["glowM","prM",1,190,2]],
                        lambda k:data[:64] if k=="coolH" else data)
        self.assertEqual([v[0],v[64],len(v)],[179,180,128])

    def test_traversal(self):
        self.assertEqual(lockwall6.check(self.groups),[1334,34774,16,30,18])

    def test_gap(self):
        ground=lockwall6.assemble(self.groups,doc("data/lock-cuts.json"))
        ground.difference_update(lockwall6.tiles(1032,-1272,16,16))
        with self.assertRaisesRegex(Invalid,"opened wall"):
            lockwall6.geometry(ground)

    def test_extra_shortcut(self):
        g=deepcopy(lockwall6.graphs()["projection"])
        g["s0"].append("7")
        with self.assertRaisesRegex(Invalid,"alternate first room"):
            lockwall6.paths(g)

    def test_western_reversal(self):
        z=deepcopy(certificate("arbor6")["returns"]["low"])
        self.assertEqual(toll6.advance(z),290)
        dict(z["rows"])["glowB"][0]=1328
        with self.assertRaisesRegex(Invalid,"second C too early"):
            toll6.advance(z)

    def test_missing_tall_ceiling(self):
        with self.assertRaisesRegex(Invalid,"first passage support"):
            toll6.flip("glowB",valley.ITEM.pack(157,12,1304,0,*([0]*32)))

    def test_all_nine(self):
        q=toll6.complete(dict(separate=sorted(toll6.support8.LEFT),fares=40,both=49),
                         (260,356,261,304),290)
        self.assertEqual(q,{0:356,1:300,2:261,3:83,39:79,40:60,41:41,64:24,67:25})

    def test_no_double_charge(self):
        with self.assertRaisesRegex(Invalid,"lower rule origin"):
            toll6.complete(dict(separate=sorted(toll6.support8.LEFT),fares=40,both=49),
                           (260,356,261,304),289)
