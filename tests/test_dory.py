import unittest
from collections import Counter

from tools import towpath as t
from tools.atlas import dory as w, shoal, tide


class Dory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.features=w.check()
        cls.rows=w.invoice()

    def test_closed(self):
        self.assertEqual(self.features,(11,83,14,131))
        self.assertEqual(len(w.choose([])),11)
        self.assertEqual(len(w.final_slots()),83)

    def test_offer_cost(self):
        self.assertEqual(Counter(w.price("arc")),{58:86,59:608,60:2818})
        self.assertEqual(Counter(w.price("stern")),{59:83,60:611})
        self.assertEqual({q for q in w.final_slots().values()},{59})

    def test_enumeration(self):
        self.assertEqual(self.rows[0],[4,"a","focusB",71,36,2053,0,12,4610,-3956,30,30,28,43,"A"])
        self.assertEqual(Counter(q[-3]for q in self.rows),{25:1,28:21,31:49,33:7,35:5})
        self.assertEqual(list(w.final_slots()),[q[0]for q in self.rows])
        self.assertEqual({q[-1]for q in self.rows},set(w.SITES))

    def test_same_passenger(self):
        self.assertEqual([len(w.leaves(r))//t.SIZE for r in sorted(w.SAIL)],
                         [98,1367,6311,8932,11848])
        with self.assertRaises(t.Invalid):
            w.leaves(32)

    def test_clause_covers_each_preimage(self):
        for _,_,_,tau,x,g,code,age,_,left,_,_,r,d,key in self.rows:
            self.assertEqual(tau,r+d)
            action,threshold,l,h,a,b,p,q=w.SITES[key]
            self.assertEqual(action,code)
            self.assertLessEqual(threshold,-left-3)
            self.assertIn(2088-g,range(a,b+1))
            for y in range(333,405):
                if max(36,y-304)==x:
                    self.assertIn(y,range(l,h+1))
            self.assertIn(age,range(p,q+1))

    def test_no_identity_by_position(self):
        i=self.rows[0][0]
        first=shoal.early()[i*t.SIZE:(i+1)*t.SIZE]
        self.assertEqual(w.requested("focusB",first),(28,43,"A"))
        # A wider speed interval, an earlier date, or a different x
        # cannot be sent to the same targeted alarm.
        tau,k,*b=t.PACKET.unpack(first)
        low=b.copy()
        low[1]=-3200
        for raw in (t.PACKET.pack(tau,k,*low),t.PACKET.pack(tau-1,k,*b),
                    t.PACKET.pack(tau,k+1,*b)):
            with self.assertRaises(t.Invalid):
                w.requested("focusB",raw)
        with self.assertRaises(t.Invalid):
            w.requested("pfI",first)

    def test_no_shift_on_nested_source(self):
        first=w.receive("arc")
        second=w.receive("stern")
        self.assertEqual(second,tide.select(first,w.price("arc"),59))
        self.assertEqual([len(z)//60 for z in (first,second)],[3512,694])

    def test_no_reserved_low_bits(self):
        old=t.lens("mapC")
        fresh=w.screen()
        self.assertEqual(len(fresh),len(old))
        pos=0
        for n in t.lens_shape(old,44):
            self.assertEqual(old[pos:pos+4],fresh[pos:pos+4])
            pos+=4
            for j in range(3):
                self.assertEqual(old[pos+j:pos+4*n:4],fresh[pos+j:pos+4*n:4])
            self.assertEqual(fresh[pos+3:pos+4*n:4],bytes([44])*n)
            pos+=4*n
        self.assertEqual(pos,len(old))

    def test_pressure_occurs_in_9(self):
        self.assertEqual(w.chain("scan"),"mapC")
        self.assertEqual(w.chain("r33"),"scan")
        self.assertEqual(w.chain("arc"),"due")
        self.assertIsNone(w.chain("r28"))
        self.assertIn("if(2>=2){",w.pitch("r33")[0]["close"].decode())
        self.assertIn("if(1>=2){",w.pitch("scan")[0]["check"].decode())

    def test_all_asks_printed(self):
        for r,days in w.SAIL.items():
            stage="r"+str(r)
            code,g,a,n=w.pitch(stage)
            self.assertEqual(n,max(days))
            self.assertIn(w.ask(r),code["close"].decode("ascii"))
            self.assertEqual(len(a),len(w.leaves(r)))

    def test_fields(self):
        for q in ["scan:close","r31:check","r33:offer","arc:close"]:
            with self.assertRaises(t.Invalid):
                w.choose([q])
        with self.assertRaises(t.Invalid):
            w.choose(["scan:check"]*2)
        self.assertEqual(w.choose(["scan:check"]),[("scan","check")])

    def test_clock(self):
        self.assertGreater(tide.ticks(11)[-1],.016)
        self.assertEqual(w.buyer("stern").count("z.stub[10]=k?0:11;"),2)

    def test_receipt(self):
        a=w.index()
        a["jobs"]["arc"]["n"]=58
        with self.assertRaises(t.Invalid):
            w.inspect(a)

    def test_no_charging_twice(self):
        z=dict(first9=1733,K9=777,gate10=212,room11=181,upper=2887,lower=2690,west=2741)
        a=w.bill(z)
        self.assertEqual([a[k] for k in ("gate9","lower","west","ms","gap")],
                         [211,2692,2741,45764,195])
        for ledger in (a,tide.settlement(z,130)):
            with self.assertRaises(t.Invalid):
                w.bill(ledger)
