import unittest
from collections import Counter

from tools.atlas import shoal as w, tide
from tools import towpath as t


def example(n,x,y,q=0,source=1):
    key=x+(y<<9)+(q<<17)+(n<<25)+(source<<40)
    return t.PACKET.pack(n,key,*([0]*32))


class Joint(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sheet=w.check()
        cls.prices=tide.check()

    def test_verified(self):
        self.assertEqual(self.sheet,(5979,13053,10691,40432,12))
        self.assertEqual(self.prices,(1040024,517,45,0,130))
        self.assertEqual(len(w.choose([])),12)
        self.assertEqual(len(tide.choose([])),5)

    def test_joint_partition(self):
        n=Counter(r for a,b,_ in w.FIRST.values()for r in range(a,b+1))
        self.assertEqual(n,Counter(range(25,82)))
        for k,(a,b,_) in w.FIRST.items():
            self.assertEqual(w.index()["jobs"][k]["n"],91-a)
        self.assertIn("origin=51,latest=56",w.lower("rim")[0])

    def test_late_join(self):
        z=w.stable("g10")[2]
        with self.assertRaises(t.Invalid):
            w.transfer(z[:-60],6000)
        with self.assertRaises(t.Invalid):
            w.transfer(z,4600)
        self.assertEqual(w.transfer(z,6000),13053)

    def test_alarm_does_not_clear(self):
        a=(w.FOLDER/"east-close.out").read_bytes()
        with self.assertRaises(t.Invalid):
            w.receipt(a.replace(b"terminal 0",b"terminal 1"),"east",51,"close")

    def test_no_missing_age(self):
        a=(w.FOLDER/"dark-close.out").read_bytes()
        with self.assertRaises(t.Invalid):
            w.receipt(a.replace(b"\n33 ",b"\n34 "),"dark",34,"close")

    def test_changed_colors(self):
        ref=w.index()
        ref["jobs"]["wave"]["apps"]["check"]["log"]="0"*64
        with self.assertRaises(t.Invalid):
            w.inspect(ref)

    def test_mixed_passengers(self):
        a=example(36,44,121,1)
        b=example(23,61,104,3)
        c=example(24,76,146)
        self.assertEqual(w.rows(c+a+b),[[23,1],[24,1],[36,1]])
        self.assertEqual(w.ferries(b+a,c,35),[b,c])
        self.assertEqual(w.ferries(b+a,c,36),[a,b""])

    def test_margins(self):
        for row in (example(22,76,105),example(37,76,106),example(30,77,105),
                    example(30,44,147),example(23,44,123,2),example(23,44,122,0,2)):
            with self.assertRaises(t.Invalid):
                w.rows(row)

    def test_identity_of_checks(self):
        info=tide.index()["jobs"]
        self.assertEqual(info["control"]["issuer"],info["west"]["issuer"])
        for k in ("control","west"):
            role=tide.roles(k)[0]
            self.assertEqual(info[k]["apps"][role]["args"][-1],"prev")
        self.assertEqual(tide.previous("control"),tide.previous("west"))

    def test_previous_stamp(self):
        a=w.pitch("bank")[0]["check"].decode()
        self.assertIn("liveMask.at(obs)!=unsigned(turn-1)",a)
        self.assertLess(a.index("if(day>1)"),a.index("drive();",a.index("if(day>1)")))
        self.assertIn("stamp(unit.x,unit.y,unit.q,unit.a)",a)
        self.assertNotIn("liveMask.at(obs)",w.pitch("wave")[0]["check"].decode())

    def test_first_movement(self):
        self.assertEqual(sorted(w.deliveries()),list(range(1,17)))
        self.assertEqual(w.deliveries()[1],112)
        self.assertEqual(w.pitch("wave")[0]["offer"].count(
            b"if(day>1){introduce(day);tape.clear();}"),1)

    def test_inversion_has_no_authority(self):
        a=tide.pitch("due")[0]
        self.assertIn(b"purchases[turn].push_back",a["offer"])
        self.assertNotIn(b"purchases[turn].push_back",a["check"])
        self.assertIn(b"issued.at(unit.slot)",a["check"])
        self.assertIn(b"if(support.empty()||parent>unsigned(day))",a["check"])
        self.assertIn(b"b.prev=max(b.prev,prev)",a["check"])

    def test_repeated_packet(self):
        # Two equal records are two slots. Selection is positional.
        a,b=example(71,51,164),example(72,46,174)
        self.assertEqual(tide.select(a+b+a,bytes([61,58,59]),59),b+a)
        with self.assertRaises(t.Invalid):
            tide.select(b+a,bytes([58]),59)

    def test_unsafe_width(self):
        for z in ([(2,58)],[(4,61)],[(2,58),(1,58)],[(2,59),(1,0)],
                  [(3,62)],[(0,60),(3,59)],[(3,59.5)],[(True,60),(2,58)]):
            with self.assertRaises(t.Invalid):
                tide.release(z,60,3)

    def test_same_packet_order(self):
        q=tide.prices("due")
        self.assertEqual(q.index(58),4)
        self.assertEqual(tide.prices("control")[0],58)
        f=tide.pitch("control")[2]
        self.assertEqual(f[:t.SIZE],w.early()[4*t.SIZE:5*t.SIZE])

    def test_wrong_price_digest(self):
        info=tide.index()
        info["jobs"]["due"]["claims"]="f"*64
        with self.assertRaises(t.Invalid):
            tide.inspect(info)

    def test_hold(self):
        self.assertGreater(tide.ticks()[-1],.033)
        self.assertGreater(tide.ticks(11)[-1],.016)
        for k in (0,12,13):
            with self.assertRaises(t.Invalid):
                tide.ticks(k)
            with self.assertRaises(t.Invalid):
                tide.constrain("",k)

    def test_no_early_refund(self):
        a=tide.pitch("west")[0]["close"]
        self.assertIn(b"right.stub[10]=20",a)
        self.assertIn(b"b.a.stub[10]==a.stub[10]",a)
        self.assertEqual(a.count(b"z.stub[10]=k?0:10;"),2)
        self.assertLess(a.index(b"if(b.stub[10]==20)"),a.index(b"if(b.refund){"))
        self.assertNotIn(b"stub[10]",tide.pitch("control")[0]["offer"])

    def test_settlement(self):
        z=dict(first9=1733,K9=777,upper=2887,gate10=212,room11=181,lower=2690,west=2741)
        a=tide.settlement(z,130)
        self.assertEqual([a[k] for k in ("lower","west","ms","gate9","gap")],
                         [2691,2741,45747,210,196])
        self.assertEqual(z["lower"],2690)
        with self.assertRaises(t.Invalid):
            tide.settlement(a,130)

    def test_bill_scope(self):
        cases,east,west=tide.branches(130)
        self.assertEqual(cases,[210,214,232,228,255,232])
        self.assertEqual(east,[958,1134,1080,1135,1239,1259,1122])
        self.assertEqual(min(west),1008)
        for i in [128,135,130.5]:
            with self.assertRaises(t.Invalid):
                tide.branches(i)

    def test_partitions(self):
        for engine,label in ((w,"wave:offer"),(tide,"west:close")):
            self.assertEqual(engine.choose([label]),[tuple(label.split(":"))])
            for items in ([label,label],["west:check"]):
                with self.assertRaises(t.Invalid):
                    engine.choose(items)
