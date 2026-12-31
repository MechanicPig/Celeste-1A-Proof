from collections import Counter
import struct
import unittest

from tools.towpath import Invalid
from tools.atlas import crossbar as cb, crosskern as ck, cross_play, network


class Crossbar(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.net = network.networks()
        cls.records = cb.index()
        cls.lines = {k:cb.text(k,r) for k,r in cls.records.items()}
        cls.summary = cb.check()
        cls.days = sum((cb.starts(cls.net,k,cls.records[k],cls.lines[k])
                        for k in ck.BASE),Counter())

    def how(self,k,dates,edits=None):
        a = self.lines[k][:]
        for day,place,delta in edits or []:
            i = day+(0 if k in ck.EDGE else cb.SCALE)
            v = list(map(int,a[i].split()))
            v[place]+=delta
            a[i]=" ".join(map(str,v))
        return cb.arrivals(self.net,k,self.records[k],a,dates)

    def test_calendar(self):
        self.assertEqual(self.days,{-5:30,-4:3220,-3:33113,-2:133878,-1:322749})
        # Omitting the exceptional row of the old Casement proof is wrong.
        with self.assertRaisesRegex(Invalid,"shadow ledger"):
            self.how("b",self.days-Counter({-5:30}))

    def test_no_equivalence_at_zero(self):
        self.assertEqual(self.how("b",self.days)[1]["at0"],(121648,53062,17703))
        self.assertEqual(self.how("union90",self.days)[1]["at0"],(121648,121648,17703))
        self.assertEqual(self.summary["last"],32)
        self.assertEqual(self.summary["split"],70039)

    def test_early_deletion(self):
        with self.assertRaisesRegex(Invalid,"premature catch"):
            self.how("b",self.days,[(-2,4,-1),(-2,5,1)])

    def test_old_controller(self):
        with self.assertRaisesRegex(Invalid,"old forward count"):
            self.how("year",self.days,[(6,1,1)])

    def test_refund_and_correlation(self):
        a = ck.build(self.net,"north")
        self.assertIn(b"sizeof(Port)==80",a)
        self.assertIn(b"z.a.unitX(z.a.r);",a)
        self.assertIn(b"while(f.read((char*)&z,64))",a)
        b = ck.build(self.net,"k7")
        self.assertIn(b"while(f.read((char*)&z,80))",b)
        self.assertIn(b"_mm_max_epu16(v.d,w.d)",b)
        self.assertNotIn(b"if(CB_TRIPLE)a.hop=",b)
        self.assertIn(b"a.refund==12&&b.refund&&b.refund!=12",b)

    def test_chain_not_just_totals(self):
        out,_ = self.how("b",self.days)
        out[0]-=1
        out[1]+=1
        with self.assertRaisesRegex(Invalid,"shadow ledger"):
            self.how("c",out)

    def test_shift_guard(self):
        self.assertEqual(cb.late(self.net,self.lines,10),(147,1208,2013,502,2013,501))
        with self.assertRaisesRegex(Invalid,"band overrun"):
            cb.late(self.net,self.lines,11)
        with self.assertRaisesRegex(Invalid,"overdrawn"):
            cb.late(self.net,self.lines,15)

    def test_missing_band(self):
        t = dict(self.lines)
        t["bands"] = [l for l in t["bands"] if not l.startswith("c 141 1208 ")]
        with self.assertRaisesRegex(Invalid,"profiles"):
            cb.late(self.net,t,cb.SCALE)

    def test_wrong_publisher(self):
        rec = self.records["north"]
        part = cb.packed(self.net,"north",rec)
        with self.assertRaisesRegex(Invalid,"wrong parent"):
            cb.extract(self.net,"north",part,rec["end"])
        with self.assertRaisesRegex(Invalid,"short Crossbar value"):
            cb.prefix(struct.pack("<I",1)+bytes(31),1,32)

    def test_fork(self):
        self.assertEqual(cross_play.selection(["k7"]),["A","W","panel6b","bar","dive","north","k7"])
        self.assertEqual(cross_play.selection(["late"]),["A","W","b","late"])
        self.assertEqual(cross_play.selection(["early0"]),["A","W","b","c","d","early0"])
        self.assertEqual(cross_play.selection(["year"]),["A","W","year"])
        # Check the exact order used by the proof's finite induction.
        ix = {k:i for i,k in enumerate(ck.STEPS,1)}
        prev = {i:ix.get(ck.EDGE.get(k),0) for k,i in ix.items()}
        self.assertEqual(prev,{i:0 if i in (1,20,21,22) else 3 if i==13 else 1 if i==19
                               else i-1 for i in range(1,27)})

    def test_invoice(self):
        a = cb.bill(self.summary,(160,156),638,777,(965,1013),2887)
        self.assertEqual((a["span"],a["first9"],a["lower"],a["west"],a["ms"],a["gap"]),
                         (1103,1741,2706,2754,46002,181))
        self.assertNotIn("firstK",a)
        with self.assertRaisesRegex(Invalid,"translation"):
            cb.bill({"virtual":[127,130]},(160,156),638,777,(965,1013),2887)
