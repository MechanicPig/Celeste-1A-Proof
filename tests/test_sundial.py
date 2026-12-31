from collections import Counter
import lzma
import struct
import unittest

from tools.towpath import Invalid
from tools.atlas import crosskern as ck, network, sun_dates, sun_pair, sun_end, sundial as s
from tools.atlas.store import raw,sha


class Sundial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.net=network.networks()
        cls.ix=s.index()
        cls.lines={k:s.text(k,v) for k,v in cls.ix.items()}
        cls.tail=sun_end.catalogue()
        cls.stats=s.check()

    def test_clock(self):
        self.assertEqual(self.stats["days"],
                         {-8:30,-7:3220,-6:33113,-5:133878,-4:322749,
                          -3:634485,-2:1046616,-1:1581798})
        self.assertEqual(self.stats["clocks"],256)
        self.assertEqual(self.stats["limit"],(147,1208,2013,502,2013,501))

    def test_initial_speed(self):
        from tools.atlas import sun_play
        self.assertEqual(s.stride(),7105)
        for i in (8,9,*range(16,24)):
            v=bytearray(128)
            struct.pack_into("<h",v,64+2*i,6*462)
            sun_play.initial_speed(v)
            struct.pack_into("<h",v,64+2*i,6*462+1)
            with self.assertRaisesRegex(Invalid,"unbounded"):
                sun_play.initial_speed(v)

    def test_mask_layout(self):
        # 3 and 8 share dates 1 and 3. 14 is only on date 2.
        seq=struct.pack("<4I",3,3,5,6)+b"".join(i.to_bytes(17,"little") for i in (5,5,2))
        target=struct.pack("<8I",2,3,8,1,14,2,3,8)+bytes(4*130)
        self.assertEqual(sun_dates.unpack(lzma.compress(seq),sha(target)),target)
        with self.assertRaisesRegex(Invalid,"ordered stream"):
            sun_dates.unpack(lzma.compress(seq),sha(target[:-4]))
        with self.assertRaisesRegex(Invalid,"deltas"):
            list(sun_dates.reconstruct(seq[:8]+bytes(4)+seq[12:]))

    def test_calendar_limits(self):
        a=struct.pack("<II",1,8)
        for i in (0,1<<133):
            with self.assertRaisesRegex(Invalid,"outside work"):
                list(sun_dates.reconstruct(a+i.to_bytes(17,"little")))
        with self.assertRaisesRegex(Invalid,"terminal page"):
            list(sun_dates.reconstruct(a+(1<<132).to_bytes(17,"little")))

    def test_deletion_of_an_alarm(self):
        k="W"
        v=[l for l in self.lines[k] if not l.startswith("alarm 131 ")]
        with self.assertRaisesRegex(Invalid,"alarm accounting"):
            s.entry(k,self.ix[k],v)

    def test_earlier_alarm_not_discarded(self):
        for k in ("b","year","panel6b","union90"):
            bad=Counter(self.stats["days"])
            bad[-8]-=1
            bad[-7]+=1
            with self.assertRaisesRegex(Invalid,"packet count"):
                s.strikes(self.net,k,self.ix[k],self.lines[k],bad)

    def test_started_from_actual_entrance(self):
        for k,n in (("A",17),("W",34),("low",2),("initial",34),("west",34)):
            self.assertEqual(int(self.lines[k][0].split()[1]),n)
        with self.assertRaisesRegex(Invalid,"lost prefix"):
            s.entry("west",self.ix["west"],self.lines["west"][1:])

    def test_discrete_rights(self):
        for k in ("union90","dive"):
            a=sun_pair.build(self.net,k).split(b"namespace R{")[1]
            self.assertIn(b"z.a.hop=z.a.hop?2:(z.a.refund?1:0);",a)
            self.assertIn(b"b.refund&&b.refund!=12",a)
            self.assertIn(b"b.clk>=7",a)
            self.assertNotIn(b"if(CB_TRIPLE)a.hop=",a)
        for k in ("north","k7"):
            a=sun_pair.build(self.net,k).split(b"namespace R{")[1]
            intro=a.split(b"void intro(")[1].split(b"void control()")[0]
            recode=b"z.a.hop=z.a.hop?2:"
            if k=="north":
                self.assertEqual(a.count(recode),0)
                self.assertIn(b"req(z.a.hop<=2",intro)
                self.assertIn(b"if(64==64)",intro)
            else:
                # The legacy encoder text survives only inside the
                # constant-false arm of the full-width importer.
                self.assertEqual(a.count(recode),1)
                self.assertIn(ck.LIFT.replace("LENGTH","80").encode(),intro)
                disabled=intro.split(b"if(80==64){")[1].split(b"}")[0]
                self.assertIn(recode,disabled)
                self.assertIn(b"z.a.unitX",disabled)
            self.assertIn(b"sizeof(Port)==80",a)
            self.assertIn(b"if(!P::inL.limit(",a)

    def test_same_p(self):
        for k in ck.STEPS:
            before=ck.build(self.net,k).split(b"namespace R{")[0]
            self.assertEqual(s.fetch(self.net,k).split(b"namespace R{")[0],before)

    def test_no_discount_by_forgetting_residuals(self):
        self.assertEqual(self.stats["fork"],{"north":234,"k7":200})
        self.assertEqual(self.stats["discharged"],434)
        for value in (234,433,435):
            with self.assertRaisesRegex(Invalid,"undischarged"):
                s.bill(dict(self.stats,discharged=value),(160,156),638,777,(965,1013),2887)

    def test_wrong_parent(self):
        k="north"
        with self.assertRaisesRegex(Invalid,"parent mismatch"):
            s.prior(self.net,k,dict(self.ix[k],parent=self.ix["k7"]["parent"]))

    def test_no_shortcuts_in_handoff(self):
        # The b records from the first day are not interchangeable
        # with a b record at another time, even though totals agree.
        old,stats=s.strikes(self.net,"b",self.ix["b"],self.lines["b"],Counter(self.stats["days"]))
        self.assertEqual(stats["issued"],3933849)
        old[0]-=1
        old[1]+=1
        with self.assertRaisesRegex(Invalid,"packet count"):
            s.strikes(self.net,"c",self.ix["c"],self.lines["c"],old)

    def test_split_boundary(self):
        a=raw(self.tail["trunk"])
        sun_end.trunk(a)
        for b in (a[:-80],a[:80]+a,a[80:]+a[:80]):
            with self.assertRaisesRegex(Invalid,"unpaid remainder"):
                sun_end.trunk(b)

    def test_projection_is_not_an_oracle(self):
        a=raw(self.tail["tags"])
        damaged=sun_end.remove_one(a)
        # The missing item is not a malformed page. Its logical
        # necessity is checked by the independent C++ control.
        self.assertEqual(sun_end.layout(damaged,109,2),91547)
        self.assertNotEqual(sha(damaged),self.tail["tags"]["id"])
        with self.assertRaisesRegex(Invalid,"truncated date|short page"):
            sun_end.layout(a[:-1],109,2)

    def test_fine_contract(self):
        lines=s.text("fine",self.tail["fine"])
        m=lines[-2].split()
        m[-1]="1"
        with self.assertRaisesRegex(Invalid,"tail not empty"):
            sun_end.verify_log("fine",lines[:-2]+[" ".join(m),lines[-1]])

    def test_hits(self):
        self.assertEqual(self.stats["traffic"]["red"][1],[(108,28),(109,1147),(110,16886)])
        self.assertEqual(self.stats["traffic"]["fine"],(43123241,[]))

    def test_arithmetic(self):
        z=s.bill(self.stats,(160,156),638,777,(965,1013),2887)
        self.assertEqual(tuple(z[k]for k in ("span","first9","lower","west","ms","gap")),
                         (1106,1744,2709,2757,46053,178))
        self.assertEqual(min(s.detours().values()),173)
        with self.assertRaisesRegex(Invalid,"factors"):
            s.bill(self.stats,(156,156),638,777,(965,1013),2887)
