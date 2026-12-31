import unittest

from tools.towpath import Invalid
from tools.atlas import crest, lancet, ogee as q, ogee_screen as screen, ogee_clock as v


class Ogee(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = q.index()
        cls.cost,cls.work,cls.end,cls.critical = q.verify_cases(cls.db)

    def test_price(self):
        self.assertEqual([q.tariff(x,True) for x in range(3892,3909)],
                         [48]*3+[47]*2+[48]+[49]*6+[50]*5)
        self.assertEqual({q.tariff(x,False) for x in range(3892,3909)}, {50})
        for x in (3891,3909):
            with self.assertRaises(Invalid):
                q.tariff(x,True)
        self.assertEqual(q.price(77,[]),125)
        # Need every retained date and both channels, not the first
        # receipt or an unconditional bound at only the final date.
        z = [(75,3895,7,0),(76,3898,3,1),(77,3897,1,9)]
        self.assertEqual(q.price(77,z),125)
        for t,x in [(74,3908),(75,3903),(76,3897),(77,3895),(77,3896)]:
            self.assertEqual(q.price(77,z+[(t,x,7,1)]),124)
        for bad in [(0,3896,1,0),(78,3896,1,1),(72,3901,0,0),(74,3892,1,-1)]:
            with self.assertRaises(Invalid):
                q.price(77,[bad])

    def test_end(self):
        for k in q.END:
            code,rows,args = q.finish(k)
            self.assertEqual(args,["49","8","0","0","1"])
            if k in lancet.NEAR:
                self.assertEqual((code,rows),lancet.finish(k)[:2])
            if k!="farCheck":
                self.assertEqual(self.end[k][-1],0)
                report,_=q.read(k,self.db[k])
                with self.assertRaises(Invalid):
                    q.stages(k,report.rsplit(b"\n",2)[0])
        self.assertEqual(v.last_jump(),(6,3018))
        self.assertEqual(q.finish("upper")[1].splitlines()[1:],
                         [f"0 {x} 18 0 0 0 0 0".encode() for x in range(3904,3909)])

    def test_far_is_not_a_clearance(self):
        log,_ = q.read("farCheck",self.db["farCheck"])
        self.assertEqual(self.end["farCheck"][-1],49)
        with self.assertRaises(Invalid):
            crest.closure(log,49,8)

    def test_cases(self):
        q.check_keys()
        self.assertEqual((len(self.db),len(self.work),len(q.REUSE),len(q.VERTICAL)),(43,32,9,6))
        data = list(zip(*self.work.values(),strict=True))
        self.assertEqual([sum(data[0]),max(data[1]),sum(data[2]),sum(data[3])],
                         [18281533483,9804170,150853,2212])
        self.assertEqual(self.critical,[(77,3895,2),(77,3896,2)])
        for k in ("alarm","outside","oldC","a19Jump","a19Up"):
            with self.assertRaises(Invalid):
                q.verify_cases({j:x for j,x in self.db.items() if j!=k})

    def test_v_sources(self):
        self.assertEqual(v.shaft(),(27,4828,0))
        for k in q.MIXED:
            s,data,args = q.prepare(k+"Jump")
            t = q.prepare(k+"Up")
            self.assertEqual(t[1:],(data,args))
            self.assertIn(b"a.attack=0;a.extra=a.i2=18;a.hop=1;a.refund=12;a.grace=5;",s)
            self.assertIn(b"a.attack=7;a.extra=a.i2=18;a.zap();a.r=a.l=90*XS;a.grace=5;",t[0])
        self.assertNotIn("oldA",self.work)
        n,*_,rows = q.inspect("oldA",*q.read("oldA",self.db["oldA"]))
        self.assertEqual(q.price(n,rows),124)
        self.assertEqual(self.cost["a19"],125)

    def test_screen(self):
        outside,rows = q.read("outside",self.db["outside"])
        ordinary,base = q.read("oldC",self.db["oldC"])
        self.assertEqual((q.normalize(outside),rows),(ordinary,base))
        self.assertIn(b"red 833809063 tainted 114651098",outside)
        with self.assertRaises(Invalid):
            q.normalize(ordinary)
        self.assertEqual(len(screen.data()),970)
        self.assertEqual(screen.CUT[63],(140,140,53,56))
        for cut in (screen.CUT[1:],screen.CUT[:-1]+((0,0,1,0),)):
            with self.assertRaises(Invalid):
                screen.data(cut)
        mark,g,args = q.prepare("outside")
        focus,b,cmd = q.prepare("c22")
        self.assertEqual((b,cmd),(g,args))
        self.assertIn(b"b.prev|=prev;",mark)
        self.assertIn(b"if(!seenCell(X(k),Y(k)))parent=1;",mark)
        self.assertNotIn(b"if(!seenCell(X(k),Y(k)))continue;",mark)
        self.assertIn(("if("+screen.RATE+')req(!parent,"uncut risk");').encode(),mark)
        self.assertIn(b"if(!seenCell(X(k),Y(k)))continue;",focus)
        self.assertIn(b"if(day>=51){",focus)
        self.assertEqual(g,q.prepare("oldC")[1]+screen.data())
        inside,grid = q.read("c22",self.db["c22"])
        self.assertEqual(grid,b"")
        self.assertEqual([int(z.split()[4])for z in inside.splitlines()[62:65]],[806,20,0])

    def test_reuse(self):
        self.assertEqual(v.crossing(),[30,30,29,28,27,26,25,24,23,22,21])
        self.assertEqual(v.motor(),(79,89,10,9,2906))
        self.assertEqual(v.excursion(),([50,46,46,50],[(58,30),(68,21),(58,30)]))
        self.assertEqual(v.components(self.cost)[-1],(143,135))
        for k in ("shadow","purse","c22","a19","n22","ridgeEmpty","ridgeAge","ridgeQ","ridgeFresh"):
            with self.assertRaises(Invalid):
                v.components(dict(self.cost,**{k:self.cost[k]-1}))

    def test_branches(self):
        s = v.aggregate(dict(limits=[120,135,143],prices=(305,331,337)),dict(amount=357),self.cost)
        self.assertEqual(s,358)
        self.assertEqual(v.diadem_clock.tails(s),([963,1136,1082,1138,1239,1259,1122],
                                                [1011,1186,1132,1064,1165,1185,1048]))
        new = v.bill(dict(first9=1735,lastThree=357,lower=2697,west=2745,upper=2887),s)
        self.assertEqual([new[k]for k in ("lower","ms","west","westMs","gap")],
                         [2698,45866,2746,46682,189])
