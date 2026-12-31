from collections import Counter
import lzma
from pathlib import Path
import struct
import tempfile
import unittest

from tools.towpath import Invalid
from tools.atlas import ogee, reed as m, reed_clock as u, reed_channel as s, reed_control as ctrl


class Reed(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = ogee.verify_cases(ogee.index())[0]
        cls.index = m.index()
        cls.audit,cls.ends,cls.cost,cls.tested,cls.sizes = m.verify_cases(cls.index,cls.old)

    def test_tariff(self):
        self.assertEqual([m.tariff(x,True) for x in range(3892,3909)],
                         [48]*3+[47]*2+[48]+[49]*6+[51]*5)
        self.assertEqual({m.tariff(x,False) for x in range(3892,3909)},{51})
        self.assertEqual(m.price(79,[]),127)
        self.assertEqual(m.price(79,[(76,3896,1,0),(76,3904,0,1),(78,3898,1,1)]),127)
        for t,x,c,h in [(75,3898,1,0),(75,3904,0,1),(77,3898,1,1),
                        (78,3897,4,1),(79,3895,0,1),(79,3896,1,1)]:
            self.assertEqual(m.price(79,[(t,x,c,h)]),126)
        for bad in [(0,3900,1,0),(80,3898,1,0),(79,3899,0,0),
                    (79,3894,-1,2),(67,3909,1,1),(71,3891,3,0)]:
            with self.assertRaises(Invalid):
                m.price(79,[bad])

    def test_end(self):
        self.assertEqual(len(self.ends),7)
        self.assertEqual(self.ends["flatR"],(42,47,48,49,50,50,0))
        self.assertEqual(self.ends["upper"],(43,48,49,49,0))
        for key,first in self.ends.items():
            source,roots,args = m.finish(key)
            self.assertEqual(args,["50","8","0","0","1"])
            self.assertEqual((source,roots),ogee.finish(key)[:2])
            self.assertEqual(first[-1],0)
        self.assertNotIn("farCheck",self.ends)

    def test_probe(self):
        self.assertEqual(len(self.index),67)
        self.assertEqual(len(m.roots()),33)
        self.assertEqual(len(m.CHANNELS),20)
        self.assertEqual(set(self.tested),self.audit.keys()-m.roots().keys())
        self.assertEqual(Counter(self.tested.values()),{44:1,45:6,46:12,47:8})
        self.assertEqual(self.sizes,192852)
        a,b,c = zip(*self.audit.values(),strict=True)
        self.assertEqual((sum(a),max(b),sum(c)),(25691181176,15161395,794834))
        for drop in ("c11Gate2","n16Gate0","n16","markR","c08x8"):
            with self.assertRaises(Invalid):
                m.verify_cases({k:v for k,v in self.index.items() if k!=drop},self.old)

    def test_format(self):
        def w(*a):
            return struct.pack("<"+"I"*len(a),*a)
        first = 18*512+95
        self.assertEqual(s.shape(w(2,first,1,0),2),2)
        for b in (w(1,first),w(1,0,0),w(2,first,0,0),w(2,first,2),
                  w(1,first+75*131072,0),w(0,0,1,first),w(1,first,0)+b"x"):
            with self.assertRaises(Invalid):
                s.shape(b,2)
        for dep in (0,65,-1):
            with self.assertRaises(Invalid):
                s.shape(w(0),dep)
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"h.xz"
            body = lzma.compress(w(0,0),preset=3)
            p.write_bytes(body+body)
            with self.assertRaises(Invalid):
                s.read(p,2)

    def test_chain(self):
        self.assertEqual(m.CHANNELS["c11"],[(35,"room",1),(64,"room",14),(64,"core",24)])
        _,_,_,_,_,mapdata = m.base("c11")
        parts = [s.read(m.appendix("c11",i),d)
                 for i,(d,*_) in enumerate(m.CHANNELS["c11"])]
        counts = [s.shape(a,b[0]) for a,b in zip(parts,m.CHANNELS["c11"],strict=True)]
        self.assertEqual(counts,[57099,105328,56282])
        for i in range(4):
            k = m.label("c11",i)
            program,data,args = m.prepare(k)
            self.assertEqual(data,mapdata+b"".join(parts[max(0,i-1):i+1]))
            self.assertEqual(b"if(!candidate.pass(" in program,i!=3)
            self.assertEqual(b"||!prior.pass(" in program,i!=0)
            self.assertEqual(b"Reed missing parent" in program,i!=3)
            if i:
                self.assertLess(program.index(b"receipt(x,y,q,a);"),program.index(b"||!prior.pass("))
            self.assertEqual(args,["g","79","67","0","-","-"])
            self.assertEqual(self.audit[k][-1],[38833,239,28,0][i])

    def test_cut(self):
        a,b,args = m.prepare(ctrl.KEY)
        x,d,f,rows = ctrl.last()
        self.assertEqual((a,args),(x,f))
        self.assertEqual(rows[-1],(3896,3014,6))
        self.assertIn(b"1ULL<<(t-first)",a)
        self.assertIn(b"b.prev|=prev;",a)
        self.assertEqual(len(b)-len(d),4)
        cleared,grid = m.read(ctrl.KEY,self.index[ctrl.KEY])
        with self.assertRaises(Invalid):
            m.inspect(ctrl.KEY,ogee.normalize(cleared),grid)
        self.assertEqual(m.inspect(ctrl.KEY,cleared,grid)[-1],
                         [(75,3900,1,0),(79,3895,0,10),(79,3896,0,10)])
        self.assertEqual(self.audit["n10"][-1],0)

    def test_early(self):
        self.assertEqual(u.lease(),(10,35,7))
        self.assertEqual((u.lintel(),u.slab()),(5016,7254))
        self.assertEqual(u.high(),(2937021,2940014,55,56))
        self.assertEqual([t for _,t in u.gamma()],
                         [32,20,21,24,32,31,30,29,28,27,26,25,24,23])
        self.assertEqual(u.motor(),(6962,12,10,2908))
        self.assertEqual(u.recross()[1][-1],(12,47,220))
        self.assertEqual(u.recross()[2],[(63,30),(74,21),(61,30)])
        self.assertIn(b"a.u=13200;a.d=0;",m.prepare("ridgeQ")[0])
        self.assertIn(b"for(int q:{B,L})",m.prepare("ridgeEmpty")[0])

    def test_prefix(self):
        self.assertEqual(u.components(self.cost,self.old)[-1],(145,137))
        self.assertEqual(self.cost["ridgeQ"],92)
        self.assertEqual(self.cost["ridgeAge"],91)
        self.assertEqual(self.cost["ridgeFresh"],87)
        self.assertEqual(self.cost["c08"],127)
        for k in ("a01","n16","c14","shadow","purse","shaft9","ridgeFresh"):
            with self.assertRaises(Invalid):
                u.components(dict(self.cost,**{k:self.cost[k]-1}),self.old)
        with self.assertRaises(Invalid):
            u.components(self.cost,dict(self.old,ridgeEmpty=88))
        old = dict(first9=1735,lastThree=358,lower=2698,west=2746,upper=2887)
        nxt = u.bill(old,360)
        self.assertEqual((nxt["lower"],nxt["west"],nxt["gap"]),(2700,2748,187))
        self.assertEqual((nxt["ms"],nxt["westMs"]),(45900,46716))


if __name__=="__main__":
    unittest.main()
