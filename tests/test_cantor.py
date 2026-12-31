import copy
import struct
import unittest
from unittest import mock

from tools.towpath import Invalid
from tools.atlas import cantor as z, cantor_code as c, cantor_word as w, cantor_play as run


class Cantor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = z.index()
        cls.guides = z.supports(cls.rows)

    def test_measure(self):
        jobs,limit,counts = z.inspect(self.rows,self.guides)
        self.assertEqual((len(self.rows),len(counts),sum(counts.values())),(25,14,22876606))
        self.assertEqual((jobs,limit),(11282059388,6739228))
        self.assertEqual([counts[s] for s in ("root0","root1","root2")],[5108,510,490])
        self.assertEqual([counts[s] for s in ("ramp","aisle","step41","step35","car","needle")],
                         [1674845,1399223,1345693,1218433,1181401,1133416])

    def test_dates(self):
        self.assertEqual(w.origin(self.guides),20)
        self.assertEqual(w.late(),(12940,36))
        self.assertEqual(w.pair(self.guides),(160,156))
        self.assertEqual(w.socket((160,156)),323)
        for a in [(157,153),(160,153),(160,157),(156,160)]:
            with self.assertRaises(Invalid):
                w.socket(a)
        moved = self.guides | {"root2":self.guides["root0"]}
        with self.assertRaises(Invalid):
            w.origin(moved)

    def test_cohorts(self):
        self.assertEqual(z.COHORTS["early"][:3],(19,25,119))
        self.assertEqual(self.rows["normal"]["volume"][:18],[0]*17+[52])
        for k,volume,lo,hi,n in [("left",12657,15,19,7079),
                                  ("normal",436983,26,45,366676),
                                  ("normal",436983,19,25,49097)]:
            b = self.rows[k]["volume"]
            self.assertEqual(sum(b),volume)
            self.assertEqual(sum(b[lo:hi+1]),n)
        self.assertEqual(sum(self.rows["normal"]["volume"][:44]),375319)
        data = copy.deepcopy(self.rows)
        data["normal"]["volume"][19] -= 1
        k = "normal"
        with self.assertRaises(Invalid):
            z.census(k,data,*z.records(k,z.read(k,data[k])))

    def test_motor(self):
        self.assertEqual(w.motor(),(70,98,10))
        self.assertEqual(w.lip(),448)
        self.assertEqual(w.hi[27],68)
        self.assertEqual(w.body_lift[27],67)
        with mock.patch.object(w,"body_lift",w.hi):
            with self.assertRaises(Invalid):
                w.motor()
        # Positive sign first, current position before target.
        options = {(4,6),(4,4),(6,5)}
        self.assertEqual(w.wiggles(4,5,1,lambda i,j:(i,j) in options),(4,6))
        self.assertIsNone(w.wiggles(4,5,1,lambda i,j:False))

    def test_slice(self):
        self.assertEqual(w.focus(self.guides),(1,4))
        wing = w.hot(self.guides["aisle"])
        self.assertEqual((len(wing[45]),len(wing[58])),(29,280))
        q = w.hot(self.guides["car"])
        self.assertEqual(q[43],[(204,864,0,1)])
        self.assertEqual(q[44],[(204,868,0,1)])
        orig = self.guides["needle"]
        alt = run.mutation(orig)
        self.assertEqual(len(alt),len(orig)-4)
        self.assertEqual(w.hot(alt)[25],[])
        with self.assertRaises(Invalid):
            w.focus(self.guides|{"needle":alt})
        with self.assertRaises(Invalid):
            run.mutation(alt)

    def test_shape(self):
        for b in (b"",bytes(12),struct.pack("<II",1,0)):
            with self.assertRaises(Invalid):
                z.pages(b,2,100)
        with self.assertRaises(Invalid):
            z.combine("step41",bytes(8*4),self.guides["root0"])
        with self.assertRaises(Invalid):
            z.combine("needle",bytes(76*4-4)+struct.pack("<II",1,345),self.guides["car"])
        d = copy.deepcopy(self.rows)
        d["car"]["offer"] = d["needle"]["offer"]
        self.assertNotEqual(z.sha(self.guides["car"]),d["car"]["offer"])

    def test_damaged(self):
        k = "needle"
        rows,tail = z.records(k,z.read(k,self.rows[k]))
        cts = {"car":1181401,"needle":1133416}
        self.assertEqual(z.audit_motion(k,rows,tail,cts,self.rows),(359923285,12))
        for wrong in ("Charges 11 36 70217347 7950534 1181401 1133416",
                      "Charges 12 36 70217347 0 1181401 1133416",
                      "Charges 12 36 70217347 7950534 1181401 1133415"):
            with self.assertRaises(Invalid):
                z.audit_motion(k,rows,[wrong,tail[1]],cts,self.rows)
        with self.assertRaises(Invalid):
            z.records(k,z.read(k,self.rows[k]).split(b"\n",1)[1])
        with self.assertRaises(Invalid):
            z.audit_static("east",[(1,75,*([1]*21))],
                           "Cleared 123 red 0 tainted 0 support 0 terminal 1",{})

    def test_overlap(self):
        # A different key schedule must not inherit the status of this one.
        code,files,args,feed = z.build("car",self.guides)
        self.assertEqual(feed,"short")
        moved = code.replace(b"join(a.wr[0]/110);", b"join(a.wr[0]/120);")
        self.assertNotEqual(moved,code)
        self.assertNotEqual(z.ticket((moved,files,args,feed),z.feed_info(self.rows)),
                            self.rows["car"]["job"])
        for name in ("step35","step41","needle"):
            self.assertIn(b"highGate&&day==",z.source(name)[0].encode())
        self.assertEqual(c.schedule(94).count(","),94)

    def test_total(self):
        old = dict(first5=638,firstK=958,first9=1735,lower=2700,west=2748,upper=2887)
        fresh = w.bill(old,323)
        self.assertEqual([fresh[k] for k in ("firstK","first9","lower","west","ms","westMs","gap")],
                         [961,1738,2703,2751,45951,46767,184])
        with self.assertRaises(Invalid):
            w.bill(fresh,323)
        self.assertEqual(old["first9"],1735)
