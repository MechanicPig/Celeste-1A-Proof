from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tools.atlas import plumb, span
from tools.atlas.store import manifests, sha
from tools.towpath import Invalid


class Span(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.j = manifests()['archway10']['tasks']
        cls.ref = span.index()
        cls.prior = plumb.check()
        cls.out = span.check(cls.prior)

    def test_chain(self):
        s = self.out
        self.assertEqual(s["stages"],len(span.ROWS))
        self.assertEqual(s["proposals"],s["stages"]-1)
        self.assertEqual(s["first"][:6],[151,153,160,164,167,170])
        self.assertTrue(all(s["alarms"][:-1]))
        self.assertEqual(s["alarms"][-1],0)
        self.assertEqual(s["prices"][1:],[219,258,219,250])
        self.assertEqual(s["amount"],min(s["body"]+40,219))
        self.assertGreater(s["amount"],210)

    def test_no_disconnected_masks(self):
        a=list(span.ROWS)
        for rows in (a[1:],a[:-1],[a[1],a[0],*a[2:]]):
            with self.subTest(rows=rows),self.assertRaises(Invalid):
                span.inspect(self.j,rows,self.ref,span.FOLDER)
        # Even a re-written schedule with an unchanged index of reports
        # cannot remove the rejecting pass.
        q=deepcopy(self.ref)
        last=q["plan"].pop()
        del q["proof"][last[0]]
        with self.assertRaises(Invalid):
            span.inspect(self.j,a[:-1],q,span.FOLDER)

    def test_no_wider_second_pass(self):
        q=deepcopy(self.ref)
        q["plan"][0][1]=177
        with self.assertRaises(Invalid):
            span.inspect(self.j,[tuple(z) for z in q["plan"]],q,span.FOLDER)
        with self.assertRaises(Invalid):
            span.plate(self.prior,180)

    def test_slices_require_all_days_and_all_points(self):
        from tools.atlas import drift
        window = drift.window()
        self.assertEqual(drift.trace(window["pages"]),[1,2,13,21,28,27,24,21,16,12])
        for day,point in [(119,[68,162,1]),(120,[68,162,4]),(130,[67,122,12]),(132,[65,117,0]),
                          (135,[52,112,0]),(138,[62,104,0]),(140,[55,104,0])]:
            z = deepcopy(window["pages"])
            z[str(day)].append(point)
            with self.subTest(day=day),self.assertRaises(Invalid):
                drift.trace(z)
        self.assertEqual(drift.braking(),[-119,-31,-556])
        self.assertEqual(drift.free(self.j),2240)
        self.assertEqual(self.out["automatic"],171)
        self.assertEqual(self.out["body"],172)

    def test_page_price_is_inclusive(self):
        from tools.atlas import drift
        def word(n):
            return n.to_bytes(4,"little")
        edge = 68+(162<<9)+(2<<17)
        z = bytes(119*4)+word(2)+word(edge+(171<<24))+word(edge+1+(172<<24))+bytes(58*4)
        self.assertEqual(drift.project(z)["pages"]["120"],[[68,162,2]])
        with self.assertRaises(Invalid):
            drift.project(z+word(0))

    def test_overlapping_history_not_repriced(self):
        for fee in (210,213,219):
            a,b=span.tail(fee)
            self.assertEqual(a[:3],[743+fee,921+fee,867+fee])
            self.assertEqual(a[3:],[1135,1239,1259,1122])
            self.assertEqual(b,[1008,1186,1132,1061,1165,1185,1048])

    def test_arms_and_escort(self):
        for key in ("rise","reset","arms"):
            q=deepcopy(self.prior)
            q[key]=None
            with self.subTest(key=key),self.assertRaises(Invalid):
                span.plate(q,179)

    def test_cache_only_as_transport(self):
        with TemporaryDirectory() as d:
            a,b,c=map(lambda k:Path(d,k),("a","b","c"))
            a.write_bytes(b"mask")
            valid=sha(a.read_bytes())
            span.keep(a,b,valid)
            span.keep(a,b,valid)
            b.write_bytes(b"late")
            with self.assertRaises(Invalid):
                span.keep(a,b,valid)
            with self.assertRaises(Invalid):
                span.material(c,b,valid)
            with self.assertRaises(Invalid):
                span.keep(b,a,valid)
            self.assertEqual(a.read_bytes(),b"mask")
            self.assertEqual(b.read_bytes(),b"late")

    def test_challenge_only_changes_one_byte(self):
        # In-memory layout test only. The 171 counter is replayed by --control.
        with TemporaryDirectory() as d:
            f = Path(d)/"tickets"
            mark = 68+104*512+(1<<17)
            deck = [(171<<24)+j for j in range(20)]+[(171<<24)+mark]
            deck += [(178<<24)+mark+j+1 for j in range(3236-len(deck))]
            payload = bytes(139*4)+b"".join(n.to_bytes(4,"little") for n in [3236,*deck])
            f.write_bytes(payload)
            span.raise_one(f)
            result = f.read_bytes()
            self.assertEqual(len(payload),len(result))
            self.assertEqual([(i,x,y) for i,(x,y) in enumerate(zip(payload,result)) if x!=y],
                             [(140*4+4*20+3,171,172)])
            with self.assertRaises(ValueError):
                span.raise_one(f)

    def test_no_duplicate_or_unknown_stages(self):
        z=span.choose(span.ROWS,[])
        self.assertEqual(len(z),2*len(span.ROWS)-1)
        self.assertEqual(span.choose(span.ROWS,["ribb:check"])[0],(2,"check"))
        for a in (["ribb:close"],["mistb:offer"]*2,["a/b:offer"]):
            with self.subTest(a=a),self.assertRaises(Invalid):
                span.choose(span.ROWS,a)

    def test_bill_and_no_double_collection(self):
        clock=span.bill(amount=self.out["amount"])
        self.assertEqual(clock["lower"],2514+self.out["body"])
        self.assertEqual(clock["west"],2739)
        self.assertEqual(clock["upper"],2887)
        self.assertEqual(clock["gap"],clock["upper"]-clock["lower"])
        with self.assertRaises(Invalid):
            span.bill(clock,self.out["amount"])
        with self.assertRaises(Invalid):
            span.bill(amount=self.out["amount"]+1)
