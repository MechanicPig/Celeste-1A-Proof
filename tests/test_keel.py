import unittest
from collections import Counter
from tools import towpath as t
from tools.atlas import keel as k, tide, shoal


class Keel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.summary=k.check()
        cls.info=k.index()
        cls.obligations=k.obligations()

    def test_full_run(self):
        self.assertEqual(self.summary,(33,1019,1102,37,31,132))
        self.assertEqual(len(k.choose([])),33)

    def test_chronology(self):
        self.assertEqual(Counter(k.orders().values()),{59:83,60:936})
        self.assertEqual({day:len(group)for day,group in self.obligations.items()},
                         {25:28,26:1,28:277,29:21,31:412,32:49,33:139,34:7,35:163,36:5})

    def test_true_slack(self):
        dates={}
        for day,group in self.obligations.items():
            for d,i,*_ in group:
                dates.setdefault(i,[]).append(day)
        for i,q in k.orders().items():
            days=dates[i]
            self.assertEqual(len(days),61-q)
            self.assertEqual(max(days)-min(days),60-q)

    def test_42(self):
        # No second activation allowed for these two expensive rows.
        spot=k.requests("spot")
        self.assertEqual({z[1]for z in spot},{32527,32528})
        for z in spot:
            self.assertIn(z,self.obligations[35])
            self.assertNotIn(z,self.obligations[36])
            self.assertEqual(z[0],42)

    def test_late_split(self):
        a=k.requests("c")
        b=k.requests("d")
        self.assertEqual((len(a),len(b)),(329,132))
        self.assertEqual((max(z[0]for z in a),min(z[0]for z in b)),(44,45))
        self.assertEqual(k.previous("c0"),"mapC")
        self.assertIsNone(k.previous("d0"))

    def test_same_axis_receipts(self):
        rows=k.limits(self.info)
        self.assertEqual([len(z)for z in rows],[15,2,11,2,7])
        self.assertEqual(sum(len(q)for q in rows),37)
        self.assertEqual(len(k.coupons(rows)),31*t.SIZE)
        self.assertFalse({32527,32528}.intersection(r[0]for r in rows[-1]))

    def test_permutation(self):
        receipt=b"Seeds 2 0\n"
        s=b"Match 77 4 335 941 -600 60 -30\n"
        v=b"Match 77 4 335 600 -200 61 -31\n"
        self.assertEqual(k.trim(receipt+s+v),k.trim(receipt+v+s))
        a,b=k.trim(receipt+s+v)
        self.assertEqual(b,[[77,941,-200,61,-30]])
        self.assertNotEqual(k.trim(receipt+s+s+v)[0],a)

    def test_signed_intersection(self):
        original=shoal.early()[1605*t.SIZE:1606*t.SIZE]
        self.assertEqual(t.row_fields(original)[5:],(4323,-3596,-419,3183))
        receipt=self.info["jobs"]["c"]["limits"][0]
        self.assertEqual(receipt,[1605,3929,-3812,-440,3601])
        new=k.clip(original,receipt[1:])
        self.assertEqual(t.row_fields(new)[5:],(3932,-3809,-419,3183))
        self.assertEqual(new[:12]+new[20:],original[:12]+original[20:])

    def test_equality_kept(self):
        a=shoal.early()[1605*t.SIZE:1606*t.SIZE]
        self.assertTrue(k.clip(a,(3593,-3599,9000,1500)))
        self.assertFalse(k.clip(a,(3592,-3599,9000,1500)))
        self.assertFalse(k.clip(a,(3593,-3599,9000,388)))

    def test_stale_hull(self):
        info=k.index()
        info["jobs"]["f"]["limits"]=info["jobs"]["f"]["limits"][1:]
        with self.assertRaises(t.Invalid):
            k.limits(info)

    def test_duplicate_entry(self):
        info=k.index()
        r=info["jobs"]["c"]["limits"]
        r.append(r[-1])
        with self.assertRaises(t.Invalid):
            k.limits(info)

    def test_unfunded_first_date(self):
        # First delivery arrives after at least one empty day. Neither
        # truncate the graph at day one nor skip the earlier masks.
        z=k.send()
        self.assertGreater(min(t.U32.unpack_from(v)[0]for v in t.rows(z)),71)
        report=(k.FOLDER/"return-close.out").read_bytes()
        self.assertEqual(report.splitlines()[0],b"Seeds 31 0")
        self.assertIn(b"terminal 0",report)
        self.assertEqual(k.previous("return"),"lift")

    def test_horizons(self):
        for key in "abcdef":
            lo,hi,_,limit=k.SLICES[key]
            arm=k.supply(key)
            self.assertEqual({t.U32.unpack_from(q)[0]for q in t.rows(arm)},set(range(lo,hi+1)))
            self.assertEqual(max(q[0]for q in k.requests(key)),limit)
            self.assertIn("Keel overrun",k.kernel(key,"base",False))

    def test_malformed_match(self):
        with self.assertRaises(t.Invalid):
            k.trim(b"Match 1 2 3 4 5 6\n")

    def test_missing_replay(self):
        info=k.index()
        del info["jobs"]["a"]
        with self.assertRaises(t.Invalid):
            k.inspect(info)
        with self.assertRaises(t.Invalid):
            k.choose(["a:offer"])

    def test_new_accounting(self):
        g,e,w=tide.branches(132)
        self.assertEqual(g,[212,214,232,228,255,232])
        self.assertEqual(e,[960,1136,1082,1135,1239,1259,1122])
        self.assertEqual(min(w),1008)
        self.assertEqual(1733+min(e),2693)
