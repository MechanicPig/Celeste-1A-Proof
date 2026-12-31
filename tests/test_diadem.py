from collections import Counter
import unittest

from tools.atlas import diadem as d, diadem_clock as c, fret
from tools.towpath import Invalid


class Diadem(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = d.index()
        cls.rows = d.tasks()
        cls.tiles = []
        for k in cls.rows:
            _, b = d.read(k, cls.db[k])
            cls.tiles.extend(d.PACK.iter_unpack(b))
        cls.prices = {v[0]:int(cls.db[k]["args"][1])+1 for k,v in cls.rows.items()}

    def test_inputs(self):
        self.assertEqual(set(self.db), set(self.rows) | {"plain", "climb", "right", "far", "east",
                                             "lease", "westMark", "eastMark", "upper"})
        self.assertEqual((len(self.rows), fret.calendar(self.rows)), (42,112))
        self.assertEqual([self.rows[k][2] for k in ("c08x8","c08x9")], [[8,8],[9,10]])
        for k, row in self.rows.items():
            a, _, args = d.prepare(k)
            gap = fret.STEP.get(row[0], 3)+1
            self.assertEqual(int(args[1]), fret.expense(row[0]))
            self.assertEqual(a.count(b"receipt(x,y,q,a);"), 1)
            self.assertEqual(a.count(b"    terminal();"), 1)
            self.assertIn(b"exit(5);", a)
            self.assertIn(f"cost[day-{gap}]".encode(), a)
            self.assertEqual(args[2:], ["67","0","-","-"])

    def test_all_tables(self):
        v = [d.verify_table(k, self.db[k]) for k in self.rows]
        self.assertEqual(sum(a for a,_,_,_ in v), 19781902344)
        self.assertEqual(max(b for _,b,_,_ in v), 8092405)
        self.assertEqual(max(x for _,_,x,_ in v), 3018006)
        self.assertEqual(sum((c for *_,c in v), Counter()),
                         {"tube":5928, "ridge":1444, "climb":82})

    def test_no_shortcuts(self):
        m, fin = d.read("c22", self.db["c22"])
        a, peak, count = d.columns(m,75,22)
        self.assertGreater(a, peak)
        self.assertEqual(count, 289)
        self.assertEqual(d.frontier(fin,75,count)["ridge"],52)
        for bad in (fin[:-1],fin+d.PACK.pack(*self.tiles[0]),fin[64:]):
            with self.assertRaises(Invalid):
                d.frontier(bad,75,count)
        for mm in (m.replace(b"red 0", b"red 1"), m.replace(b"support 0", b"support 1"),
                   m[m.index(b"\n")+1:], m.replace(b"\n54 ",b"\n55 ")):
            with self.assertRaises(Invalid):
                d.columns(mm,75,22)
        with self.assertRaises(Invalid):
            d.columns(m,75,23)
        with self.assertRaises(Invalid):
            d.read("c22",dict(self.db["c22"],frontier=None))

    def test_shift_uses_whole_calendar(self):
        for k in ("c08x8","ridgeEmpty","shadow","stale","shaft1","purse"):
            a,_,args = d.prepare(k)
            v = self.rows[k]
            with self.assertRaises(Invalid):
                d.budgets(v[0],v[2],a,int(args[1])+1)

    def test_narrow_diagnostic_only(self):
        a = next(x for x in self.tiles if x[1] == 105 and x[12] > 0)
        b = next(x for x in self.tiles if x[1] == 108 and x[12] > 0)
        h = next(x for x in self.tiles if x[3] == 3)
        w = next(x for x in self.tiles if x[16] > 0)
        self.assertEqual((a[12],a[15]), (1020,0))
        self.assertEqual(d.diagnostic(a,a[0]),"right")
        for record, fields in (
            (a, {0:a[0]-1,1:104,2:22,3:2,12:1021,15:1,16:1,22:1,23:1,27:13,28:1,33:1}),
            (b, {12:1501,15:1501}), (h, {1:103,12:1,19:1,23:19,33:1}),
            (w, {1:96,16:3901,22:1,23:1}),
        ):
            for slot, bad in fields.items():
                q = list(record)
                q[slot] = bad
                with self.subTest(slot=slot, bad=bad), self.assertRaises(Invalid):
                    d.diagnostic(q,record[0])

    def test_right_roots(self):
        rows = set(d.end_rows("right"))
        self.assertEqual(len(rows),13)
        self.assertEqual(rows,{(0,x,0,13,0,170,n,0) for x in range(3905,3908)
                               for n in range(1,4)} |
                              {(0,3908,0,13,0,250,n,0) for n in range(1,5)})
        # x=3908 is NOT permission to discard the east bank.
        self.assertTrue(any(q[1] == 108 and q[15] > 0 for q in self.tiles))

    def test_neutral_and_west(self):
        rows = d.end_rows("plain")
        self.assertEqual(len(set(rows)),33)
        self.assertEqual({(x,n,v) for _,x,_,_,_,v,n,_ in rows},
                         {(x,0,0) for x in range(3892,3909)} |
                         {(x,j,-650) for x in range(3892,3896) for j in range(1,5)})

    def test_hot_is_wide(self):
        code,data,cmd = d.prepare("climb")
        self.assertFalse(data)
        self.assertEqual(cmd,["47","7","-2","0","1"])
        self.assertIn(b"for(int x=3904;x<=3908;x++){\n            State z=seed({x,18,",code)
        self.assertIn(b"z.be=z.bw=12;z.hop=3;",code)
        self.assertEqual({q[1] for q in self.tiles if q[3]==3},set(range(104,109)))

    def test_final_rejections(self):
        self.assertEqual([d.verify_table(k,self.db[k]) for k in d.END],
                         [[42,47,0],[42,47,0],[41,43,45,47,0],[42,47,0],[41,47,0],
                          [42,47,0],[41,47,0],[41,45,47,0],[41,43,45,47,0]])
        for k in d.END:
            data,_ = d.read(k,self.db[k])
            with self.assertRaises(Invalid):
                d.crest.closure(data.rsplit(b"\n",2)[0],47,7)

    def test_end_does_not_pay_twice(self):
        a,b,w = c.dates(self.prices)
        self.assertEqual((len(a),len(b),w),(14,7,(94,86)))
        self.assertEqual(min(x+y for x,y in a),94)
        self.assertEqual([x+y for x,y in b], [86,86,86,86,87,89,87])
        for k in self.prices:
            with self.assertRaises(Invalid):
                c.dates(dict(self.prices, **{k:self.prices[k]-1}))

    def test_motor(self):
        self.assertEqual(c.overlap(), (69,79,87,26,2898))

    def test_bookkeeping(self):
        p = {"limits":[120,135,143],"prices":(305,331,337)}
        h = {"amount":308,"windows":(93,85)}
        e = {"due":47,"recovery":(59,65,74)}
        self.assertEqual(c.bound(p,h,e,(94,86)),356)
        self.assertEqual(c.bound(p,h,e,(95,87)),356)  # still capped by 108
        for windows in [(93,86),(94,85),(90,90)]:
            with self.assertRaises(Invalid):
                c.bound(p,h,e,windows)
        with self.assertRaises(Invalid):
            c.bound(p,h,dict(e,recovery=(47,65,74)),(94,86))
        self.assertEqual(c.tails(356),([961,1136,1082,1136,1239,1259,1122],
                                      [1009,1186,1132,1062,1165,1185,1048]))
        for rows in zip(c.tails(355),c.tails(356)):
            self.assertEqual([b-a for a,b in zip(*rows)], [1,0,0,1,0,0,0])
        x = dict(first9=1735,gate9=212,gate10=212,room11=181,lower=2695,west=2743,upper=2887)
        price = c.bill(x,356)
        self.assertEqual([price[k] for k in ("lower","ms","west","westMs","gap")],
                         [2696,45832,2744,46648,191])

    def test_control_must_not_be_sold(self):
        feed, log = d.control()
        self.assertNotEqual(feed, d.prepare("lease")[1])
        self.assertEqual(feed.replace(b" 25 ",b" 21 "), d.prepare("lease")[1])
        self.assertEqual(int(feed.splitlines()[0]),16)
        self.assertEqual([int(r.split()[2]) for r in log.splitlines()], [41,46,46,47,47,47])
        self.assertIn(b"keep 9025 ",log.splitlines()[-1])
        with self.assertRaises(Invalid):
            d.crest.closure(log,47,7)

    def test_reopen_old_bank(self):
        for q in self.tiles:
            alt = list(q)
            alt[12:20] = [30000]*8
            self.assertEqual(d.classify(q,q[0]),d.classify(alt,q[0]))
        q = list(next(x for x in self.tiles if x[1] == 105 and x[12] > 0))
        q[15],q[28],q[33] = 2500,1,18
        with self.assertRaises(Invalid):
            d.diagnostic(q,q[0])
        self.assertEqual(d.classify(q,q[0]),"ridge")
        q[23] = 18
        with self.assertRaises(Invalid):
            d.classify(q,q[0])

    def test_interface_coverage(self):
        rows = d.end_rows
        self.assertEqual(c.socket(),(2464,27))
        sides = rows("plain")+rows("lease")+rows("westMark")+rows("eastMark")
        self.assertEqual(len(set(sides)),98)
        for _,x,_,bits,_,v,_,_ in sides:
            self.assertEqual(bool((bits-10)&4), v<=0)
            self.assertTrue(v<=0 or 3905<=x<=3908)
            self.assertEqual((bits-10)%4,3)
        labels = d.crest.intake(range(3892,3909),{
            "pure15":rows("plain")+[(t,x,a,b+4,u,v,l,s) for t,x,a,b,u,v,l,s in rows("lease")],
            "pure23":rows("westMark")+[(t,x,a,b+4,u,v,l,s) for t,x,a,b,u,v,l,s in rows("eastMark")],
            "gap6":rows("far")})
        self.assertEqual(labels,{"pure15":49,"pure23":49,"gap6":24})

    def test_attack_at_wrong_door(self):
        q = list(next(x for x in self.tiles if x[3] == 3))
        q[1] = 100
        self.assertEqual(d.classify(q,q[0]),"climb")
        q[1] = 99
        with self.assertRaises(Invalid):
            d.classify(q,q[0])
        fields,_,_ = d.prepare("upper")
        self.assertIn(b"for(int x=3900;x<=3908;x++){\n            State z=seed({x,18,",fields)
