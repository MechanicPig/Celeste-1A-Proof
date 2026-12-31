import unittest

from tools.towpath import Invalid
from tools.atlas import diadem, lancet as l, lancet_clock as clock


class Lancet(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = l.index()
        cls.dates,cls.stats,cls.end = l.verify_cases(cls.db)

    def test_cases(self):
        self.assertEqual((len(self.db),len(self.stats),len(self.end)),(55,43,11))
        self.assertEqual(set(l.tasks()),set(diadem.tasks())|{"ridgeFresh"})
        self.assertEqual(sum(row[1] for row in self.stats),21497774601)
        self.assertEqual(max(row[2] for row in self.stats),8891748)
        self.assertEqual(sum(row[3] for row in self.stats),74561)
        self.assertEqual(sum(row[4] for row in self.stats),1409)
        self.assertEqual((min(row[5] for row in self.stats),min(row[6] for row in self.stats)),
                         (3897,3906))

    def test_gate(self):
        for key in l.tasks():
            code,data,args = l.describe(key)
            self.assertEqual(args[2:],["67","0","-","-"])
            self.assertIn(b"if(day==stopAt||y<=18)return;",code)
            self.assertIn(b"int h=(q==U||q==T||a.attack);",code)
            self.assertIn(b"if(!permitted(x,y,q,a))return;",code)
            self.assertLess(code.index(b"receipt(x,y,q,a);"),code.index(b"if(!permitted(x,y,q,a))return;"))
            self.assertIn(b"exit(5);",code)
            self.assertTrue(data)
            if key=="ridgeFresh":
                self.assertIn(b"cost[day-1]",code)
                self.assertEqual(args[1],"36")

    def test_band(self):
        self.assertTrue(l.clean_band([(76,75,3898,1),(76,76,3897,1),(76,75,3892,0)]))
        for t,x in ((75,3897),(76,3895),(76,3896)):
            self.assertFalse(l.clean_band([(76,t,x,1)]))

    def test_view(self):
        self.assertEqual(list(l.arrivals(b"",76,0)),[])
        a = b"75 3897 1 0\n76 3897 0 1\n"
        self.assertEqual(list(l.arrivals(a,76,2)),[(75,3897,1,0),(76,3897,0,1)])
        for z in (a+a,a[12:],a.replace(b"75 ",b"76 "),a.replace(b"76 ",b"77 "),
                  a.replace(b"3897",b"3909"),a.replace(b"0 1",b"0 0"),
                  a.replace(b"0 1",b"-1 2")):
            with self.assertRaises(Invalid):
                list(l.arrivals(z,76,2))

    def test_counterexample(self):
        bad = l.read("comparison",self.db["comparison"])
        good = l.read("c22",self.db["c22"])
        self.assertEqual(l.inspect("c22",*bad)[-2:], (3892,3904))
        self.assertEqual(l.inspect("c22",*good)[-2:], (3905,3909))
        self.assertIn(b"76 3895 120 2\n",bad[1])
        self.assertIn(b"76 3895 265 0\n",good[1])
        self.assertEqual(l.prepare("comparison")[1:],l.prepare("c22")[1:])
        with self.assertRaises(Invalid):
            l.read("c22",self.db["comparison"])

    def test_representatives(self):
        self.assertEqual(l.suite(),{"pure15":49,"pure23":49,"gap6":24})
        self.assertEqual(sum(len(l.near(k)) for k in l.NEAR),98)
        for kind in ("flat","mark"):
            self.assertEqual([len(l.near(kind+j)) for j in ("Z","L","R")],[17,16,16])
            for g in l.GROUPS:
                for _,_,_,v,_,_,_,_ in l.near(kind+g):
                    self.assertEqual((v-10)&7,3)
        self.assertEqual(l.finish("shortU")[1],b"1\n0 3897 18 0 0 0 0 0\n")
        self.assertEqual([int(a.split()[1]) for a in l.finish("leftU")[1].splitlines()[1:]],
                         [3892,3893,3894])
        self.assertEqual(l.finish("rightU")[1:],(b"",["48","8","-2","0","1"]))

    def test_zero(self):
        for key in l.END:
            prices = self.end[key]
            bound = 47 if key in ("leftU","shortU") else 48
            self.assertEqual(int(self.db[key]["args"][0]),bound)
            self.assertEqual(prices[-1],0)
            self.assertTrue(all(0<t<=bound for t in prices[:-1]))
            ledger,_ = l.read(key,self.db[key])
            with self.assertRaises(Invalid):
                l.check_end(key,ledger.rsplit(b"\n",2)[0])

    def test_lip_and_interference(self):
        self.assertEqual(clock.socket(),(405,5880,60,27))
        self.assertEqual(clock.motor(),(79,88,29,2906))

    def test_duration(self):
        self.assertEqual(clock.fees(self.dates,47),(95,87))
        self.assertEqual(clock.fees(self.dates,48),(94,86))
        for k in self.dates:
            with self.assertRaises(Invalid):
                clock.fees(dict(self.dates,**{k:self.dates[k]-1}),47)
        with self.assertRaises(Invalid):
            clock.fees(self.dates,49)
        self.assertEqual(clock.aggregate({"limits":[120,135,143],"prices":(305,331,337)},
                                        {"amount":308},{"amount":356},self.dates),357)

    def test_branches(self):
        money = dict(first9=1735,lastThree=356,lower=2696,west=2744,upper=2887)
        new = clock.bill(money,357)
        self.assertEqual([new[k] for k in ("lower","ms","west","westMs","gap")],
                         [2697,45849,2745,46665,190])
        self.assertEqual(clock.previous.tails(357),([962,1136,1082,1137,1239,1259,1122],
                                                   [1010,1186,1132,1063,1165,1185,1048]))
