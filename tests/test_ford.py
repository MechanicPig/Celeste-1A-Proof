from copy import deepcopy
from unittest import TestCase

from tools.atlas import ford, monitor
from tools.atlas.network import networks
from tools.towpath import Invalid


class Ford(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r,cls.m = monitor.check_graph()
        cls.base = ford.original()
        cls.c = ford.pack()
        cls.groups = networks()

    def test_prices(self):
        self.assertEqual(ford.margins(self.r,self.m,self.c),list(range(775,780)))
        self.assertEqual(len(self.c["high"]),56)
        self.assertEqual(len(self.c["cut"]),41)
        self.assertEqual([i for i,x,y in self.c["cut"] if x<9],
                         [3,14,48,97,197,456])
        self.assertEqual([i for i,x,y in self.c["cut"] if y<4],[14,97])
        self.assertEqual(self.c["labels"][20],410)
        self.assertEqual(self.c["origin"][20],407)

    def test_two_terminal_labels(self):
        p=self.c["potential"]
        self.assertEqual((p[56],p[86]),(775,779))
        edges=self.c["higher"]
        self.assertEqual(ford.path(edges,[2,14,59,182]),775)
        self.assertEqual(ford.path(edges,[3,18,76,210,315,420]),779)
        self.assertEqual(ford.path(edges,[1,8,28,97,216,333]),779)

    def test_reserves_do_not_stack(self):
        # If 67 were interpreted as an independent surcharge, the edge would
        # exceed 68. If an extra arrival could pay 67, the proof would fail.
        self.assertEqual(self.c["edges"][28],[7,20,68])
        extra=[*self.m[1],(0,7,40,1,[])]
        with self.assertRaises(Invalid):
            ford.receipts(extra,self.c["edges"])

    def test_missing_one_on_the_side(self):
        for i in (3,48,197,456):
            altered=deepcopy(self.c["edges"])
            altered[i][2]-=1
            with self.subTest(i=i),self.assertRaises(Invalid):
                old=ford.charges(ford.terms(self.r,self.base),self.m)
                ford.sweep(self.c["origin"],self.c["high"],old,altered)

    def test_unpaid_loan(self):
        d=ford.paid(self.base)
        d[67]+=1
        with self.assertRaises(Invalid):
            ford.careful(self.r,self.m,d)

    def test_entrance_not_unique(self):
        arcs=[*self.m[1],(1,36,40,1,[])]
        with self.assertRaises(Invalid):
            ford.anchors(arcs,182,[2,14,59])

    def test_variable_cap(self):
        for j,k in ((5,0),(1,2),(-1,0),(True,0)):
            with self.subTest(j=j,k=k),self.assertRaises(Invalid):
                ford.paid(self.base,j,k)

    def test_north_and_wall(self):
        self.assertEqual(ford.holes(self.groups),[4032,11581,380])
        self.assertEqual(ford.north(self.groups),28)
        # This is a counterexample *word*, not an in-game replay.
        weakened=ford.enhanced(self.base)
        weakened[57]=27
        fees=ford.careful(self.r,self.m,weakened)
        path=[2,14,61,193,298,408]
        self.assertEqual(ford.path(fees,path),778)
        self.assertEqual(ford.path(self.c["higher"],path),779)

    def test_both_intermediate_actions_required(self):
        st,arcs,last=deepcopy(self.m)
        a,b,c,d,t=arcs[298]
        arcs[298]=(a,b,c,d+1,t)
        with self.assertRaises(Invalid):
            ford.careful(self.r,(st,arcs,last),ford.enhanced(self.base))

    def test_strict_screen(self):
        # A replay cannot silently replace the graph or the validated Lean table.
        text=(ford.ROOT/"lean"/"Ford.lean").read_text(encoding="utf8")
        self.assertEqual(ford.compare(self.c,text),470)
        with self.assertRaises(Invalid):
            ford.compare(self.c,text.replace("(0, 3, 396)","(0, 3, 397)",1))
        d=deepcopy(self.c)
        d["potential"][86]-=1
        with self.assertRaises(Invalid):
            ford.compare(d,text)
