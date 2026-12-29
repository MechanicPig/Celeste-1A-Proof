from copy import deepcopy
from unittest import TestCase

from tools.atlas import plumb as p
from tools.atlas.store import manifests
from tools.doors import graphs
from tools.towpath import Invalid


class Plumb(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = manifests()["archway10"]["tasks"]
        cls.ref = p.index()
        cls.board = p.crystal10.spool10.terrain()[0]

    def test_receipts(self):
        z = p.check()
        self.assertEqual((z["rise"],z["reset"],z["former"]),(49,219,119))
        self.assertEqual(z["arms"],[258,219,250])
        self.assertEqual(sum(a["transfers"] for a in z["stats"]),1735219156)
        self.assertEqual(sum(a["slots"] for a in z["stats"]),16704719)

    def test_six_heads_and_change_of_grid(self):
        self.assertEqual(set(p.cut(self.board)),p.FLOORS)
        for x,y,c in [(74,150,"0"),(50,142,"1"),(221,171,"1")]:
            tiles = list(self.board)
            i,j = (x+24)//8,(y+24)//8
            self.assertNotEqual(tiles[j][i],c)
            tiles[j] = tiles[j][:i]+c+tiles[j][i+1:]
            with self.subTest(x=x,y=y),self.assertRaises(Invalid):
                p.cut(tiles)

    def test_charged_and_spent_are_not_spliced(self):
        s = p.shaft(self.files,"mouth")
        self.assertIn("Sky c=a;c.charged=0;",s)
        self.assertIn("c.charged=1;c.high=11;c.attack=0",s)
        self.assertIn("if(y>=155)for",s)
        self.assertNotIn("if(y>=155)for",p.shaft(self.files,"wide"))
        self.assertEqual(p.stock(),27)

    def test_all_windows_are_bound_to_the_same_debt(self):
        s = p.kernel(self.files,"velvetb")
        self.assertEqual(s,p.lift(s,46))
        u = p.lift(s,49)
        for k in ("&&n<=49)","n<49)","wet[g-2192]+48","one[q1][g-2192]+63","int k=n-48;"):
            self.assertIn(k,u)
        with self.assertRaises(Invalid):
            p.lift(s,50)

    def test_earlier_cutoff_only(self):
        rows = p.SERIES["shaft"]
        for alt in (rows[:-1], [rows[1],rows[0],rows[2]], [rows[0],rows[0],rows[2]]):
            with self.subTest(alt=alt),self.assertRaises(Invalid):
                p.inspect_group(self.files,"shaft",alt,self.ref["shaft"],p.FOLDER)

    def test_no_unmarked_dead_end(self):
        a = (p.FOLDER/"shaft-mouth-offer.out").read_bytes()
        b = (p.FOLDER/"shaft-mouth-check.out").read_bytes()
        f = p.measure(a,"offer",49,3100)
        p.pair(f,p.measure(b,"check",49,3100))
        with self.assertRaises(Invalid):
            p.measure(b,"close",49,3100)
        with self.assertRaises(Invalid):
            p.pair(f,p.measure(b.replace(b"support 27242",b"support 27241"),"check",49,3100))
        with self.assertRaises(Invalid):
            p.measure(a.replace(b"First 48",b"First 50"),"offer",49,3100)

    def test_filtered_debit_and_refusal(self):
        rows = p.SERIES["shaft"]
        for tag in ("code","mask","first"):
            ref = deepcopy(self.ref["shaft"])
            if tag=="code":
                ref["wide"]["check"][0]="f"*64
            else:
                ref["wide"][tag]=0 if tag=="first" else "missing"
            with self.subTest(tag=tag),self.assertRaises(Invalid):
                p.inspect_group(self.files,"shaft",rows,ref,p.FOLDER)

    def test_graph_closure_and_probe_bounds(self):
        adj = graphs()["chambers"]
        rect = p.crystal10.doc("data/port-slices.json")["boxes"]
        self.assertEqual(p.detours(adj,rect),[258,219,250])
        for x,y in [("1","9b"),("10a","9"),("10a","10a")]:
            trial = deepcopy(adj)
            trial[x].append(y)
            with self.subTest(x=x,y=y),self.assertRaises(Invalid):
                p.detours(trial,rect)
        rect = deepcopy(rect)
        rect["9c"][0] = 3836
        with self.assertRaises(Invalid):
            p.detours(adj,rect)
