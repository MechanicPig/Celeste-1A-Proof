from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tools.atlas import chime as w, twelfth as a, ford
from tools.atlas.store import manifests,sha
from tools.towpath import Invalid


class Chime(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.book=w.index()
        cls.tasks=manifests()["derrick7"]["tasks"]
        cls.evidence=w.check()

    def test_charges(self):
        e=self.evidence
        self.assertEqual((e["steps"],e["pairs"],len(w.choose([]))),(18,15,33))
        self.assertEqual([e["transfers"],e["terms"],e["slots"],e["peak"]],
                         [15414748555,258681,11117579,4781792])
        self.assertEqual(e["short"]["sizes"],{"as":115,"wr":74})
        self.assertEqual((e["prices"],e["floor"],e["middle"]),([92,92,93],92,777))

    def test_placement_after_first_walls(self):
        self.assertEqual(a.profiles(),1666)
        self.assertEqual([a.right(y)for y in [209,208,201,200]],[100,116,116,172])
        self.assertLess(a.error(),Fraction(1,360))
        # Remainders are not rounded twice when a board is absent.
        start=(99,225,99*360,210,0,210,10,True,True,11,0,0,0)
        poss={s[1] for s in a.advance(start,{(99,223),(99,224)})}
        self.assertEqual(poss,{223,224})

    def test_ties_facing_either_way(self):
        self.assertEqual(a.choices(180,360),(0,1))
        self.assertEqual(a.choices(-180,360),(-1,0))
        self.assertEqual(a.choices(179,360),(0,))
        self.assertEqual(a.choices(-181,360),(-1,))

    def test_wall_uses_old_foot_and_sign(self):
        self.assertEqual(list(a.restore(960,2,175,100,209)),[(175,960,1)])
        self.assertEqual(list(a.restore(960,2,175,100,208)),[(960,0,0)])
        self.assertEqual(list(a.restore(960,2,-175,100,208)),[(-175,0,0)])
        self.assertEqual(list(a.restore(960,2,0,100,208)),[(0,0,0),(960,0,0)])
        self.assertEqual(list(a.restore(-960,1,-20,84,210)),[(-20,0,0)])

    def test_forced_end(self):
        self.assertEqual(list(a.vertical(210,0,True,True,6)),[(180,0,False,True,6)])
        self.assertEqual(list(a.vertical(210,1,True,True,6)),[(210,0,True,True,6)])

    def test_one_column_matters(self):
        pos=a.window(a.table()["as"],91,{1})
        self.assertEqual(a.exact(pos)[-2:],[58,0])
        pos[-1].add((113,201))
        self.assertEqual(a.exact(pos)[-2:],[58,52])

    def test_debt_may_return_one_day_late(self):
        pos=a.window(a.table()["wr"],91,{1,147})
        n,r=a.pin(pos)
        self.assertEqual(n,[201336,197004,192672,188340])
        self.assertEqual(r,[165668,211336,207004,202672])
        self.assertGreater(sum(r),13*60000)
        # If the sixth collision cannot force a small remainder, the
        # simple four-step comparison is insufficient.
        pos[3].add((97,219))
        with self.assertRaises(Invalid):
            a.pin(pos)

    def test_bank_and_charge_are_not_position(self):
        z=a.table()["as"]
        z[0][0]^=341*248
        with self.assertRaises(Invalid):
            a.window(z,91,{1})

    def test_no_late_substitution(self):
        z=a.table()["as"]
        z[-1]=[(x&0xffffff)|(92<<24) for x in z[-1]]
        with self.assertRaises(Invalid):
            a.window(z,91,{1})
        z=a.table()["wr"]
        z[3].append(z[3][0])
        with self.assertRaises(Invalid):
            a.window(z,91,{1,147})

    def test_bid_seal(self):
        data=json.loads(a.WINDOW.with_name("quotes.json").read_bytes())
        for arm,bid in data.items():
            whole=a.rebuild(bid)
            self.assertEqual(sha(whole),self.book["jobs"][arm]["bid"])
            a.compare(arm,whole)
            with self.assertRaises(Invalid):
                a.compare(arm,whole[:80])
            with self.assertRaises(Invalid):
                a.rebuild(bid[:-1])
            with self.assertRaises(Invalid):
                a.rebuild([bid[0][::-1]]+bid[1:])
        j=deepcopy(self.book["jobs"])
        j["as"]["bid"]=j["wr"]["bid"]
        with self.assertRaises(Invalid):
            a.sealed(j)

    def test_capture_calendar(self):
        ledges=w.movement(self.tasks)
        self.assertEqual([ledges[x] for x in ["ta","tw","cold","a0","w0","ar","wk"]],
                         [53,53,53,53,53,59,60])
        g=w.prepare(self.tasks,"wk")["check"]
        self.assertEqual(g.count(b'early activation'),2)
        self.assertIn(b"lower||now>67?costs[now]:0",g)
        with self.assertRaises(Invalid):
            w.stages(self.tasks,"primeA",93)
        with self.assertRaises(Invalid):
            w.lock("",59)

    def test_calendar_does_not_inherit_from_another_branch(self):
        r=w.plan()
        r["ap"][3]="w3"
        with self.assertRaises(Invalid):
            w.itinerary(r)
        r=w.plan()
        r["ak"]=["pivotA",92,17,"ar",3]
        with self.assertRaises(Invalid):
            w.itinerary(r)
        with self.assertRaises(Invalid):
            w.choose(["wr:close"])
        with self.assertRaises(Invalid):
            w.choose(["a0:check"]*2)

    def test_recompute_needs_parent(self):
        with TemporaryDirectory() as d:
            with self.assertRaisesRegex(Invalid,"producer first"):
                w.run_one(self.tasks,"wr","offer",self.book,Path(d))

    def test_time_base_bound(self):
        ledger=deepcopy(self.book)
        ledger["jobs"]["tw"]["apps"]["close"]["args"][1]="43"
        with self.assertRaises(Invalid):
            w.inspect(self.tasks,ledger,w.FOLDER)
        with patch.dict(w.SINGLE,{"tw":("touchW",43,68,None,0)}):
            with self.assertRaises(Invalid):
                w.itinerary(w.plan())

    def test_other_words_are_still_priced(self):
        z=ford.pack()
        self.assertEqual([w.join(k,z)for k in range(90,95)],[775,776,777,778,779])
        z["higher"].append([3,56,1])
        with self.assertRaises(Invalid):
            w.join(92,z)

    def test_only_replace_once(self):
        def ledger(n):
            return dict(upper=2887,gate10=212,room11=181,first9=n,west=n+1008,lower=n+957)
        q=w.settlement(ledger(1731),777)
        self.assertEqual([q[x]for x in ("first9","west","ms","gap")],[1733,2741,45730,197])
        self.assertEqual(w.settlement(ledger(1730),777)["lower"],2689)
        with self.assertRaises(Invalid):
            w.settlement(q,777)
