"""Regression tests for the two independent pressure arguments."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from tools.atlas import horizon as h, pressure as p, requests as r, shadow as s
from tools.atlas.chain import certificate
from tools.towpath import Invalid


class Calendar(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tables = r.tables()

    def test_late_requests(self):
        # A draft started each possible effect exactly one day after a request.
        a = certificate("surge")["rates"]["5"]["activations"]
        self.assertEqual(r.offered_days(a)-r.offered_days(a, late_limit=1),
                         {129,130,131,132,147,148,149,150})

    def test_archive_tick_convention(self):
        f = certificate("surge")["DP"]["first"]
        extra = sum(len(r.offsets(k in "AB")) * len(rows) for k,rows in f.items())
        self.assertEqual(extra,1242)
        self.assertEqual(sum(len(r.offsets(k in "AB"))*(d[-1]-c+1)
                             for k,rows in f.items() for c,d in enumerate(rows)),1724379)
        self.assertEqual(r.surge(self.tables),1059)

    def test_single_clock(self):
        for k,plan in r.BANDS.items():
            for c in (0,1,5,6,11):
                m = r.greedy(plan,False,c)
                self.assertEqual(r.sweep(plan,False,c),m)
                self.assertEqual(m[0],c-12)

    def test_two_motors(self):
        for flag in (True,False):
            for c in range(1 if flag else 12):
                self.assertEqual(r.two_dates(flag,c),r.two_inverse(flag,c))

    def test_tail_change(self):
        v = self.tables["C",True][0][16]
        self.assertEqual(v[7:9],[250,209])
        self.assertEqual(r.demand(r.days("B",True,0),69,8,7),118)
        self.assertEqual(r.demand(r.days("B",True,0),69,8,8),88)

    def test_empty_visit(self):
        self.assertEqual(self.tables["C",False][11][0], list(range(11,-1,-1)))
        self.assertEqual(r.room_capacity(r.days("C",False,9),69,3,5),-1)
        self.assertEqual(r.room_capacity(r.days("C",False,9),69,3,6),0)

    def test_profile_damage(self):
        m = deepcopy(self.tables["C",False])
        m[0][16][1] += 1
        with self.assertRaisesRegex(Invalid,"cost class changed"):
            r.compress(m,r.N)

    def test_all_carries_against_literal_product(self):
        # Uneven initial costs also test the zero-request term.
        for tag in "XYJABCS":
            mat = self.tables[tag,False]
            prev = [[(j*427+c*311)%631 for c in r.D] for j in range(19)]
            expected = [[min(prev[k-i][c]+mat[c][i][b]
                             for c in r.D for i in range(k+1)) for b in r.D] for k in range(19)]
            self.assertEqual(expected,r.forward(prev,mat))

    def test_charged_all_paths(self):
        self.assertEqual(p.archived(self.tables),dict(opening=46,early=1059,visits=14,
                                                       age=1079,gaps=[15,10],post=33042196))

    def test_ghost(self):
        west, *_ = h.itineraries()
        costs, t = r.ghost(west,self.tables)
        self.assertEqual((costs,t),([60,194,48,192,48,192,48,37],1311))
        self.assertNotIn(["5a",37],west["6"])
        self.assertIn(["5a",37],h.graphs()[1]["6"])

    def test_free_calendar_fails_old_argument(self):
        _, selected, *_ = h.itineraries()
        for tag, cost in (("S",991), ("C",979)):
            table = self.tables.copy()
            for first in (True,False):
                table[tag,first] = [[[max(0,c+12*j-s) for s in r.D] for j in range(r.N+1)]
                                    for c in range(1 if first else 12)]
            rows = r.beyond(selected,table)["rows"]
            broken = [min(v) for _,_,_,limit,v in rows if min(v)<=limit]
            self.assertIn(cost,broken)


class Range(TestCase):
    def test_six_window(self):
        a = h.reserve()
        self.assertEqual(a,(477,513,66,359))
        table = p.change_origin(738,157,a[-1],a[0])
        self.assertEqual([table["floor"],table["rawFloor"],table["cap"]],[178,180,1298])

    def test_wells(self):
        for n,new in ((9,True),(8,False)):
            a = p.shaft(n,new)
            self.assertEqual(a[-2:],[["H1"],[]])
            self.assertTrue(p.shaft(n,new,sealed=False)[-1])

    def test_window_boundaries(self):
        self.assertEqual(p.final_bill(1100,68)[-1],105996141)
        self.assertGreater(p.final_bill(925,69)[-1],0)
        self.assertLess(p.room(p.final_bill(1100,69)[3]),0)

    def test_insufficient_seed_protection(self):
        self.assertGreater(p.room(p.worst(14000,1008,72)),0)
        self.assertLess(p.room(p.worst(14000,1009,72)),0)
        self.assertLess(p.room(p.worst(14000,1008,60)),0)

    def test_doors(self):
        g,_ = h.graphs()
        full, long, small = h.enumerate_z(g)
        self.assertEqual(list(map(len,(full,long,small))),[22,74,14])
        self.assertIn("cut 6b 7zb 6b 6c 7",[word for word,*_ in full])
        self.assertNotIn("cut 6b 7zb 6b 6c 7",[word for word,*_ in small])

    def test_perturbed_graph(self):
        g,_ = h.graphs()
        g["7"]["9"] = 40
        with self.assertRaisesRegex(Invalid,"post reserve"):
            h.toward9(g)


class Dual(TestCase):
    def test_shorter(self):
        self.assertEqual(s.check(),dict(tail=491, first=1031,second=1262,
                                        Z=(1008,121931535777,1093)))

    def test_no_s0_or_tensor(self):
        failure = AssertionError("used old proof")
        with patch.object(r,"tensor",side_effect=failure), patch.object(r,"tandem",side_effect=failure), \
                patch.object(r,"before",side_effect=failure), patch.object(r,"greedy",side_effect=failure):
            self.assertEqual(s.check()["second"],1262)

    def test_phase(self):
        self.assertEqual(s.profiles(),{"a15":37,"b15":24,"a16":50,"b16":32,"c16":48})

    def test_more_licenses(self):
        hA = s.phase_profile(16, r.A)
        with self.assertRaisesRegex(Invalid,"request potential"):
            s.inspect_profile(hA,16,((0,184),),34)

    def test_no_stationary_certificate(self):
        with self.assertRaisesRegex(Invalid,"no phase potential"):
            s.phase_profile(16,((0,207),))

    def test_do_not_drop_wait(self):
        z = s.phase_profile(16,r.C)
        # Pick an ineligible day with a tight waiting inequality.
        d = next(i for i in range(44,88) if z[i])
        z[d] -= 1
        with self.assertRaisesRegex(Invalid,"wait potential"):
            s.inspect_profile(z,16,r.C,32)

    def test_launder_free_reentry(self):
        data = s.dual_input()
        h0 = s.potentials(data)
        self.assertEqual(len(data[4]),47)
        data[4].append((0,5,0))
        with self.assertRaisesRegex(Invalid,"room potential"):
            s.inspect_dual(data,h0)

    def test_too_large_finish(self):
        data = s.dual_input()
        x = s.potentials(data)
        x[data[0].index("6a")] += 1
        with self.assertRaisesRegex(Invalid,"finishing potential"):
            s.inspect_dual(data,x)

    def test_one_less_end_read(self):
        self.assertEqual(s.finish_without_x(),14)
        with self.assertRaisesRegex(Invalid,"itinerary classes"):
            s.stage_z(946,490,s.profiles())
