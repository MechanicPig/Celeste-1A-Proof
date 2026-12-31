import struct
import unittest

from tools.doors import check, graphs, stage_history, reach, category
from tools.prices import graph_value, prefix, read_ledger, recorded_summary, summarize
from tools.proofs import check_files
from tools.sweep import check_sweeps
from tools.towpath import (Invalid, PACKET, exclusion, lens_shape, parse_layers,
                           program, sorted_digest, trace)
from tools.validation import check_chain, price


class Arithmetic(unittest.TestCase):
    def setUp(self):
        self.z = read_ledger()

    def test_join_not_independent(self):
        p = self.z["joint"]
        self.assertEqual(prefix(p), 946)
        self.assertEqual(627 + min(x for x,_ in p) + min(y for _,y in p), 942)
        with self.assertRaises(Invalid):
            prefix([[153,162], *p[1:]])

    def test_costs(self):
        c = summarize(self.z)
        self.assertEqual((c["lower"], c["west"], c["gap"]), (2671,2710,216))
        self.assertFalse(c["optimal"])
        self.assertEqual(recorded_summary()["native_ticks_100ns"], 490790000)

    def test_bad_row_gap_not_just_total(self):
        self.z["official"][0][4] += 1
        self.z["official"][1][4] -= 1
        with self.assertRaisesRegex(Invalid, "row gaps"):
            summarize(self.z)

    def test_zero_price_shortcut(self):
        p = self.z["monitor"]["proof"]
        p["edges"][0] = [0,56,0]
        with self.assertRaisesRegex(Invalid, "potential"):
            graph_value(p)

    def test_fabricated_west(self):
        self.z["arms"][1][0] += 1
        with self.assertRaisesRegex(Invalid, "conservative"):
            summarize(self.z)

    def test_weaker_detour(self):
        self.z["payments"]["walks"][1] = 203
        with self.assertRaisesRegex(Invalid,"gate split"):
            summarize(self.z)


def ticket(x=36, g=2054, left=-3956, q=4, t=75, age=1):
    code = x + ((2224-g)<<9) + (q<<17)
    return PACKET.pack(t,code,4635,left,10213,-10152,*([0]*12),age,*([0]*15))


class Doors(unittest.TestCase):
    def test_cut_closure(self):
        self.assertEqual(check()["terminal_labels"], 54)
        a = graphs()
        for key, possible in (("projection",True), ("chambers",False)):
            self.assertEqual("end"in reach(a[key], skip={("9b","10a")}), possible)

    def test_unproved_shunt(self):
        a = graphs()["chambers"]
        a["11z"].append("11:E")
        self.assertIn("end", reach(a, skip={("9b","10a")}))
        with self.assertRaisesRegex(Invalid, "east chamber"):
            stage_history(a)

    def test_fly_vs_visit(self):
        self.assertEqual(category((1,0,0)), 3)
        self.assertEqual(category((2,0,0)), 6)


class Integration(unittest.TestCase):
    def test_early_clock(self):
        self.assertEqual(price(32,44), ("ss31",75))
        self.assertEqual(price(33,44), ("ss33",77))
        self.assertEqual(price(33,45), ("focusC",76))
        self.assertEqual(price(34,47), ("btC",78))
        self.assertEqual(price(81,5), ("ftG",69))
        with self.assertRaises(Invalid):
            price(25,62)

    def test_back_query_needs_all_fields(self):
        self.assertTrue(exclusion("d","ss31",ticket()))
        for change in [{"left":-3955},{"q":0},{"g":2056},{"x":37},{"age":2}]:
            self.assertFalse(exclusion("d","ss31",ticket(**change)))
        self.assertFalse(exclusion("d","ss33",ticket()))
        for x in (36,41):
            self.assertTrue(exclusion("j","focusC",ticket(x=x,t=76,age=2,g=2049,left=-3596)))
        for change in [{"x":42},{"age":3},{"g":2048},{"left":-3595}]:
            self.assertFalse(exclusion("j","focusC",ticket(t=76,**change)))

    def test_multiplicity(self):
        u, v = ticket(), ticket(x=37)
        self.assertEqual(sorted_digest(u+v+u), sorted_digest(u+u+v))
        self.assertNotEqual(sorted_digest(u+v+u), sorted_digest(v+u+v))

    def test_cut_format(self):
        words = struct.pack("<III", 1, 100, 0)
        self.assertEqual(lens_shape(words,2), [1,0])
        for m in (words[:-1], words+b"\0", struct.pack("<III",1,1<<24,0)):
            with self.assertRaises(Invalid):
                lens_shape(m,2)

    def test_no_stolen_support(self):
        check_chain(["c0","c1","c2","c3"])
        with self.assertRaises(Invalid):
            check_chain(["c0","c2","c3"])
        with self.assertRaises(Invalid):
            check_chain(["j0","j1","j2"])

    def test_paired_control(self):
        self.assertEqual(program("d3"),program("unasked"))
        self.assertEqual(program("j3"),program("unaskedQ"))
        self.assertNotEqual(program("c3"),program("ceiling"))
        _, _, d = parse_layers(trace("unaskedQ"),52)
        self.assertEqual(d[-1],182)
        with self.assertRaises(Invalid):
            parse_layers(trace("unaskedQ"),53)

    def test_obstacles(self):
        self.assertEqual(check_sweeps(), 151039)

    def test_kernel_sources(self):
        self.assertEqual({k:len(v) for k,v in check_files().items()}, {"Towpath":21,"Chapter":13,"West":9,"Shadow":33,"Pier":13,"Rise":8,"Skew":11,"Sill":13,"Arch":13,"Relay":17,"Fret":17,"Weir":11,"Plumb":14,"Span":17,"Ford":12,"Vault":17,"Chime":18,"Shoal":24,"Dory":12,"Keel":15,"Jib":13,"Cleat":15,"Diadem":18,"Lancet":16,"Ogee":19,"Reed":19,"Cantor":16,"Plinth":6,"Crossbar":10,"Sundial":14})


if __name__ == "__main__":
    unittest.main()
