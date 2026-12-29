import copy
from unittest import TestCase

from tools.atlas import weir as w, fret, relay, arch, sill
from tools.atlas.store import raw
from tools.towpath import Invalid


class Weir(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.net = w.network.networks()
        cls.plate = cls.net["casement6"]["logic"]["6a"]
        cls.grid = raw(cls.net["ridge6c"]["jobs"]["b"]["inputs"]["cells"])

    def test_suffix_must_start_at_later_cut(self):
        before = fret.bill()
        after = w.bill(before)
        self.assertEqual((before["firstK"],after["firstK"],after["oldK"]), (955,956,955))
        self.assertEqual((after["first9"],after["lower"],after["west"],after["ms"]),
                         (1731,2684,2739,45628))
        self.assertEqual(after["gap"],203)
        with self.assertRaisesRegex(Invalid,"old split"):
            w.bill(after)
        with self.assertRaises(Invalid):
            w.bill({**before,"west":2739})
        relaxed = fret.bill(relay.bill(arch.bill(sill.bill(use_east=False))))
        self.assertEqual(w.bill(relaxed)["lower"],2683)

    def test_class_clock(self):
        self.assertEqual(w.price(dict(A=122,W=126)),[320,320,323])
        with self.assertRaises(Invalid):
            w.price(dict(A=126,W=122))
        for missing in ([319,320,323],[320,319,323],[320,320]):
            with self.assertRaises(Invalid):
                w.bill(amounts=missing)

    def test_pure_down_is_not_a_consumable_step(self):
        self.assertEqual(w.fall(),[1,1,1,3,2,2])
        for key in w.DATES:
            body, args = w.build(self.net,key)
            ctrl, control = w.build(self.net,key,True)
            self.assertEqual(args,control)
            self.assertIn(b"if(cross)",ctrl)
            self.assertNotIn(b"if(cross)",body)
            self.assertIn(b"former+ordinary+diagonal+plunge==exits",body)
            self.assertEqual(w.sha(ctrl),w.index()[key]["control"])

    def test_snag_at_head_height(self):
        self.assertEqual(w.tube(self.grid,self.plate),2419)
        lines = self.grid.splitlines()
        row = 2+(103+8+24)//8
        s = bytearray(lines[row])
        i = (390-320+24)//8
        self.assertEqual(s[i],ord('0'))
        s[i] = ord('1')
        lines[row] = bytes(s)
        with self.assertRaisesRegex(Invalid,"blocked"):
            w.tube(b"\n".join(lines),self.plate)

    def test_short_spike_or_wrong_board(self):
        with self.assertRaisesRegex(Invalid,"spike"):
            w.tube(self.grid.replace(b"64 165 32",b"64 165 31"),self.plate)
        bad = copy.deepcopy(self.plate)
        bad["boards"][1][2] -= 1
        with self.assertRaisesRegex(Invalid,"platform"):
            w.tube(self.grid,bad)

    def test_fees_require_original_authority(self):
        tab = w.quotes.rule("rateA")["quotes"]["rateA"]
        for adj in (dict(n=122),dict(k="rateW"),dict(t=42),{}):
            with self.assertRaisesRegex(Invalid,"rate window"):
                w.canopy("A",{**tab,**adj},b"",b"",b"")

    def test_every_count_and_shift_margin(self):
        for key,z in w.index().items():
            report = (w.FOLDER/(key+".out")).read_bytes()
            line = report.splitlines()[-3]
            self.assertEqual(line.split()[0],b"Weir")
            for i in range(1,8):
                fields = line.split()
                fields[i] = str(int(fields[i])+1).encode()
                with self.subTest(k=key,i=i), self.assertRaisesRegex(Invalid,"bands"):
                    w.receipt(key,z["meta"],report.replace(line,b" ".join(fields)))
            with self.assertRaisesRegex(Invalid,"totals"):
                w.receipt(key,z["meta"],report.replace(b"red 30",b"red 31") if key=="A"
                          else report.replace(b"red 18",b"red 19"))

    def test_approved_total(self):
        z = w.check()
        self.assertEqual(z["tested"],dict(A=711847256,W=420582875))
        self.assertEqual(z["seams"],[320,320,323])
