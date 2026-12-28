"""Damage tests for the two coupled prices in the opening."""
import copy
import io
import struct
import unittest

from tools.towpath import Invalid
from tools.atlas import exchange as ex, receiver as r, packets, critical
from tools.atlas.chain import certificate
from tools.atlas.network import networks, order, records
from tools.atlas.store import raw


class Windows(unittest.TestCase):
    def test_clocks(self):
        self.assertEqual(r.precision(),certificate("lamina")["precision"])
        self.assertEqual(r.calendar()["rows"],4512)
        self.assertEqual(r.calendar(80,66)["rows"],6160)
        with self.assertRaisesRegex(Invalid,"return already"):
            r.calendar(103,66)

    def test_no_early_support(self):
        y=r.vertical(False)
        self.assertTrue(all(min(map(int,w))>160 for w in y[:5]))
        self.assertEqual(y[5]["160"][:2],[1,6300])
        self.assertLess(y[5]["160"][2],2)
        self.assertGreaterEqual(r.vertical(True)[-1]["168"][1],4497)

    def test_ambiguous_last_angle(self):
        # The two ends straddle several tiny binary32 values for cos, but
        # both endpoints map to exactly the same interpolation parameter.
        self.assertEqual(r.ease(1.),(1.5707963705062866,1.))
        g=certificate("gable4")
        z=r.motor(g["height"]["movement"])
        self.assertEqual(z["angles"],g["numeric"]["angles"])
        self.assertGreater(z["clearance"],1/1024)
        self.assertGreater(z["slack"],1/20)

    def test_cheaper_motor(self):
        z=copy.deepcopy(certificate("gable4")["height"]["movement"])
        z[2][2]-=2
        with self.assertRaisesRegex(Invalid,"lift charge"):
            r.motor(z)

    def test_damage_day_not_element(self):
        page=31*13*144
        raw0=struct.pack("<i",547000)*page
        row=struct.pack("<i",542999)*page
        source=raw0+row*48
        self.assertEqual(critical.damage(source),raw0*2+row*47)
        self.assertEqual(critical.damage(source,False),raw0+raw0[:4]+row[4:]+row*47)
        with self.assertRaisesRegex(Invalid,"original table"):
            critical.damage(critical.damage(source))

    def test_remove_outbound(self):
        self.assertEqual(critical.omission()[:3],["shaft omission",6,22])

    def test_no_early_six(self):
        table=certificate("gable4")["height"]["movement"]
        charges=r.pulse(table)["flights"]
        self.assertEqual(max(p[3] for p in charges[:5]),1260)
        self.assertEqual(max(p[3] for p in charges),1429)
        self.assertTrue(all(p[1]>p[2] for p in charges))


class Supply(unittest.TestCase):
    def test_collision_panel(self):
        b=networks()["shatter3b"]["jobs"]["g75"]
        cells=raw(b["inputs"]["cells"])
        r.panels(cells)
        pages=cells.splitlines(keepends=True)
        pages[34:68]=pages[:34]
        with self.assertRaisesRegex(Invalid,"crumble geometry"):
            r.panels(b"".join(pages))

    def test_incompatible_inlet(self):
        tiers=copy.deepcopy(certificate("lamina")["tables"])
        self.assertEqual(ex.pair(tiers,[138,150,149],[138,148]),274)
        with self.assertRaisesRegex(Invalid,"rebuild"):
            ex.pair(tiers,[137,150,149],[138,148])
        tiers["rich3b"]["recipe"]=tiers["rich3b"]["recipe"].replace("rim3b","eve3b")
        with self.assertRaisesRegex(Invalid,"narrow predecessor"):
            ex.pair(tiers,[138,150,149],[138,148])

    def test_horizons(self):
        a=networks()["lamina"]["jobs"]
        self.assertEqual(order(a,["pass2"]),["pass2"])
        self.assertNotIn("pass2",order(a,["roof2"]))
        self.assertNotIn("pane3b",order(a,["atrium3"]))
        a["pass2"]["inputs"]["cut"]["lens"]=103
        with self.assertRaisesRegex(Invalid,"short projection"):
            ex.family("lamina","pass2",a,certificate("lamina")["tables"]["pass2"])

    def test_ledger_dates(self):
        day=[("39",123),("40",21),("41",100)]
        self.assertEqual(ex.inventory([(39,40),(41,41)],day),244)
        for windows in ([(39,40),(40,41)],[(39,39),(41,41)],[(40,41),(39,39)]):
            with self.assertRaisesRegex(Invalid,"overlapping"):
                ex.inventory(windows,day)

    def test_statics_not_packets(self):
        a=struct.pack("<iii52x",74,192,5)
        s,z=packets.grain(io.BytesIO(a),True)
        self.assertEqual(s["hits"],{"74":1})
        self.assertFalse(s["supplied"])
        self.assertEqual(z["74"],[1,192,192,0,0,0,0])
        with self.assertRaisesRegex(Invalid,"partial"):
            packets.grain(io.BytesIO(a[:-1]),True)

    def test_lost_site(self):
        m=networks()["gable4"]["jobs"]
        z=raw(m["trunk4b"]["programs"]["audit"]["kernel"]).decode()
        self.assertEqual(ex.dispatched(z,"ports").encode(),
                         raw(m["outtrunk4b"]["programs"]["source"]["kernel"]))
        z=z.replace("if(y<=EV){","if(y<EV){")
        with self.assertRaisesRegex(Invalid,"both discharge"):
            ex.dispatched(z,"ports")

    def test_no_loan(self):
        a=networks()["gable4"]["jobs"]["ledgerA"]
        lines=records(a,"source")[0]
        with self.assertRaisesRegex(Invalid,"missing loan"):
            ex.parse_doors([t for t in lines if not t.startswith("loan 76 ")],True)
        duplicate=next(t for t in lines if t.startswith("loan "))
        with self.assertRaisesRegex(Invalid,"loan data"):
            ex.parse_doors([duplicate]+lines,True)

    def test_second_bound(self):
        v=certificate("vane3b")
        m=networks()["gable4"]["jobs"]
        self.assertEqual(ex.feeds(m,v),[1294,1336,1416,1429,1429,1429])
        changed=copy.deepcopy(v)
        changed["late"]["A"]["tag"]="ledgerA:northB:61:71:80:base"
        with self.assertRaisesRegex(Invalid,"wrong parent"):
            ex.feeds(m,changed)


if __name__=="__main__":
    unittest.main()
