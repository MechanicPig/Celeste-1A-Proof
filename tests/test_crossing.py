"""Crossing, wall and availability certificates, including failure controls."""
from copy import deepcopy
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools.atlas import crossing8 as aq, support8 as su, turn8 as gates, red8
from tools.atlas.network import networks, records, first_pages
from tools.atlas.chain import doc
from tools.atlas.monitor import check_graph
from tools.towpath import Invalid


class Entry(unittest.TestCase):
    def test_receipt(self):
        z=networks()["wafer8"]["jobs"]
        self.assertEqual(red8.entrance(z),559)
        self.assertEqual(red8.check(z),(47,[3672872498,2301807985,403873]))
        self.assertEqual(records(z["firm"],"audit")[1][46][5],316)

    def test_copy_live_page(self):
        with TemporaryDirectory() as d:
            a,b=Path(d)/"a",Path(d)/"b"
            a.write_bytes(pack("<6I",0,2,12,34,1,56))
            first_pages(a,b,2)
            self.assertEqual(b.read_bytes(),pack("<4I",0,2,12,34))

    def test_copy_short_page(self):
        with TemporaryDirectory() as d:
            a,b=Path(d)/"a",Path(d)/"b"
            a.write_bytes(pack("<3I",0,2,12))
            with self.assertRaisesRegex(Invalid,"missing member"):
                first_pages(a,b,2)

    def test_truncated_label(self):
        z=networks()["wafer8"]["jobs"]
        for m in [z["firm"]["outputs"]["selected"],z["thin46"]["parents"]["keep"]]:
            m["copy"]=45
        with self.assertRaisesRegex(Invalid,"prefix truncation"):
            red8.check(z)

    def test_tooth(self):
        m=gates.patch(networks())
        self.assertEqual(gates.closed(m),388)
        m[375,-249]=0
        with self.assertRaisesRegex(Invalid,"gap in curtain"):
            gates.closed(m)

    def test_platform_y_not_x(self):
        original=gates.certificate
        def bad(k):
            v=deepcopy(original(k))
            if k=="spindle":
                v["sections"]["facts"]["7a"][1][2]=-1616
            return v
        with patch.object(gates,"certificate",bad):
            with self.assertRaisesRegex(Invalid,"north of 7a"):
                gates.closed(gates.patch(networks()))

    def test_mobile(self):
        self.assertEqual(gates.envelopes()["56"][-1],33)
        self.assertEqual(gates.last_drop(),23)
        self.assertEqual(gates.exceptions()["7","8z"],628)

    def test_overcount_free_columns(self):
        self.assertEqual(su.clearance(),14)

    def test_six(self):
        z=aq.tables(aq.inputs())
        self.assertEqual(sum(len(s["rows"]) for s in z.values()),197)
        self.assertEqual(gates.portals(z),(24,21))
        self.assertEqual([z[t]["rows"][-1][9]for t in ("east","noClock","all")],[21,20,15])

    def test_wrong_window(self):
        z=aq.tables(aq.inputs())
        with self.assertRaisesRegex(Invalid,"wrong run"):
            aq.totals("east",z["noClock"])
        z["east"]["rows"][18][9]=19
        with self.assertRaisesRegex(Invalid,"early acceptance"):
            aq.totals("east",z["east"])

    def test_lost_corner(self):
        z=aq.tables(aq.inputs())
        z["retained"]["rows"][20-6][4]=2851
        with self.assertRaisesRegex(Invalid,"southern escape"):
            gates.portals(z)


class TwoWays(unittest.TestCase):
    def setUp(self):
        self.d=doc("data/minimum.json")
        self.e=doc("data/extremes.json")

    def test_supports(self):
        b=su.variants(self.d,self.e)
        self.assertEqual([i for i,v in enumerate(b)if v!=self.d["sufficient"][i]],[5,65])
        rules,model=check_graph()
        self.assertEqual(su.settlements(rules,model,b),5)
        self.assertEqual(su.broad()[65],30)
        self.assertEqual(su.narrow()[35],21)

    def test_damaged_single(self):
        self.e["single"]["88"]["edges"].pop()
        with self.assertRaisesRegex(Invalid,"not a witness"):
            su.variants(self.d,self.e)

    def test_missing_single(self):
        self.e["single"].pop("72")
        with self.assertRaisesRegex(Invalid,"not a dichotomy"):
            su.variants(self.d,self.e)

    def test_damaged_potential(self):
        self.e["potential"][44]+=1
        with self.assertRaisesRegex(Invalid,"second support: missing edge"):
            su.variants(self.d,self.e)

    def test_late_loan(self):
        rules,model=check_graph()
        bad=self.d["sufficient"]
        bad[20]-=1
        with self.assertRaisesRegex(Invalid,"prior fares"):
            su.settlements(rules,model,bad)
