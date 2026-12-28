"""Challenge the upstream date, extent, and price assumptions, not live inputs."""
import unittest
from copy import deepcopy
from struct import pack

from tools.atlas import north6 as n, ferry6 as f
from tools.atlas.chain import certificate
from tools.atlas.network import networks, records
from tools.atlas.store import raw
from tools.towpath import Invalid


class Supply(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph=networks()

    def test_totals(self):
        self.assertEqual(n.check(self.graph),
                         dict(earliest=105,checks=19429886130,tickets=44,consumers=84,
                              by136=1124,later=1132))

    def test_C_and_turns(self):
        self.assertEqual(f.check(self.graph),
                         dict(terminal=[21,29],raw=36114221,paid=2973708,
                              checks=14260459463,turns=[219,220,223,191,197]))

    def test_missing_first_contact_group(self):
        graph={k:v for k,v in self.graph.items() if k!="ridge6c"}
        with self.assertRaisesRegex(Invalid,"incomplete first-contact graph"):
            n.first(graph)

    def test_interrupt_before_youngest_mask(self):
        graph=deepcopy(self.graph)
        del graph["vault6"]["jobs"]["rise5"]
        with self.assertRaisesRegex(Invalid,"legacy stages"):
            n.first(graph)

    def test_different_duration(self):
        graph=deepcopy(self.graph)
        a=graph["ridge6c"]["jobs"]
        first=a["b"]["outputs"]["slice"]
        first["prefix"]-=1
        a["c"]["parents"]["guide"]=first
        with self.assertRaisesRegex(Invalid,"projection size|truncated old contact"):
            n.first(graph)

    def test_misrouted_contact(self):
        graph=deepcopy(self.graph)
        layers=graph["portico6"]["jobs"]
        layers["early0"]["inputs"]["keep"]=layers["late"]["inputs"]["keep"]
        with self.assertRaisesRegex(Invalid,"unsold initial mask"):
            n.first(graph)

    def test_unamended_late_band(self):
        j=self.graph["quarry6"]["jobs"]
        tall=n.full(j["bands"],136)
        ext=n.full(j["total"],224)
        ext["rows"][115][5]+=1
        with self.assertRaisesRegex(Invalid,"inconsistent continuations"):
            n.rates(tall,ext,certificate("portico6")["margins"]["offers"][:-1],105)

    def test_uncovered_height(self):
        tall=n.full(self.graph["quarry6"]["jobs"]["bands"],136)
        tall["envelope"].pop()
        with self.assertRaisesRegex(Invalid,"empty late day"):
            n.bands(tall)

    def test_width_after_136(self):
        p=certificate("quarry6")["schedule"]["cheap"]
        with self.assertRaisesRegex(Invalid,"program buy-in"):
            n.compare_with_consumers(self.graph["strake6a"]["jobs"],
                                     p,[137,1128,1210,2023,1124])

    def test_initializer_syntax(self):
        # Both styles occur: compact 6a bill ends in a comma and the
        # formatted static before[] does not. Do not skip trailing junk.
        src=b"constexpr int bill[][5]={{106,1128,1135,2015,650}"
        self.assertEqual(n.extract(src+b",};"),n.extract(src+b"};"))
        with self.assertRaisesRegex(Invalid,"malformed rates"):
            n.extract(src+b",SNEAK,};")
        with self.assertRaisesRegex(Invalid,"multiple ticket"):
            n.extract((src+b"};")*2)

    def test_west_clamp_attempts_are_not_merges(self):
        j=self.graph["portico6"]["jobs"]["AL"]
        record=certificate("portico6")["scans"]["rows"]["AL"]
        paid,_=n.scalar(j,record,43200)
        end=records(j,"source")[1][-1]
        self.assertEqual((paid,end[16]),(854844085,946458653))
        self.assertIn(b"if(x<46)return;",raw(j["programs"]["source"]["kernel"]))

    def test_reverse_clock(self):
        blob=pack("<i",183)+bytes(60)+pack("<i",185)+bytes(60)
        self.assertEqual(f.take(blob,184),(183,185,blob[:64]))
        with self.assertRaisesRegex(Invalid,"reversed"):
            f.take(blob[64:]+blob[:64],185)

    def test_transfer_omission(self):
        jobs=deepcopy(self.graph["foundry6"]["jobs"])
        del jobs["westB"]["parents"]["arcY9"]
        with self.assertRaisesRegex(Invalid,"incomplete seller"):
            f.rule("westB",jobs,197,153,188)

    def test_late_C_payment(self):
        j=self.graph["foundry6"]["jobs"]
        with self.assertRaisesRegex(Invalid,"late C coverage"):
            f.rule("highB3",j,226,153,195)
        with self.assertRaisesRegex(Invalid,"west tail"):
            f.rule("westB",j,198,153,188)

    def test_broken_output_count(self):
        jobs=deepcopy(self.graph["foundry6"]["jobs"])
        jobs["arcA78"]["outputs"]["city.arm"]["size"]-=64
        with self.assertRaisesRegex(Invalid,"different claims"):
            f.sources(jobs)

    def test_cap0_is_not_a_certificate_of_29(self):
        graph=deepcopy(self.graph)
        cap=graph["foundry6"]["jobs"]["cap1"]
        cap["inputs"]["keep"]=graph["foundry6"]["jobs"]["highB0"]["inputs"]["test"]
        with self.assertRaisesRegex(Invalid,"mask count"):
            f.roots(graph)
