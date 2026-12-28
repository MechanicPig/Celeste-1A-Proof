"""Falsification checks for the west-only estimate and its domain."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from tools.atlas import west9 as w
from tools.atlas.key10 import free_cells
from tools.atlas.store import manifests
from tools.towpath import Invalid


class Gates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packs = manifests()
        cls.cam = cls.packs["cam9"]["tasks"]

    def test_price(self):
        v = w.check()
        self.assertEqual([v["wide"],v["gate"],v["west"],v["west_ms"],v["whole"]],
                         [169,179,2726,46342,2671])
        self.assertEqual(v["tests"], 2*792)

    def test_seals(self):
        cells = free_cells(self.cam)
        self.assertEqual(w.geometry(self.cam), (11972, 6))
        missing = dict(cells)
        del missing[485,-261]
        with self.assertRaises(Invalid):
            w.geometry(self.cam,missing)
        hole = dict(cells)
        for j in (-269,-270,-271):
            for i in (451,452):
                hole[i,j] = 0
        with self.assertRaises(Invalid):
            w.geometry(self.cam,hole)

    def test_two_profiles(self):
        self.assertEqual(w.calendar(True), (30,2063993,13,792))
        self.assertEqual(w.calendar(False), (28,2055991,20,792))
        self.assertEqual(w.cutoff(w.forward(False,[w.HEIGHT]*22,True,30)),27)
        self.assertEqual(w.cutoff(w.dense_height()), 30)

    def test_threshold_witness(self):
        start = [0]*22
        start[4] = 2063992
        self.assertLess(max(w.forward(True,start,True,29)[29]),w.GO)
        start[4] += 1
        self.assertEqual(w.cutoff(w.forward(True,start,True,29)),29)

    def test_wrong_reverse(self):
        cert = w.certificate
        changed = deepcopy(cert("gantry"))
        changed["calendars"][1]["need"][29][4] -= 1
        with patch.object(w,"certificate",return_value=changed), self.assertRaises(Invalid):
            w.calendar(True)

    def test_early_reset(self):
        self.assertEqual(w.restart(26),33)
        p = deepcopy(w.certificate("switch9"))
        p["terrain"]["changes"][0]["nodes"][0] = [3608,-2176]
        lookup = w.certificate
        with patch.object(w,"certificate",side_effect=lambda k:p if k=="switch9" else lookup(k)):
            with self.assertRaises(Invalid):
                w.restart(26)

    def test_count_free_restart(self):
        g = w.doc("data/doors.json")["chambers"]
        self.assertEqual(len(w.short_words(g)),10)
        easier = deepcopy(g)
        easier["1"].append("10")
        self.assertEqual(w.distance(easier,"9",["10"]),1)
        with self.assertRaises(Invalid):
            w.short_words(easier)

    def test_other_words(self):
        a,b,n = w.excursions(self.packs,69,12,w.camera())
        self.assertEqual((a,n),([214,232,228,255,232],10))
        self.assertGreaterEqual(min(b),185)
        with self.assertRaises(Invalid):
            w.excursions(self.packs,69,11,w.camera())

    def test_read_after_reset(self):
        terrain = deepcopy(w.certificate("switch9")["terrain"])
        self.assertIn([3608,-2176],terrain["respawns"])
        self.assertEqual(w.restart(26),33)
        with patch.object(w,"HEIGHT",2108000), self.assertRaises(Invalid):
            w.restart(26)

    def test_curtain_before_west(self):
        # The projected right bank can hold the high value, but the
        # near bank is never lowered by the west cap.
        for h in (2120000,2126000,2154000,2165100):
            v = w.plate(h,True,True)
            self.assertGreaterEqual(v, h)
            self.assertLessEqual(v, max(h,2126000))
        self.assertGreater(w.plate(2154000,False,True),w.plate(2154000,True,True))

    def test_strongest_return(self):
        t = w.HEIGHT
        self.assertEqual(w.rise(True,True,1,t),t)
        self.assertEqual(w.rise(True,True,2,t),t+4001)
        self.assertEqual(w.transitions(0),((1,3),(12,3)))
        self.assertNotIn((0,1),w.transitions(10))


if __name__=="__main__":
    unittest.main()
