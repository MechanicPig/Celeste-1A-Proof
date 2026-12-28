import unittest

from tools.towpath import Invalid
from tools.atlas.chain import doc, certificate
from tools.atlas.ports import check, foot_scan, projection_input, west, projected


class Projections(unittest.TestCase):
    def setUp(self):
        self.src=doc("data/port-slices.json")

    def test_reconstructed_chambers(self):
        self.assertEqual(check(), (38,180,(454,3632)))

    def test_plant_hole(self):
        # Move one wall witness to an irrelevant column. Total unchanged.
        row=self.src["solidCuts"]["-311"]
        self.assertEqual(row[0],[454,454])
        row[0]=[469,469]
        row.sort()
        projection_input(self.src)
        with self.assertRaisesRegex(Invalid,"chamber partition"):
            west(self.src)

    def test_ambiguous_motion_owner(self):
        self.src["boxes"]["9b"][0]+=90
        with self.assertRaisesRegex(Invalid,"ambiguous downward owner 10"):
            west(self.src)

    def test_missing_ceiling(self):
        rows=self.src["solidCuts"]["0"]
        rows[0][0]-=1
        rows[0][1]-=1
        # Move a second row too so the enlarged opening can be reached.
        old=self.src["solidCuts"]["-1"]
        old[0][0]-=1
        old[0][1]-=1
        with self.assertRaisesRegex(Invalid,"upper gap 1"):
            projected(self.src,certificate("landmarks"))

    def test_miss_is_not_air(self):
        rooms,solid=projection_input(self.src)
        free={(i,int(j)) for j,spans in self.src["empty"].items()
              for a,b in spans for i in range(a,b+1)}
        self.assertEqual(foot_scan("10",rooms,solid,free,11,"9b"),([[3580,3612]],726,1452))
        with self.assertRaisesRegex(Invalid,"unwitnessed free descent"):
            foot_scan("10",rooms,solid,set(),11,"9b")
