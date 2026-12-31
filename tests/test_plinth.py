import unittest

from tools.atlas import plinth
from tools.towpath import Invalid


class Plinth(unittest.TestCase):
    def test_credit_is_a_second_requirement(self):
        self.assertEqual(plinth.check(), (3552,["dive","north","k7","union90"]))
        self.assertTrue(plinth.witness(117,0,10182)[1])
        self.assertFalse(plinth.witness(119,568,10183)[1])
        with self.assertRaises(Invalid):
            plinth.witness(119,616,10183)

    def test_original_cut(self):
        q = plinth.bill((160,156),638,777,(965,1013),2887)
        self.assertEqual([q[x] for x in ("firstK","first9","lower","west","ms","westMs","gap")],
                         [960,1737,2702,2750,45934,46750,185])
        with self.assertRaises(Invalid):
            plinth.bill((161,157),638,777,(965,1013),2887)
