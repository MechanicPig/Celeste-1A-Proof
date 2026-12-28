"""Only small synthetic maps here; use --controls on the owned original."""
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools.atlas import mapfile as m, mapcheck as a
from tools.towpath import Invalid, sha


def text(s):
    return bytes([len(s)])+s.encode()


def stub():
    return text("CELESTE MAP")+text("1-ForsakenCity")+pack("<h",1)+text("Map")+bytes(5)


def fake(cells,x=0,y=0):
    return m.Room([x,y,8,8],cells,[],{},{})


class Parser(unittest.TestCase):
    def test_area(self):
        self.assertEqual(m.Pack(stub()).parse(), ("Map",{},[]))
        for b in (b"",stub()[:-1],stub()+b"\n",stub().replace(b"1-",b"2-")):
            with self.assertRaises(Invalid):
                m.Pack(b).parse()

    def test_repeated_letters(self):
        self.assertEqual(m.Pack(bytes([7,4,0,2,48,3,49])).value(),"00111")
        for b in (bytes([7,3,0,2,48,3]),bytes([7,2,0]),bytes([8]),bytes([7,255,255])):
            with self.assertRaises(Invalid):
                m.Pack(b).value()

    def test_strings(self):
        t = m.Pack(bytes([0x82,1])+b"z"*130)
        self.assertEqual(t.text(),"z"*130)
        with self.assertRaises(ValueError):
            m.Pack(bytes([0x80]*5)).text()
        with self.assertRaises(Invalid):
            m.Pack(bytes(2)).key()

    def test_bounds(self):
        with self.assertRaises(Invalid):
            m.Pack(b"").node(16)
        with self.assertRaises(Invalid):
            m.one(("Map",{},[("room",{},[])]*2),"room")

    def test_the_original_must_match(self):
        with TemporaryDirectory() as tmp:
            x = Path(tmp)/"fixture.bin"
            x.write_bytes(stub())
            with patch.object(m.Pack,"parse",side_effect=AssertionError("read unverified map")):
                with self.assertRaises(Invalid):
                    m.read(x)
            self.assertEqual(m.checked_bytes(x,sha(stub())),stub())

    def test_explicit_clear(self):
        first = fake(["1"],-8,-8)
        missing = fake([],-8,-8)
        clear = fake(["0"],-8,-8)
        self.assertIn((-1,-1),m.raster({"A":first,"B":missing},[]))
        self.assertNotIn((-1,-1),m.raster({"A":first,"B":clear},[]))

    def test_stop_at_marked_cell(self):
        # The marked interior x=2 stops expansion. The gap x=1 itself is
        # not marked, so the later room can overwrite it in either order.
        a,b = fake(["1"]),fake(["0"],16,0)
        field = m.raster({"A":a},[])
        self.assertIn((1,0),field)
        self.assertIn((2,0),field)
        forward = m.raster({"A":a,"B":b},[])
        reverse = m.raster({"B":b,"A":a},[])
        self.assertEqual({x for x,y in forward if y==0},set(range(-3,1)))
        self.assertEqual({x for x,y in reverse if y==0},set(range(-3,2)))
        for both in (forward,reverse):
            self.assertNotIn((2,0),both)
            self.assertNotIn((3,0),both)

    def test_box_and_normalization(self):
        obj = ("panel",{"id":1,"x":0,"y":3},[("node",{"x":7,"y":2},[])])
        body = m.normalize(obj,32,-40)
        self.assertEqual((body.x,body.y,body.nodes),(32,-37,((39,-38),)))
        level = ("level",{"x":0,"y":-184,"width":320,"height":184,"name":"lvl_debug"},
                 [("entities",{},[obj]),("triggers",{},[]),("solids",{},[])])
        key,r = m.room(level)
        self.assertEqual((key,r.bounds),("debug",[0,-184,320,180]))


class Index(unittest.TestCase):
    def test_counts(self):
        tables, plans, receipt = a.inventory()
        self.assertEqual(set(tables),set(plans))
        self.assertEqual(receipt,dict(users=dict(audit=305,flow=384,tow=71),distinct=32,
                                     pages=47,tile_tests=93049,bytes=97126))

    def test_mutation(self):
        original,_,_ = a.captures()
        corrupted = dict(original)
        corrupted.pop(next(iter(original)))
        with patch.object(a, "captures",return_value=(corrupted,{},{})):
            with self.assertRaises(Invalid):
                a.inventory()

    def test_overlay(self):
        r = fake([])
        r.bodies[9]=m.Body("zipMover",9,-8,0,8,8,())
        plan = {"origin":[-2,0],"shape":[1,2,4],"solid":[["r",9]]}
        buf,n = a.grid(plan,{"r":r},{(0,0)})
        self.assertEqual((buf,n),(b"0\n0110\n0000\n",1))
        with self.assertRaises(Invalid):
            a.grid(plan,{"r":r},{(-1,0)})

    def test_matching_body_is_not_matching_header(self):
        r = fake([])
        r.bodies[2]=m.Body("spikesUp",2,0,0,8,0,())
        plan={"origin":[-3,-3],"shape":[1,1,1],"spikes":[["test",2]],"users":["fixture"]}
        buf,n=a.grid(plan,{"test":r},set())
        self.assertEqual(buf,b"1\n0 -3 8 3\n0\n")
        source={"case":buf.replace(b"-3",b"-2")}
        with self.assertRaises(Invalid):
            a.compare(source,{"case":plan},{"test":r},set())


if __name__=="__main__":
    unittest.main()
