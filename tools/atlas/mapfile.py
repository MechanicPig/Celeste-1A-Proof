"""Read only the pinned campaign data, in memory, for geometry comparison.

No game, editor, renderer, or network access. Nothing is extracted to disk.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import struct

from .chain import certificate
from .store import require,sha


class Pack:
    """The subset of the binary map grammar exercised by this reference."""

    def __init__(self, blob):
        self.data = blob
        self.pos = 0
        self.words = []

    def block(self, n):
        i = self.pos
        require(n >= 0 and i+n <= len(self.data), "truncated field")
        self.pos += n
        return self.data[i:i+n]

    def byte(self):
        return self.block(1)[0]

    def number(self, form):
        fmt = struct.Struct("<"+form)
        return fmt.unpack(self.block(fmt.size))[0]

    def text(self):
        n = 0
        for j in range(5):
            t = self.byte()
            n += (t & 127) << (j*7)
            if t < 128:
                return self.block(n).decode("utf8")
        raise ValueError("invalid length prefix")

    def key(self):
        k = self.number("h")
        require(0 <= k < len(self.words), "map string out of range")
        return self.words[k]

    def value(self):
        code = self.byte()
        if code == 0:
            return bool(self.byte())
        if code == 1:
            return self.byte()
        if code in (2,3,4):
            return self.number({2:"h",3:"i",4:"f"}[code])
        if code == 5:
            return self.key()
        if code == 6:
            return self.text()
        require(code == 7, "unknown map value")
        pairs = self.block(self.number("h"))
        require(len(pairs)%2==0, "incomplete repeated pair")
        return "".join(chr(pairs[i+1])*pairs[i] for i in range(0,len(pairs),2))

    def node(self, depth=0):
        require(depth<16,"unexpected nesting")
        tag, attrs = self.key(), {}
        for _ in range(self.byte()):
            name = self.key()
            require(name not in attrs, "repeated map property")
            attrs[name] = self.value()
        size = self.number("h")
        require(size>=0, "negative child count")
        return tag, attrs, [self.node(depth+1) for _ in range(size)]

    def parse(self):
        require(self.text()=="CELESTE MAP" and self.text()=="1-ForsakenCity", "wrong area")
        n = self.number("h")
        require(n > 0, "missing strings")
        self.words = [self.text() for _ in range(n)]
        tree = self.node()
        require(self.pos==len(self.data) and tree[0]=="Map", "map boundary")
        return tree


def one(node,key):
    matches = [n for n in node[2] if n[0]==key]
    require(len(matches)==1,"missing or duplicate "+key)
    return matches[0]


def checked_bytes(path, digest):
    f = Path(path)
    require(f.is_file() and not f.is_symlink() and f.stat().st_size < 16*(1<<20),
            "not the expected input file")
    data = f.read_bytes()
    require(sha(data)==digest, "version mismatch: no attempt to interpret different map bytes")
    return data


@dataclass(frozen=True)
class Body:
    tag: str
    ident: int
    x: int
    y: int
    width: int
    height: int
    nodes: tuple
    event: str = ""


@dataclass
class Room:
    bounds: list
    cells: tuple
    spawns: list
    bodies: dict
    triggers: dict


def normalize(node, x, y):
    tag,p,children = node
    return Body(tag,p["id"],x+p["x"],y+p["y"],p.get("width",0),p.get("height",0),
                tuple((x+u["x"],y+u["y"]) for _,u,_ in children),p.get("event",""))


def room(node):
    tag,a,_ = node
    require(tag=="level" and a["name"].startswith("lvl_"), "room name")
    require(a.get("windPattern","None")=="None" and not any(a.get(t,False)
            for t in ("underwater","space","dummy")), "environmental change")
    x,y,w,h = [a[k] for k in ("x","y","width","height")]
    require(x%8==y%8==0, "nonintegral tile anchor")
    layers = []
    respawns = []
    for k in ("entities","triggers"):
        group = {}
        for obj in one(node,k)[2]:
            u = normalize(obj,x,y)
            if u.tag=="player" and k=="entities":
                respawns.append([u.x,u.y])
            else:
                require(u.ident not in group, "duplicate id in one layer")
                group[u.ident] = u
        layers.append(group)
    body = tuple(one(node,"solids")[1].get("innerText","").splitlines())
    return a["name"][4:], Room([x,y,w,180 if h==184 else h],body,respawns,*layers)


def raster(rooms,fill):
    """Stamp specified cells, reserve open exit rows, then extend both axes.

    A missing char is NOT an explicit command to erase a prior room.
    Preserve original room order and level origins for negative coordinates.
    """
    known, rock = set(),set()
    def assign(k,value):
        if value:
            rock.add(k)
        else:
            rock.discard(k)
    spans = []
    for r in rooms.values():
        x,y,w,h = r.bounds
        l,t,cols,rows = x//8,y//8,(w+7)//8,(h+7)//8
        spans.append((l,t,l+cols,t+rows))
        for j in range(rows):
            s = r.cells[j] if j < len(r.cells) else ""
            for i in range(cols):
                k = (l+i,t+j)
                known.add(k)
                if i < len(s):
                    assign(k,s[i]!="0")
    for x,y,w,h in fill:
        strip = {(u,v) for u in range(x//8,(x+w+7)//8)
                 for v in range(y//8,(y+h+7)//8)}
        known.update(strip)
        rock.update(strip)
    for l,t,r,b in spans:
        for u in range(l,r):
            for v,step in ((t,-1),(b-1,1)):
                if (u,v) not in rock:
                    known.update((u,v+step*i) for i in range(1,8))

    def extend(u,v,dx,dy):
        on = (u,v) in rock
        for n in (1,2,3):
            p = u+n*dx,v+n*dy
            if p in known:
                break
            assign(p,on)
    for l,t,r,b in spans:
        for u in range(l,r):
            extend(u,t,0,-1)
            extend(u,b-1,0,1)
        for v in range(t-4,b+4):
            extend(l,v,-1,0)
            extend(r-1,v,1,0)
    return rock


def compare_export(path, rooms, fill):
    """Separate historical cross-check. An export is not needed for a pack replay."""
    raw = checked_bytes(path,certificate("gateway")["geometry"]["mapSHA"])
    d = json.loads(raw)
    records = d["rooms"]
    by = {r["name"]:r for r in records}
    require(len(records)==len(rooms) and by.keys()==rooms.keys() and d["filler"]==fill,
            "export structure")
    bodies, tiles = 0,0
    for k,r in rooms.items():
        other = by[k]
        require(r.bounds==[other[f] for f in ("x","y","width","height")] and
                sorted(r.spawns)==sorted(other["spawns"]), "export geometry "+k)
        for name,source in (("entities",r.bodies),("triggers",r.triggers)):
            require(len(source)==len(other[name]), "export count "+k)
            for obj in other[name]:
                key = obj["id"]
                value = Body(obj["type"],key,obj["x"],obj["y"],obj.get("width",0),
                             obj.get("height",0),tuple(map(tuple,obj.get("nodes",[]))),
                             obj.get("attrs",{}).get("event",""))
                require(value == source[key], "export object "+k)
                bodies += 1
        for j in range((r.bounds[3]+7)//8):
            row = r.cells[j] if j<len(r.cells) else ""
            for i in range((r.bounds[2]+7)//8):
                on = i<len(row) and row[i]!="0"
                require(on==(other["solids"][j][i]!="."), "export tile "+k)
                tiles += 1
    return bodies,tiles


def read(path):
    signature = certificate("gateway")["geometry"]
    tree = Pack(checked_bytes(path, signature["packSHA"])).parse()
    levels = one(tree,"levels")[2]
    rooms = dict(map(room,levels))
    require(len(rooms)==len(levels)==signature["verifiedPhysicsFlags"]==38,
            "room count")
    fill = [[8*a[k] for k in ("x","y","w","h")] for _,a,_ in one(tree,"Filler")[2]]
    f = raster(rooms,fill)
    require(len(f)==signature["staticSolidCells"],"level-loader extension")
    return rooms,fill,f
