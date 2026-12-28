"""Cuts from pointwise body masks, not from shortest paths or door labels."""
from functools import lru_cache
from itertools import groupby

from ..doors import graphs
from .ports import tiles,projection_input
from .chain import doc,certificate
from .store import require as need,raw
from .leases import patches


BARS=[
    (2109,2147,1307,1383),(2148,2163,1307,1327),(2173,2211,1307,1327),
    (2197,2211,1243,1327),(2229,2243,1227,1263),(2229,2324,1227,1227),
    (2477,2491,1371,1455),(2541,2612,1371,1391),(2613,2644,1260,1456),
    (2492,2595,1451,1456)]
BORDERS=[(1032,1051,1195,1395),(2005,2019,1259,1311),
         (2109,2147,1312,1378),(2325,2339,1371,1415)]
IMPOSSIBLE={("6b","7z"),("s0","7z"),("s0","6c")}


def assemble(ns,slabs):
    # Unknown tiles in the western supplement are left free. For exact
    # aperture counts we only use the two complete local controller grids.
    material={}
    west=certificate("arbor6")["returns"]["doors"]
    c=certificate("chicane6c")["walls"]
    pairs=ns["arbor6"]["jobs"]
    bounds,old=projection_input(doc("data/port-slices.json"))
    need({k:bounds[k]for k in c["bounds"]}==c["bounds"] and
         [list(b) for b in BARS]==c["masks"] and
         [list(b) for b in BORDERS]==west["walls"],"terrain table")
    need(slabs["emptyTriggers"]==["6b","6c"] and
         west["stations"]["6b"]==[[2016,-1128],[2320,-1304],[2016,-1312]] and
         west["stations"]["6c"]==[[2336,-1304]] and
         max(x for x,y in west["stations"]["s0"])<=2000 and
         all(not west["cars"][k] for k in ("6c","7z","6a")) and
         west["cars"]["s0"]==[[1808,1368,[[1760,-1368]]],[1880,1480,[[1880,-1392]]]],
         "motion supply")
    entities=c["entities"]
    need(len(entities)==9 and
         sorted([x,-y,m] for k,x,y,_,_,m in entities if k=="zipMover")==west["cars"]["6b"]
         ==[[2096,1152,[[2160,-1152]]],[2216,1160,[[2216,-1208]]]] and
         sorted((x,-y,w,h) for k,x,y,w,h,_ in entities if k=="zipMover")
         ==[(2096,1152,32,16),(2216,1160,40,16)] and
         sorted((x,-y,w) for k,x,y,w,h,_ in entities if k=="jumpThru")==
         [(2024,1288,16),(2032,1128,32),(2152,1288,16),(2160,1328,16)] and
         sorted((x,-y) for k,x,y,*_ in entities if k=="spring")==[(2376,1328),(2488,1312)]
         and ["dashBlock",2320,-1440,24,24,[]] in entities,"stimuli")
    for (origin,dest,key),wanted in zip(((264,-176,"glowA"),(290,-184,"upA")),
                                       c["tags"],strict=True):
        inp=pairs[key]["inputs"]["city"]
        grid=raw(inp).decode("ascii").splitlines()
        need(inp["id"]==wanted and grid[0]=="0" and len(grid)==40,"stair reference")
        for j,s in enumerate(grid[1:],dest-3):
            need(len(s)==62 and set(s)<={"0","1"},"columns")
            for i,ch in enumerate(s,origin-3):
                need(material.setdefault((i,j),ch=="1")== (ch=="1"),"mismatched boundaries")
    supplement=set()
    for j,xs in slabs["rows"]:
        for i in xs:
            need((i,j) not in material and (i,j) not in supplement,"duplicate obstacle")
            supplement.add((i,j))
    need(len(supplement)==290 and all(material.get(q,True) for q in old),
         "overlap with projection")
    for patch in patches():
        x,y=patch["corner"]
        for j,bits in enumerate(patch["masks"],y):
            for i in range(patch["columns"]):
                p=(x+i,j)
                if p in material or p in supplement:
                    need((p in supplement or material[p])==bool((bits>>i)&1),"motor seam")
    return {p for p,v in material.items() if v}|supplement


def geometry(solid):
    def band(lo,hi):
        return list(range(lo,hi+1))

    @lru_cache(None)
    def clear(x,g,h=6):
        return not (tiles(x-4,-g-h,8,h)&solid)

    hits=0
    for i,j,a,b in BARS+BORDERS+[(2002,2333,1371,1390),(1998,2020,1353,1536)]:
        for x in range(i,j+1):
            need(not any(clear(x,g) for g in range(a,b+1)),"opened wall "+str((x,a,b)))
        hits+=(j-i+1)*(b-a+1)
    for g in range(1307,1312):
        need([x for x in range(2144,2212) if clear(x,g)]==band(2164,2172),"A")
    for g in range(1243,1251):
        need([x for x in range(2212,2237) if clear(x,g)]==band(2212,2228),"B")
    for g in range(1371,1376):
        need([x for x in range(2492,2645) if clear(x,g)]==band(2492,2540),"C")

    def inside(x,g):
        return (x>=2144 and g>=1307) or (x>=2212 and g>=1243) or (x>=2237 and g>=1228)
    z=certificate("chicane6c")["walls"]
    need([sum(clear(x,g,h) and inside(x,g) for x in range(2144,2325)
              for g in range(1228,1384)) for h in [6,11]]==z["region"]==[13344,12334],
         "upper component")
    low=[]
    for x in range(2319,2333):
        for h in [6,11]:
            heights=[g for g in range(1276,1409) if clear(x,g,h)]
            need(heights==band(1304,1376-h),"low passage")
            if x<=2324:
                low.append([x,h,len(heights)])
            if 2325<=x<2332:
                need(all(not clear(x,g,h) or clear(2332,g,h) for g in range(1299,1379)),
                     "padding at east transfer")
    belts=band(1304,1370)+band(1416,1434)
    for x in range(2326,2333):
        need([g for g in range(1260,1451) if clear(x,g)]==belts,"westbound passage")
    reach=[[g,max(x for x in range(2016,2332) if not clear(x,g))+1] for g in belts]
    ceiling=[x for x in range(2332,2645) if any(clear(x,g) for g in range(1451,1457))]
    need(reach==z["west"] and min(x for g,x in reach)>=2052 and low==z["lip"] and
         ceiling==z["ceiling"]==band(2596,2612),"east and top cuts")
    # Body 8x6, at most six more columns gifted *after* its sweep.
    def ray(g):
        x=2012
        while x<2320 and clear(x+1,g):
            x+=1
        return x+6
    rows=[]
    for x,gs in groupby(range(1536,1289,-1),key=ray):
        q=list(gs)
        rows.append([-q[0],-q[-1],x])
    need(rows==certificate("isthmus")["geometry"]["rays"]["satelliteSide"]["bands"] and
         max(x for a,b,x in rows)==2114<2320,"s0 long lookup")
    need(tiles(2000,-1392,336,16)<=solid and tiles(2000,-1528,16,176)<=solid and
         1370+6<1379 and 1378<1379 and 1352+6<1379 and 1194+5<1207 and
         1396-8>1378 and 1047<=1051 and 1296-15>1259 and
         2108+5<2144 and 2114<2144,"short lookup")
    return hits

def paths(g):
    # Stop on first 6c. A reset to 1 adds no new point to this closure.
    seen=["1"]
    exits=set()
    for u in seen:
        for v in g[u]:
            if (u,v) in IMPOSSIBLE:
                continue
            if v=="6c":
                exits.add((u,v))
            elif v not in seen:
                seen.append(v)
    old=certificate("isthmus")["closures"]
    need(sorted(seen)==old["second"] and {"7z","9"}.isdisjoint(seen) and
         exits=={("6b","6c")} and old["last"]==[["6b","6c"]],"alternate first room")
    # A reset before here is settled by reselecting the *last* 1 entrance
    # and the *last* paid K on that stretch. Do not delete arbitrary cycles.
    todo=[("6b",)]
    words=[]
    for p in todo:
        u=p[-1]
        if u=="6c":
            if len(p)>2:
                words.append(p[1:])
            continue
        if len(p)<=5:
            todo.extend(p+(v,) for v in g[u] if (u,v) not in IMPOSSIBLE)
    need(len(words)==len(set(words))==30 and ("6b","6c") in todo,"short walks")
    prior=certificate("arcade6")["walk"]["other"]["rows"]
    need(set(words)=={tuple(word) for word,_,_ in prior} and len(prior)==30 and
         all((w[0]=="7zb")==(reason=="wall")==(price is None) for w,reason,price in prior),
         "wrong return classes")
    keep=sorted([p for p in words if p[0]!="7zb"],key=lambda w:(len(w),w))
    need([list(p) for p in keep]==certificate("watershed6")["returns"]["words"]
         and all(len(p)==5 and p[0] in ("s0","6a") and
                 (p[0]=="s0" or "s1" not in p) for p in keep[4:]),
         "return paths")
    return [len(seen),len(words),len(keep)]


def check(ns):
    solid=assemble(ns,doc("data/lock-cuts.json"))
    hits=geometry(solid)
    return [len(solid),hits,*paths(graphs()["projection"])]
