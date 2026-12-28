"""Geometric exceptions and first-car allowance in the middle graph.

Each wall test uses the shorter hitbox.  Tile coordinates are world
columns and rows, half-open.  Unknown cells are not treated as air.
"""
from functools import cache
from itertools import groupby
from .chain import certificate,doc
from .store import raw, require as need
from .crane7 import board
from .beam8 import motors
from .monitor import NO_PORT,expand,check_graph,graphs,distances


def patch(groups):
    cells=board().copy()
    def take(x,y,bit):
        need(cells.setdefault((x,y),bit)==bit,"inconsistent wall")
    for g,k,x,y in [("gondola8","home",372,-245),("wafer8","steam",291,-241)]:
        m=groups[g]["jobs"][k]["inputs"]["cells"]
        rows=raw(m).decode("ascii").splitlines()
        field=rows[1+int(rows[0]):]
        need(len(field)==39 and all(len(row)==62 and set(row)<={"0","1"}
                                 for row in field),"wrong translation")
        for j,row in enumerate(field):
            for i,v in enumerate(row):
                take(x+i,y+j,int(v))
    ports=doc("data/port-slices.json")
    for kind,bit in (("empty",0),("solidCuts",1)):
        for j,ls in ports[kind].items():
            for u,v in ls:
                for i in range(u,v+1):
                    take(i,int(j),bit)
    # Two remaining pieces of the old cut.py and sections.py curtains.
    # No other tile is created by these claims, in particular no AIR.
    for i,j,w in ((296,-193,2),(375,-253,3)):
        for a in range(i,i+w):
            for b in range(j,j+8):
                need((a,b)not in cells,"unexpected extension")
                take(a,b,1)
    return cells


def ray(free,start,target,y0,y1):
    rows=[]
    for y in range(y0,y1+1):
        x=start
        while x<target and free(x+1,-y):
            x+=1
        rows.append(x+6)
    need(max(rows)<target,"open horizontal sweep")
    v=[]
    for k,seq in groupby(enumerate(rows,y0),lambda pair:pair[1]):
        a=list(seq)
        v.append([a[0][0],a[-1][0],k])
    return dict(start=start,threshold=target,bands=v)


def closed(cells):
    s=certificate("spindle")["sections"]
    @cache
    def free(x,g,h=6):
        return not any(cells[i,j]for i in range((x-4)//8,(x+3)//8+1)
                       for j in range((-g-h)//8,(-g-1)//8+1))
    walls=[(2368,-1856,16,408),(2528,-1720,16,272),(2824,-1704,16,272),
           (3000,-2056,24,216),(3008,-1808,24,152),(3096,-1896,8,96)]
    count=0
    for x,y,w,h in walls:
        for i in range(x//8,(x+w)//8):
            for j in range(y//8,(y+h)//8):
                need(cells[i,j]==1,"gap in curtain")
                count+=1
    need(s["walls"][:3]==list(map(list,walls[-3:])),"opening")
    towers=certificate("isthmus")["geometry"]["rays"]
    need(ray(free,2382,2528,-1685,-1576)==towers["upperRed"] and
         ray(free,2702,3008,-1868,-1690)==towers["upperBlue"],"side lookup")
    old=certificate("landmarks")["conditionedRoof"]["7"]
    need(old["targets"]==["8"] and old["upFloorXRanges"]==[[2716,2732]] and
         all([x for x in range(2540,2853)if free(x,g)]==list(range(2716,2733))
             for g in range(1659,1678)),"north exit of 7")
    facts=s["facts"]
    boxes=doc("data/port-slices.json")["boxes"]
    need(all(boxes[k]==v for k,v in s["rooms"].items()),"outer scales")
    need([p[:5]for p in facts["7"] if p[0]=="fallingBlock"]==
         [["fallingBlock",2688,-1512,32,24],["fallingBlock",2720,-1592,16,32]],
         "moving curtain")
    def lifts(k):
        return [row[1:] for row in facts[k] if row[0]=="zipMover"]
    south=lifts("7a")
    # A through-rail displacement counts twice for timing uncertainty.
    need(max(-p[2] for p in facts["7a"] if p[0]=="jumpThru")==1592 and
         len(south)==3 and min(x for x,y,w,h,pts in south)==3032 and
         max(-pts[0][1]for x,y,w,h,pts in south)==1608 and
         max(y-pts[0][1] for x,y,w,h,pts in south)==72 and
         max(certificate("spindle")["timing"]["rail"][k][1]for k in ["48","56","64","72"])==4 and
         2*(1690+6+2*4+12)+11 < 2*1724,"north of 7a")
    north=lifts("9z")
    need(north==[[2896,-1992,16,24,[[2800,-1992]]],
                 [2960,-1920,24,24,[[2960,-1968]]]] and
         max(max(x,pts[0][0])+w for x,y,w,h,pts in north)==2984 and
         1834+6+8<1857,"east of 9z")
    need(all(not free(x,g) for x in range(3093,3108)for g in range(1795,1923))
         and all(not free(x,g)for x in range(3013,3036)for g in range(1658,1808)),
         "tooth or low entry")
    floors={-g for x in range(3020,3333)for g in range(1757,1808)
            if free(x,g) and not free(x,g-1)}
    need(sorted(floors)==s["dropSurfaces"]==[-1792],"unaccounted landing")
    return count


def exceptions():
    rules,model=check_graph()
    graph=graphs()["projection"]
    need(NO_PORT=={("7","8z"),("8z","7"),("9z","8b"),("8zb","8b"),
           ("7a","8b"),("7","8zb"),("7","7a")},"exception list")
    extra={e for e in NO_PORT if e[1] not in graph[e[0]]}
    need(extra=={("8zb","8b")} and expand(rules,graph,NO_PORT-extra)==model,
         "projection mismatch")
    tests={}
    for port in sorted(NO_PORT-extra):
        wider=expand(rules,graph,NO_PORT-{port})
        tests[port]=distances(rules,wider,set(range(len(rules))))[0]
    need(list(tests.values())==[598,628,582,669,600,711],"unexpected margin")
    return tests

def envelopes():
    # Use exact rationals until final rounding to either side of a
    # 1/64 uncertainty. Include the return rail and both turnarounds.
    from math import ceil,floor
    from fractions import Fraction as Q
    from .receiver import DT,ease,f
    spans={}
    for rate,count in [(2,31),(.5,121)]:
        t=0.
        seq=[]
        for _ in range(count):
            frac=Q(ease(t)[1])
            seq.append(frac if rate==2 else 1-frac)
            t=min(1.,f(t+f(rate*DT)))
        need(seq[0]==int(rate!=2)and seq[-1]==int(rate==2),"missing endpoint")
        for w in (48,56,64,72):
            u=[range(ceil(w*x-Q(33,64)),floor(w*x+Q(33,64))+1) for x in seq]
            need(all(u),"vacuous rounding")
            spans.setdefault(w,[]).extend(u+[u[-1]]*28)
    res={}
    for w,cycle in spans.items():
        upper=[0]*13
        for i,I in enumerate(cycle):
            # A wait of 28 or longer separates all twelve-read windows.
            states={a:0 for a in I}
            for j in range(1,13):
                states={b:max(score+max(b-a,0) for a,score in states.items())
                        for b in cycle[(i+j)%len(cycle)]}
                upper[j]=max(upper[j],max(states.values()))
        res[str(w)]=upper
    need(res==certificate("spindle")["timing"]["rail"] and
         max(row[2] for row in res.values())<=8 and
         max(res[k][1] for k in ("48","56"))==3 and
         max(res[k][12] for k in ("48","56"))==33,"rail envelope")
    return res


def last_drop():
    s=certificate("spindle")
    a=motors()
    need(s["sections"]["facts"]["8b"]==[
        ["zipMover",3152,-1760,32,16,[[3152,-1808]]],
        ["zipMover",3240,-1752,48,16,[[3240,-1808]]]] and
         [[1936-z[0][1],1936-z[-1][1]]for z in a]==[[1760,1808],[1752,1808]],
         "wrong motors")
    # Integer milli-potential in the downward direction. Offer every
    # surface within the range, even without standing or checking dash.
    drop=[-1803000]
    for _ in range(10):
        p=drop[-1]
        snaps=[min(p+3000,(y+1)*1000) for y in (-1872,-1808,-1792,-1760,-1752)
               if p>=(y-3)*1000]
        drop.append(max([p,*snaps])+4001)
    t=next(i for i,g in enumerate(drop)if g>=-1794000)
    k=next(i for i,g in enumerate(drop)if g>=-1760000)
    need(t==3 and k==10 and drop==s["fall"],"drop prices")
    # No motor: include a full-size rise on the crossing read.
    up=(1899-1795+5-1)//5
    early=[max(1766+3*(r-k)+5*(n-r+1)+3*max(0,n-13) for r in range(k,n+1))
           for n in range(k,28)]
    need(early==s["lateCar"] and max(early)==1898<1899,"earlier powered departure")
    need(t+up-1==23 and 1813+10*5+33<1899 and 26>=23,"wide price")
    return t+up-1


def portals(t):
    # Earliest western / southern exit before shifts can cause effects.
    need(t["east"]["rows"][-1][9]==21 and t["noClock"]["rows"][-1][9]==20 and
         t["all"]["rows"][-1][9]==15,"crossing conditions")
    for which,far,g in [("main",2844,1754),("retained",2845,1748)]:
        z=t[which]["rows"]
        need(max(row[4]for row in z if row[0]<=20)==far and far+5<2856,
             "southern escape")
        need(max(row[5]for row in z if row[0]<=22)==g and
             g+6<1768 and g<1792-19 and
             z[-1][11]>=33 and z[-1][1]+15>23 and z[-1][12]>23,
             "western escape")
    need(26>=24,"restart")
    return 24,21
