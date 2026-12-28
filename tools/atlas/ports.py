"""Recover Landmarks' projected graph from sparse collision witnesses.

This is not a map dump. Unspecified tiles may be treated as air, never
as obstacles. Motion envelopes and the exceptional 12z seam are physical
lemmas, not conclusions from room names or from a sparse display.
"""
import math

from .chain import certificate, doc
from .store import require


def compact(xs):
    rows=[]
    for t in sorted(set(xs)):
        if rows and rows[-1][1]+1==t:
            rows[-1][1]=t
        else:
            rows.append([t,t])
    return rows


def tiles(x,y,w,h):
    return {(i,j) for i in range(x//8,(x+w-1)//8+1)
                  for j in range(y//8,(y+h-1)//8+1)}


def projection_input(src):
    room=src["boxes"]
    solid=set()
    for row,spans in src["solidCuts"].items():
        for lo,hi in spans:
            require(lo<=hi,"empty barrier")
            solid.update((x,int(row)) for x in range(lo,hi+1))
    require(len(room)==38 and len(solid)==3179,"cut inventory")
    return room,solid


def side(A,B,detail,source,solid,special):
    x,y,w,h=A
    bx,by,bw,bh=B
    lo=max(y,by)
    hi=min(y+h,by+bh+8)
    if special:
        # Separate 12z-to-12a impossibility from the ordinary sweep.
        return []
    if source["relaxedScript"]:
        return [[lo,hi]]
    left,right=detail["preHorizontal"]
    rise,fall=detail["riseAfterMain"],detail["fallAfterMain"]
    require(left<=x<=x+w<=right and rise>=15 and fall==11,"source envelope")
    require(bx>=x+w or bx+bw<=x,"overlapping rooms")
    if bx>=x+w:
        x0=right+8
        x1=max(x+w-4,bx-8)-4
    else:
        x0=min(x+3,bx+bw+7)-4
        x1=left-16
    # One witness in a row is enough to stop a full-width swept move.
    blocked={j for i,j in solid if x0<=8*i<=x1}
    return compact(f for f in range(lo,hi+1)
                   if any(j not in blocked for j in range((f-fall-1)//8,(f+rise)//8+1)))


def ray(y,rule,label):
    pos=y-24
    if label=="6zb":
        return pos-12-17*6-92
    if rule["relaxedScript"]:
        return -10**9
    budget=rule["budget"]
    for a,b in reversed(rule["liftBands"]):
        if pos<=a:
            continue
        gap=max(0,pos-b)
        if gap>budget:
            break
        budget-=gap
        pos=a
    return pos-budget


def roof(label,board,rooms,solid,r):
    x,y,w,h=board
    rise=r["rise"]
    require(r["nearBand"]==[y+1-rise,y+7+rise] and r["minUpFoot"]==y+3-rise and
            all(t>=y+6 for _,_,t in r["inlets"]) and
            (r["anchorFloor"] is None or r["anchorFloor"]-rise>y+6),"roof premises")
    lo=x-16
    hi=x+w+16
    j0,j1=r["nearBand"]
    def free(c,j,radius=4):
        return all((i//8,j//8) not in solid for i in range(c-radius,c+radius))
    def air(c,j):
        return (any(free(c,t,3) for t in range(j-1,j+2)) if label=="1"
                else free(c,j))
    points={(i,j) for i in range(lo,hi+1) for j in range(j0,j1+1) if air(i,j)}
    reach={(i,j) for i,j in points if j>=y-1 and x-6<=i<=x+w+6}
    scan=list(reach)
    passed=set()
    for i,j in scan:
        zone=-1 if i<lo+6 else 1 if i>hi-6 else 0
        if zone and zone not in passed:
            passed.add(zone)
            other={p for p in points if (p[0]<lo+6 if zone<0 else p[0]>hi-6)}
            scan.extend(other-reach)
            reach.update(other)
        for a in range(i-5,i+6):
            for b in range(j-2,j+3):
                if (a,b) in points and (a,b) not in reach:
                    reach.add((a,b))
                    scan.append((a,b))
    closed=[tiles(i-8,j0,16,j1-j0+1)<=solid for i in (x,x+w)]
    extra=set()
    if not closed[0] and any(i<=x+4 for i,_ in reach):
        extra.add(x+4)
    if not closed[1] and any(i>=x+w-4 for i,_ in reach):
        extra.add(x+w-4)
    require(sorted(extra)==r["admittedExtra"] and closed==r["edgeCurtains"],"rim")
    columns=set()
    target=set()
    for j in range(y+3-rise,y+7):
        legal=extra|{i for i in range(x+4,x+w-3)
                     if ((i,j-1) in reach or (label=="1" and (i,j-2) in reach))
                     and free(i,j-1)}
        columns.update(legal)
        for c in legal:
            for t in range(math.floor(j-18.5),min(y-12,j-15)+1):
                choices={k for k,(l,p,a,b) in rooms.items() if l<=c<l+a and p<=t<p+b}
                require(choices or j>y+3,"escape from ceiling")
                target.update(choices-{label})
    require(compact(columns)==r["upFloorXRanges"] and sorted(target)==r["targets"],
            "upper gap "+label)
    return target


def projected(src,land):
    rooms,solid=projection_input(src)
    graph={}
    rows={}
    for n,a in rooms.items():
        x,y,w,h=a
        top=land["roof"][n]
        rule=land["priceRules"][n]
        if top["ok"]:
            require(top["rise"]==rule["budget"]+(6-rule["body"]),"rise envelope")
            up=roof(n,a,rooms,solid,top)
        else:
            up=None
        q=ray(y,rule,n)
        allow=set()
        for name,b in rooms.items():
            if n==name:
                continue
            xb,yb,wb,hb=b
            if y<yb+hb and yb<y+h:
                s=side(a,b,land["sourceBeforeH"][n],rule,solid,(n,name)==("12z","12a"))
                rows[n+">"+name]=s
                if any(high>=q for _,high in s):
                    allow.add(name)
            if x>=xb+wb or xb>=x+w:
                continue
            if yb<y and max(q,yb+12)<=min(y+8,yb+hb+20):
                if (up is None or name in up) and (name!="end" or (n=="12a" and q<=-3019)):
                    allow.add(name)
            if y+h<yb+hb:
                allow.add(name)
        graph[n]=sorted(allow)
    require(rows==land["allowedSideFeet"],"side rays")
    return graph


def west(src):
    rooms,solid=projection_input(src)
    x,y,w,h=rooms["11"]
    # Even omitting interior walls must leave the same west component.
    allowed=tiles(x,y-32,w,h+45)-solid
    first=(3401//8,-2422//8)
    require(first in allowed,"west sample")
    reached={first}
    queue=[first]
    for a,b in queue:
        for p in ((a-1,b),(a,b-1),(a+1,b),(a,b+1)):
            if p in allowed and p not in reached:
                reached.add(p)
                queue.append(p)
    t=certificate("bubblegate")["west"]
    l,r=t["rimYSpan"]
    near=tiles(x,l,24,r-l+1)-solid
    left=tiles(x,l,8,r-l+1)-solid
    require(near<=reached and sorted(8*j for _,j in left)==t["throughRimRows"],"11z rim")
    edge=max(8*(i+1) for i,j in reached)
    _,(a,ya),(b,yb)=src["westRespawns"]
    require(ya==yb and a+b==2*t["eastRespawnBisector"] and
            len(reached)==t["westAirCells"] and edge==t["westRegionRightEdge"] and
            edge<t["eastRespawnBisector"], "chamber partition")
    fractional(src,rooms,solid,allowed,reached)
    return len(reached),edge


def split(graph):
    result={}
    for v in (set(graph)-{"11"})|{"11:W","11:E"}:
        n=v.split(":")[0]
        fresh={"1"}
        for t in graph[n]:
            if ((n=="10" and t=="10a") or (v=="11:W" and t in {"10a","12","12z"})
                    or (v in ("11:E","11z") and t=="12z")):
                continue
            if t!="11":
                fresh.add(t)
            elif n in ("10","11z"):
                fresh.add("11:W")
            elif n=="10a":
                fresh.add("11:E")
            else:
                fresh.update({"11:E","11:W"})
        result[v]=sorted(fresh)
    return result


def check():
    g=doc("data/doors.json")
    src=doc("data/port-slices.json")
    land=certificate("landmarks")
    adj=projected(src,land)
    require(adj==g["projection"]==land["projection"], "projection")
    sides=split(adj)
    require(sides==certificate("bubblegate")["cut"]["adj"],"two chambers")
    sides["end"]=[]  # The first D is the terminal for this part of the proof.
    require(sides==g["chambers"],"door stops")
    return len(adj),sum(map(len,adj.values())),west(src)

def owners(rooms,c,t):
    return {k for k,(x,y,w,h) in rooms.items() if x<=c<x+w and y<=t<y+h}


def foot_scan(label,rooms,solid,air,maximum,receiver,west=None):
    """Hold floor(x) fixed. For each ceil(y), check both possible heights."""
    x,y,w,h=rooms[label]
    count=queries=0
    cols=set()
    for c in range(x+4,x+w-3):
        for j in range(y+h+1,y+h+maximum+1):
            core=tiles(c-4,j-6,8,6)
            if (west is not None and not core<=west) or core&solid:
                continue
            for height in (6,11):
                bottom=math.floor(j-1-height/2+12)
                highest=math.floor(j-height/2+12)
                require(all(owners(rooms,c,p)=={receiver} for p in range(bottom,highest+1)),
                        "ambiguous downward owner "+label)
                require(tiles(c-4,j-height+4,8,height)<=air,"unwitnessed free descent")
                queries+=highest-bottom+1
                count+=1
                cols.add(c)
    return compact(cols),count,queries


def fractional(src,rooms,solid,field,west_air):
    """Rebuild the fractional checks used when pricing 11z and both 11s."""
    air={(i,int(j)) for j,spans in src["empty"].items() for a,b in spans for i in range(a,b+1)}
    require(not air&solid,"contradictory geometry")
    c=certificate("bubblegate")
    west_c=c["west"]
    ten=c["tenRight"]
    tape=c["tape"]
    L,T,W,H=rooms["11"]
    v0,v1=tape["curveCheckedFoot"]
    require(west_c["rimYSpan"]==[v0-27,v1+30] and
            tape["curveWriteX"][1]+6<L-4,"overlong planted path")
    require(tiles(*tape["preHWall"])<=solid,"missing tape curtain")
    zx,zy,zw,zh=rooms["11z"]
    side={n for n,(a,b,w,h) in rooms.items() if n!="11z" and max(b,zy)<min(b+h,zy+zh)}
    require(side=={"11"} and L+24<rooms["12"][0] and
            v0-18>=rooms["12z"][1]+rooms["12z"][3],"late clamp")
    require(tape["unwrittenMinFoot"]-18==tape["unwrittenMinLookup"] and
            min(tape["unwrittenMinLookup"],v0-18)>rooms["12z"][1]+rooms["12z"][3],
            "upper lookup")
    cols,count,queries=foot_scan("11",rooms,solid,air,12,"10",west_air)
    require(queries==2*count,"west fractional endpoints")
    require(cols==west_c["westDownX"] and count==west_c["westDownPhaseProbes"],"west probes")
    probes=0
    for lo,hi in cols:
        for x in range(lo,hi+1):
            for j in range(-2426,-2419):
                core=tiles(x-4,j-6,8,6)
                require(core<=west_air and core<=air,"west start")
                probes+=1
    require(probes==west_c["westUpstreamStartCores"],"truncated basin")
    seed=(3710//8,-2422//8)
    require(seed in field,"east sample")
    east={seed}
    todo=[seed]
    for i,j in todo:
        for unit in ((i-1,j),(i+1,j),(i,j+1),(i,j-1)):
            if unit in field and unit not in east:
                east.add(unit)
                todo.append(unit)
    require(not east&west_air,"joined basins")
    top=set()
    probes=0
    for x in range(L+4,L+W-3):
        for j in range(T-11,T+7):
            if not tiles(x-4,j-1,8,1)<=east:
                continue
            for h in (6,11):
                if j-1-h/2>=T:
                    continue
                lo=math.floor(j-1-h/2-12)
                hi=min(T-12,math.floor(j-h/2-12))
                for k in range(lo,hi+1):
                    require(owners(rooms,x,k)=={"12"},"east exit")
                    probes+=1
                top.add(x)
    require(compact(top)==west_c["first12FloorX"] and
            probes==west_c["eastUpPhaseProbes"],"first 12 probes")
    x,y,w,h=rooms["10"]
    require(ten["firstDownFootOverrun"]==ten["bodyDownBeforeMain"]+6==11,
            "bottom edge budget")
    # BubbleGate reported bodies for 11, but individual lookup points for 10.
    cols,count,queries=foot_scan("10",rooms,solid,air,11,"9b")
    require(cols==ten["downColumns"] and count==726 and
            2*count==queries==ten["downProbes"],"10 bottom")
    require(ten["rightShield"]==[x+w-8,y-24,16,h+32] and
            ten["nearBottomRims"]==[[x-8,y+h-26,16,34],[x+w-8,y+h-26,16,34]]
            and src["tenRespawnMax"]<=x+w-4,"10 extent")
    for region in [ten["rightShield"],ten["carEjectionShield"],*ten["nearBottomRims"]]:
        require(tiles(*region)<=solid,"unblocked east or bottom edge")
