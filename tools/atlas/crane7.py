"""From 6c to the two high entrances: terrain, deadlines, shutter clock.
The motor/death implications are in book/viaduct.md. A high speed sample
is not assumed to be an available wall deposit after a transition.
"""
import functools
from functools import cache,lru_cache
from bisect import bisect_right
import math
import struct

from .chain import certificate as cert,doc
from .layers import parse
from .stone12 import calY
from .store import raw,require as need,manifests


@cache
def board():
    cells={}
    for k,tag,a,b in (("derrick7","phaseW",311,-214),("ramp8","stoneN",331,-239)):
        m=manifests()[k]["tasks"][tag]
        rows=raw(m["inputs"]["g"]).decode("ascii").splitlines()
        grid=rows[1+int(rows[0]):]
        need(len(grid)==39 and all(len(s)==62 and set(s)<={"0","1"} for s in grid),"terrain")
        for j,s in enumerate(grid):
            for i,c in enumerate(s):
                need(cells.setdefault((a+i,b+j),int(c))==int(c),"inconsistent overlap")
    more=doc("data/upper-cuts.json")
    count=0
    for j,z in more["bands"].items():
        for l,u,bit in z:
            need(l<=u and bit in {0,1},"invalid gate band")
            for x in range(l,u+1):
                p=x,int(j)
                need(p not in cells,"nonminimal slice")
                cells[p]=bit
                count+=1
    need(count==more["count"]==1063,"incomplete cuts")
    ports=doc("data/port-slices.json")
    for kind,bit in (("empty",0),("solidCuts",1)):
        for j,spans in ports[kind].items():
            for l,r in spans:
                for i in range(l,r+1):
                    need(cells.get((i,int(j)),bit)==bit,"seam conflict")
    return cells


def solid(i,j):
    need((i,j)in board(),("untested cell",i,j))
    return board()[i,j]


@cache
def atW(x,g,h=6):
    return not any(solid(i,j)for i in range((x-4)//8,(x+3)//8+1)
                   for j in range((-g-h)//8,(-g-1)//8+1))


def band(F,x0,x1,g0,g1):
    return [g for g in range(g0,g1+1) if any(atW(x,g) for x in range(x0,x1+1))]


def rims7():
    # The first otherwise blocked pixel of an ascending vertical axis.
    r=set()
    for h in range(1556,1669):
        for size in (6,11):
            if (h+size-1)%8:
                continue
            for x in range(2540,2853):
                if atW(x,h,size) or not atW(x,h-1,size):
                    continue
                if any(atW(x+i,h,size) for i in range(-5,6)):
                    r.add(h)
                    break
    return [1000*k for k in sorted(r)]


@cache
def rims(k):
    need(k==7,"height domain")
    return rims7()


goal={7:1666500}
states=tuple((p,c)for p in range(12)for c in range(2))


def reset(h,k):
    if k==7:
        return max(h,min(1592000,((h+500)//1000)*1000))
    return max(h,1872000) if h>=1871500 else h


def pay(h,k):
    if k==7:return min(h,1592500)
    return min(h,1872500) if h>=1871500 else 0


def ceilstep(h,k):
    a=rims(k)
    i=bisect_right(a,h+500)
    rounded=max(h,min(1555000,((h+500)//1000)*1000)) if k==7 else h
    return max(rounded,a[i-1]) if i else rounded


def corner(h,k):
    top=1592000 if k==7 else 1872000
    if k==88 and h<top-4500:return 0
    return min(top+500,h+4001)


def nextval(h,k,phase,stock):
    a=reset(h,k)
    if phase>=10:return ceilstep(a+2667,k)
    u=max(corner(a,k),ceilstep(a+(2830 if stock else 4001),k))
    return u


def edges(v,k):
    p,c=v
    for refill in range(1 if c or p<5 else 2):
        new=c or refill
        yield (min(11,p+1),new),refill,0
        if new and p==11:yield (0,0),refill,1


def step(h,k,v,refill,cast):
    if refill:h=pay(h,k)
    if h<=0:return 0
    if cast:return reset(h,k)
    return nextval(h,k,v[0],v[1] or refill)


@lru_cache(None)
def inverse(k,n):
    if n==0:return {v:goal[k]for v in states}
    child=inverse(k,n-1)
    payback={}
    for v in states:
        r=goal[k]
        for w,j,d in edges(v,k):
            lo,hi=0,r
            while lo<hi:
                mid=(lo+hi)//2
                if step(mid,k,v,j,d)>=child[w]:hi=mid
                else:lo=mid+1
            r=min(r,lo)
        payback[v]=r
    return payback


def request7(T):
    # day t corresponds to the end of the t-th paid update, incl a possible reload cost.
    turn=[min(inverse(7,min(n,49)).values()) for n in range(T)]
    cells=[0 if x<=1500000 or n>49 else (x+499)//1000 for n,x in enumerate(turn)]
    return list(reversed(cells))


def maxD(t):
    # Number of days since a possible first downward displacement,
    # with 1 for the day of that displacement. The first three steps
    # are 0,0,1 (integer); a wait can never put the stone farther.
    if t<=0:return 0
    return math.floor(sum(min(j*500*.016667,160)*.016667 for j in range(1,t+3))+.502)


def decFloat(x):
    return struct.unpack('<f',struct.pack('<f',x))[0]


def profileD(p='.0166667',g=500):
    f=decFloat
    dt=f(float(p))
    row=[]
    b=c=d=0
    for i in range(47):
        b=min(160,f(b+f(g*dt)))
        c=f(c+f(b*dt))
        u=round(c);d+=u;before=c;c=f(c-u)
        need(0<=u<=3 and abs(c)<=.5,'integer descent')
        row.append([b,before,d,c])
    return row


def returnD(z):
    # Reindex the already proved 11-date motor bill from the first 1726.
    cost=[46+1,46+1,39+1+26]
    need(1725+5+1+6*5<1774 and 1725+5+1+6*5<1790,'free wedge')
    need(26+40>=65,'reset')
    need(6+1+15>17,'still rock')
    rows=[]
    for i,(t,dx,pre,post,e)in enumerate(z['tower']):
        day=i+7
        need(day==t-38 and pre==1774+dx*2+5*i+(e-int(pre>=1837))and post==pre+int(pre>=1837)+5,'carry')
        need(pre<1850 and post<1856,'end')
        rows.append([day,dx,pre,post])
    need(rows[-1]==[17,11,1847,1853]and min(cost)+18==65,'passage')
    return dict(earliest=cost,tail=rows,total=65)


def inverseD():
    gs=cert('chute7')['calendar']['matrix']
    need(gs==[[inverse(7,j)[v] for v in states]for j in range(50)],'Chute table')
    k=0
    for j in range(1,50):
        for v,h in zip(states,gs[j]):
            need(0<h<=1666500,'cap')
            for w,a,b in edges(v,7):
                need(step(h-1,7,v,a,b)<gs[j-1][states.index(w)],'back step')
                k+=1
    sets={}
    for cap in [89,92]:
        arr=request7(cap+1)
        for t,h in enumerate(arr):
            j=cap-t
            if h:need(j<=48 and (h-1)*1000+500<min(gs[j]) and min(gs[j])>1500000,'request')
            if t<41:need(not h,'no early height screen')
        sets[cap]=arr
    for a in sets.values():
        need(a[51]>=1527 and a[73]>=1602,'separated clocks')
    return dict(rows=gs,edges=k,bounds={str(k):v for k,v in sets.items()})


@functools.lru_cache(None)
def predicatesD(hi,v,y,ph):
    z,t=(96,32)if hi else (176,24)
    z+=v;t+=z
    a,b=[(-9,16),(-5,5),(-9,10)][ph]
    # Integer feet at z+1 .. t+h-1. A clipped empty interval has a
    # single code regardless of whether the rectangle lies above or below.
    def clip(lo,up):
        l=max(lo,a+y);u=min(up,b+y)
        return (l,u)if l<=u else None
    buckets=[clip(z+1,t+h-1)for h in (6,11)]
    if ph==2:
        if hi:buckets+=[clip(z+11,z+23+h)for h in (6,11)]
        else:buckets+=[clip(z+11,t+h-1)for h in (6,11)]+[clip(t+3,t+2+h)for h in (6,11)]
    return tuple(buckets)


def lineD(hi,v,y,ph):
    z,t=(96,32)if hi else (176,24)
    a,b=[(-9,16),(-5,5),(-9,10)][ph]
    r=y+b+1;l=y+a;u=z+v
    return (l<=u<=r or l<=u+t+11 and u+t+5<=r or ph==2 and l<=u+t+18 and u<=r)


def shapesD():
    count=keep=0
    for hi,h in [(False,14),(True,21)]:
        for y in range(256):
            for ph in range(3):
                prev=None
                for v in range(maxD(h)+1):
                    p=predicatesD(hi,v,y,ph)
                    if v==0 or lineD(hi,v,y,ph):
                        prev=p;keep+=1
                    need(prev==p,'missed '+str([hi,v,y,ph,prev,p]))
                    count+=1
    return [keep,count]


def phaseD():
    a=shapesD()
    # The “other” slab can be static in this time band. Direct transport
    # precedes the player update; a stored target may be remote.
    low=1688-1527;high=1688-1602
    need(low+3+4+5<176 and high+3+5<96,'ignored slab')
    need(high+3+4<96 and high+3+3<96,'horizontal and pull-in')
    need(158+8<172 and 242-8>228,'foot window')
    # Even before the next demand, an optional drop below the lower row
    # cannot be recovered by date 44. The lower slat requires g>=1461
    # before a boost. For five main steps even with a full five each
    # the first possible boost is the sixth; allow 1489 then.
    need(1440+4*5<1461 and 1440+7*5<1502 and 1489+2*5<1502 and request7(93)[44]>=1502,'early underflow')
    need(maxD(14)==19 and maxD(21)==37 and 176+24+11+19+3+3<=247,'shape')
    return dict(representatives=a,overlaps=[low,high],lower=[maxD(k)for k in range(15)],
        upper=[maxD(k)for k in range(22)])


def daily(a,cap=3170):
    v=[-10**9]*12
    for i,x in enumerate(a):
        j=min(11,i+1)
        v[j]=max(v[j],x+(4001 if i<10 else cap))
    v[0]=a[11]
    return v


def western():
    values=cert("derrick7")["physics"]["walls"]["west"]
    need(values["6c"] and {v["type"] for v in values["6c"]}<=
         {"spikesUp","spikesDown","dashBlock","spring"} and
         max(-v["y"] for v in values["6c"] if v["type"]=="spring")==1328,"late loan")
    boxes=doc("data/port-slices.json")["boxes"]
    need(boxes["7z"]==[2008,-1584,320,200] and boxes["8z"]==[2056,-1888,320,304]
         and boxes["s0"]==[1688,-1528,320,232],"side rooms")
    roof=cert("landmarks")["conditionedRoof"]["7z"]
    need(roof["ok"] and roof["upFloorXRanges"]==[[2164,2188]],"upper route")
    eggs=values["7z"]
    need(set(u['type']for u in eggs)=={'refill','jumpThru','dashBlock','spikesUp'},'7z')
    need([(u['x'],-u['y'],u['width'])for u in eggs if u['type']=='jumpThru']==[(2272,1416,16),(2232,1520,16)],'boards')
    brick,=[u for u in eggs if u['type']=='dashBlock']
    need((brick['x'],brick['y'],brick['width'],brick['height'])==(2160,-1592,32,24)and brick['attrs']['canDash'],'brick')
    need(all(solid(x,-h) for x in list(range(267,270))+list(range(274,277)) for h in range(197,200)),'edge')
    F=None
    for x in range(2164,2189):
        for h in range(1579,1591):
            need((x-2168)**2+(h-1608)**2<(x-2368)**2+(h-1856)**2,'respawn')
    block=sorted([u['type'],u['x'],u['y'],u.get('width'),u.get('height'),u.get('nodes',[])]
                for u in values['8z']if not u['type'].startswith('spikes'))
    need(block==cert('spindle')['sections']['facts']['8z'],'old map')
    need(block==[['crumbleBlock',2200,-1680,24,None,[]],['crumbleBlock',2304,-1712,24,None,[]],
      ['fallingBlock',2280,-1816,24,16,[]],['jumpThru',2160,-1608,32,None,[]],
      ['jumpThru',2312,-1856,24,None,[]],['zipMover',2216,-1768,16,32,[[2216,-1832]]]],'tower map')
    for x in range(2220,2237):
        for h in range(1768,1787):need(atW(x,h,11),'no solid wiggle')
    for x in range(2213,2220):
        for h in range(1739,1787):need(not atW(x,h),'west obstruction')
    need(band(F,2368,2375,1680,1880)==list(range(1856,1867)),'east')
    need(band(F,2316,2331,1371,1516)==list(range(1416,1435))and
        band(F,2477,2491,1275,1455)==list(range(1312,1371)),'return')
    return values
def red7():
    # H in milli-px. Allow every initial age.
    r=[[1440000]*12]
    def add(x):
        if x<1501000:return x
        return max(x,min(1521000,x+(1000 if x<1514000 else 6000)))
    while max(r[-1])<1557000:r.append(daily(list(map(add,r[-1]))))
    need(len(r)==31 and max(r[29])<1557000<=max(r[30]),'earliest contact')
    # First 5 reads from g=1562 on the rebound cannot reach 1579.
    after=[max(3170*d,(d-1)*4001) for d in range(6)]
    need(1562000+max(after)<1579000,'post')
    # An early rebuild after breaking it still pays the original break;
    # an earlier rebuild is a new start, no closer.
    need(26+12>36 and 1417000+12*5000<1579000,'rebuild')
    return dict(matrix=r,following=after,price=len(r)-1+6)
def red8():
    # 11 reads cannot start dash. No horizontal dash alignment through the low plate then.
    r=[[1590000]*12]
    for n in range(1,45):
        a=[max(x,min(1609000,x+(1000 if n<=11 or x<1602000 else 6000))) for x in r[-1]]
        r.append([max(a)+3170]*12 if n<=11 else daily(a))
    need(max(max(v)for v in r[:38])==1725740<1726000<=max(r[38])and
         1725+11==1768-32,'rider')
    need(max(r[44])==1752239,'body')
    early=calY(80)['high'][:14]
    need(early==[0,0,0,1,2,3,4,5,7,9,11,13,15,18],'stroke')
    need(all(a<=b for a,b in zip(early,early[1:]))and 1768+max(early)==1786,'zip')
    # Arrival or update after activation, generously allow phase 1 at 45.
    top=max(r[-1]);gift=0;lines=[]
    for j,x in enumerate(early[1:],1):
        pre=top+(j-1)*5000+2*x*1000+gift
        need(pre<1850000,'flat correction')
        if pre>=1837000:gift+=1000
        high=top+j*5000+2*x*1000+gift
        need(high<1856000,'aperture')
        lines.append([44+j,x,pre,gift,high])
    need(lines[-1][-1]==1855239 and max(h[-1]for h in lines[:5])<1789000 and
         50+11>57,'no descent cause')
    need(1610+23*5<1726 and 1610+31*5<1856 and 26+32==58,'rebuild lag')
    return dict(matrix=r,gains=lines,price=58)
def redbody():
    return dict(geometry=western(),brick=red7(),tower=red8())

def brick8():
    # The 6c arrival may keep a strong jump from a late vertical lift on the left.
    # Count 27 full-strength actions from then, not from the next transition.
    tests=[]
    for t in range(28):
        h=min(1440000,1380000+t*5000)
        trail=[h]
        for i in range(1,30):
            if h>=1501000:
                h=max(h,min(1521000,h+(7000 if h>=1514000 else 1000)))
            h+=5000 if i+t<=27 else 4001
            trail.append(h)
        need(h<1579000,'7z last')
        tests.append(trail)
    need(max(c[-1]for c in tests)==1577014 and 291-14*4<=240,'warm')
    need(26+4==30 and 1417+4*6<1579,'7z fresh')
    return tests


def tower8():
    # Use only the 44 initial steps without the car, not the tighter moving argument.
    blocks=red8()['matrix']
    need(len(blocks)==45 and max(blocks[37])<1726000<=max(blocks[38]),'onset 8z')
    r=calY(80)['high'][:11]
    need(r==[0,0,0,1,2,3,4,5,7,9,11]and max(blocks[44])<1774000,'phases')
    q=0;seq=[]
    for j in range(45,56):
        pre=1774+2*r[j-45]+5*(j-45)+q
        gift=int(pre>=1837)
        q+=gift
        top=pre+gift+5
        need(pre<1850 and top<1856,'upper slat')
        seq.append([j,r[j-45],pre,top,q])
    need(seq[-2:]==[[54,9,1837,1843,1],[55,11,1847,1853,2]] and
         max(max(v)for v in blocks)<1789000 and 45+15>55,'45..55')
    need(1610+22*5<1726 and 22+8==30 and 1610+29*5<1856 and 26+30==56,'8z fresh')
    return dict(matrix=blocks,second=seq)


def slotsD():
    F=None
    n=0;hits=[]
    # western() checks all nonscenery actors; the absence of a trigger
    # placing a new character in the shaft is a map premise.
    for g in range(1443,1467):
        for h in (6,11):
            gap=[x for x in range(2328,2649)if atW(x,g,h)]
            need(gap==list(range(2596,2613)),'high throat '+str([g,h]))
            ends=[x for x in gap if not atW(x+1,g,h)]
            hits.append(ends);n+=len(gap)
    need(hits==[[2612]]*len(hits) and 1451-5>=1443 and 2612-10==2512+90,'bank')
    # Continued solid-free strip and east wall for either body.
    need(all(atW(x,g,h)for x in range(2596,2613)for g in range(1421,1479)for h in (6,11)),'no last nudge')
    need(1443>1416+5*5 and 1451-1416>5*6,'no grace')
    m=western()
    overlap=range(-199,-170)
    wall=[(x,y)for x in (250,251,252,253)for y in overlap]
    need(all(solid(*v)for v in wall),'s0 full notch')
    need(1384-15-8>1360 and 1528+10<1592 and 2008+4<2032,'west lip')
    no=0
    for x in (2110,2358):
        for g in range(1560,1738):
            need(not atW(x,g),'8z entry wall')
            no+=1
    # 7: falling at most one slot into the previous lower band, no squeeze.
    need(all(atW(x,g,11)for x in range(2684,2741)for g in range(1418,1594)),'two moving columns')
    need(band(F,2368,2375,1550,1899)==list(range(1856,1867)),"tower terminus")
    return dict(rows=hits,cells=n,seal=len(wall),clamps=no,west=m,tower=tower8()["second"])


def warranty():
    m=cert("derrick7")["physics"]["actors"]
    vals=[];dt=decFloat(.0166667)
    for ini,cnt in ((.06,4),(.2,12),(.3,18)):
        t=decFloat(ini);q=[]
        while t>0:q.append(t);t=decFloat(t-dt)
        need(len(q)==cnt,'live age');vals.append(q)
    # First colour of this room: no springs, water, wind, holdables or external launch.
    need(m['actors']['Spikes']==[[2717,-1584,3,16],[2720,-1504,3,16],[2688,-1488,32,3]],'hurt')
    seq=profileD();need(m['clock']['trajectory']==[v[:3]for v in seq[:7]]and seq[2][2]==1 and m['clock']['wait']==12,'phase')
    need(all(v[2]<=maxD(j-1)for j,v in enumerate(seq)),'supremum')
    return seq,vals


def receipt(tasks):
    """Charge the first, last and rebuilt arrivals from different roots."""
    f=cert("derrick7")
    d=f["runs"]
    need(set(tasks)==set(d["cases"]) and len(tasks)==16,"Derrick inventory")
    gates=inverseD()
    seq,countdown=warranty()
    walls=slotsD()
    matter=f["physics"]
    need(seq==matter["trace"] and countdown==matter["countdowns"] and
         gates==matter["clock"] and phaseD()==matter["drops"] and
         walls==matter["walls"] and returnD(walls)==matter["payment"],"Derrick entrance")
    cap=0
    dates={}
    parents={"phaseA":"primeA","phaseW":"primeW","pivotA":"phaseA",
             "pivotW":"phaseW","shutter":"pivotW"}
    open_set=set(parents.values())
    for k,j in tasks.items():
        z=d["cases"][k]
        s=raw(j["kernel"]).decode()
        n=j["days"]
        need([z["n"],z["m"],z["prior"]]==[n,67,parents.get(k)]
             and j["kernel"]["id"]==z["code"] and j["ledger"]["id"]==z["report"]
             and j["args"]==["g",str(n),"67","0","test" if k in open_set else "-",
                              "keep" if k in parents else "-"],"frozen request")
        if k in parents:
            j0=tasks[parents[k]]
            need(j0["inputs"]["test"]==j["inputs"]["keep"] and
                 j0["inputs"]["g"]==j["inputs"]["g"] and n==j0["days"]==89,"wrong ancestor")
        need("exit(5);" in s and "if(support.empty()||parent)" in s,"alarm dropped")
        if k=="pivotA":
            need("a.attack=17;" in s and "for(int t:{0}){" in s,"A rights")
        if k=="shutter":
            need("a.wr[i]=(inlet&&x>=90)?HI:0;" in s,"W east debt")
        if not k.startswith("west"):
            t="92" if k.startswith("door") else "89"
            need("demand[]={"+",".join(map(str,gates["bounds"][t]))+"};" in s and
                 "if(h<demand[date])return;" in s,"reverse liability "+k)
        rows,summary=parse(raw(j["ledger"]),n)
        need(summary==z["summary"] and rows[0][1]>0 and
             bool(summary["terminal"])==bool(summary["tainted"])==(k in open_set),
             "unpaid engine output "+k)
        if k not in open_set:
            need(not any(v for c,v in summary.items() if c!="Cleared"),"marked exit "+k)
        cap+=summary["Cleared"]
        dates[k]=n+1
    need(cap==d["arcs"] and [dates[k] for k in ("touchA","touchW")]==[44,45],
         "drop availability")
    need([(dates["door"+k]+cost) for k,cost in zip("AWN",(0,0,26))]==[38,38,38] and
         [dates["west"+k]+cost for k,cost in zip("AWN",(0,0,26))]==returnD(walls)["earliest"],
         "first report")
    price=min(dates["pivotA"],dates["shutter"],26+dates["fresh"])
    need(price==90 and min(dates["westA"],dates["westW"])+18==65,
         "Derrick expected window")
    return cap,price
