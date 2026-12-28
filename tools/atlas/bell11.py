"""11 east: chamber separation, sensor epoch, pressure wires, split debt.

The independent 41-day static guard is deliberately used for a weaker
short-revisit inequality than the historical 86. Nothing is repriced
on the strength of a single player trajectory.
"""
from __future__ import annotations
from collections import Counter,deque
from fractions import Fraction
from functools import lru_cache
import struct

from . import frozen11,spool10
from .crystal10 import elapsed
from .stone12 import calY
from .chain import certificate,doc
from .store import raw,require as need,sha
from .receiver import DT


def stage(packages):
    source=packages["vernier11"]["tasks"]["root"]["inputs"]["g"]
    old=certificate("harp11")["grid"]
    need(source["id"]==old["grid"] and
         all(t["inputs"]["g"]==source for k in ("harp11","vernier11")
             for t in packages[k]["tasks"].values()),"mixed board")
    o=old["objects"]
    need([p for p in o if not p[0].startswith("spikes")]==[
         ["strawberry",3616,-2464,0,0],["jumpThru",3704,-2432,24,0],
         ["spring",3672,-2456,0,0],["zipMover",3736,-2560,16,32],
         ["crumbleBlock",3656,-2616,40,0]],"11 mechanism")
    need(["spikesUp",3736,-2560,16,0] in o and
         certificate("cleft11")["environment"]["real"][-1]==
         ["zipMover",3736,2560,16,32,[[3736,-2624]]],"moving cap")
    rows=raw(source).decode("ascii").splitlines()
    spikes=[[x-3408,y+2696-3,w,3]for t,x,y,w,h in o
            if t=="spikesUp" and x!=3736]
    need(int(rows[0])==9 and [list(map(int,x.split()))for x in rows[1:10]]==spikes,
         "fixed hazards")
    cells={}
    for grid,a,b in ((rows[10:],423,-340),(spool10.terrain()[0],455,-306)):
        need(len(grid)==(47 if a==423 else 39) and
             all(len(row)==62 and set(row)<={"0","1"}for row in grid),"11 extent")
        for i,row in enumerate(grid):
            for j,v in enumerate(row):
                need(cells.setdefault((a+j,b+i),int(v))==int(v),"10a/11 overlap")
    return cells


def clear(c):
    @lru_cache(maxsize=250000)
    def fits(x,g,h=6):
        return not any(c[i,j]for i in range((x-4)//8,(x+3)//8+1)
                         for j in range((-g-h)//8,(-g-1)//8+1))
    return fits


def placements(fits):
    h=certificate("harp11")["grid"]
    lo=range(3708,3725)
    for size in (6,11):
        for g in range(2370,2432):
            need([x for x in range(3652,3749)if fits(x,g,size)]==list(lo),
                 "side of inlet")
        for g in range(2401,2417):
            need([x for x in range(3676,3989)if fits(x,g,size)]==list(lo),"top of 10a")
        need(not any(fits(x,g,size)and not fits(x,g-1,size)
                     for x in range(3676,3989)for g in range(2370,2416)),"old floor grace")
    choices=(3400,3720,3568)
    need(all(min(choices,key=lambda p:(x-p)**2)==3720 for x in lo),"spawn")
    rects=[[20,243,2579,2583],[141,163,2584,2615],[221,243,2396,2583],
           [0,19,2580,2680],[45,59,2619,2680],[341,348,2396,2680]]
    need(h["rects"]==rects,"cut positions")
    for a,b,p,q in rects:
        need(not any(fits(x+3408,g) for x in range(a,b+1)for g in range(p,q+1)),
             "room gap")
    need([x for x in range(20,341)if any(fits(x+3408,g)for g in range(2674,2681))]
         ==list(range(28,45)) and 2*2674+11<5360<2*2675+11,"upper slot")
    for height in range(2507,2520):
        mouth=[x for x in range(3652,3749)if fits(x,height)]
        need(mouth==list(range(3660,3669))+
             (list(range(3732,3749)) if height>=2512 else []),"lower gap")
    need(h["lip"]==list(range(3660,3669)) and
         all(not fits(x,g)for x in range(3725,3749)for g in range(2401,2512)),
         "clamp")
    n=0
    for roof in range(2560,2625):
        for x in range(3732,3749):
            for height in (6,11):
                start=roof if x>3732 else roof-32-height+1
                need(all(fits(x,g,height)for g in range(start,roof+1)),"rider contact")
                n+=1
    need(n==h["sweep"]==2210,"number of contacts")
    return n


def corners(cells,fits):
    rows=[]
    for y in range(-2560,-2625,-1):
        count=closed=0
        for direction,x in ((1,3732),(-1,3756)):
            ray=x+4 if direction==1 else x-5
            def is_air(j):
                return not cells[ray//8,j//8] and not (3736<=ray<3752 and y<=j<y+32)
            for h in (6,11):
                for foot in range(y+1,y+32+h):
                    if not fits(x,-foot,h) or not fits(x,1-foot,h):
                        continue
                    count+=1
                    def slip(a):
                        return is_air(foot-h+4+a) and is_air(foot-h+2*a)
                    if not slip(0):continue
                    mid=x+direction*8
                    need(mid+4>3736 and mid-4<3752 and foot>y-3 and foot-h<y and
                         slip(-1),"new follow pointer")
                    closed+=1
        rows.append([count,closed])
    need(rows==certificate("cleft11")["environment"]["phase"]==[[79,7]]*65,
         "pointer count")
    return sum(n for n,_ in rows)


def trigger(fits):
    q=certificate("vernier11")["physics"]
    spring=q["spring"]
    touch=[(x,y)for x in range(237,291)for y in range(225,256)
           if x+4>256 and x-4<272 and y-2>234 and y-6<240 and fits(3408+x,2696-y)]
    need(touch==[(x,y)for x in range(253,276)for y in range(237,241)] and
         len(touch)==spring["hits"] and spring["cols"]==[253,275],"spring")
    need(all(fits(x+3408,2696-y,h)==(y<=240)
             for x in range(253,276)for y in range(233,251)for h in (6,11)) and
         spring["depths"]==[6,11]and spring["bracket"]==[233,234,235],"spring clearance")
    area=sum(fits(x,g,11)for x in range(3732,3749)for g in range(2512,2625))
    need(area==spring["noCrush"]==17*113,"crush")
    taps=[0,0]
    for x in range(240,298):
        for y in range(66,110):
            for h in (6,11):
                def overlap(dx,dy):
                    return x+4>248+dx and x-4<288+dx and y>80+dy and y-h<88+dy
                if overlap(0,0):continue
                if overlap(0,-1):
                    need(y==80 and 244<x<292,"top")
                    taps[0]+=1
                if overlap(-1,0)or overlap(1,0):
                    need(x in (244,292) and 80<=y<=100,"face")
                    taps[1]+=1
    need(taps==q["hits"]==[94,62],"sensor faces")
    return taps

def motor():
    base=certificate("harp11")["chronology"]
    timing=certificate("vernier11")["physics"]
    u={}
    for t,n in ((.16,10),(.2,12),(.25,15),(.4,24),(.5,30),(2,120)):
        clock=elapsed(t)
        need(len(clock)==n+1 and clock[-1]<=0<clock[-2],"timebase")
        u[str(t)]=[clock[0],clock[-2],clock[-1],n]
    need(timing["timers"]==u,"duration")
    s=calY(64)
    need(s==certificate("spout")["motors"]["64"] and s["high"]==s["low"],
         "rail endpoints")
    paid=[]
    for d in range(78):
        phase=min(30,max(0,d-8))
        paid.append([d,phase,s["high"][phase],min(s["speed"][phase],130) if 8<d<=38 else 0])
    early=[(int((i*105+(i+1)*40)*DT*10000+2)+5000)//10000 for i in range(5)]
    slope=[sum(2*325*6+492*i for i in range(1,j+1))for j in range(1,19)]
    need(dict(tick=str(Fraction(DT)),decrement=elapsed(.1),stop=len(elapsed(.5))-1,
              phase=paid,prior=early,unit=slope,guard=2886)==base and
         timing["motor"]==paid and paid[11][2]==1 and paid[10][2]==0,"phase")
    need(60-50+1<=12 and 60-3+1<=12*3+24 and 70+120>138,"crumble cycle")
    return s


def margin():
    rows=[]
    for n in range(68,88):
        t=max(0,n-67-10)
        # Find the last speed satisfying *all* earlier strict inequalities.
        def eligible(s):
            return all((302-44-8*d)*72000 > 148*d*(2*s+246*(d+1))
                       for d in range(1,t+1))
        left,right=1950,30000
        need(eligible(left),"late displacement")
        while right-left>1:
            m=(left+right)//2
            if eligible(m):left=m
            else:right=m
        rows.append([n,t,left])
    need(rows==certificate("vernier11")["physics"]["guard"] and
         319-6>302 and 324-319==5 and 321+3+4==328 and 38+30==68,"late guard")
    return {n:u for n,_,u in rows}


PACKET=struct.Struct("<iQ16h16B")
SLICES={"ordered":[(53,57),(58,58),(59,60),(61,67)],"XA":[(68,109)],"XB":[(53,83)]}


def count_envelopes(stream,windows):
    freq=Counter()
    for date,key,*v in PACKET.iter_unpack(stream):
        x=key&511
        y=(key>>9&255)+(key>>61&1)*256
        need(v[17]==0 and v[26] in (0,1) and x<=340 and
             (x==324 and 137<=y<=178 or 325<=x and y==136),"sensor position")
        freq[date,v[26]]+=1
    def dates(flag):return min(t for t,d in freq if d==flag)
    out=[[lo,hi,*[sum(freq[t,d]for t in range(lo,hi+1))for d in (0,1)]]
         for lo,hi in windows]
    return dict(total=sum(freq.values()),first=min(dates(0),dates(1)),
                charged=dates(1),windows=out)


def intakes(pkgs):
    expected=certificate("vernier11")["first"]
    out={}
    for name,intervals in SLICES.items():
        k="vernier11" if name=="ordered" else "harp11"
        stream=raw(pkgs[k]["tasks"][name]["outputs"]["g.arm"])
        need(len(stream)%60==0 and PACKET.size==60,"wire layout")
        out[name]=count_envelopes(stream,intervals)
    need(out==expected,"calendar changed")
    z=out["ordered"]
    need(z["first"]==53 and z["charged"]==58 and
         sum(p+q for _,_,p,q in z["windows"])==z["total"]==21571 and
         out["XB"]["first"]==53 and out["XA"]["first"]==51,"date range")
    return out


def settled(jobs):
    # The final column is a cumulative value, the second is not.
    ref=certificate("vernier11")["runs"]["consumed"]
    for k,start in (("early",39),("late",39),("rebate",70),("unfolded",None)):
        task=jobs[k]
        src=raw(task["kernel"]).decode()
        report=raw(task["ledger"]).decode().splitlines()
        z=[[int(v) for v in line.split()]for line in report if line[:1].isdigit()]
        need([sum(row[1]for row in z),z[-1][19],int(report[-1].split()[1])]==ref[k],
             "count aggregation "+k)
        if start is not None:
            words=6 if k=="rebate" else 8
            need(all(not r[19]for r in z if r[0]<=start) and z[-1][19]>0 and
                 all(word in src for word in (
                 "v.join(b);",f"static_assert(sizeof(Sky)=={words*8}&&",
                 f"return bit_cast<array<uint64_t,{words}>>(v)==bit_cast<array<uint64_t,{words}>>(*this);",
                 "e.date<day&&e.id==k","if(e.cap.covers(a))",
                 f"if(day>={start}&&seen.settled(k,z.a))continue;",
                 f"day=={start}?stopAt:day")),"premature subsumption "+k)
        else:
            need("seen.settled(" not in src and z[-1][19]==0,"control has subsumption")
    need(ref["unfolded"][2]>ref["rebate"][2],"control count")
    return ref["unfolded"][2]-ref["rebate"][2]


def evidence():
    # Historical counterexample only; never used to lower a price.
    e=certificate("vernier11")["counterexample"]
    p,q,r,s=e["samples"]
    need(len(e["interfaces"][0])==38 and e["interfaces"][0]==e["interfaces"][1]
         and p["body"]==q["body"] and p["car"]==q["car"] and
         p["card"]["climbNoMoveTimer"]!=q["card"]["climbNoMoveTimer"] and
         q["t"]-p["t"]==s["t"]-r["t"]==2 and
         r["body"][3]==-160 and s["body"][3]==-186.2353 and
         s["card"]["lastLiftSpeed"][1]==-26.2353,"discarded phase")

LIVE=(("early","ordered",53,57,0),("rare","ordered",58,60,0),
      ("last","ordered",61,67,0),("late","XA",68,109,0),
      ("again","XB",53,83,26))
STATIC="root reach flank slot lift tablet minute arc joist slope apex bound peg attic".split()


def static(jobs,cases):
    previous=None
    for k in STATIC:
        j=jobs[k]
        a=cases[k]
        need(j["days"]==a["n"]==138 and a["prior"]==previous and
             (j["role"],a["summary"]["terminal"]==0)==
             (("closed",True) if k=="attic" else ("colour",False)),
             "static alarm "+k)
        if previous:
            need(j["inputs"]["keep"]==jobs[previous]["inputs"]["test"],
                 "static projection")
        previous=k
    for k in ("rebate","unfolded"):
        need(cases[k]["n"]==jobs[k]["days"]==112 and jobs[k]["role"]=="closed" and
             cases[k]["summary"]["terminal"]==0,"static restart")
    return min(cases["attic"]["n"]+1,26+cases["rebate"]["n"]+1)


def firsts(jobs,cases,stats,curve,guard):
    # For each row the earliest time gives the most future, not the
    # latest possible destruction date. Keep these directions separate.
    amounts=[]
    money={}
    intake={0:53,26:53}
    miles=",".join(map(str,curve["high"]))
    rates=",".join(map(str,curve["speed"]))
    for label,group,low,top,paid in (*LIVE,("newborn",None,110,130,0)):
        j=jobs[label]
        dst=cases[label]
        n=j["days"]
        code=raw(j["kernel"]).decode()
        scope=f"origin={low},latest={top},miles[]={{"+miles+"},rates[]={"+rates+"};"
        need(scope in code and n==dst["n"] and dst["summary"]["terminal"]==0 and
             j["role"]=="closed","motor scope "+label)
        if n>=68:
            k=39 if label in ("early","late")else 67
            need(f"x>=302&&day>={k}&&max(a.l,a.wl[0])>{guard[n]}"in code,"late range")
        if group:
            need(intake[paid]==low,"date gap")
            intake[paid]=top+1
            w=stats[group]["windows"]
            view=[item for item in w if item[0]>=low and item[1]<=top]
            need([i for l,r,p,q in view for i in range(l,r+1)]==list(range(low,top+1)),
                 "missing handoff dates")
            total=sum(p+q for l,r,p,q in view)
            amount=sum(q for l,r,p,q in view)
            sale=dst["extra"]
            need(sale["owner"]==group and sale["window"]==[low,top] and
                 total==sale["seeds"]==int(raw(j["ledger"]).splitlines()[0].split()[1]),
                 "first-event totals")
            amounts.append([total,amount])
        else:
            need(n==29 and all(ready+levy==110 for levy,ready in intake.items()) and
                 "for(int x=324;x<=340;x++)for(int y=136;y<=178;y++)"in code and
                 "if(x!=324&&y!=136)continue;"in code and
                 int(raw(j["ledger"]).splitlines()[0].split()[1])==38704,
                 "any late starter")
        money[label]=low+paid+n+1
    need(amounts==[[1853,0],[3083,1047],[16635,8491],[311437,69932],[127062,29605]]
         and money==dict(early=139,rare=139,last=139,late=139,again=139,newborn=140),
         "misaligned dates")
    return amounts,min(money.values())


def back(adj,curve):
    # All possible detours before first 12. Free returns do not count
    # as a transition but change the following chamber to '1'.
    seen=set()
    frontier=deque([("11:E",0)])
    precede=set()
    pairs=set()
    while frontier:
        x,d=frontier.popleft()
        if (x,d) in seen:continue
        seen.add((x,d))
        for y in adj[x]:
            if y=="12":
                precede.add((x,d))
            else:
                if y=="11:E" and d<=1:pairs.add((x,d))
                frontier.append((y,min(3,d+int(y!="1"))))
    need(precede=={("11:E",0),("11:E",2),("11:E",3)} and pairs=={("10a",1)}
         and {x for x,n in seen if not n and "10a"in adj[x]}=={"11:E"},
         "uncovered return")
    # Arbitrary lower re-entry: 21 to the ridge and 11 more at the lip;
    # the observation at the slit may be the ridge read itself.
    need(2464+8*6==2512<2517 and curve["high"][4]==1 and
         2464+20*6+2*curve["high"][4]==2586<2616 and
         2619+10*5<2674,"last opening")
    any_return=min(21+11-1,26+5)
    # On the short branch we use only earliest CONTACT, not the old hot run.
    first=min(frozen11.dates(k,frozen11.data(k)[1]) for k in ("wide","respawn"))
    need(first==41 and 28<first,"premature heat")
    left=58-first
    index=left-6  # grant two phases more than the forward calendar
    need(index==11 and all(0<=v<=10 for v in curve["high"][:index+1]),"early credit")
    peak=2562+left*5+2*curve["high"][index]
    need(peak==2667<2675,"unpriced early exit")
    colder=first+left+1
    bills=[28+80+any_return,80+colder,3*37+any_return]
    need(bills==[139,139,142],"rewind")
    return bills


def check(packages):
    cells=stage(packages)
    fits=clear(cells)
    geo=[placements(fits),corners(cells,fits),*trigger(fits)]
    curve=motor()
    guard=margin()
    receipts=intakes(packages)
    jobs=packages["vernier11"]["tasks"]
    cases=certificate("vernier11")["runs"]["cases"]
    labels,hot=firsts(jobs,cases,receipts,curve,guard)
    plain=static(jobs,cases)
    turns=back(doc("data/doors.json")["chambers"],curve)
    overall=min(hot,plain,*turns)+40
    need(overall==doc("data/ledger.json")["payments"]["upstream"]["chamber"]==179,
         "chamber charge")
    return dict(shape=geo,submitted=settled(jobs),aligned=labels,
                direct=[hot,plain],loops=turns,charge=overall)
