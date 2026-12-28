"""Last two rooms: prove which time inequalities must coexist.

A proposed lower bound on the first approach is not a lower bound on
every retry or side entry. Check these prices and the return language
separately. We use only the topological and discrete camera rules of the
ordinary (no prior flight) branch.
"""
import collections
from fractions import Fraction as F
from functools import cache
from itertools import product
import math

from .chain import doc, certificate as cert
from .store import require as need
from .stone12 import (grid, geometry, DT as dt, fp as single, shift_table,
                      tunnelY, expandC, calY, rangesW)
from .needle import freshN

B, C, Z, D = "12", "12a", "12z", "end"
WIDTHS={0:24,5:8,6:24,9:24,18:16,21:16}
HEIGHTS={6:40,9:32,21:24}


def border(room):
    x,y,w,h=doc("data/port-slices.json")["boxes"][room]
    return (x+4,x+w-4,-y-h,-y)


@cache
def board():
    # Cleft supplies columns 422..483, rows -368..-330. Add the two
    # other levels of the roof used by the shutter argument, overlapping
    # the main grid in one row. No phantom free cells outside the window.
    first=[(1<<62)-2,(1<<62)-4,(1<<60)-4]
    rows=[sum(1<<i for i,c in enumerate(s) if c=="1") for s in grid()]
    need(rows[0]==first[-1] and len(rows)==39,"Cleft overlap")
    return tuple(first[:2]+rows)


@cache
def atW(x,g,h=6):
    left=(x-4)//8-422
    right=(x+3)//8-422
    top=(-g-h)//8+370
    bottom=(-g-1)//8+370
    need(0<=left<=right<62 and 0<=top<=bottom<len(board()),"uncovered cell")
    return all(not (board()[j]>>left)&((1<<(right-left+1))-1)
               for j in range(top,bottom+1))


def bodies():
    # Numerical inputs (type, id, X, height g at top, optional endpoint).
    data=cert("fairlead12")["actors"]["actors"]
    need(data[B]==[["jumpThru",0,3432,2696,[]],["jumpThru",5,3512,2808,[]],
          ["fallingBlock",6,3520,2888,[]],["fallingBlock",9,3592,2848,[]],
          ["jumpThru",18,3728,2712,[]],["fallingBlock",21,3496,2784,[]]],"west fixtures")
    need(data[C][:3]==[["zipMover",1,3840,2816,[[3896,-2816]]],
        ["jumpThru",4,3872,2736,[]],["zipMover",6,4104,2840,[[4104,-2904]]]] and
        all(q[0]=="jumpThru" for q in data[C][3:]) and
        data[Z]==[["jumpThru",13,3344,2840,[]]],"east lift or western loan")
    return data


def shelfFA():
    actors=bodies()[B]
    x0,g0=actors[0][2:4]
    need((x0,x0+WIDTHS[0],g0)==(3432,3456,2696),"arrival lip")
    nearby=[[0,actors[0][0],x0,g0],[23,"fakeWall",3416,2904]]
    need(min(3400+int(s.split()[0]) for s in geometry()[1])>=3480,"spike blocker")
    # Full map: the component below the shelf, not just the most visible row.
    counts=collections.Counter()
    for x,g,h in product(range(3412,3479),range(2667,2696),(6,11)):
        need(atW(x,g,h)==(3436<=x<=3452),'exact vertical channel')
        counts['stone']+=1
        if 3436<=x<=3452 and g>=2685:
            inside=(x+4>3432 and x-4<3456 and g<2696 and g+h>2691)
            need(inside==(g>2685 or h==11),'overlap')
            counts['drift']+=int(inside)
            need(all(atW(x,w,h)for w in (g-1,g-2,g-3,g,g+1)),'no catch or bonk')
            counts['freedom']+=1
    # Width margin, solid even through the survival boundary.
    for h in (6,11):
        for y in range(2667,2688):
            need([x for x in range(3408,3825)if atW(x,y,h)]==list(range(3436,3453)),'only descending outlet')
        for x in range(3436,3453):
            need(x+4>3432 and x-4<3456 and 2695+h>2691 and atW(x,2696,h),'lid')
            counts['lid']+=1
        for g in range(2667,2696):
            need(not any(atW(x,g,h)for x in range(3453,3484))and not any(atW(x,g,h)for x in range(3408,3436)),'thickness')
            counts['sealed']+=1
    # No trailing platform can *place* the body below the lip. Only #21
    # has any reach near the bottom. All lateral squish repairs there are
    # well to the east of this channel. Force-follow uses MoveVExact.
    mov=[[n,x-4,x+WIDTHS[n]+4] for typ,n,x,g,_ in actors if typ=='fallingBlock']
    need(min(r[1]for r in mov)-10>3480,'no forced placement')
    return dict(checks=dict(counts),west=nearby,body=mov,bounds=[3436,3452,2667,2695])

def pulseFA(omit=0):
    # Deliberately wider than the real controller: allow a fresh -105
    # or -160 at every step, both apex rates anywhere, and arbitrary
    # retention. When evaluating a width/credit counterfactual, omit
    # one or more boosts immediately after the initial state.
    def step(pos,sub,move):
        v=single(sub+single(move*dt));z=round(v)
        return pos+z,single(v-z)
    live={(2685,0.,105.)};rows=[];hits=[]
    for j in range(1,8):
        fresh=set();ok=0
        for x,r,u in sorted(live):
            need(2685<=x<2696 and -0.5<=r<=0.5,'interior')
            assertive=[105.,160.]
            if j>1:assertive.extend([u,single(u-single(900*dt)),single(u-single(450*dt))])
            times=(0,1)if x==2685 else (0,)if omit>>(j-1)&1 else (1,)
            for p,b in product(set(assertive),times):
                need(p>0,'calm')
                g,c=(step(x,r,40) if b else (x,r))
                if g<2696:g,c=step(g,c,p)
                if g>=2696:ok+=1;continue
                fresh.add((g,c,p))
        live=fresh
        rows.append([j,len(live),ok,min((g for g,c,p in live),default=None)])
        hits.append(ok)
    return dict(days=rows,partial=[list(v)for v in sorted(live)[:2]])


def forcedFA():
    # Work with the true subpixel g - counterY, not a rounded frame log.
    need(F(dt)==F(4473933,1<<28)and F(single(900*dt))<F(15001,1000),'step')
    # Each operation has much more than its float error allowance. Values
    # never exceed five before the round-to-integer subtraction.
    eps=F(1,10**5)
    move=[1749,1499,1249,999,749,499,249]
    for i,v in enumerate(move):
        speed=F(105000-i*15001,1000)
        need(speed>0 and speed*F(dt)-eps>F(v,1000),'outward')
    need(40*F(dt)-eps>F(666,1000)and 8*F(1,1<<21)<eps,'residue')
    total=sum(move)+666*6
    need(move[0]>1500 and total>10500 and total-666<10500,'margin')
    good=pulseFA()
    broken=[pulseFA(1<<k)for k in range(1,7)]
    need(good['days'][-1][1]==0 and all(r['partial']for r in broken),'one drift matters')
    # At the true start the ordinary jump guarantee must hold for step one.
    c=single(.2);timer=[]
    for i in range(12):
        c=single(c-dt);timer.append(c.hex())
        need((c>0)==(i<11),'cooldown')
    return dict(main=move,drifts=6,gain=total,margin=total-10500,window=timer,
                numerical=good,missing=broken)


def freshFA():
    need(border(B)==(3412,3820,2680,2912)and border(C)==(3828,4140,2680,3024)
         and border(Z)==(3092,3404,2808,3008),'bounds')
    actors=bodies()
    # side transitions from Z or C into B. Require Y of the actual
    # receiving sample (probe plus center) to lie in the destination.
    bands=[]
    for w in (6,11):
        for l,r,y,z in ((3400,3412,2864,2888),(3813,3835,2720,2792)):
            for x in range(l,r+1):
                # The vertical query can use at most eight more descent,
                # one primary rise plus optional board boost. Give 16
                # BOTH ways even if the actual transition has no shift.
                rows=rangesW([g for g in range(2660,2932)if atW(x,g,w)])
                need(rows==[[y,z-w]],'column '+str([x,rows]))
            bands.append([w,l,r,y,z-w])
    # A future crossing of the low shaft after a horizontal return
    # therefore also starts over the shelf. Check the weaker margins.
    need(2720-16>2696 and 2864-16>2696,'shelf margin')
    # No route from the high western reentry to B's eastern side
    # in the first ten physical updates: even ignoring the moving
    # shutter, the middle ridge has uniform width SEVEN.
    for x,g in product(range(3669,3676),range(2747,2941)):
        need(not atW(x,g,6),'ridge low hole')
    need(2864-16-10*8>2747 and 2912+24<=2940 and 7>5,'edges')
    # At most 12 environment reads up to P10, short even if
    # immediate rider: the block is still in its 0.2-second wait.
    v=single(.2);ticks=0
    while v>0:ticks+=1;v=single(v-dt)
    need(ticks==12 and 10+2<=1+ticks,'early pressure')
    return dict(actors=actors,side=bands,reach=[2864-16-10*8,11],delay=ticks)
def separationFA():
    # In a side query the sampling Y stays INSIDE this room. Upper map
    # rows have no *lower* Y neighbor. Only a downward probe merits
    # checking another room, and X is then clamped in bounds.
    out={}
    for k in (B,C,Z):
        x1,x2,b,t=border(k)
        width=doc("data/port-slices.json")["boxes"]
        lower=[]
        for q,u in width.items():
            if q in ('12','12a','12z','end'):continue
            top=-u[1]
            need(top<=2680,'side '+str((k,q)))
            if x1<u[0]+u[2] and x2>=u[0]:lower.append((top,q))
        cover=sorted(lower,reverse=True)
        out[k]=[[g,q]for g,q in cover[:3]]
        if k==B:need(cover[0][0]==2680,'real lower room')
        else:need(cover[0][0]+64<b,'out of reach')
    # In Z, even giving an extra 15 and one full main move +8.
    # In C, allow +32 in addition to the main move; no lift can
    # directly engage at g<=2700. Downward probe allowance is 12.
    need(15+8+32+12<128 and 15+8+32+12<264,'reach')
    return out


def birthFA():
    # The *real* spawn only has height 2720. Low grants finish their
    # triggering update at or below 2744. H timing uses a deliberately
    # earlier free low launch; k does not.
    need(2720000+14*4001<2797000 and 2744000+13*4001<2797000,'k')
    # H grants: earliest H can be touched on day 10; even use day 8.
    # q=j-14 gives the leading sample by day 15. At day 22 an early
    # customer still can't reach V's roof. A left grip relies on a
    # previous approach, not a free wall grab at the end of a sweep.
    need(2744000+9*4001<2782000 and 2744000+22*4001<2840000,'H and V')
    actual=tunnelY(325,21,-6,False)
    independent=expandC(325,21,False,delay=14)
    control=tunnelY(325,21,1,False)
    need(expandC(325,21,False)==control and control[-1]==4109622,'unpriced motor')
    need(independent==actual and max(actual)<4095000,'two frontiers')
    # First day from X=3832 has zero speed/retention, no multiplier.
    need(3827+math.ceil(F(325*16667,10**6))>=3832,'lateral entrance')
    # Any east contact test in this 22-day window is either at the
    # beginning of an action, or a top contact (already covered).
    # A trigger written on the western wall cannot bridge the open span
    # that same day even at an overestimated rate.
    # Use only possible launch ages 1..8; one grant each.
    c=calY()
    need(max(c['speed'][:9])<=100,'small motor')
    v=F(329+22*49+8*170,1)*F(1201,1000)**2
    distance=math.ceil(v*F(16667,10**6))+13
    need(3919+distance<4095,'western slide')
    # True k >=15 and a>=23.  With r<=104 both conditions for the
    # previously certified joint contradiction are active.
    need(104-15<=89 and 104-23<=81 ,'previous limits')
    return dict(k=15,a=23,front=actual,early=control,first=105,echo=distance,absolute=26+105)


def enumerateT():
    adj=cert('bubblegate')['cut']['adj']
    def count(n):
        # Work backwards from end. A reset edge to '1' is priced separately.
        w=[('end',)]
        inv=collections.defaultdict(set)
        for s,ws in adj.items():
            for v in ws:
                if v not in ('11z','1')and s not in ('end','11z','1'):inv[v].add(s)
        for j in range(n):
            w=[(u,)+q for q in w for u in inv[q[0]]]
        return sorted([list(t) for t in w if t[0]=='12'])
    paths={str(d):r for d in range(1,9)if(r:=count(d))}
    need({k:len(w) for k,w in paths.items()}=={'2':1,'4':3,'5':2,'6':12,'7':20,'8':73},'short graph')
    need(all(paths[k]==sorted(v) for k,v in cert('delta12')['payments']['lines'].items()),'upper skeleton')
    need([k for k,v in adj.items()if 'end'in v]==['12a'],'end ingress')
    rooms=set(s for t in paths['7']for s in t)
    need(rooms==set('10 10a 11:E 11:W 12 12a 12z 9 9b end'.split()),'seventh cameras')
    return paths


def sealT(trigger=64,reload=54):
    tag=next(q for q in bodies()[B] if q[1]==6)
    block=dict(x=tag[2],y=-tag[3],width=WIDTHS[6],height=HEIGHTS[6])
    need((block['x'],-block['y'],block['width'],block['height'])==(3520,2888,24,40),'shutter')
    for h in (6,11):
        for g0 in range(2835,2856):
            need(not any(atW(x,g0,h)for x in range(3411,3524)),'south partition')
        for g0 in range(2883,2950):
            need(not any(atW(x,g0,h)for x in range(3411,3548)),'overhead partition')
        need(min(g0 for g0 in range(2681,2913)if atW(3411,g0,h))==2864,'west mouth')
    probes=0
    for d in range(6):
        for h in [6,11]:
            for x in range(3517,3548):
                for f0 in range(2856,2883):
                    need(x+4>3520 and x-4<3544 and f0<2888-d and f0+h>2848-d,'guard band')
                    probes+=1
    # Check the entire component with generous edges including five-column
    # corrections and local wiggle. No assumption of a single optimal line.
    sides={}
    for d in [0,5,6]:
        cells={(x,h)for x in range(3411,3560) for h in range(2810,2913)
           if atW(x,h)and not(3517<=x<=3547 and 2842-d<h<2888-d)}
        cut={v for v in cells if v[0]<=3516 and v[1]>=2856}
        margin=[]
        for x,h in sorted(cut):
            for dx in range(-7,8):
                for dh in range(-7,8):
                    t=x+dx,h+dh
                    if t in cells and t not in cut:margin.append([x,h,*t]);break
                if margin:break
            if margin:break
        need(bool(margin)==(d==6),'threshold')
        sides[d]=[len(cut),margin[:1]]
    prev=cert("terrace12")["coverage"]["separation"]
    need(probes==prev['examined'] and all(t[0]==prev['seal'][str(d)][0]
         for d,t in sides.items()),"gate cells")
    # Older work started the drop clock on 61, respawn on 39. Verify
    # those dates for comparison only and re-derive a conservative
    # price directly from the two Watch tables in this repository.
    def first(day):
        ticks=shift_table(day+32,day)
        k=next(i for i,x in enumerate(ticks) if x>=6)
        return k,ticks[k-7:k+1]
    need(first(61)==(82,prev["first"]) and first(39)==(60,prev["reset"]),"shutter cells")
    # Do not silently take these later estimates as a new chapter price:
    # the extra transfer offsets proven elsewhere are only for 82.
    x=first(trigger)[0]
    y=26+first(reload)[0]
    need(min(x,y)>=prev["paid"]==82,"unprotected shelf")
    return probes,sides,prev["paid"]


def entrances(groups):
    gold=cert("fairlead12")
    for name,test in (("shelf",shelfFA),("forced",forcedFA),("actors",freshFA),
                      ("below",separationFA),("reset",birthFA)):
        need(test()==gold[name],"changed boundary "+name)
    jobs=groups["cleft12"]["jobs"]
    from .network import records
    t,r=[records(jobs[k],"source") for k in ("A2","Rfirst")]
    arms=[list(map(int,s.split()[1:])) for s in t[0] if s.startswith("Watch ")]
    # Each tag may be read at either upper shutter; giving both the
    # earliest observation is safe. A reset is a different clock.
    n=min(v[0] for v in arms)
    m=len(r[1])
    need(n==64 and m==54 and not any(s.startswith("Watch ") for s in r[0]),"shutter first")
    return sealT(n,m)


def component():
    graph=cert("bubblegate")["cut"]["adj"]
    mark={"1":0}
    for _ in graph:
        for x,n in list(mark.items()):
            if x==D:
                continue
            for y in graph[x]:
                mark[y]=min(mark.get(y,10**6),n+int(y!="1"))
    need(mark[D]==19 and all(mark[y]<=mark[x]+int(y!="1")
         for x in mark if x!=D for y in graph[x]),"unpaid reset")
    high={B,C,Z,D}
    subset={x:sorted(y for y in graph[x] if y in high) for x in (B,C,Z)}
    need(subset=={B:[C,Z],C:[B,D],Z:[B]},"holes")
    gone=sorted([x,y]for x in subset for y in graph[x] if y not in high and y!="1")
    # Camera or pre-top transfer must be paid before a *first* cassette
    # after B. Never apply this integer lemma to a history already flown.
    k=cert("knot9")
    first=k["bill"]["first9"]
    need(first==1694,"early prefix benchmark")
    cost=first+min(413+179,413+37+111+102+37,511+179)+mark[D]*37
    labels=[i for i,(x,_,_,mask)in enumerate(k["product"]["automaton"]["states"])
            if x==D and mask&4 and not mask&24]
    need(cost>2886 and len(labels)==16,"late flight")
    cut=dict(drop=gone,counts=dict(collections.Counter(x for x,y in gone)),graph=subset,
             reset=dict(sorted(mark.items())),ifLate=cost,labels=labels)
    need(cut==cert("fairlead12")["region"],"cut language")
    return cut


def renew(arch,shutter):
    clock=freshN()
    narrow=arch["late"]
    wide=arch["cold"]
    last=clock["unrestricted"]
    # Up to 20 reads the envelope does not touch 2911. The upper slab
    # then costs at least another 21, for all horizontal velocities.
    need(max(clock["free"])<2911000 and len(clock["free"])+1+narrow==last and
         2792000+4001<2797000,"late price")
    # For an echo of at most 22 updates with no V passenger we use
    # a deliberately weaker first-visit bill. When supplying the west
    # tariff the return ridge takes >=11 in addition to the shutter.
    n=clock["normal"]
    need(n==84 and n-1<=104 and n-1-2<=81 and wide==62,"fresh clock")
    arm=dict(vertical=160+135+last,long=160+112+23+last,
             cold=160+112+1+2+wide,anyRebuild=160+112+26+last,shutter=160+shutter+11+n)
    need(dict(terminal=clock,categories=arm)==cert("fairlead12")["home"],"renewal prices")
    return arm


def returns(arch,shutter):
    base=component()
    atlas=enumerateT()
    need(atlas["2"]==[[B,C,D]],"bypassing")
    tags=renew(arch,shutter)
    old=cert("needle12a")["loops"]["doors"]
    paths=[w for t,ws in atlas.items() if t!="2" for w in ws]
    need(len(paths)==len(old)==110 and sorted(paths)==sorted(w for w,_,_ in old),"loop audit")
    paid=[]
    removed=collections.Counter()
    for w,prior,_ in old:
        drops=[[x,y] for x,y in zip(w,w[1:]) if [x,y] in base["drop"]]
        if drops:
            removed["outside" if prior is None else "withdrawn"]+=1
            paid.append([w,None,drops[0],prior])
            continue
        m=len(w)-1
        need(m in (4,6,8) and all(y in base["graph"][x] for x,y in zip(w,w[1:])),"unexpected word")
        if m==4:
            fee=tags["shutter"] if w[1]==Z else min(x for k,x in tags.items() if k!="shutter")
        else:
            fee=(240 if m==6 else 37*m)+(112 if w[1]==C else shutter)+26
        need(prior<=fee,"regression")
        paid.append([w,fee,None,prior])
    n=9*37+26
    active=[t for _,t,_,_ in paid if t is not None]
    result=dict(cost=min(active),skipped=dict(removed),doors=paid,long=n)
    need(len(active)==14 and n>=min(active)==337 and result==cert("fairlead12")["loops"],
         "unpriced loop")
    return min(active)


def pair(initial,limits,charge,loops):
    # The three inequalities concern the very same exit history. An
    # absent passenger drops the third question, not either of the others.
    l,k,a=initial
    cold,hot=limits
    q=min(l+105,k+cold,a+hot)
    need(q==225 and q-1-l<=104 and q-1-k<=89 and q-1-a<=81,"joint window")
    need(l>=112 and l+23>=135 and a>=135 and charge==26+105 and loops==337,"echo cover")
    prices=q+80,l+charge+80,loops
    need(prices==(305,331,337),"chamber bill")
    return prices


def check(groups,packages):
    from . import stone12,needle,arch12,tariffs
    sl=cert("slalom12")
    edges,anchor=tariffs.slalom(groups["slalom12"]["jobs"])
    first,guards,radius=stone12.check(groups)
    prior,dates=needle.predecessor(packages["oriel12"]["tasks"])
    n,cold,hot=needle.timecheck(packages["needle12a"]["tasks"])
    caps=arch12.check(groups["gantry12a"]["jobs"])
    seals,positions,shutter=entrances(groups)
    charged=returns(caps,shutter)
    # From a new spawn k>=15, a>=23 and the very same two arms.
    reset=birthFA()
    need(104-reset["k"]<cold and 104-reset["a"]<hot and reset["first"]==105 and
         reset["absolute"]==reset["first"]+26,"own clock")
    upper=[anchor,anchor+15,anchor+23]
    landed=pair(upper,(cold,hot),reset["absolute"],charged)
    need(sl["conditions"]==upper and landed==(sl["direct"][1],sl["rebuild"],sl["longer"]) and
         min(landed)==sl["offer"]==305,"12 history")
    return dict(arcs=(first,edges,prior,n,caps["accounts"]),limits=upper,
                calendars=dates,guards=guards,radius=radius,seal=seals,
                response=(cold,hot),prices=landed)


def chapters(ledger,active):
    """Cross check the live commitment, not the superseded prefix snapshot."""
    from .chain import chamber,eastern,hill,heights
    from ..prices import suffix
    fee=ledger["payments"]
    old=fee["upstream"]
    first=[min(fee["walks"])+eastern(),163+121+174]
    prior=[x+3*37+102 for x in old["early"]]
    need(first[0]==fee["cascade"]==419 and first[1]==old["first"][1] and
         old["second"]==prior and active==heights(),"current days")
    result=[suffix(x,y,chamber=chamber(),ordinary=active+hill())
            for x,y in zip(first,prior,strict=True)]
    need(result==fee["knot"],"12 offer not used by chapter graph")
    return result
