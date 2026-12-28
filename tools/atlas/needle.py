"""Needle / Oriel backward requirements, independent of the Slalom prefixes.
A payment is counted against the same clock as the trajectory offering it.
"""
import collections
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
import math
import struct

from .store import raw,sha,require as need
from .network import networks
from .chain import certificate as cert
from .receiver import ease
from .stone12 import calY

DT=F(4473933,1<<28)
Fr=F
labels=cert("needle12a")["runs"]["cases"]
hotN={k:d["order"] for k,d in labels.items() if len(k)==3 and k[1:].isdigit()}
coldN={k:d["order"] for k,d in labels.items() if k.startswith("shaft") or
       k in ("purse","stale","alarm","leaning")}


@lru_cache(None)
def motor64():
    z=calY(64)
    need(z["low"]==z["high"],"vertical motion")
    return z["low"],z["speed"]


DX,VX=motor64()


@lru_cache(None)
def atlas():
    g=networks()["gantry12a"]
    doc=g["logic"]["extra"]
    cells=g["jobs"]["A130_20_10"]["inputs"]["cells"]
    b=raw(cells)
    need(sha(b)==cert("oriel12")["pulse"]["geometry"]["solid"],"static mask")
    rows=b.decode("ascii").splitlines()
    need(rows[0]=="0" and len(rows)==40 and
         all(len(x)==62 and not set(x)-{"0","1"} for x in rows[1:]),"raw geometry")
    rock={(i+472,j-383):int(a) for j,row in enumerate(rows[1:]) for i,a in enumerate(row)}
    overlap=0
    for j,mask in enumerate(doc["rows"]):
        need(0<=mask<1<<doc["columns"],"bit count")
        for i in range(doc["columns"]):
            p=i+doc["left"],j+doc["top"]
            value=mask>>i&1
            if p in rock:
                need(rock[p]==value,"broken rock join")
                overlap+=1
            rock[p]=value
    need(overlap==92,"bottom edge")
    return rock


@lru_cache(None)
def atW(x,g,h=6):
    # Unknown tiles raise, never supply free space.
    return not any(atlas()[i,j] for i in range((x-4)//8,(x+3)//8+1)
                                for j in range((-g-h)//8,(-g-1)//8+1))


def height(v):  # milli-pixels, generous even on tie to even
    k=v//60
    return min((k+1)*1000,k*1000+((v%60)*2000+59)//60+1)


@lru_cache(None)
def bonus(h,port=0,snap=True):
    if not h:return 0
    n=h
    for s in ((2944,2976,2984,2992)if not port else(2976,2984)):
        f=s*1000
        if h>=f-19000:n=max(n,min(h+1000,f+1000))
        if snap and h>=f-6000:n=max(n,min(h+7000,f+1000))
    if port and h>=2925000:n=max(n,min(h+1000,2931000))
    return n


def geo_apex():
    ok=atW
    boards=[[3872,3880,2736],[3920,3936,2976],[3968,4000,2976],
            [4016,4032,2984],[4080,4112,2992],[4080,4120,2944]]
    moving=[[3840,16,24,2816,[[3896,-2816]]],[4104,24,32,2840,[[4104,-2904]]]]
    def price(x,y):
        if 3917<=x<=3939 or 3965<=x<=4003:return 2976
        if 4013<=x<=4035:return 2984
        if 4077<=x<=4115 and y>2960:return 2992
        return 2944 if 4077<=x<=4123 else -1
    samples=[];record=Counter()
    initial=top=0;remote=[]
    for y in range(2911,3019):
        for x in range(3824,4144):
            if not ok(x,y):continue
            top+=1
            if y<=2915:initial+=1
            need(3848<=x<=4124,'fixed high boundaries')
            q=[w for l,r,w in boards if x+4>l and x-4<r and abs(w-y)<=17]
            need(len(q)<=1,'separation')
            if q and price(x,y)!=q[0]:
                # Track ALL changes in this symmetric audit. The lookup when
                # over a board is only for stand / within 3 below / floor.
                remote.append((x,y,q[0],price(x,y)))
                need(y-q[0]>6 and price(x,y)-y>16,'outside all probe ranges')
            if not ok(x,y-1):need(y in (2984,2992),'floor')
            if y<=2943:need(ok(x,y-1),'static drop')
            if q:
                record[q[0]]+=1
                # If a dash aligns to a board, immovable solids cannot truncate
                # the partial ascent. Count blocker alternatives independently.
                if 1<=q[0]-y<=6:
                    for h in (6,11):
                        if ok(x,y,h):
                            p=next((i for i in range(y+1,q[0]+1) if not ok(x,i,h)),None)
                            if p:samples.append([x,y,h,q[0],p])
    need(top>0 and initial==1325,'upper row count')
    need(remote==[(x,2961,2944,2992)for x in range(4084,4109)],'extraneous upper strips')
    # A genuine truncated alignment may have a third target, not just
    # start / end.  Check it explicitly rather than quietly discarding it.
    need(not any(f+1<p for x,f,h,k,p in samples),('partial',samples[:5]))
    need(all((not ok(x,y)) or 3892<=x<=3908 for y in range(3019,3026) for x in range(3824,4144)),'only top')
    # Enclose gate arrivals: neither a new climb probe nor a landing
    # horizontal corner can walk around this line.
    for x in range(3824,4144):
        for y in range(2908,2911):
            if not ok(x,y):continue
            for d in [-2,2]:
                need(ok(x+d,y,11)==ok(x+d,y+2,11),'lip nudge')
        for y in range(2907,2911):
            for h in [6,11]:
                if not ok(x,y,h):continue
                for d in [-1,1]:
                    need(ok(x+d,y,h) or all(not ok(x+d,z,h) for z in range(2911,y+5)),'rise by side')
    # Left impacts cannot renew a west loan on this band; the rear
    # side of the hot car coincides with the right rock above g=2808.
    zone=0;rim=0
    for y in range(2744,2926):
        for x in range(3924,4144):
            for h in (6,11):
                if not ok(x,y,h):continue
                need(ok(x-1,y,h) and ok(x-3,y,h),'west support')
                need(x<=4132 and (y+h<=2808 or x<=4124),'east stop')
                if x<=4094:need(ok(x+5,y,h),'open hall')
                if x<=4094 and x>=3924 and y>=2798:
                    # This is a query on static terrain; the east motor
                    # is farther than a wallbounce probe.
                    need(x+5+4<=4104 and x-5-4>=3912 and ok(x-5,y,h),'hot site')
                    rim+=1
                zone+=1
    # A WB may take place even if temporarily lower than 2798.
    need(all(ok(x,y,h)for x in range(3917,4100) for y in range(2744,2926) for h in (6,11)),'spill')
    for x in range(4069,4084):
        for y in range(2931,2992):need(not ok(x,y),'ceiling belt')
    return dict(moving=moving,boards=boards,entries=initial,high=top,touches=dict(record),
          partial=samples,remote=remote,band=zone,near=rim,solid=networks()["gantry12a"]["jobs"]["A130_20_10"]["inputs"]["cells"]["id"])


def coldScheduleY():
    # a: last low-epoch height purchase b; horizons are RELATIVE.
    def coast(j):return 3000*min(j,26)+2001*max(j-26,0)
    def at(f,j):return next(t for t in range(j,61)if f(t)>=2911000)
    prices=[]
    def add(sign,day,word,tariff):
        need(day+tariff>=72,'short '+word)
        prices.append([sign,day,word,tariff])
    add(-1,at(lambda t:2801001+3000*t+1001*min(10,t),0),'nadir',38)
    add(0,at(lambda t:2801001+coast(t),0),'hold',33)
    for age in range(1,11):
        n=at(lambda t:2801002+coast(t-1-age)+4001*age,1+age)
        add(age,n,*((('north',34)if age<=5 else ('north6',36)) if age<=7 else ('north8',37)))
    # A crossing after spending a fresh dash but no longer in the
    # directional state inherits the same price 'nadir'.
    top=[];earliest=[]
    for paid in range(0,45):
        h=2801001;w=[]
        for u in range(1,45):
            if paid==0:
                d=4001 if u<=10 else 3000 if u<=38 else 2101
            else:d=1 if u==paid else 4001 if paid<u<=paid+10 else 3000
            h=bonus(h)+d
            w.append(h)
        top.append(w)
    grid=[max(t)for t in zip(*top)]
    for cut in [2911000,2926000,2944000]:
        earliest.append(next(i+1 for i,v in enumerate(grid)if v>=cut))
    need(earliest==[34,39,44],'pre-pressure dates')
    need(7+16+3<=26 and 160-3*14<=120 and 178-4*14<=123 and 2*123-120==126,'expiry')
    return dict(sales=prices,first=earliest,profiles=grid)


def spansO():
    import struct
    def f(v):return struct.unpack('f',struct.pack('f',v))[0]
    dt=f(.0166667)
    need(Fr(dt)==DT,'exact step')
    def span(x):
        x=f(x);i=0
        while x>0:
            x=f(x-dt);i+=1
        return i
    return [span(x) for x in (.1,.16,.25,.5,.3,.06)]


def timingsO():
    # no return displacement enters the part used for X.  The selection
    # of a seam by the chapter controller and the camera are orthogonal.
    need(spansO()==[6,10,15,30,18,4],'slots')
    need(DX[:5]==[0,0,0,1,1] and len(DX)==len(VX)==31 and DX[30]==64,
      'motor time')
    need(DX==sorted(DX) and VX==sorted(VX) and
         max(y-x for x,y in zip(DX,DX[1:]))<=4,'ramp')
    # A qualifying body must leave all interference before alpha.
    # Even an immediate passenger at the first poll does not return
    # by S_66. The final V uses alpha<=a+51, well before its return.
    need(1+8+30+30>66 and 1+8+30+30>51 and
         2826+1+(74-66)*10<2911,'reversal too late')
    rows=[];early=[]
    for p in range(3,31):
        if DX[p]==DX[p-1]:continue
        t=p+7;d=p-2
        level=2840+DX[p]
        warm=min(130,VX[p])
        # Price a final departure from the low domain. Include the
        # possibility of the high order from a much earlier launch.
        drop=(level-42-2791+9)//10
        m=height(max(185,160+warm))
        def after(z):return m*z+max(0,4001-m)*min(z,10)
        low=next(j for j in range(80) if after(j)>=119000)
        # Deliberately do not restrict the number of pure updates in H.
        step=max(m,4001)
        east=(84000+step-1)//step
        need(t+drop+low>=43 and low+drop>=26,'lower reset')
        need(t+12+east>=43 and east+12>=26,'side reset')
        rows.append([p,t,d,level,warm,drop,low,east])
        # No refill after taking a V transfer, up to and including the
        # final V source. A future first high contact must use the
        # same chronology as in the old expensive-V proof.
        h=1000*(level+2)
        for j in range(1,39-t):
            h=bonus(h)+max(4001,m)
            if h>=2944000:
                need(t+j+7>37,'board then car')
            # If a renewed low boost comes after a downward passage,
            # let s be the next supply. Before that one every motion
            # must pay its own rise, and the S_s mover has not yet moved.
            s=t+j
            if s<=37:
                fall=(level-42-2744+9)//10
                if j>=fall:
                    need(2744+5*(j-fall)<2798+DX[s-8],'floor then car')
                early.append([t,s,fall,h])
    need([i[2] for i in rows]==[1]+list(range(3,29)),'positive travel')
    # Fall first, then traverse the optical line. The allowance at
    # alpha covers all old high responses even when they stay fast.
    need(11+14<26 and 10+12+21==43 and (43+30)==73,'absolute expiry')
    return dict(clock=rows,early=early,geometry=[2944,2976,2984,2992])


def clearanceO():
    gx=geo_apex()
    need(gx['entries']==1325 and gx['solid']==networks()["gantry12a"]["jobs"]["A130_20_10"]["inputs"]["cells"]["id"],'grid')
    # West-adjacent walls in static solids over the entire upper arm.
    bounds=[]
    for h in [6,11]:
        edges=set();count=0
        for g0 in range(2736,3020):
            xs=[x for x in range(3828,4141) if atW(x,g0,h)]
            need(xs and max(xs)<=4132 and (g0+h<=2808 or max(xs)<=4124),'right')
            for x in xs:
                count+=1
                if not atW(x-1,g0,h):
                    edges.add(x)
                    need(x<=4084 and (x<=3916 or g0>=2926),'deposit')
                if x>=4100:
                    need(atW(x-3,g0,h) and atW(x-5,g0,h),'no z')
                    if g0<=2912:
                        if not atW(x+1,g0,h):need(x in (4124,4132),'right slide')
                        if g0>=2792:
                            need(atW(x,g0-1,h),'no static floor')
                if x>=4095 and g0<=2916:
                    need(3916<x-5,'horizontal footprint')
            if 2863<=g0<=2877:
                need(xs==list(range(3852,4125)),'gamma opening')
            # gap cannot be lifted by reaching left or right from below
            if 2865<=g0<=2868:
                for x in xs:
                    for i in (-2,-1,1,2):
                        need(atW(x+i,g0,h)==atW(x+i,g0+4,h),'lip')
        bounds.append([h,count,sorted(edges)])
    # Support strip and genuinely-overlapping probe windows
    count=[0,0];tops=[]
    for p in range(3,31):
        if DX[p]==DX[p-1]:continue
        a,b=2840+DX[p-1],2840+DX[p]
        xs=set();lo=b;hi=b-42
        for h in [6,11]:
            for x in range(4098,4134):
                for y in range(a-43,b+1):
                    if not atW(x,y,h):continue
                    overlap=4100<x<4132
                    if overlap and y<a and y+h>a-32:continue
                    side=(x in (4100,4132) and y<a and y+h>a-32)
                    under=(overlap and y==a)
                    pushed=(overlap and y<b and y+h>b-32)
                    if not (side or under or pushed):continue
                    yy=b if pushed else y+b-a
                    need(x==4100 and b-42<=yy<b or 4100<x<=4124 and yy==b,'last post')
                    need(y<=b-1 and all(atW(x,u,h) for u in range(y,yy+1)),'safe sweep')
                    need(yy+h<=2915 and y>=2798,'rise')
                    xs.add(x)
                    lo=min(lo,yy);hi=max(hi,yy)
                    count[int(side)]+=1
        need(xs==set(range(4100,4125)) and (lo,hi)==(b-42,b),'pulse coverage')
        tops.append([p,b,len(xs),lo,hi])
    need(3949<=4095-5 and all(atW(x,y,h)for x in range(3917,4101) for h in (6,11)
                       for y in range(2688,2926)),'full corridor')
    return dict(geometry=gx,bounds=bounds,top=tops,contacts=count)


def speedsO():
    # At least v * dt minus a single residual over a free west tail.
    # The small extra subtraction is deliberately more than float error.
    def width(v,n):return v*DT*n-Fr(n,2**14)-1
    def needw(v,n):return [v,n,str(width(v,n)),math.floor(width(v,n))]
    # Adjacency while storing west, or just making the deposit: the
    # *next* update cannot start in the eastern strip with that store.
    need(4084+7+7<4100 and 3916+16+7+2*8<3960,'old west')
    need(2817+11*9<2926 and 325*Fr(1201,1000)*DT < 7,'no heavy side')
    need(24>1000*DT+5+1 and width(950/Fr(1201,1000),1)>8,'wall trigger')
    need(1000-41>950 and 4132-4124==8 and width(170,1)>0,'trigger')
    # If all last seven west sprints are fast, not even the entire
    # above-car runway can hold them. Possible F0 update costs zero X.
    need(7<12 and width(285,6)>23 and width(210,7)>23,'ray')
    # A second grace/ground +40 must be purchased again.
    need(105>6*Fr(15001,1000) and Fr(15001,1000)*21*DT+1<2917-2904,'six')
    need(Fr(105,2)>3*Fr(15001,1000) and width(285,6)>23,'after super')
    # In the last nine paid reads no ground refill can be followed
    # by a return from the high slat to P_s before a V shove.
    need(2944-2906>9*Fr(4001,1000)+1 and 2944-2903>9*Fr(4001,1000)+1+3,'stock recency')
    need(2744+9*5<2798 and 2798>2744+13*Fr(4001,1000),'no low refill')
    need(9+6>11 and 11-6==5 and 9-5==4,'super reach')
    # On the above-car tail, seven steps back cannot reach a slat.
    # A charged super in that tail can follow its last refill by at
    # most five updates. Slow fall after a cancelled jump is insufficient.
    need(2903+7*5+3+1<2944 and 5*5+3+7<41,'charged super')
    need(Fr(15001,1000)*21*DT+1<7 and 7+6>11,'old super')
    # One old marker, plus a new marker at most once in eleven.
    run=[Fr(1201,1000)**2*(325+41*i)*DT+Fr(1,2**14) for i in range(1,12)]
    need(sum(run)+1<4095-3924 and 2826+1+11*8<2926 and 4100-5>=4095 and 2798-11*10>=2688,'last H')
    need(11<12 and 130<170 and 325-40==285 and 250-40==210,'bounds')
    return dict(width=[needw(v,n) for v,n in [(285,6),(210,7),(250,6),(170,1)]],
                gap=23,west=[str(x)for x in run],cross=str(sum(run)+1))


def gateO():
    # Recompute the parent upper-zone interface and earlier no-lift dates.
    arch=cert("gantry12a")["layers"]
    prefix=coldScheduleY()
    need(arch['keys'][0][:2]==['A130_20_10',20] and prefix['first']==[34,39,44],'entry')
    # Actual b through the last upward crossing gamma in the ordinary case.
    # At most 3 in a non-pure (nonrequest) update; 4.001 in a pure directional dash.
    def generic(t):return 2801001+3000*t+1001*min(t,10)
    def fresh(t,j):
        p=t-1-j
        need(p>=0,'request before directional')
        return 2801002+3000*min(26,p)+2001*max(p-26,0)+4001*j
    def seek(f,a=0):return next(t for t in range(a,45) if f(t)>=2869000)
    rows=[]
    def lift(label,i,price):
        ticks=cert("oriel12")["ledger"]["tables"][label]["n"]
        need(price+ticks+1>=82,'thin '+label)
        rows.append([label,i,price,ticks+1])
    lift('bank',-1,seek(lambda t:2801001+3000*t))
    for letter in ['spent','permit','drift']:lift(letter,0,seek(generic))
    for j in range(1,11):
        lift('ray' if j==1 else 'ray2' if j<=4 else 'ray5' if j<=7 else 'ray8',
             j,seek(lambda t:fresh(t,j),j+1))
    # A cold old WB can still be in a crossing with an active command.
    need(7+14<23 and 7+14-20<=5 and 18-10<=9,'prior jump/attack')
    # A high then a final alpha rules itself out even after renewal.
    need(2944-8-5*5>2910 and 44+7+1+30>80,'first board')
    # Unlifted but geometry-sensitive between gamma and alpha:
    # P_(a+7+p) carries the geometry used on the next player update.
    scans=[]
    for p in range(31):
        top=2840+DX[p]
        if top+3<2869:continue
        gap=(2911-top-4)*1000
        n=(gap+4000)//4001
        need(p>=18 and p+7+n>=36,'cost of passive geometry')
        scans.append([p,top,p+7,n,p+7+n])
    need(min(r[-1]for r in scans)==36,'tight passive case')
    return dict(cross=rows,first=prefix['first'],scan=scans,root=arch['keys'][0])


def coldClockN():
    old=gateO()
    need(old==cert('oriel12')['static'] and old['first']==[34,39,44],'cold clock parent')
    def coast(p):
        return min(10,p)*3000+max(0,p-10)*2001
    def bill(p,j):
        need(0<=p and 0<=j<=10,'timing')
        return 2801001+coast(p)+int(j>0)+4001*j
    def row(k,j,day):
        spec=coldN[k].split('.')
        fee=int(spec[2])+1
        need(day+fee>=90,'cheap '+k)
        if j>0:need(spec[0]=='ray' and int(spec[1])<=j,'pure')
        return [k,j,day,fee]
    simple=[
        ('purse',lambda t:bill(t,0)),
        ('stale',lambda t:2801001+3000*t+1001*min(t,10)),
        ('alarm',lambda t:2801002+3000*(t-1)+1001*min(t-1,10)),
        ('leaning',lambda t:2801002+3000*(t-1))]
    rows=[]
    for k,cost in simple:
        day=next(i for i in range(1,43) if cost(i)>=2869000)
        rows.append(row(k,0,day))
    # All 10 times since direction chosen, not 10 raw input indices.
    for j in range(1,11):
        label=max(i for i in (1,3,5,6,7,8,9)if i<=j)
        p=next(i for i in range(42)if bill(i,j)>=2869000)
        rows.append(row('shaft'+str(label),j,p+j+1))
    need([r[2] for r in rows]==[29,20,21,24,29,28,27,26,25,24,23,22,21,21],'gate')
    # The descending credit is an upper envelope on minus g plus up to 1.
    tower=[-2944000+1000+4001*i for i in range(10)]
    need(tower[8]<-2910000<=tower[9] and 44+9+1+36>89,'return arc')
    need(15-9-1==5 and 10+1>5 and 18<20,'leases')
    # A post-movement witness can be up to four/five above its own day,
    # but before the movement x or g have to admit an actual interaction.
    scans=[]
    for p in range(31):
        g=2840+DX[p]
        if g+3<2869:
            need(g+4<2869,'no post drift from active side')
            continue
        d=p-2
        need(d>=16 and (p+7)+1==10+d,'first P')
        scans.append([p,d,g,g+5])
    need(scans[0][:2]==[18,16] and scans[-1][1]==28 and 10+71==81,'witness')
    return dict(price=rows,prior=old['first'],returnCredit=tower,scan=scans)


def freshN():
    # Last chamber under ordinary non-flight histories. The last fresh 12a
    # costs at least 42 even if the incoming heat is unconstrained.
    # The *last* upward displacement by V pays by position, not by adding
    # another copy of the main movement. The first passenger is >=1.
    stages=[]
    for j in range(1,21):
        raw=2809000+j*5000
        if j>=10:
            p=j-7
            raw=max(raw,(2841+DX[p])*1000)
        stages.append(raw)
    best=[max(stages[i-1]+5000*(j-i) for i in range(1,j+1))for j in range(1,21)]
    need(max(best)<2911000 and 21+21==42,'fresh loose')
    need(2809+5*10<2911 and 5+21==26,'repeat')
    # Cold ordinary renewals and their final local rebuilds have >=2 to k.
    # On a fresh horizontal transition no Y remainder is inherited.
    need(2792000+4001<2797000 and 83-2<=81 and 83<=104,'fresh envelope')
    return dict(free=best,normal=84,unrestricted=42,repeat=26)


def lowClockN():
    dates=timingsO()
    need(dates==cert('oriel12')['slots'],'clocks')
    s=dates['clock']
    def steps(v,h):
        m=height(v)
        return next(z for z in range(70)if z*m+min(z,10)*max(4001-m,0)>=h)
    high=2944
    body=[]
    for p,t,d,y,v,drop,l,east in s:
        # i=1 at the first P after S_T. No renewals. The latest hot
        # wall launch is i=10, with at most 14 further holds. In this
        # branch pure U movement cannot occur at i>10.
        need(t==p+7 and t+1==d+10 and drop>=1 and l+drop>=26,'phase')
        base=max(185,105+v)
        nonq=drop+steps(base,119000)
        def qspeed(i):
            best=max(base,160+v-14*max(0,i-24))
            return max(height(best),4001 if i<=10 else 0)
        total=0
        for ii in range(drop+1,85):
            total+=qspeed(ii)
            if total>=119000:break
        # after a low reset or a second visit to the hot east high board
        # we use separate dates, not this speed partition
        hp=12+steps(max(185,160+v),84000)
        need(nonq>=26 and t+nonq>=46,'A1 low weak')
        need(ii>=26 and t+ii>=45 and total>=119000,'A1 low hot')
        need(hp>=26 and t+hp>=46,'A2 H')
        # Non-hot remaining ordinary speed at i>=26: last revival at
        # i<=10, plus 11 further actions, then five losses at 14.
        need(235-5*14<=185 and 290-16*14<=185,'low heating')
        # Additional recharges after S_T are alternatives.
        down=(y-42-2744+9)//10
        need(down>=6 and int(2911-2745)==166 and down+34>=40 and t+down+34>=50,'late low')
        old=min(drop+l,12+east)
        need(t+old>=43 and old>=26,'old general')
        # High before the last low. Count the complete excursion either
        # from the high to the last low or from the low through the high.
        first=next(i for i in range(70)if (y+1+5*i)>=2911)
        need(first>=1 and t+first>=24,'first high gate')
        # 2944 -> 2826 needs at least 12 at 10/day; then 17 more,
        # then the already sealed universal melt fee (alpha-T >= 33). If lower than 2792, need >=24 more.
        need(first+4+12+17>=26 and t+first+4+12+17+30>81,'high before H')
        need(t+first+4+16+24+21>81,'high before low')
        # If a high slat is reached after the last low, the earlier
        # crossing counted at t+old is not the last alpha.
        need(t+old+4+7+1+30>81,'late board')
        body.append([p,t,drop,nonq,t+nonq,ii,t+ii,hp,t+hp,down])
    need([min(a[i]for a in body)for i in [4,6,8]]==[46,45,46],'minima')
    highSeq=[2915000]
    for i in range(4):highSeq.append(bonus(highSeq[-1])+5000)
    need(max(highSeq[:4])<2944000 and 2944-8-5*5>2910,'high returns')
    return dict(sales=body,slat=highSeq,highReset=9,late=30)


def axesN():
    # Oriel rollout uses min(day+2,30). Check each eligibility mask.
    pocket={}
    for name,z in hotN.items():
        tag,l,h,n,law,mode,k,q,*rest=z.split('.')
        l,h=map(int,(l,h))
        need(n=='71'and mode=='67'and law=='7'and k=='19'and q=='1','entry flags')
        rate=min(130,VX[h+2])
        for d in range(l,h+1):
            adr=tag+'_'+str(d)
            need(adr not in pocket and rate>=min(130,VX[d+2]),'phase')
            need(d+71-d+10==81 and d+10+14<=h+10+14,'rate')
            pocket[adr]=[name,l,h,rate,d+10,DX[d+2]-DX[d+1]]
    need(set(pocket)=={q+'_'+str(d) for q in 'cnau' for d in range(1,29)},'supply')
    need({k for k,v in pocket.items()if not v[-1]}=={q+'_2'for q in 'cnau'},'empty motion')
    return pocket


def clocksN():
    return dict(fresh=freshN(),cold=coldClockN(),low=lowClockN(),active=axesN())


def crownN():
    n=0
    xx=[["12","fallingBlock",3520,24],["12","fallingBlock",3592,24],
        ["12","fallingBlock",3496,16],["12a","zipMover",3840,16],["12a","zipMover",4104,24]]
    m=geo_apex()['moving']
    need(m==[[3840,16,24,2816,[[3896,-2816]]],[4104,24,32,2840,[[4104,-2904]]]],'cars')
    # Before X=3860, ground at 2736 upwards: no opening of width 8
    # between the eastern end of the solid roof and the stationary H.
    for h in (6,11):
        for x in range(3796,3860):
            for g in range(2736,2802):
                r=atW(x,g,h)
                if x<=3812:need(r==(g+h<=2800),'chamber crown')
                if 3813<=x<=3843:need(r==(g+h<=2792),'arch')
                if x>=3844:need(r,'east clearance')
                # g above the bottom of H but below the top
                if x>=3828 and g>=2796:
                    need(not r or 3836<x<3860 and g+h>2792 and g<2816,'CH')
                n+=1
        for x in range(3813,3840):
            for g in range(2736,2793-h):
                need(atW(x,g,h),'inside')
                for sign in [-1,1]:
                    for step in [1,2,3,5]:
                        need(atW(x+step*sign,g,h) and g+h<=2792,'no rebuy Q')
                        n+=1
        # A ceiling correction farther east than X=3796 needs free space
        # in the direction of motion at the obstructed height.
        for x in range(3796,3821):
            for g in range(2765,2803):
                need(atW(x,g,h) or all(not atW(x+i,g,h) for i in range(1,6)),'slope')
    # Dash A<=17; active pure retires at 11; at most six further actions.
    # The final <=6 reads are allowed one camera clip and ANY late corner.
    need(2796-6*5>2736 and 3820+6*2+7<3840,'coast')
    need(6*11<90 and 6*90*DT<10 and 1+10>6,'H late')
    need(3795+6*(3+5)+7<3860 and 3820+6*3+7+5<3860,'Q too early')
    need(170*DT<3 and 160-3*14<=120 and 6+11-14>=3,'height coast')
    need(53>13*4.001 and 178-5*14<=120 and 185-10*14<=120,'old jump')
    return dict(contacts=n,movers=xx,cap=[3840,3860],motion=[17,11,6,10])
def turnN():
    # At an earliest passenger of 1, outbound p=30 is at slot >=38.
    # The return cannot start before 69. Even allowing p=1 in slot 67
    # there has been no whole pixel to the west through slot 75.
    need(spansO()==[6,10,15,30,18,4],'engine')
    need(1+7+30+30>=67,'occupied slots')
    f=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    dt=f(.0166667);need(F(dt)==DT,'step')
    t=0;trace=[]
    for j in range(1,12):
        t=f(t+f(dt*.5))
        angle=f(f(math.pi*.5)*t)
        _,factor=ease(t)
        vector=f(3896-f(56*factor))
        trace.append([j,int(round((3896-vector)*4096)),3896-round(vector)])
        if j<=9:
            need(angle<.119 and F(56*119**2,2*1000**2)+F(1,100)<F(1,2),'position safe margin')
            need(3896-round(vector)==0,'west slot')
    need(2826+1+(104-21-75)*10<2911 and 81-21<67,'late interference')
    return dict(trace=trace,earliest=67,clean=75,limit=83)
def forceN():
    geom=clearanceO()
    need(json.loads(json.dumps(geom))==cert('oriel12')['pulse']and speedsO()==cert('oriel12')['tail'],'original width')
    # Oriel fees re-used for the last shunt. Strengthened local cases
    # below; use a generous 1/2^14 column per movement for float loss.
    def width(v):return sum(v)*DT-1-F(len(v),2**14)
    prints={}
    def witness(k,u,w=23):
        dist=width(u)
        need(dist>w,k)
        prints[k]=[list(map(str,u)),str(dist),w]
    # Each entry is an upper-travel *contradiction*: these hypothetical
    # ending speeds would cost more space than is available.
    need(60*DT>1 and 60*DT-F(1,2**20)>1,'one pixel')
    witness('eight',[210]+[170+F(43*j,10)for j in range(1,8)])
    witness('f0',[210]*6+[250])
    witness('lateSuper',[250]*6)
    witness('laterHyper',[260]*6)
    witness('high',[325-11*i for i in range(5)])
    witness('shadow',[390]*5,29)
    # Last renewed dash is horizontal at Super; high-to-top passage
    # must contain a true descent. Measured here from 2944 DOWN.
    need(2944-1-(5+4)*4.001>2903 and 2944-1-7*4.001>2903,'descent')
    need(2904-1+13==2916 and 2917-8>2903,'bonk')
    need(105-6*15.001>0 and 52.5-3*15.001>7,'age')
    need((105+130)*.5<=118 and 7+1<12 and 260-3*4.3<250,'break')
    need(2816+1+5*4.001<2840 and 2792+11*4.001<2840,'lower jump')
    # No WSR from the western lip and no horizontal passenger lift at
    # an unassisted crossing or a later unassisted witness in this band.
    need(2826+1+10*4.001<2869,'cold H warmth')
    need(2926-2*8>2909 and 3813+5<3840,'cold deposit')
    need(2944-8-4*5>2909 and 4124-4095==29,'no grace after high')
    prints['side']=[60,str(60*DT-F(1,1000000)),1]
    return dict(width=prints,top=geom['top'],handoff=geom['contacts'])
def stripN():
    # Look at eight end receipts; apply the rate law to the latest seven
    # only. A special initial sale could be earlier; count even an F at 0.
    # P: ordinary +40; W: inherited (not west-resetting) dash/launch rate;
    # X: standard west 240 reset in a horizontal dash. F: no displacement.
    # O: ordinary drift. S/H purchases treated separately below.
    def inspect(target,stock,ordinary=7):
        n=8
        # A charged suffix contains no new F0 or active charge-recovering
        # direction, only ordinary drift. For the broad suffix deliberately
        # forget all the minimum brake and most restrictions on W.
        strokes='OP' if stock else 'OPWF'
        counts=collections.Counter();cheapest=10**6;winner=None;lim=[]
        for symbols in product(strokes,repeat=n):
            if symbols.count('F')>1:continue
            if symbols[1:].count('P')>1:continue
            v=target*10;cost=0;last=[]
            for i in range(n-1,-1,-1):
                op=symbols[i]
                # d is the observed post-speed, or the effective F0 escrow.
                last.append(v)
                if op!='F':cost+=v
                if i==0:break
                if op=='P':v-=400
                if stock and i>=8-ordinary:v+=43
            need(min(last)>=1700,'cannot renew from a small reset')
            # An intervening X with W at most 240 would have to be
            # followed by P within <=6 subsequent movements in this
            # window (or it cannot produce the target). A cancellation
            # to a +40-ready ordinary action at this rate is not available
            # in the strip. Earlier resets still pay all eight receipts.
            if not stock:
                for j,x in enumerate(last[:-1]):
                    if x<2400:need(0<j<=6 and 'P'in symbols[n-j:],'reset')
            counts['words']+=1
            counts['ties']+=int(cost==cheapest)
            if cost<cheapest:
                counts['ties']=1;winner=''.join(symbols);cheapest=cost;lim=last
        need(cheapest>600*24,'real width')
        return dict(checked=counts['words'],ties=counts['ties'],minimum=cheapest,example=winner,rates=lim)
    fine=inspect(210,True);broad=inspect(250,False)
    # Even if an earlier direction has carried through high recharge.
    partial=inspect(210,True,4);need(partial['minimum']==14946,'four brakes')
    need(fine['minimum']==15204 and broad['minimum']==15100,'min costs')
    # A half-height launch can be held or released but does not change
    # its horizontal law. No further requests are available in this case.
    hints=[]
    for age in range(6):
        low=max(0,52500-15001*age)
        distance=sum(325-11*j for j in range(age+1))
        hints.append([age,low,distance])
        need(low>16 or distance>24*60,'half fall')
    return dict(stock=fine,four=partial,active=broad,half=hints)


def levy(ledger,timing):
    from .network import records
    from .layers import summary
    days={}
    programs={}
    total=0
    surface=cert("oriel12")["pulse"]["geometry"]["solid"]
    need(set(ledger)==set(labels) and len(ledger)==42,"second-room family")
    for k,j in ledger.items():
        z=labels[k]
        s=raw(j["kernel"]).decode()
        # A single uninterrupted receipt is not a timed intake file.
        raw_rows=raw(j["ledger"]).decode().splitlines()
        p=[list(map(int,line.split())) for line in raw_rows if line[0].isdigit()]
        n=z["n"]
        need(j["kernel"]["id"]==z["code"] and j["ledger"]["id"]==z["report"] and
             j["inputs"]["g"]["id"]==z["world"]==surface and
             not z["prior"] and not z["masks"] and
             j["args"]==["g",str(n),str(z["m"]),"0","-","-"],"fresh acceptance "+k)
        need([row[0] for row in p]==list(range(1,n+1)) and p[0][1]>0 and
             all(a[4]==b[1]for a,b in zip(p,p[1:]))and
             max(max(row[1:5]) for row in p)==z["peak"],"second-room layers "+k)
        bill=summary(raw_rows[-1])
        need(bill==z["summary"] and bill["Cleared"]>0 and
             not any(q for tag,q in bill.items() if tag!="Cleared"),"open offer")
        total+=bill["Cleared"]
        days[k]=n+1
        if k in hotN or k=="shadow":
            i=16 if k=="shadow" else int(k[1:])
            need(n==71 and p[i-1][15]>0 and not any(a[15] for a in p[:i-1]),"paid seed "+k)
            need("miles[]={"+",".join(map(str,DX))+"},rates[]={"+",".join(map(str,VX))+"};" in s,
                 "motor cap")
            if k in hotN:
                a,b,c,h,_,_=timing["active"][k[0]+"_"+str(i)]
                need(a==k and b==i and f"constexpr int heat={h}*YS;" in s and
                     f"if(day<={c+10}+14)" in s and f"day<{i}||day>{c}" in s,"issue dates")
                need("a.jump&&day+a.jump<=" in s and "a.high&&day+a.high<=" in s and
                     "p.u+=oldLift()/2;" in s,"hot expiration")
                if k[0]=="n":
                    need(all(a in s for a in ("b.l>1500","118*YS","b.l,250*XS")),"fast west")
                if k[0]=="c":
                    need("a.l=1260;" in s,"stock")
                programs[k]=c-i+1
    need(total==cert("needle12a")["runs"]["arcs"] and len(programs)==26 and
         sum(programs.values())==112,"hot projection")
    need([days[k] for k in ("ridgeFresh","ridgeAge","ridgeEmpty","ridgeQ")]==[36,36,37,38],
         "arch heights")
    cold=timing["cold"]["price"]
    need(all(tag in days and days[tag]==cost for tag,i,start,cost in cold),"cold receipt")
    return total,min(start+cost for tag,i,start,cost in cold),10+days["shadow"]


def timecheck(tasks):
    q=cert("needle12a")
    timing=clocksN()
    need(timing==q["clocks"],"schedule")
    force=dict(clock=turnN(),crown=crownN(),force=forceN(),invoices=stripN())
    need(all(q["physics"][k]==v for k,v in force.items()),"calendar witness")
    total,cold,hot=levy(tasks,timing)
    need(cold>=90 and hot>=82 and freshN()["normal"]-1<=hot+1,"joint contradiction")
    return total,cold,hot


def predecessor(ledger):
    # No forecast or suffix film. Rebase the older no-lift / hot clock
    # on its actual offer dates, which Needle reuses in a different window.
    from .layers import parse
    target=cert("oriel12")
    proof=target["ledger"]
    waves=set()
    hand=[]
    fixed=[]
    fees={}
    total=peak=0
    need(set(ledger)==set(proof["tables"]) and len(ledger)==44,"missing oriel survey")
    for k,o in proof["tables"].items():
        j=ledger[k]
        n=o["n"]
        raw0=raw(j["ledger"])
        body=raw(j["kernel"]).decode()
        need([j["kernel"]["id"],j["ledger"]["id"],j["inputs"]["g"]["id"]]==
             [o["code"],o["report"],o["world"]] and o["world"]==target["pulse"]["geometry"]["solid"] and
             not o["prior"] and not o["masks"] and o["m"]==int(k=="archUp") and
             j["args"]==["g",str(n),str(o["m"]),"0","-","-"],"offer "+k)
        rows,stat=parse(raw0,n)
        need(rows[0][1]==o["initial"]>0 and all(x[4]==y[1] for x,y in zip(rows,rows[1:])) and
             max(max(row[1:5]) for row in rows)==o["peak"],"state continuity "+k)
        need(stat==o["summary"] and stat["Cleared"]>0 and
             not any(v for key,v in stat.items() if key!="Cleared"),"unresolved prefix "+k)
        if "to" in k and k[1:2].isdigit():
            lo,hi=map(int,k[1:].split("to"))
            mode=k[0]
            need(n==62 and rows[0][1]==1 and 1<=lo<=hi<=28 and mode in "cnua" and
                 "if(!press||day<"+str(lo)+"||day>"+str(hi)+")return;" in body and
                 rows[lo-1][15]>0 and all(not x[15] for x in rows[:lo-1]),"phase support "+k)
            for index in range(lo,hi+1):
                need((mode,index) not in waves,"duplicate sale")
                waves.add((mode,index))
            hand.append([mode,lo,hi,k,rows[lo-1][15]])
        else:
            if k.startswith("arch") or k=="melt":
                need(n==(29 if k in ("melt","arch") else 36),"renewed shaft")
            fixed.append([k,rows[0][1],n])
        total+=stat["Cleared"]
        peak=max(peak,o["peak"])
        fees[k]=n+1
    need(waves==set(product("cnua",range(1,29))) and hand==proof["transfers"] and
         fixed==proof["static"] and [total,peak]==[proof["count"],proof["peak"]],"prior windows")
    dates=timingsO()
    need(dates==target["slots"] and all(sum(a<=d<=b and name==c and count>0
         for name,a,b,k,count in hand)==1 for _,_,d,*_ in dates["clock"] for c in "cnua"),
         "oriel purchase")
    stamps=gateO()
    need(stamps==target["static"] and all(fees[k]==n and n+e>=82
         for k,_,e,n in stamps["cross"]),"original cold crossing")
    return total,len(waves)
