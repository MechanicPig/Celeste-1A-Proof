"""Independent clocks, keeping each upper stair and its wall budget together.

Integer capacity checks and outward bounds: Arcade -> Arbor -> Watershed.
Binary32 operations below are rounded at each engine read.
"""
from fractions import Fraction as R
from functools import lru_cache
from math import ceil
import struct

from .chain import certificate as cert
from .store import require as need
from .network import networks

Fr=R


def f32(x):
    return struct.unpack("<f",struct.pack("<f",float(x)))[0]


@lru_cache(None)
def patches():
    return networks()["watershed6"]["logic"]["windows"]


def rock(i,j):
    for z in patches():
        x,y=z["corner"]
        if 0<=i-x<z["columns"] and 0<=j-y<len(z["masks"]):
            return (z["masks"][j-y]>>(i-x))&1
    raise ValueError("uncovered cell "+str((i,j)))


@lru_cache(None)
def atW(x,g,h=6):
    need(h in (6,11),"unknown body")
    return not any(rock(i,j)
                   for i in range((x-4)//8,(x+3)//8+1)
                   for j in range((-g-h)//8,(-g-1)//8+1))


def addPlate(x):
    u=x
    for z in (1288000,1328000):
        if x>=z-19000:u=max(u,min(x+1000,z+1000))
        if x>=z-6000:u=max(u,min(x+6000,z+1000))
    return u


def gain(v):
    return max(4001,min(5000,(2000*v+59)//60-4000+2))


def rising(H,rates,high):
    a=[1000*H]*12
    out=[max(a)]
    for t in range(80):
        b=list(map(addPlate,a))if high else a
        if t<len(rates):
            a=[max(b)+rates[t]]*12
        else:
            a=[b[11],*(x+4001 for x in b[:10]),max(b[10],b[11])+3170]
        out.append(max(a))
    return out


def firstBand(line,g):
    return next(n for n,v in enumerate(line)if v>=1000*g)


def billDay(d,H,rate):
    rows=[]
    # If final direct event at day 1 is before the update, that
    # rider pose already costs 93; after the update it also costs 93.
    fee=max(93,91+d)
    for k in [0,1]:
        line=rising(H,rate,k)
        low,mid,high,end=[firstBand(line,max(g,1328*k)) for g in (1304,1317,1322,1450)]
        lengths=[low+40,low+36,mid+35,high+34,end]
        rows.append(dict(route=k,dates=[low,mid,high,end],price=[p+fee for p in lengths],
                         min=fee+min(lengths),reach=line))
    return dict(day=d,base=H,fee=fee,rate=rate,rows=rows,total=min(t['min']for t in rows))


def motor(rails):
    lo,hi=rails['samples']
    s=rails['velocity']
    need(len(hi)==31 and s[:11]==[5,13,21,28,36,44,51,59,66,73,80]and hi[18]==20
         and hi==sorted(hi) and len(s)==30 and s[20]>130,'samples')
    out=[]
    for d in range(1,30):
        top=1161 if d<=26 else 1166
        p=[[i,top+hi[i],hi[min(30,d+4)]-lo[max(0,i-2)]]for i in range(max(0,d-8)+1)]
        H=max(a+b for i,a,b in p)if d<=28 else 1226
        band=rising(H,[5000]*12,True)[:12]
        need(max(band)<=1283000 and (d>26 or max(band)<1269000),'credit')
        # Regions d=9..18 stay <=240. Later, charge separately
        # for the local peak, decay tail and cooled calendar.
        v=240 if d<=18 else min(291,162+max(s[:d-8]))
        rate=[]if d<=8 else [gain(min(v,291-14*max(0,n-24)))for n in range(1,33)]
        z=billDay(d,H,rate)
        out.append(dict(**z,velocity=v,unsettled=band,advances=p if d<29 else []))
    return out


def plus(y,bands):
    b=[y]
    for s in bands:
        if y>=(s-19)*1000:b.append(min(1000*(s+1),y+1000))
        if y>=(s-6)*1000:b.append(min(1000*(s+1),y+7000))
    return max(b)


def waveZ(start,n,speed=4001):
    x=[1000*start]
    for _ in range(n):x.append(plus(x[-1],[1288,1328])+speed)
    return x


def bill_gate6():
    rows=cert('arcade6')['movement']['lift']
    rail=cert('flume')['tower']['rails']
    hi,lo=rail['samples'][1],rail['samples'][0]
    need(len(hi)==len(lo)==31 and hi[-1]==lo[-1]==48,'zip')
    need(max(hi[i]-lo[max(0,i-2)]for i in range(31))<=6,'lag')
    need(max(hi[i]-lo[max(0,i-14)]for i in range(31))<=32,'old hop')
    need(max(rail['velocity'][:10])==73,'early')
    pts=[]
    for d in range(9,30):
        r=rows[d-1]
        need(r['day']==d and r['fee']+18==109+d,'credit')
        cost=109+d
        premium=min(1215,r['base'])*1000
        q=premium;arms=[q]
        # Until first crossing 1243, no useful board bonus. Until 1307,
        # only the 1288 slat. Allow the looser old rates, no stock check.
        lo=999;we=999;eb=999;pre=999
        for j in range(1,40):
            gain=r['rate'][j-1] if j<=len(r['rate'])else 4001
            q=plus(q,[1288,1328])+gain
            arms.append(q)
            if q>=1243000:lo=min(lo,j)
            if q>=1307000:we=min(we,j)
            if q>=1304000:eb=min(eb,j)
            if j<=13 and q>=1264000:pre=min(pre,j)
        need(we>=17 and cost+we>=150,'left gate')
        need(lo>=(13 if d<=18 else 6)and cost+lo>=(136 if d<=18 else 140),'right gate')
        # The arm may retain a charged speed acquired before the cut.
        pts.append([d,cost,premium,lo,we,eb,pre,arms[:14]])
    return pts


def gifts(g,allow=True):
    drift=max(g,min(g+1000,1289000))if g>=1269000 else g
    if allow and g>=1282000:drift=max(drift,min(g+7000,1289000))
    return drift


def relaxedAR(base,n,free):
    # Early rail. Cost of alignment is ignored; a new request still
    # requires 12 slots, with at most 10 fast steps after each such request.
    t=[base]*12
    hist=[t]
    for _ in range(n):
        p=[gifts(x)for x in t]
        t=[p[-1]]+[x+4002 for x in p[:10]]+[max(p[10:])+free]
        hist.append(t)
    return hist


def lateAR(base,n,rates,allow,zero=0):
    # Only a possible aligned history needs to point to a request;
    # it can lie anywhere, even in the second half of the trace.
    raw=[base]
    for j in range(n):
        raw.append(gifts(raw[-1],allow)+(0 if zero==j+1 else rates[j]))
    return raw


def timersAR():
    def n(x,t):
        u=f32(x)
        n=0
        while u>0:
            u=f32(u-t)
            n+=1
        return n
    vals=(.1,.15,.16,.2,.25,.3,.5);t=R(4473933,2**28)
    z=[n(x,f32(t))for x in vals]
    other=[n(x,f32(1/60))for x in vals]
    need(z==[6,9,10,12,15,18,30]and other[3]==13 and 900*t*3>45,'clock')
    need(117+8+29+30>182 and 133+8+29+30>182,'outbound')
    return dict(clock=list(t.as_integer_ratio()),counts=z,wrongDT=other)


def heightQ():
    # A hot Q after an actual X credit >350, with a long residual, must buy F0
    # at age 1 or 2. H contact is after Q. Even grant six (!) pixels of old
    # V pre-motion before F0, plus every V motion separately.
    rail=cert('flume')['tower']['rails']
    lo,hi=rail['samples']
    span=lambda n:max(x-lo[max(0,i-n)]for i,x in enumerate(hi))
    need(span(11)==26 and span(12)==28 and span(2)==6,'carrier window')
    age=[]
    for f in [1,2]:
        for t in range(f,12):
            for h in range(t+1):
                # last H before or after dash request. Allow an extra full slot
                # of V assignments either way; old pointer ends before F.
                main=[0 if j==f else (4001 if j>f else 5000) for j in range(h+1,t+1)]
                high=1158000+6000+span(t-h+1)*1000+sum(main)
                need(high<1243000,'two old continuations suffice')
                age.append([f,t,h,high])
    need(12+6+1>17 and 1+12>12 and 3+12>14,'climb, renewal, recovery')
    need(241*R(1201,1000)**2<350 and 14-12==2,'deferred charge')
    return dict(maxima=max(x[-1]for x in age),ages=age)


def earlyHop():
    rail=cert('flume')['tower']['rails'];lo,hi=rail['samples']
    need(len(hi)==len(lo)==31 and min(lo[j]-hi[j-1]for j in range(7,31))>=1,'rolling')
    # Last three S before P. P with H lease must be no later than
    # forward sample 8 if there is still a later move of the pointer.
    history=[[i,lo[i],hi[i],min(lo[j]-hi[j-1]for j in (i-2,i-1,i))]
             for i in range(3,31)]
    last=max(i for i,l,h,w in history if w==0)
    need(last==8 and hi[last+12]==24,'early climbing')
    lastV=1160+hi[last+12]
    ceilings=[lastV*1000+2001+12*5000,
              (lastV+1+6)*1000+12*4001,
              (lastV+1+6)*1000+12*5000]
    need(max(ceilings[:2])<1248000 and ceilings[-1]<1264000,'with early credit')
    # V contact is lost upward only if at g=top-1. SlipCheck uses points
    # at g+7 and g+11, 11px standing, g+11>top-16.
    side=[g for g in range(-26,0) if not(-16<g+7<=0 or -16<g+11<=0)]
    need(side==list(range(-6,0))and -6-3*(1+3)>-27,'at the lip')
    zone=[]
    for h in (6,11):
        xs=list(range(2196,2213));ys=list(range(1100,1238))
        need(all(atW(x,g,h)for x in xs for g in ys),'free')
        near=[]
        # Enumerate west-facing body edges of terrain within any possible
        # displacement from one of the last three right-wall checks.
        for g in ys:
            for x in range(2197,2228):
                if atW(x,g,h) and not atW(x+1,g,h):near.append((x,g))
        need(not near,'other wall')
        zone.append([h,xs[0],xs[-1],ys[0],ys[-1]])
    need(1154-3*(1+3)>1100 and 1207+3*(2+3)<1238 and
         2196+3+8+5<=2212 and 2212+8+5<2228,'side scope')
    # 5 is not available in conjunction with 8+3: squish at H is after
    # the main motion and there is no demand for an upward correction here.
    return dict(lease=history,top=lastV,ceil=ceilings,lip=side,zone=zone)


def earlyStep():
    # Starting with the P impulse. Use the westmost V ejection as a free
    # restart. An old marker gets its multiplier; H has not yet been used.
    t=R(4473933,2**28);d=R(1201,1000)
    need(206*d*d<350 and 241*d<350 and 325<350,'unfunded X')
    z=ceil(171*d*t)
    # If F starts on the first read we grant the following two hyper steps;
    # otherwise grant one new hyper and a preceding westward step.
    dx=[z*3,2*ceil(325*t),z+ceil(325*t)]
    need(dx==[12,12,10]and 2212-max(dx)>2198 and 2210-2*ceil(325*t)>2196,'fresh H')
    need(2210-ceil(325*t)>2198 and 2212-2*z>2198,'queries')
    a=[1158+32+9*5,1215*1000+8*4001,1215+8*5]
    need(a[0]<1248 and a[1]<1248000 and a[2]<1264,'after H')
    need(ceil(350*t)==6 and 2228+3*(6+5+2)==2267,'F bound')
    return dict(scan=dx,credit=a,x=2267)


def earlyWS():
    z=bill_gate6()
    v=cert('flume')['tower']['rails']['velocity']
    lines=[]
    for d,t,h,*_ in z[:10]:
        speed=max(v[:d-8])
        warm=(max(185,162+speed)*100+2)//3-3000+2
        free=min(4002,max(3170,warm))
        vals=relaxedAR(h,20,free)
        j=next(i for i,y in enumerate(vals)if max(y)>=1243000)
        fee=t+j+28
        need(max(160+speed,185)<190 or fee>=167,'late boost')
        need(max(vals[13])<=1243026 and j>=13 and fee>=165 and 105+speed<=180 and 160+speed<=235,'deadline')
        lines.append([d,h,speed,free,j,fee,max(vals[j-1]),max(vals[j])])
    return lines


def refWS():
    z=cert('arbor6')

    w=bill_gate6()
    rail=cert('flume')['tower']['rails']
    lo,hi=rail['samples']
    need(len(lo)==len(hi)==31 and (hi[-1],lo[-1])==(48,48),'motion')
    need(len(w)==21 and all(v==d+109 for d,v,*_ in w),'V day')
    need(timersAR()['counts']==[6,9,10,12,15,18,30] and 138+8+29+30>203,'ages')
    return w,lo,hi


def westWS():
    w,lo,hi=refWS()
    dt=Fr(4473933,2**28)
    need(900*dt-15>Fr(1,65536)+Fr(1,1000000) and 290-8*15==170,'eight subtractions')
    # Max H (in units of 1/1000) by active m, v>170 at D, or remainder>0.
    z=lateAR(1215000+9*5000,16,[4001]*16,False)
    b=lateAR(1235000,16,[4001]*16,False)
    need(z[10]<1307000 and z[11]<1310000 and b[-1]<1307000 and 235*100-5*1499<170*100,'last ordinary')
    # The current hot variable jump cannot recover after any F (timer <=11).
    # Old Q at or before the last direct V contact, followed by F.
    ref=[]
    for nf in range(1,3):
        for p in range(1,22): # charge age at the first post-d read
            h=1215000
            for age in range(p,22):
                free=5000 if age<=15 else 4769 if age==16 else 4302 if age==17 else 4001
                rise=0 if age==nf else 4001 if nf<age<=nf+11 else free
                h=gifts(h,True)+rise
                need(h<1307000,'too close after F')
            ref.append([nf,p,h])
    need(171*1201**2<350*10**6 and 241*1201**2<350*10**6
         and 29000-8*1499<=17100 and lateAR(1190000,21,[5000]*21,True)[-1]<1307000,'no new H')
    # Geometry needed when moving east with credit >350; the sides of
    # the lower high passage are independent of pose.
    def at(x,y,b):return atW(x,y,b)
    pieces=[]
    for h in (6,11):
        for y in range(1159,1261):
            for x in range(2012,2104):
                if not at(x,y,h):continue
                need(at(x+5,y,h) and at(x,y-1,h),'western wall')
        # Between 2109 and 2155 no placement at this height, up to 1287.
        need(all(not at(x,y,h)for x in range(2109,2156)for y in range(1259,1288)),'middle column')
        need(all(not at(x,y,h)for x in range(2165,2173)for y in range(1267,1296)),'tooth')
        need(all(not at(x,y,h)for x in range(2173,2197)for y in range(1267,1328)),'back')
        need(all(at(x,y,h)for x in range(2164,2173)for y in range(1296,1312)),'corridor')
        need(all(not at(x,y,h) for x in range(2148,2164) for y in range(1307,1328)),'roof')
        need(all(at(x,y,h)==(x>=2164 or y<=1312-h+0) for x in range(2156,2165)for y in range(1260,1307)),'slot')
        land=[]
        for y in range(1159,1261):
            for x in range(2104,2213):
                if at(x,y,h)and not at(x,y-1,h):land.append((x,y))
        need(all(y in (1160,1192)and x>=2109 for x,y in land),'low floors')
        steps=set()
        for x in range(2104,2213):
            for y in range(1159,1261):
                if not at(x,y,h):continue
                for dy in (1,-1):
                    if not at(x,y+dy,h):
                        for u in range(1,6):
                            if at(x-u,y+dy,h):
                                steps.add(x-u)
                                break
        need(steps<={2108,2124,2164,2172,2196} and min(steps)>2103,'nudge')
        pieces.append([h,len(land),sorted(steps)])
    # Four activities of wall carry cannot clear 1288 from a ceiling of
    # 1260, not even with the plate. No horizontal gifts on a hot flight.
    need(lateAR(1260000,5,[4001]*5,False)[-1]<1288000,'retention')
    need(lateAR(1288000,4,[4001]*4,False)[-1]<1307000 and
         1299999+4001<1307000,'at least five / two')
    dt=Fr(4473933,2**28)
    need(350*dt>5 and 2*350*dt>9 and 5*350*dt>18 and 2104+5>2108,'corridor run')
    need(2210-9*6-5*5>2123 and ceil(325*dt)==6,'active pointer')
    need(1193000+5*5000<1235000 and 1158000+32000+9*5000<=1235000,'floor')
    # No large east deposit is created by steering, by a refund or by
    # the one hidden downward multiplier after crossing to X<=2103.
    need(241*1201/1000+41<350 and 325<350 and 192-10<188,'reset')
    nudges=set()
    for h in (6,11):
        for y in range(1159,1307):
            for x in range(2012,2164):
                if at(x,y,h)and not at(x,y+1,h):
                    c=next((x+i for i in range(1,6)if at(x+i,y+1,h)),None)
                    if c:nudges.add(c)
    need(nudges=={2020,2028,2124,2156,2164}and 2024+7*16+5*5<2164 and
         ceil(367*dt)<=7 and 1215+7*5<1254,'short wall or recent clamp')
    return dict(after=z,before=b,extensions=ref,walls=pieces,east=sorted(nudges))


def earlyAgeWS():
    a=earlyWS()
    need([r[0] for r in a]==list(range(9,19))and min(r[5]for r in a)==165 and
       min(r[4]for r in a)==13 and all((r[2]+160<=190 and r[4]>=17)or r[5]>=167 for r in a),
       'cold allowance')
    need(11-(13-10)==8 and 14-(13-10)==11 and 14-(17-10)<=8,'retained')
    return a


def eastWS():
    w,lo,hi=refWS()
    age=cert('arcade6')['movement']['lift']
    a=earlyStep();b=earlyHop()
    # No westbound H assumptions after day 187. Prior absolute 205,4 bounds
    # and geometry through the last check needed before Quarry's broad case.
    need(203+223-147>=276 and 204<138+67,'rider')
    # At most 13 reads from a final direct interaction to an old echo.
    # For a visit to 1264 with echo alive, n>=10, so no new heat.
    need(1215+9*5<1264 and 1208000+2001+12*4001<1264000 and
         1215000+12*4001<1264000,'forced Q')
    # If the only quick rise came from a Q issued *before* P, the
    # last pre-existing hot lease is already at age >=7 at P.
    rates=[5000]*8+[4769,4302,4001,4001]
    need(2*max(0,290000-16*14990)-240000<4769*60 and
         2*max(0,290000-17*14990)-240000<4302*60,'decay')
    limits=[1208000+2001+sum(rates[:11]),1215000+sum(rates[1:11])]
    need(max(limits)<1264000 and 12+6>=18 and 1+6==7 and 1+12>12,'no late F')
    dt=Fr(4473933,2**28)
    need(ceil(206*dt)==4 and 2228+3*(4+2)<=2246 and 2246<2256,'exit width')
    gap=[]
    # Check actual nudges; merely counting such a nudge as a main sweep
    # would be too strong near the right edge of the 1264 shelf.
    for h in (6,11):
        for x in range(2228,2256):
            for y in range(1228,1276):
                if not atW(x,y,h):continue
                for dy in (1,-1):
                    if not atW(x,y+dy,h):
                        for a0 in range(1,6 if dy==1 else 5):
                            if atW(x+a0,y+dy,h):gap.append((h,x,y,dy,a0));break
    need(not gap,'no east nudge')
    # Profiles of the early paid B/T buyers.
    def lag(d):
        return max(hi[i]-lo[max(0,i-2)]for i in range(min(d-8,30)+1))
    calendar=[]
    for T in range(168,173):
        for d in range(19,1+T-137):
            if T-137-d<1:continue
            j=T-137-d
            vmax=age[d-1]['rate'][0] if d<=29 else 5000
            if d<=29:need(max(age[d-1]['rate'][:j])<=vmax,'phase cap')
            # No echo contributing after last direct V, respectively
            # final echo at least k=1 player step before D.
            by=1161+hi[min(d-8,30)]
            end=1161+hi[T-146]+lag(d)
            jcap=by*1000+j*vmax
            ged=end*1000+j*vmax
            need(jcap<1243000,'no no-echo')
            if T==168:need(ged<1243000,'sufficient cooling on day 168')
            if j<=5:need(ged<1243000,'too little ascent')
            if 6<=j<=9:
                # P+12 is at least k=1 before today's D. Exclude k>=5.
                need(end<=1203 and 1167+hi[T-145-5]+5*j<1243,'time slack')
            calendar.append([T,d,j,vmax,lag(d),by,jcap,end,ged])
    need(1167+hi[27]==1208 and 1208000+8*4001<1243000 and
         1158+32+9*5<1243 and b['ceil'][1]<1243000 and b['top']*1000+2001+7*5000+5*4001<1243000,'H during actual P')
    need(1203000+3*5000+6*4001<1243000 and 1203000+8*5000==1243000 and
         1167+hi[23]+8*5+4.001<1243 and 206+41*3<350,'after Q')
    return dict(tall=limits,early=calendar,gap=gap,prior=[a,b,heightQ()])


def weatherWS():
    return dict(west=westWS(),mid=earlyAgeWS(),east=eastWS())


def curvesWS():
    fw=waveZ
    arms,lo,hi=refWS()
    # Late t >=225. Either a cold leave, a new grant or reloading.
    y=fw(1211,21,4001)
    fresh=max(fw(h//1000,32-(d-1),5000)[-1] for d,T,h,*_ in arms if d<=33)
    need(y[-1]<1304000 and fresh<1304000 and 1180+21*4.001<1304,'cold 22 or hot 33')
    west=[]
    for t in range(151,169):
        need(t-137>=9,'initial')
        z=max(fw(h//1000,t-137-d,5000)[-1]for d,T,h,*_ in arms if 137+d<=t)
        need(z<1291000,'s0 activation')
        west.append([t,z])
    # Low turn via 6a. In the warm subcase p<158 implies d<=20.
    eff=cert('arcade6')['movement']['lift']
    need(all(not x['rate']or max(x['rate'])<=4002 for x in eff[:8]) and max(max(x['rate'])for x in eff[8:20])<=4502,'early rail')
    a=fw(1211,30,4502)
    need(a[16]<1304000 and a[30]+1000<1371000 and
        1337+8*4.001<1371,'no C through 30 or sprint')
    need(fw(1211,7,5000)[-1]<1307000 and min(d-1+j for d,_,__,j,*_ in arms)>=19,'last gates')
    # If s0: V impact cannot reach x=2325 under 33, full grant there
    # still needs at least 21. If no V and through A/B, guard paid C.
    rise=fw(1312,12,4001)
    need(rise[-1]+1000<1371000 and 1337+8*4.001<1371 and
         1329+1+8*5<1371,'s0 after D')
    return dict(none=y,fresh=fresh,first=west,arm=a,rise=rise)


def check():
    import json
    due=cert("watershed6")
    lift=motor(cert("flume")["tower"]["rails"])
    need(lift==cert("arcade6")["movement"]["lift"],"rise ledger")
    measure=json.loads(json.dumps(weatherWS()))
    need(measure==due["exposure"],"west, charged, east envelope")
    need(curvesWS()==due["returns"]["geometry"],"detour dates")
    return len(lift),len(measure["east"]["early"]),len(measure["mid"])
