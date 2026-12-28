"""Supply conditions before the two high falling blocks (Slalom).
All calculations here are in the frame of the 12 controller, not the
physical origin of the room. x=X-3400, f=Y+2920, g=-Y.
"""
from functools import cache
from itertools import product
from fractions import Fraction as Rn
from math import ceil, floor

from .chain import certificate as cert
from .store import require as need,raw
from .network import records,networks
from .receiver import DT,ease,f as fp
from .layers import summary

boards=((29,59,224),(109,123,112),(325,347,208))


def grid():
    return geometry()[0]


@cache
def geometry():
    z=networks()["cleft12"]["jobs"]["A2"]
    data=raw(z["inputs"]["cells"]).decode().splitlines()
    need(int(data[0])==12 and len(data)==52 and all(len(x)==62 and
         set(x)<={"0","1"} for x in data[13:]),"twelve board")
    return data[13:],data[1:13]


@cache
def calY(span=56):
    # Allow 1/64 pixel on either end of each velocity difference.
    t=0.
    v=[]
    eps=Rn(1,64)
    for i in range(31):
        v.append(span*Rn(ease(t)[1]))
        t=min(1.,fp(t+fp(2*DT)))
    low=[ceil(x-eps-Rn(1,2)) for x in v]
    high=[floor(x+eps+Rn(1,2)) for x in v]
    speed=[0]+[ceil((b-a+2*eps)/Rn(DT)) for a,b in zip(v,v[1:])]
    need(all(high[i-1]<=low[i] and v[i]-v[i-1]>2*eps for i in range(1,31)),"rider phases")
    return dict(low=low,high=high,speed=speed)


def rangesW(xs):
    rows=[]
    for x in xs:
        if rows and rows[-1][1]+1==x:
            rows[-1][1]=x
        else:
            rows.append([x,x])
    return rows


def shift_table(limit=67,t=23):
    v=res=total=0;dt=4473933/(1<<28)
    s=[0]*(t+13)
    while len(s)<=limit:
        v=min(160,fp(v+fp(500*dt)))
        res=fp(res+fp(v*dt));r=round(res)
        need(0<=r<=3,'linear brake')
        res=fp(res-r);total+=r
        s.append(total)
    return s[:limit+1]


def layoutSL(t):
    need(112<=t<=122,'admit up to last pass at 128')
    nd=t+6-1-64
    rd=min(nd,t+6-1-(69 if t<=120 else 71))
    delta=shift_table(nd,0)
    return nd,rd,delta,delta[-1],delta[rd]



def shapesSL(t):
    *_,left,right=layoutSL(t)
    return ((92,116,136,24,72),(116,148,32,40,left),(188,220,72,32,right))


bounds=shapesSL(120)


def lip(x,y):
    return any(a<=x<=b and f==y for a,b,f in boards)


@cache
def tile(x,y,h):
    return any(grid()[j][(x+20)//8:(x+27)//8+1].count('1') for j in range((y-h+24)//8,(y+23)//8+1))


def active(x,y,h,s):
    return tile(x,y,h) or any(d>=0 and l<x<r and t+d<y<t+d+a+h for (l,r,t,a,_),d in zip(bounds,s))


def lanes(x,y,h):
    areas=[]
    for l,r,t,a,L in bounds:
        areas.append((-1,)+tuple(k for k in range(max(0,y-t-h-a+1),min(L,y-t)+1)) if l-4<x<r+4 else (-1,))
    return product(*areas)


def flankC():
    cases=blocked=0;faults=[];skips=[]
    for h in (6,11):
        candidates=set()
        for x in range(12,421):
            for y in range(12,241):
                if not tile(x,y,h) and (tile(x,y+1,h) or lip(x,y)):
                    if any(not tile(x+s,y+1,h)and not lip(x+s,y)for s in (-4,-3,-2,-1,1,2,3,4)):
                        candidates.add((x,y))
        for l,r,t,a,d in bounds:
            for z in range(d+1):
                for x in (*range(l+1,l+5),*range(r-4,r)):
                    if not tile(x,t+z,h):candidates.add((x,t+z))
        for x,y in sorted(candidates):
            for k in lanes(x,y,h):
                if active(x,y,h,k)or not(active(x,y+1,h,k)or lip(x,y)):continue
                for s in (-1,1):
                    j=next((j for j in range(1,5)if not active(x+s*j,y+1,h,k)and not lip(x+s*j,y)),None)
                    if j is None:continue
                    cases+=1
                    a=next(i for i in range(1,j+1)if not active(x+s*i,y+1,6,k)and not lip(x+s*i,y))
                    b=next((i for i in range(1,j+1)if active(x+s*i,y,h,k)),j+1)-1
                    if b<j:
                        blocked+=1
                        if b==0:faults.append([x,y,h,*k,s,j])
                    if b>a:skips.append([x,y,h,*k,s,j,a,b])
    return cases,blocked,faults,skips


def stockC(cases):
    flags=[]
    for q in range(8):
        r=[a for a in cases if a[1]==q]
        need(r and all(len(v)==8 and v[2]>0 and v[0]<=80 for v in r),'shape')
        p=min(v[0] for v in r)
        flags.append([p,q,len(r),sum(v[2]for v in r),*[max(v[i]for v in r)for i in range(3,7)]])
        for t,i,count,borrow,d,v,g,y in r:
            need(g==0 and t>=(64 if q<4 else 71)+(3 if q%2 else 0),'class')
            need(y<=(82 if i<4 else 114),'high side')
            if q<2:
                need(t>=66+3*(i%2),'normal vs C')
                if t<=69:need(d+901<=130*60 and max(borrow,v,130*6)+240<=300*6,'spr distinct')
            if q%4<2:
                need(d+901<=205*60 and max(borrow,v,130*6)+240<=400*6,'upper charge')
            else:need(borrow==v==0 and d<=80*60+2,'climb')
    # At the two normal pre-observations there is no floor.
    floors=[]
    for x,t in ((116,170),(148,82),(220,114)):
        for y in range(137 if x==116 else 12,t+1):
            for h in (6,11):
                if active(x,y,h,(0,0,0)):continue
                need(not active(x,y+1,h,(0,0,0))and not lip(x,y),'no fresh floor')
                floors.append((x,y,h))
    return dict(rows=cases,transfers=flags,floorChecks=len(floors))

def reachSL(offers):
    bills={'Q9':[],'T1':[],'T2':[]}
    for u in offers:
        t,j,count,g,vy,d,v,l,rB,lB,cd,gr,hot,jump,strong,mark=u
        cn=j>=2
        before=g+(0 if cn else 3)
        need(not gr and not rB and not strong and count>0 and t<=48,'pressure')
        if t<38:
            row='Q9'
            need(j%2==0 and not hot and not mark and not jump and before<=2767,'spent bandwidth')
            if not cn:
                need(max(l,lB,780)+241<=250*6 and d+901<=160*60,'turn and fall')
        elif j%2:
            row='T1'
            need(not hot and not jump and before<=2769,'paid bandwidth')
            if not cn:
                need(max(l,lB,780)+241<=265*6 and d+901<=180*60,'limit')
        else:
            row='T2'
            if cn:need(not jump,'attached')
        bills[row].append((t,j,count,before))
    out={}
    for k,a in bills.items():
        need(a,'class '+k)
        out[k]=[min(w[0]for w in a),max(w[0]for w in a),sum(w[2]for w in a),max(w[3]for w in a)]
    need(out['Q9'][:2]==[28,37]and out['T1'][0]==38 and out['T2'][0]==38,'first')
    return out


def centralSL(t):
    moving=shapesSL(t)
    # Movable 26 is not an additional stationary hazard.
    x,y=192,72
    need("192 69 24 3" not in geometry()[1],"spike still stationary")
    # The one-pixel test on each individual candidate, not on the union.
    def under(p):
        origin=p[0]+4,p[1]-4
        return x<origin[1]and origin[0]<x+24 and p[2]==y
    need([i for i,w in enumerate(moving)if under(w)]==[2],'spike donor')
    need(all(not (x<r-3+8 and l+3<x+24 and y-3<b+5 and b<y+1) for l,r,b in boards),'no plate')
    need(all(grid()[(y-1+24)//8][(u+24)//8]=='1'for u in range(192,216)),'static at rest')
    states=0
    for X in range(189,220):
        for q in range(49,203):
            if tile(X,q,6):continue
            need(not tile(X,q+1,6)and not lip(X,q),'empty vertical column')
            states+=1
    # Explicit contact witness: the upper edge cannot overtake
    # a body below it. Covered from the instant of each downward move.
    a,b,f,w,m=moving[2]
    overlap=0
    for h in (6,11):
        for shift in range(m+1):
            for X in range(a+1,b):
                need(X+4>x and X-4<x+24,'lateral hurtbox')
                new=f+shift
                need(new-2>new-3 and new-h<new,'vertical')
                for size in range(0,min(3,shift)+1):
                    old=new-size
                    need(old+w+h>new,'not from below')
                    overlap+=1
    need(55-6>48 and f+m+w+11<=220,'band')
    return dict(contacts=overlap,empty=states,cap=m,holder=26)


def tideSL(t):
    B=shapesSL(t)
    need(B==bounds,"chart age")
    blocks,stops,wrong,skip=flankC()
    need(blocks and not (stops or wrong or skip),'down through gap')
    nd,rd,values,*_=layoutSL(t)
    count=ban=0
    for i in (1,2):
        x0,x1,y,h,z=B[i]
        for d in range(z+1):
            for k in range((x0+28)//8,(x1+19)//8+1):
                for j in range((y+d+24)//8,(y+d+h+23)//8+1):need(grid()[j][k]!='1','no tile change')
        for f in range(13,(nd if i==1 else rd)+1):
            p=y+h+values[f-1];u=y+h+values[f]
            for x in range(x0+1,x1):
                for H in (6,11):
                    for pre in range(p,u):
                        if tile(x,pre+H,H):ban+=1;continue
                        for v in range(pre+1,u+1):
                            need(not tile(x,v+H,H),'live solid squeeze')
                            count+=1
    need(count and ban and 72+B[1][4]+11+8<=242,'charts')
    return dict(steps=values,shape=[list(k)for k in B],tall=ban,full=count,flanks=blocks)

def brakeSL(last=82):
    L=shift_table(65,0)
    need(L[44:49]==[61,64,66,69,72],'squeeze dates')
    cases=[]
    for first,y in [(64,82),(69,114)]:
        for s in range(73,last+1):
            for r in range(first,s+1):
                path=[y]
                for i in range(r+1,s+1):
                    ceiling=path[-1]
                    if ceiling>=200-3*(s-i+2)-5:ceiling+=6
                    if i-1-r>=15:ceiling+=6
                    # No snap on empty bands. Values smaller than the band
                    # are always allowed to take the larger update.
                    if i-1-r<15 and (81<=ceiling<=108 or 115<=ceiling<=132):ceiling+=5
                    else:ceiling+=8
                    path.append(ceiling)
                cases.append([path[-1],s,r,first,path])
    # Validate each row of every fixed support, including extended boundaries.
    rows={}
    for y in range(10,234):
        candidates=[x for x in range(12,421)if not tile(x,y,6)and (tile(x,y+1,6)or lip(x,y))]
        if candidates:rows[str(y)]=rangesW(candidates)
    need(not any(str(y)in rows for j,k in [(79,111),(113,135)]for y in range(j,k+1)),'air')
    rise=[2688]
    for _ in range(19):
        u=rise[-1];high=u
        for y in (2696,2712,2808):
            if u>=y-6:high=max(high,y)
            elif u>=y-18:high=max(high,u+1)
        rise.append(high+5)
    return dict(earliest=73,drop=max(cases),rows=rows,gain=rise)


def quotaSL():
    # Simultaneously controls fresh and carried eastern multipliers.
    values=[]
    for v,past,days,limit in ((390,False,20,4094341),(325,True,20,4094837)):
        # guard=-30: no positive H phase before examination.
        forward=tunnelY(v,days,-30,past)
        inverse=expandC(v,days,past,False)
        need(forward==inverse and max(inverse)==limit<4095000,'no eastern wall')
        values.append([v,past,days,forward])
    need(2745000+4001*9<2782000 and 2745000+4001*21<2840000,'column')
    c=calY()
    need(c['high'][:4]==[0,0,0,1] and max(c['speed'][:4])<=26,'Zip')
    # If V not at the foot nor the immediate trigger, the only last
    # moving surface or prior surface for the side-flag is near the west.
    s=(390+4+49*21+120)*Rn(1201,1000)**3
    need(s<2800 and 3891+8+47<4098,'isolated middle')
    return values


def boundSL(n,start):
    # Move each single multiplier as late as it can still be consumed.
    # At least one request day without addition per NEW direction,
    # allowed to end with a fresh activation on the last read.
    items=[]
    for j in range((n-2)//12+2):
        dates=list(range(n-1-12*(j-1),n,12))+[n]
        need(len(dates)==j+1 and min(dates)>=1,'spacing')
        v=Rn(start)
        for l,r in zip([0]+dates,dates):
            paid=r-l-int(r<n)
            need(paid>=0,'zero')
            v=(v+41*paid)*Rn(1201,1000)
        travel=8-(-v*16667//1000000)
        items.append([dates,v.numerator,v.denominator,travel])
    return items


def rampSL(t):
    # Construct the same upper endpoints as Cleft, through the longer horizon.
    delta=fp(.0166667)
    need(delta==4473933/(1<<28),'dt')
    step=fp(300*delta)
    def rewind(v,step):
        z=fp(v+step)
        return min(240.,max(160.,z))
    err=[]
    old={0:160.,16:240.}
    for tick in range(1,t+21):
        rows={0:160.,16:240.}
        for k,u in old.items():
            for sign in [-1,1]:
                code=min(16,max(0,k+sign));v=rewind(u,sign*step)
                need(60*v<=60*(160+5*code)+1,'fall cap')
                rows[code]=max(rows.get(code,0),v)
        old=rows
        er=max(round((v-160-5*k)*65536)for k,v in rows.items())
        need(er<=tick,'ulp')
        err.append(er)
    v=fp(.1)
    reads=[]
    for _ in range(7):
        reads.append(v)
        v=fp(v-delta)
    need(min(reads[:6])>0>=reads[6],'7th eligible')
    return dict(fall=err,refill=reads)


def grossY(u):return (1201*u+999)//1000


def dxY(u):return (u*1000+59)//60+2


def tunnelY(speed,n=25,guard=1,marker=True):
    # 1/1000 px ceiling for x+0.5+remainder. A new turn pays one
    # plus its actual skip window. No launch height is charged here.
    c=calY()
    cap=lambda x:(x+1)*1000
    x=max(3828,3827+(speed*16667+999999)//1000000)
    z=grossY(max(325,speed+4)) if marker else max(325,speed+4)
    B={(0,1):[(cap(x),z)]};row=[]
    for j in range(1,n+1):
        due=max(0,j-8+guard)
        impulse=grossY(c['speed'][due]);G=49+impulse;V=326+grossY(impulse)
        p=c['high'][due]
        edge=cap(max(3890,3868+p));wall=cap(3861+p)
        D={}
        def add(X,Z,d,q):
            bank=D.setdefault((d,q),[])
            if any(x>=X and z>=Z for x,z in bank):return
            bank[:]=[(x,z)for x,z in bank if x>X or z>Z]
            bank.append((X,Z))
        for (d,m),items in B.items():
            for X,Z in items:
                for y,g in ((X,0),(min(X,edge),1)):
                    if y<=edge and not g:continue
                    q=1 if g else m
                    v=max(y,wall) if due else y
                    def move(u):
                        x=max(v,min(v,edge)+2000)+dxY(u)
                        return max(x,min(edge,x+6000))
                    if not d:add(move(0),Z+impulse,-1,q)
                    t=10 if d<0 else max(0,d-1)
                    if d<0:
                        z=max(240,grossY(Z))
                        add(move(z),z,t,q)
                    z=max(Z,V)
                    add(move(z),z,t,q)
                    if q:
                        z=max(Z+G,V)
                        add(move(z),z,t,g)
        B=D
        row.append(max(x for a in B.values()for x,z in a))
    return row


def expandC(v,n,late=False,live=True,inks=49,delay=7):
    # Deliberately invert loop orders vs. upstream tunnelY.
    factor=lambda a:-(-1201*a//1000)
    x=max(3828,3827-(-16667*v//10**6))
    v0=max(325,v+4)
    if late:v0=factor(v0)
    # plane consists of [next-dash clock,jump allowance,x+res+0.5,speed].
    front={(0,1,1000*(x+1),v0)}
    motor=calY()
    steps=[]
    for tick in range(1,n+1):
        g=max(0,tick-delay) if live else 0
        lift=factor(motor['speed'][g])
        edge=1000*(1+max(3890,3868+motor['high'][g]))
        wall=(3862+motor['high'][g])*1000 if g else 0
        table=set()
        for d,m,p,u in front:
            charge=10 if d<0 else max(0,d-1)
            for touch in (True,False):
                if not touch and p<=edge:continue
                h=max(wall,min(p,edge) if touch else p)
                can=int(touch or m)
                allowed=max(u,326+factor(lift))
                kinds=[(allowed,allowed,charge,can)]
                if d==-1:
                    f=max(240,factor(u));kinds.append((f,f,10,can))
                if d==0:kinds.append((0,u+lift,-1,can))
                if can:
                    f=max(u+inks+lift,allowed);kinds.append((f,f,charge,int(touch)))
                for vel,cap,r,s in kinds:
                    new=max(min(h,edge)+2000,h)+2-(-vel*1000//60)
                    table.add((r,s,max(new,min(edge,new+6000)),cap))
        steps.append(max(x for _,_,x,_ in table))
        # skyline sort on each independent pair, not a fieldwise join
        winners={};front=set()
        for d,m,x,u in sorted(table,reverse=True):
            if winners.get((d,m),-1)<u:
                winners[d,m]=u;front.add((d,m,x,u))
    return steps


@cache
def thresholdsC():
    rows=[]
    for j in range(21):
        if j<2:rows.append(5000);continue
        a,b=0,5000
        while b-a>=2:
            u=(a+b)//2
            if max(tunnelY(u,j,1,False))<4095000:a=u
            else:b=u
        rows.append(b)
    return rows


def leftSL(rows):
    billing={}
    for lo,hi,m0,m1 in [(64,69,74,78),(70,75,59,67),(76,80,49,55)]:
        for paid,cap in enumerate((m0,m1)):
            entries=[r for r in rows if lo<=r[0]<=hi and r[1]%2==paid]
            first=min(r[0]for r in entries)
            by={k:min((r[0]for r in entries if r[1]//2==k),default=99)for k in (0,1)}
            if lo==64:need(by=={0:66+3*paid,1:64+3*paid},'intake')
            def projected(r):return r[2]-3*int(r[1]<2)
            need(min(projected(r)for r in entries)==cap,'exposure')
            for t,key,l,r,att,mark,strong,jump,borrow in entries:
                need(borrow==strong==jump==0,'no transit')
                if paid or lo==64:need(att==mark==0,'spent')
            billing[str(lo)+'-'+str(paid)]=[first,cap,len(entries)]
    need(len(rows)==sum(v[2]for v in billing.values()),'timetable')
    return billing


def recoilSL():
    rows=brakeSL()
    near=brakeSL(83)
    need(rows['drop'][0]==229 and near['drop'][0]>=230,'bounded dates')
    need(len(rows['gain'])==20 and max(rows['gain'])<2806,'no high by 19')
    return dict(early=rows,loose=near['drop'])


def annotations(jobs):
    original=cert("cleft12")["ground"]
    ext=cert("slalom12")["files"]
    edges=0
    lenses={}
    dates={}
    grids=set()
    for k,j in jobs.items():
        q="A2" if k=="drip" else k
        d=original[q]
        src=j["programs"]["source"]
        if k=="drip":
            pair=(ext["checks/drip.cpp"],ext["checks/drip.data"])
        else:
            pair=(d["code"],d["report"])
        need((src["kernel"]["id"],src["ledger"]["id"])==pair and
             j["inputs"]["cells"]["id"]==d["world"] and not j["parents"] and not j["outputs"],
             "cleft program")
        grids.add(d["world"])
        args=["cells",str(d["n"]),str(d["m"]),"0"]
        for owner,label in ((q,"test"),(d["prior"],"keep")):
            claim=d["masks"].get(owner)
            args.append(label if claim else "-")
            if not claim:
                need(label not in j["inputs"],"unearned price")
                continue
            record=j["inputs"][label]
            need([record["id"],record["stamps"]]==claim[1:] and record["lens"]>=d["n"],
                 "invalid first mask")
            if label=="keep":
                need(jobs[owner]["inputs"]["test"]==record,"earlier window")
        need(args==src["args"],"bad controller horizon")
        lines,steps=records(j,"source")
        charges=summary(lines[-1])
        need(charges==d["summary"] and [x[0] for x in steps]==list(range(1,d["n"]+1)) and
             all(len(x)==20 for x in steps) and max(max(r[1:5]) for r in steps)==d["peak"] and
             all(a[4]==b[1] for a,b in zip(steps,steps[1:])),"wrong daily receipt")
        need(("test" in j["inputs"])==bool(charges["terminal"]) and
             (charges["support"]==j["inputs"].get("test",{}).get("stamps",0)),"unpaid entry")
        edges+=charges["Cleared"]
        dates[k]=steps
        title="Side" if k.startswith("L") else "Watch"
        lenses[k]=[list(map(int,v.split()[1:])) for v in lines if v.startswith(title+" ")]
        need(len(lenses[k])+1+len(steps)==len(lines),"unexpected observation")
    need(len(grids)==1 and set(jobs)==set("LR L0 L1 L2 Rfirst A0 A1 A2 radius drip".split())
         and not any(lenses[q] for q in ("LR","Rfirst","radius")),"extra reset")
    data=cert("cleft12")["measured"]
    low=lenses["L2"]
    need(low==data["firstLow"] and stockC(lenses["A2"])==data["map"]["triggers"],"contact")
    need([t[:8] for t in lenses["drip"]]==lenses["A2"] and dates["drip"]==dates["A2"] and
         all(len(t)==15 for t in lenses["drip"]),"diagnostic drift")
    bank=[z[:2]+[256-z[8],z[7]]+z[9:14] for z in lenses["drip"] if z[1]<4]
    rad=dates["radius"]
    need(len(rad)==37 and len(original["radius"]["masks"])==0,"radius root")
    body=raw(jobs["radius"]["programs"]["source"]["kernel"]).decode()
    need(all(s in body for s in ("census(2,max(int(a.r),int(a.wr[0])));",
         "census(3,max(int(a.l),int(a.wl[0])));",
         "void census(int key,int x){gauge[key]=max(gauge[key],x);}")),"wrong watch")
    return edges,reachSL(low),leftSL(bank),max(max(x[7:9]) for x in rad[5:])


def range_limit(speed,t=120):
    need(speed==3872<=650*6,"upper speed")
    normal=boundSL(t+21-37,650)
    reset=boundSL(t+21-26,325)
    rad=max(p[-1] for p in normal+reset)
    need(3412-rad-8>=3088 and 3820+rad+8<4144,"adjoining pillar")
    return dict(first=speed,normal=normal,reset=reset,radius=rad)


def tunnel():
    fresh=thresholdsC()
    old=[5000,5000,4677,3393,2674,2201,1849,1563,1328,1137,1012,908,798,717,
         649,581,515,458,413,364,0,0,0,0,0,0]
    # The old cut-offs are proposals only: challenge their immediately
    # cheaper speeds in both the sequential and the reverse skyline DP.
    curves=[]
    for n in range(2,21):
        for marked,limits in ((False,fresh),(True,old)):
            if not limits[n]:
                continue
            u=limits[n]-1
            xs=expandC(u,n,marked)
            need(xs==tunnelY(u,n,1,marked) and max(xs[:-1])<4095000 and xs[-1]<4100000,
                 "lateral escape")
            curves.append([n,u,int(marked),xs])
    for n,u in ((14,750),(17,460)):
        case=expandC(u,n)
        need(max(case)<4095000 and case==tunnelY(u,n,1,False),"extra guard")
    last=[]
    for t,v in [(121,966),(122,990),(123,1110)]:
        n=134-t
        xs=expandC(v,n-1,False,False)
        need(max(xs[:-1])<4095000 and xs[-1]<4098000,"two-lookup slit")
        last.append([t,v,n,xs])
    blind=last[0][3]
    need(4095000<=blind[-1]==4096292<4098000,"first guard alone insufficient")
    result=dict(curves=curves,fresh=fresh,last=last,old=old,lag=calY(),blind=blind)
    need(result==cert("cleft12")["measured"]["side"],"tower limits")
    return result


def check(groups):
    edges,front,late,speed=annotations(groups["cleft12"]["jobs"])
    limits=tunnel()
    derived=dict(intake=front,head=late,radius=range_limit(speed),edge=quotaSL(),
                 clock=rampSL(120),faces=centralSL(120),angles=tideSL(120),brake=recoilSL())
    need(derived==cert("slalom12")["cover"],"changed domain")
    for k,j in groups["slalom12"]["jobs"].items():
        text=raw(j["programs"]["source"]["kernel"]).decode()
        need(j["inputs"]["cells"]["id"]==groups["cleft12"]["jobs"]["A2"]["inputs"]["cells"]["id"]
             and all(("int "+slot+"[]={"+",".join(map(str,limits[key]))+"};") in text for
                     slot,key in (("required","old"),("fresh","fresh"))),"transfer indices "+k)
    return edges,len(limits["curves"]),derived["radius"]["radius"]
