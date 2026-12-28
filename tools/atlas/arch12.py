"""Gantry: earlier but still important broad offer for a fresh return.
Verify both receiver calendars and every nonscripted height purchase.
The account uses independent impulses, not an autonomous mandatory route.
"""
from collections import Counter
from fractions import Fraction as F
from .store import require as need
from .chain import certificate as cert
from .pigment import accounts
from .needle import height,bonus,calY,DX,VX

tops=['A130_20_10','G70_30_-6','G110_29_-4','G130_28_0','G130_26_10',
      'N50_33_-6','N90_30_-4','N125_29_-3','N130_27_0','N130_26_10']
overhead=['J26_2924','J22_2938','J18_2949','J16_2966E']
wings=['H80_33_-3_3986','H130_31_5_3998','H130_26_10_3960']
vers=VX
cal=[[0,0,2801001,4001]]+[[p,p+6,1000*(2842+DX[p]),height(max(240,160+min(130,VX[p])))]
                           for p in range(3,31)]


def ramp(t):
    # number t of updates after k already consumed
    p=min(t-6,30)
    row=cal[p-2]
    need(3<=p<=30 and p==row[0] and row[1]==min(t,36),'phase')
    v=min(vers[p],130)
    return p,row[2],v


def meter(cls,v,j):
    main=height(max(185,v+(160 if cls=='H' else 105)))
    return j*main+(0 if cls=='G'else min(10,j)*max(0,4001-main))


def west(j):return 4095- (j*250*4473933+2**18+2**28-1)//2**28


def fits(w,cls,v,n,r,x):
    if cls!=w[0]:return False
    b,h,rem,*left=map(int,w[1:].split('_'))
    if b<v or h<n or rem<r:return False
    return not left or left[0]<=x


def find(vectors=None,target=62):
    totals=Counter();duty=[]
    if vectors is None:vectors=tops+wings
    for cls in 'GNH':
        for t in range(9,40):
            p,base,temp=ramp(t)
            for j in range(1,41-t):
                if base+meter(cls,temp,j)<2911000:continue
                y=t+j;left=target-1-y;r=11-j
                # A velocity-only breakpoint at X=4095, not a demand
                # that the protagonist stood on top of the moving car.
                x=west(j)if cls=='H'else 0
                tags=[w for w in vectors if fits(w,cls,temp,left,r,x)]
                need(tags,("missing cold supplier",cls,p,t,j,y,temp,left,r,x))
                u=tags[0]
                totals[u]+=1;duty.append([cls,t,p,j,base,temp,left,r,x,u])
    return dict(suppliers=duty,use=dict(totals))


def cuts():
    f=calY(64)
    need(f['low']==f['high'] and f['speed']==vers,'motor')
    need(cal==[[0,0,2801001,4001]]+
         [[p,p+6,1000*(2842+f["high"][p]),height(160+max(80,min(130,f["speed"][p])))]
          for p in range(3,31)],"height and speed cap")
    # A low epoch following a hot contact. Allow the earliest possible
    # renewed contact to take all remaining motor displacement, plus a
    # further phase on either side of the interval.
    def D(j):return f['high'][min(30,max(0,j))]
    lows=[]
    for radius in range(26):
        cap=2744+5*radius
        for i in range(1,radius+1):
            for p in range(1,31):
                if 2744+5*i>=2798+D(p-1):
                    cap=max(cap,2744+5*radius+D(p+radius-i+1)-D(p-1))
        lows.append(cap)
    need(max(lows)<2911 and 2798-7*5-8*2>2744 and 2816-7*8-7*2>2744 and 2744+8+2+11<2792,'low')
    # Warm band arrivals before the selected static cut.
    left=[];middle=[]
    for p,t,h,u in cal:
        v=min(vers[p],130)
        if t<31:left.append([p,h+meter('H',v,31-t)])
        if t<33:
            w=h
            for _ in range(33-t):w=bonus(w)+u
            middle.append([p,w])
        need(u>=height(max(240,160+v)),'old primary')
    need(max(v[1]for v in left)<2926000 and max(v[1]for v in middle)<2944000,'high road')
    # The right slat starts at 2944. Up to seven reads from the lower
    # side cannot support y>=2944 and come back to <=2910 in six.
    need(2944-8-5*5>2910,'return after high')
    dt=F(4473933,2**28)
    need((7*49+16*28)*dt+1<16 and 32+8==40,'drop from grip')
    return dict(low=lows,limit31=left,limit33=middle)


def phases():
    routes=[]
    for t in range(9,40):
        p,h,v=ramp(t)
        w=h
        for j in range(1,9):
            w=bonus(w)+5000
            if w>=2944000:routes.append([t,p,j,t+j])
    need(routes and min(q[2]for q in routes)==7 and min(q[-1]for q in routes)==43,'renewal threshold')
    w=2906000
    for _ in range(10):w=bonus(w,1)+4001
    any_side=2906000
    for _ in range(10):any_side=bonus(any_side)+5000
    need(w==2947010 and 2944-8>2930 and any_side==2966000 and any_side<2992000,'east')
    # All heights in a ten-read prime window also follow from the unrestricted iteration.
    allowed=[]
    panels=[(26,2924,False),(22,2938,False),(18,2949,False),(16,2966,True)]
    path=[]
    for b in range(10,51):
        for t in range(max(9,b-11),min(b-1,39)+1):
            p,h,v=ramp(t)
            t0=h
            for _ in range(b-t-1):h=bonus(h)+4001
            if b>=46:
                # A newly activated second WB requires a prior high
                # recharge on the east side. The request and U remove
                # two of at most three intervening principal drops.
                y=t0
                for _ in range(b-t-1):y=bonus(y)+5000
                need(y<2992000,'still in the eastern wing')
                path.append([b,t,h,y])
                parts=[(False,min(w,h)),(True,max(h,y))]
            else:parts=[(False,h)]
            for east,H in parts:
                if H<2911000:continue
                tags=[i for i,(tall,lim,loc)in enumerate(panels)
                    if (east or not loc)and tall>=62-b and lim>=H//1000]
                need(tags,(b,t,H,east))
                k=tags[0]
                allowed.append([b,t,p,62-b,H,int(east),overhead[k]])
    use=Counter(q[-1]for q in allowed)
    need(set(use)==set(overhead)and min(z[0]for z in allowed)==36,'post clocks')
    return dict(renew=routes,west=w,post=path,cover=allowed,use=dict(use))


def distances():
    dt=F(4473933,2**28)
    # After a western collision, either still against the western
    # obstacle or subject to the velocity/adjacency test on that read.
    need(3916+16+7+2*8<3960 and (260+250)*F(5,4)*F(1201,1000)*dt<13,'west stored')
    # Trace a speed of 750 back over the last six readings (no new dash
    # direction other than pure up where control is possible).
    prev=F(750000,1201)-41*6
    need(prev>325 and prev*dt>6 and 6*6>4132-4098,'west paid')
    step=[F(1201,1000)*(750+41*i)*dt for i in range(1,9)]
    need(sum(step)+1<4095-3924 and 9*171*dt+1<4095-3924,'remote wall')
    # To stack a third west-adding jump, the coyote timer of the first
    # and second must each have been repurchased on the car.
    need(105>6*F(15001,1000) and F(15001,1000)*21*dt+1<2917-2904,'support gaps')
    need(2*7*170*dt-1>4132-4101,'support width')
    need(2*40+170==250 and min(map(west,range(1,32)))>=3960,'budget')
    return dict(old=str(prev),before=[str(s)for s in step],back=[west(j)for j in range(32)])


def check(jobs):
    g=cert("gantry12a")
    full=g["layers"]
    expected=full["keys"]
    need(list(jobs)==tops+wings+overhead==[r[0] for r in expected],"missing upper branch")
    digest=g["geometry"]["solid"]
    audits=[0]*3
    for key,n,m,peak,cost in expected:
        j=jobs[key]
        fields=full["stats"][key]
        x=fields["entry"]
        p=j["programs"]
        need([n,1]==x["scenario"][1:] and
             p["source"]["kernel"]["id"]==x["production"] and
             p["audit"]["kernel"]["id"]==x["review"] and j["inputs"]["cells"]["id"]==digest and
             p["source"]["ledger"]["id"]==x["producer"] and
             p["audit"]["ledger"]["id"]==fields["checked"]["hash"],"upper program")
        for role in ("source","audit"):
            need(p[role]["args"]==["cells",str(n),"1"]+(["0"] if role=="source" else [])+
                 ["bank","-","dye"],"upper duration")
        need(not j["parents"] and x["incoming"] is None and
             j["outputs"]["bank"]["id"]==x["projection"] and
             j["outputs"]["dye"]["id"]==x["plain"],"partial mask")
        info,measure=accounts(j,n,m)
        need(m>0 and info==x["data"] and info["peak"]==peak and info["roots"]==[0,m,0] and
             not info["first"] and not info["slots"] and
             measure==[cost,cost,0]==fields["checked"]["checks"],"insufficient refusal")
        audits=[a+b for a,b in zip(audits,measure,strict=True)]
    need(audits==full["total"],"forward totals")
    left=find()
    right=phases()
    need(g["turn"]==distances() and g["warm"]==cuts() and
         g["calendar"]==dict(left=left,right=right),"dates")
    horizons={k:n for k,n,*_ in expected}
    # Check the assigned seller separately from its selection criterion.
    for target,t,p,j,base,amount,late,rem,west0,k in left["suppliers"]:
        bound,days,expiry,*limit=map(int,k[1:].split("_"))
        need(target==k[0] and amount<=bound and horizons[k]==days and
             rem==11-j<=expiry and t+j+days>=61,"first ascent")
        if target=="H":
            need(len(limit)==1 and limit[0]<=west0 and
                 (4095-limit[0])*2**28>=j*250*4473933+2**18,"west drift")
    for beta,t,p,n,h,east,k in right["cover"]:
        days,high=map(int,k[1:].rstrip("E").split("_"))
        need(horizons[k]==days>=n==62-beta and h//1000<=high and
             (east or not k.endswith("E")),"hot jump")
    need(len(left["suppliers"])==624 and len(right["cover"])==101 and
         expected[0][:2]==["A130_20_10",20],"upper census")
    return {"late":21,"cold":62,"accounts":audits[0]}
