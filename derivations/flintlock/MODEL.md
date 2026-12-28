# flintlock · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Flint.lean](Flint.lean)

- [flint_cells.py](#src-flint-cells-py)
- [flint_checks.py](#src-flint-checks-py)
- [flint_clock.py](#src-flint-clock-py)
- [flint_demand.py](#src-flint-demand-py)
- [flint_drive.py](#src-flint-drive-py)
- [flint_echo.py](#src-flint-echo-py)
- [flint_funnel.py](#src-flint-funnel-py)
- [flint_pilot.py](#src-flint-pilot-py)
- [flint_walk.py](#src-flint-walk-py)
- [Marks.lean](#src-marks-lean)
- [verify_flint.py](#src-verify-flint-py)

<a id="src-flint-cells-py"></a>
## flint_cells.py

[回到本节](README.md)

~~~~~~python
"""Map facts needed by the extreme horizontal burst calendar.
Two reconstructions: stops from room free intervals and nearest obstructed
columns from all support cells. No short TAS traces define the domain.
"""
from flint_demand import *
ZDRY=('6','6a','6z','6zb','7zb','6c','7z')
ZMOB=('6b','s0')
@cache
def blockF(x,g,h):
    return any((i,v) in tiles for i in range((x-4)//8,(x+3)//8+1)
               for v in range((-g-h)//8,(-g-1)//8+1))
def dynF(x,g,h,M):
    z=None
    for a,b,v,t,s in M:
        if a<x<b and v-t<g+h and g<v:z=s
    return z
@cache
def rightF(k,y,h,subset):
    # Include doors, even if the endpoint is *in the next room*.
    l,r,b,t=border(k)
    # starting from actual X support columns, trace both signs.
    @cache
    def status(x):
        if blockF(x,y,h):return 'rock'
        return dynF(x,y,h,subset)
    def support(x,p):
        return (blockF(x,p-1,h)or
               any(a<x<z and top==p for a,z,top,*_ in subset+shelves0) )
    shelves0=tuple(shelves(k))
    masks=[x for x in range(l,r+1) if not status(x) and support(x,y)]
    result=set()
    for d in (1,-1):
        cap=10**7;label=''
        for start in (reversed(masks)if d==1 else masks):
            if d*(start-cap)<0 or not label:
                cap=start
                while not status(cap+d):
                    cap+=d;need(-50<cap<4280,('edge',k,start,y,h))
                label=status(cap+d)
            p=cap+d
            if h==6:result.add((d,cap,y,label));continue
            if blockF(p,y,6)or dynF(p,y,6,subset):continue
            if any(support(cap,u)for u in range(y-5,y+1)):result.add((d,cap,y,'post_'+label))
    return frozenset(result)
def verifyCellsF(k,M):
    a=frozenset((d,x,g,f) for d,x,g,f,s,z in test_region(k,M))
    l,r,b,t=border(k)
    lvls=tuple(i for i in range(b-15,t+19)if i%8==0)+tuple(sorted({v for p,e,v,z,w in M if v%8}))
    s=set()
    for y in lvls:
        for h in (6,11):
            sub=tuple(p for p in M if p[2]>=y-5 and p[2]-p[3]<y+h)
            s.update(rightF(k,y,h,sub))
    need(a==s,('cell rays',k,M,sorted(a^s)[:5]))
    return sorted(a)
def originF():
    low={};walls={};stats={}
    for k in ZDRY+ZMOB:
        l,r,b,t=border(k)
        X=atlas()[2][k];A=city[k]
        need(X['windPattern']=='None' and not X['space'] and not X['underwater'],'air')
        need(all(e['type']in ['cameraTargetTrigger','changeRespawnTrigger','cameraOffsetTrigger']
                 for e in A['triggers']),'trigger')
        need(all(e['type']in 'checkpoint dashBlock fakeWall jumpThru refill spikesUp spikesDown spikesRight spikesLeft strawberry wire bonfire npc crumbleBlock spring zipMover'.split()
                 for e in A['entities']),'hazard list')
        need(all(e['attrs'].get('canDash') for e in case(k,'dashBlock')),'dash')
        need(all(not v.get('attrs',{}).get('side')for v in case(k,'spring')),'floor')
        for a,z,y in shelves(k):
            need(not y%8,'supports')
            for x in range(a+1,z):
                need(all(not atW(x,v)or atW(x,v-1)for v in range(y-6,y)),'prior support')
            for c,d,v,u,q in field(k):
                if q!='zipMover':continue
                V=next(e for e in case(k,q)if e['x']-4==c)
                X2,Y2=V['nodes'][0]
                need(max(d,X2+V['width']+4)<=a or min(c,X2-4)>=z or
                    max(v,-Y2)<y-6 or min(v,-Y2)>=y,'snap')
        for x,y in A['spawns']:
            need(atW(x,-y,11),'spawn')
            need(not any(v[-1]=='zipMover'and coll((v,),x,-y,11)for v in field(k)),'spawn body')
        # For an ordinary first downward crossing below b: at most 12,
        # except with moving platforms. Also check below b-15 while
        # accounting for every possible receiving-room probe.
        U=set()
        for h in (6,11):
            for x in range(l,r+1):
                for p in range(b-32,b):
                    if not atW(x,p,h):continue
                    d=roomat(x,2*p+h-24)
                    if not d:continue
                    if atW(x,p-4,h):continue
                    U.add((b-p,h,x))
        if U:need(k=='7zb'and min(z[0]for z in U)>=9,'down transition')
        low[k]=len(U)
        if k in ('6z','6zb','s0','7z'):
            need(all(not atW(x,b)for x in range(l,r+1)),'base curtain')
        # ceiling clamp if there is no up transition. At roof heights away
        # from a motor there is no vertical bonus in a 6..7zb visit.
        if k in ('6','6a','6z','6zb','7zb'):
            need(all(g<t-30 for a,e,g in shelves(k)+bounces(k)),'top')
            for h in (6,11):
                for x in range(l,r+1):
                    if atW(x,t+24-h,h):continue
                    need(all(not atW(x,g,h)or roomat(x,2*g+h+24)
                         for g in range(t+25-h,t+24)),'seam')
        # No position selected just from a map probe.
        walls[k]=[rangesW([g for g in range(b-12,t+19)if atW(x,g)])for x in (l-1,r+1)]
        stats[k]=[sorted(set(u['type']for u in A['entities'])),A['spawns']]
    need(walls['s0']==[[[1496,1506]],[[1312,1346]]],'s0')
    need(walls['7zb']==[[],[]],'7zb')
    # At b=1212 there is no solid support between 1201 and 1212
    # and a fall from b cannot start with a snap into a lower room.
    drift=[]
    for h in (6,11):
        for g in range(1204,1212):
            for x in range(660,1037):
                if atW(x,g,h):
                    need(roomat(x,2*g+h-24)in (['6z'],['6zb'])and
                         atW(x,g-4,h),'first down')
                    if not atW(x,1196,h):drift.append((h,x,g))
    cols=sorted({x for h,x,g in drift})
    need(len(drift)==1440 and rangesW(cols)==[[724,740],[756,771],[813,844],[860,884]],'projection countercase')
    side=sorted({(x,d)for h,x,g in drift for d in (-1,1) if atW(x+d,1196,h)})
    need(side==[(771,1),(813,-1)],'early edge')
    # Clear both shortcut walls, in physical coordinates. In s0 the
    # required height is not in the band admitted to a west-7zb search.
    n=0
    for x in range(1032,1052):
        for g in range(1195,1396):
            need(not atW(x,g),'long west')
            n+=1
    need(border('7zb')==(660,1036,1212,1392)and
         1040+8<=1052 and 1194+5<1207 and 1378+8<1396,'long west prices')
    need(1496-12>1392 and 1346+12<1379,'s0 bands')
    return dict(bottom=low,openings=walls,spawns=stats,wide=n,blocked=[len(drift),side])
@cache
def reverseF(k,d,x,g,M,r=6,w=7):
    reach=[]
    for a in range(g-2,g+w+1):
        for h in (6,11):
            if not insideQ(k,a,M,x,h):continue
            for j in range(1,r+1):
                u=x-d*j
                if not insideQ(k,a,M,u,h):
                    need(j==1,('reverse obstruction',k,d,x,g,a,h,M,j))
                    break
                reach.append((u,a,h))
                need(not any(l<u<b and z-9<=a<=z+6 for l,b,z in bounces(k)),('spring',k,x,g))
    return len(reach)
def externalF(k,d,x,g):
    for extra in range(-4,5):
        need(edge(k,x+d,g+extra)in ('S','U')and
             edge(k,x,g+extra)in('S','U'),('side',k,x,g,d,extra))
    return 1
def dryF():
    by={};plates=set()
    for k in ZDRY:
        labels=set();l,r,b,t=border(k)
        for M,a,v in trips(k):
            for d,x,g,w in verifyCellsF(k,M):
                if (k=='7z' and g>t-3):
                    need(cert('landmarks')['conditionedRoof'][k]['ok'],'roof')
                    continue
                need(x%8==4 and g%8==0 and w in ('rock','dashBlock'),'aligned drive')
                if x<l or x>r:
                    externalF(k,d,x,g)
                    labels.add((d,x,g,'door'))
                    continue
                if w=='dashBlock':
                    need(k in ('6','6c'),'brick')
                    labels.add((d,x,g,'brick'));continue
                # other solids may disappear next read (crumble or brick).
                need(all(not atW(x+d,y)for y in range(g-4,g+8)),('slip',k,x,g))
                need(all(not (a<x<c and g-12<=z<=g+15) for a,c,z in bounces(k)),('on spring',k,x,g))
                for a,c,z in shelves(k):
                    if a<x<c and 0<z-g<=22:plates.add((k,d,x,g,z))
                for ob in (M,tuple()):reverseF(k,d,x,g,ob)
                labels.add((d,x,g,'shut'))
        by[k]=sorted(labels)
    need(plates=={('6',1,1540,1056,1072),('7z',1,2284,1400,1416)},'drift')
    return by
def plateF():
    # The old claim "head below the top -> no overlap" is stronger
    # than necessary: the plate has thickness 5. Check actual walls.
    q=set()
    for k in T5:
        for a,b in rayS(k):
            for d,x,g,w in groups(k,a,b):
                for j,l,p in shelves(k):
                    if j<x<l and 0<p-g<=22:q.add((k,d,x,g,p))
    need(q=={('5a',-1,1468,760,776)},'earlier plates')
    q.update({('6',1,1540,1056,1072),('7z',1,2284,1400,1416)})
    for k,d,x,g,p in q:
        need(g+16==p and atW(x,g+1,11) and g+1+11>p-5,'underside')
        need(all(not atW(x+d,y) for y in range(g-4,g+16)),'full wall')
        need(all(atW(x-j*d,y,11)for j in range(8)for y in range(g,g+10)),'back')
    need(3*(107+40)*dtw+1<9,'drift reach')
    return sorted(q)
if __name__=='__main__':
    print(originF()['bottom'])
    print({k:len(v)for k,v in dryF().items()})
    print(plateF())
~~~~~~

<a id="src-flint-checks-py"></a>
## flint_checks.py

[回到本节](README.md)

~~~~~~python
"""Original chapter start, no patched states. Marker and motion-phase checks."""
from flint_echo import *
def traceF():
    a=co.g
    n=a.SCORE
    need(n['paid_game_ticks']==2887 and n['recorded_from_start']and n['completed']and n['valid'],'upper')
    w=a.join(a.ROW)
    r=a.runs([dict(inputs=w,time=True,player=True,stop_on_room=False)])[0]
    need(r['time']==n['native_ticks_100ns'] and r['detail']=='end_city','control')
    base=r['frames'][0][0]-1
    movie=a.sim.expand(w)
    end={v:i for i,k,v in r['events']if k=='entered'}
    raw={v:i for i,k,v in r['events']if k=='room'}
    tick={e[0]:p//170000 for e,p in zip(r['frames'],r['times'],strict=True)}
    need(tick[end['6']]==818 and tick[end['6b']]==1159,'controls')
    pick={}
    for e in r['frames']:
        if end['6a']<e[0]<=raw['6b']:pick[tick[e[0]]]=e
    lo=max(k for k,e in pick.items() if e[1]<=1703.5 and e[2]>=-1058.5)
    mid=min(k for k,e in pick.items() if k>lo and e[2]<-1143.5)
    cut=max(j+1 for j in range(lo,mid)if pick[j][2]>-1090.5)
    need((lo,cut)==(1023,1042)and cut+9<mid,'gates')
    # Fresh exact snapshots of the body at each of these ages, not just
    # rounding rendered X/Y to reconstruct an integer coordinate.
    ids=[lo]+list(range(cut-1,cut+10))+[mid]
    jobs=[a.req(a.sim.compress(movie[:pick[j][0]-base]))for j in ids]
    data=a.runs([dict(batch=jobs)])[0]['results']
    summary=[]
    for i,m in zip(ids,data,strict=True):
        need(m['ok']and not m.get('warnings') and m['room']=='6a'and m['time']==i*170000,'prefix')
        p=m['player'];x,y=p['Position'];sx,sy=p['Speed']
        need(abs(pick[i][1]-x-p['movementCounter'][0])<.001 and abs(pick[i][2]-y-p['movementCounter'][1])<.001,'center')
        summary.append([i,x,-y,sx,sy,p['wallSpeedRetentionTimer'],p['wallSpeedRetained']])
    need(summary[1][2]<=1090 and min(v[2]for v in summary[2:-1])>=1091 and summary[-1][2]>=1144,'calendar')
    for u in ('6a','6b','6c','7'):
        need(end[u]-raw[u]==tick[end[u]]-tick[raw[u]]==40,'camera')
    return dict(marker=cut+9,loc=summary,entrance={z:tick[end[z]]for z in ('6','6a','6b','6c','7')},
             terminal=r['time'],source=sh(a.MOVIE),start=sh(a.START),authority=sh(a.EXE))
if __name__=='__main__':print(traceF()['loc'])
~~~~~~

<a id="src-flint-clock-py"></a>
## flint_clock.py

[回到本节](README.md)

~~~~~~python
"""Independent upper ledgers for actual (not prepaid) marked pulses.
A burst of length t covers first E>B through the first potential loss of
representability. The last body call counts, even if the collision after an
unsafe H would be unknown. Bounds are on a time-constrained pressure, not IGT.
"""
from flint_walk import *
BFL=340000
def digitsF(s,cold,n,warm=360):
    # Independent age-free pricing by last request. Check every prefix against
    # the full cooldown-state recurrence.
    y=[s];u=[s]+[0]*11
    for j in range(1,n+1):
        def f(x,w):
            return (100001*x+99999)//100000+(52 if w<=cold else warm)
        a=y[max(j-12,0)]
        for w in range(max(1,j-11),j+1):a=f(a,w)
        y.append(max(f(y[-1],j),(1201*a+999)//1000))
        v=[0]*12
        for d,x in enumerate(u):
            if x:
                k=max(0,d-1);g=oldPressure.grow(x,52 if j<=cold else warm)
                v[k]=max(v[k],g)
                if not d:v[11]=oldPressure.inc(g)
        need(max(v)==y[-1] and y[-1]>y[-2],'timing DP')
        u=v
    if warm==360:need(y==oldPressure.digits(s,cold,n),'old credit')
    return y
def rawF(t,p):
    # The two latest receipts can be instantaneous, all earlier ones are
    # constrained by spacing of actual F0s (including the old entitlement).
    days=[t-12*max(0,p-2-j)for j in range(p)]
    need(days[0]>=1,'clock length')
    x=BFL
    dues=collections.Counter(days)
    for i in range(1,t+1):
        x=oldPressure.grow(x,360)
        for _ in range(dues[i]):x=oldPressure.inc(x)
    # Rational affine upper sum, independently of integer rounding.
    # f <= a*x+b, m <= c*x+1. Contributions inserted at each possible
    # stage, stop at first bad sample. All coefficients are positive.
    a=Fraction(100001,100000);c=Fraction(1201,1000)
    q=a**t*c**p*BFL
    l=0
    for j in range(p+1):
        r=t if j==p else days[j]
        # Every f evolves through the remaining payments, including all
        # payments on the same day. The round-off of m is prepaid as well.
        q+=361*(a**(t-r))*(a**(r-l)-1)/(a-1)*c**(p-j)
        if j<p:q+=a**(t-r)*c**(p-j-1)
        l=r
    y=math.ceil(q)
    room=int(2147483647-dtw*y-256)
    return [t,p,days[0],x,y,room]
def pressureF():
    f=funnelF()
    pre=[]
    for k,x,c,i in [('6',7000,300,223),('full',7000,0,156),('gold',900,300,279),
                    ('gold H',900,0,170),('funnel',14000,300,192),('east',14000,80,174)]:
        a=digitsF(x,c,i+1)
        need(a[-2]<=BFL<a[-1],'cross '+k)
        pre.append([k,x,c,i,*a[-2:]])
    # Current avatar before the first east handoff; include the last camera.
    z=max(f['left']-223-40, f['left']-156-37-40, f['left']+20-279-40,
          f['left']+20-170-3*37-40)
    need(z==1079 and z<1100,'pre w')
    # Seven or more paid cameras after Z, or a new avatar on a gold reset.
    # Up to seven, all horizontal motors have x displacement <=64.
    A=schemeF()['seven']
    arms=[]
    (p,r),_=ratiosS()
    peak=[max(math.ceil((64*(b-a)+Fraction(1,32))/dtw)for a,b in zip(L,L[1:]))for L in (p,r)]
    need(peak==[203,53] and Fraction(1201,1000)*(40+max(peak))+2<300,'small H')
    for lane,k,T,c in [('long',8,1298-8*37,360),('gold',10,1298+20-10*37,360),
          ('Theo or Heart',7,max(y for w,u,v,y in A if '6zb'in w or 's1'in w),360),
          ('other 7',7,max(y for w,u,v,y in A),300)]:
        big=digitsF(14000,80,T,c)[-1]
        need(oldPressure.signed(big),lane)
        arms.append([lane,k,T,c,big,int(2147483647-dtw*big-256)])
    for w,u,v,y in A+schemeF()['selected']:
        for z0 in w.split()[1:-1]:
            for a in case(z0,'zipMover'):need(abs(a['nodes'][0][0]-a['x'])<=64,'motion')
    upper=rawF(1100,68);hot=rawF(925,69);broken=rawF(1100,69)
    need(all(w[3]<=w[4]and w[5]>0 for w in (upper,hot))and broken[5]<0,'need pulses')
    need(all(t-174<=(925 if 's0'in w else 1100)for w,p,q,t in schemeF()['selected']),'durations')
    return dict(cross=pre,preLimit=z,extra=arms,bands=[upper,hot],edge=broken,thermal=peak)
if __name__=='__main__':print(pressureF())
~~~~~~

<a id="src-flint-demand-py"></a>
## flint_demand.py

[回到本节](README.md)

~~~~~~python
"""Min-plus proof with label-dependent costs at entry and persistence across
zero-length visits. The objective is to BUY enough real charges, not to move.
"""
from flint_clock import *
from functools import cache
import hashlib
N=69;TX=90000
def specF():
    V=((10,28),(113,195))
    m=cert('surge')['rates']
    return {'A':tuple(map(tuple,m['5']['mask'])),'B':tuple(map(tuple,m['5a']['mask'])),
            'C':((0,43),(88,182)), 'S':((((70,141),),V),(((1,21),),V))}
def sigF(z):
    return hashlib.sha256(np.asarray(z,'<i4').tobytes()).hexdigest()
@cache
def startsF(mask,first,lo):
    # lo=-1: universal first 18. lo>=0: only the marked dates >=lo.
    need(219-mask[-1][1]+mask[0][0]>=12,'restart')
    r=[any(a<=i<=b for a,b in mask)for i in range(219)]
    wait=[next(q for q in range(219)if r[(j+q)%219])for j in range(219)]
    table=[]
    for c in range(1 if first or lo>=0 else 12):
        g=[c-12]+[TX]*N
        if lo>=0:g[0]=-1
        for off in range(-218 if first else 0,31):
            x=max(c,lo)
            for j in range(1,N+1):
                if lo>=0 or x>=18:
                    x=max(x,off);x+=wait[(x-off)%219]
                g[j]=min(g[j],x)
                x+=12
        need(all(g[j]<=max(c,lo)+mask[0][0]+219*j<TX for j in range(1,N+1)),'constructive schedule')
        if mask==((1,21),) and lo==18:need(g[-1]==7456,'sparse plus')
        table.append(g)
    return tuple(tuple(z)for z in table)
def parallelF(plan,first):
    # First 18 and final 16 are universal. Keep stationary H and V
    # phases independent. Drop mutual cooldown between the two cars,
    # then intersect with a necessary global cooldown bound.
    a=[]
    for H,V in plan:
        h=startsF(H,first,18)[0];v=startsF(V,first,18)[0]
        a.append([min(max(h[i],v[j-i])for i in range(j+1))for j in range(N+1)])
    public=[min(w[j]for w in a)for j in range(N+1)]
    rows=[]
    for c in range(1 if first else 12):
        free=(29-c)//12
        g=[c-12]
        for j in range(1,N+1):
            g.append(max(g[-1]+12,public[max(0,j-free)]))
        rows.append(g)
    return rows
def tensorF(tag,first,sp):
    # Carry in cooldown c, out with cooldown *at most* s. Event-free
    # chambers still pass time or preserve the incoming age restriction.
    if tag in ('X','J','Y'):
        u=dict(X=4,J=16,Y=5)[tag]
        return np.array([[[max(0,c+12*j-s) if j<=u else TX for s in range(12)]for j in range(N+1)]
                            for c in range(1 if first else 12)],dtype=np.int32)
    a=parallelF(sp[tag],first)if tag=='S'else startsF(sp[tag],first,-1)
    ans=[]
    for g in a:
        v=[]
        for k in range(N+1):
            v.append([])
            for s in range(12):
                n=min(k,(16+s)//12)
                v[-1].append(max(0,g[k-n]+12*(n+1)-s))
        ans.append(v)
    return np.array(ans,np.int32)
def throughF(a,m):
    y=np.empty((N+1,12),np.int32)
    for k in range(N+1):
        y[k]=(a[:k+1,:,None]+m[:,k::-1].transpose(1,0,2)).min(axis=(0,1))
    return np.minimum(y,TX)
def distancesF(r,k):
    p={k:0}
    for _ in range(len(r)):
        for u,edges in r.items():
            if u in p:
                for v,q in edges:p[v]=min(p.get(v,TX),p[u]+q)
    return p
def foreF(r):
    ordinary=distancesF(r,'6')
    restart=distancesF(r,'1')
    lead={};last={}
    for w in r:
        # Repeated routes to the very same room can warm earlier:
        # do NOT just assign the cold value at the shortest route.
        a,b=ordinary[w],restart[w]
        launch=156+max(a,37 if w!='6'else 74)
        if a==37 and w!='5a':launch=156+74
        u=min(a+223,launch)
        gold=min(279+b,170+max(b,111))-20
        lead[w]=min(u,gold)
        last[w]=min(distancesF(r,w)['G'],restart['G'])
    need(lead['6']==223 and min(last.values())==40 and last['1']>=8*37,'independent')
    return lead,last
def earlyTagF(k):
    return {'5':'A','5a':'B','4':'Y','6zb':'J'}.get(k,'X')
def dictionaryF():
    # The single 4 exception is above its 2+2 free terms. Theo is the
    # only scripted actor before the east handoff.
    s=specF()
    return {(k,i):tensorF(k,i,s)for k in ('X','Y','J','A','B','C','S')for i in (True,False)}
def earlyF(M):
    g=schemeF()['first'];p,q=foreF(g)
    store={};U={};tags={w:earlyTagF(w)for w in g}
    for h in range(1,11):
        out={}
        for w in sorted(g):
            z=M[tags[w],h==1]
            if h==1:b=p[w]+z[0]
            else:
                entry=[U[k]+fee for k,edges in g.items()for v,fee in edges if v==w]
                need(entry,'inbound')
                b=throughF(np.minimum.reduce(entry),z)
            out[w]=np.minimum(TX,b)
        U=out;store[h]=U
    S=[min((int(t[68].min())+q[w],w)for w,t in layer.items())for layer in store.values()]
    need(min(f for f,w in S)>1312,'pre corridor')
    # Ten or more internal cameras: keep the last one in addition.
    fee=min(p.values())+10*37+40+67*12+1
    need(fee>1312,'long pre')
    return dict(initial=p,trailing=q,tag=tags,byVisits=S,long=fee,
        data=[sigF(np.stack([u[k]for k in sorted(u)]))for u in store.values()]),store
def lateF(M):
    result=[];memo={}
    def costs(word):
        if word not in memo:
            if len(word)==1:w=M[word,True][0]
            else:w=throughF(costs(word[:-1]),M[word[-1],False])
            memo[word]=w
        return memo[word]
    for w,f,r,t in schemeF()['selected']:
        tags=''.join({'6b':'C','s0':'S','7':''}.get(k,'X')for k in w.split())
        t0=69 if 'S'in tags else 68
        cells=[int(costs(tags[i:])[t0].min())+(192 if i==0 else 174)for i in range(len(tags))]
        # Can truncate the last visit at the near-overflow update; let the
        # unused visits take zero time with zero demands. A multiplier in
        # the first 5 of 7 can only be from a prior request.
        need(min(cells)>t,('post corridor',w,cells,t))
        result.append([w,tags,t0,t,cells])
    return dict(rows=result,maps={k:sigF(v)for k,v in sorted(memo.items())}),memo
if __name__=='__main__':
    M=dictionaryF()
    print(earlyF(M)[0])
    print(*lateF(M)[0]['rows'],sep='\n')
~~~~~~

<a id="src-flint-drive-py"></a>
## flint_drive.py

[回到本节](README.md)

~~~~~~python
"""Moving faces: necessity guards for on-ground grants and standing glides."""
from flint_cells import *
@cache
def lawF():
    (a,b),_=ratiosS()
    z=a[1:]+31*(Fraction(1),)+tuple(1-i for i in b[1:])+38*(Fraction(0),)
    need(len(z)==219,'cycle days')
    def H(x):
        return tuple(range(math.ceil(x-Fraction(52,100)),math.floor(x+Fraction(52,100))+1))
    act={name:tuple(H(p+u*s)for s in z)for name,p,u in
        [('C',1160,48),('H',1808,-48),('V',1480,-88)]}
    need(all(all(r for r in items)for items in act.values()),'round')
    lifted=[math.ceil((88*(z[i-1]-z[i])+Fraction(1,32))/dtw)for i in range(219)]
    need(max(lifted[:120])==50 and max(lifted)<=71,'thermal')
    need([max(math.ceil((48*(y-x)+Fraction(1,32))/dtw)for x,y in zip(t,t[1:]))
          for t in (a,b)]==[153,40],'H pulse')
    for k,w in [('6b',[(2096,1152,32,16,2160,1152),(2216,1160,40,16,2216,1208)]),
                ('s0',[(1808,1368,16,32,1760,1368),(1880,1480,16,56,1880,1392)])]:
        need([(j['x'],-j['y'],j['width'],j['height'],j['nodes'][0][0],-j['nodes'][0][1])for j in case(k,'zipMover')]==w,'motors')
    return act
def sweepF(k):
    fc=collections.defaultdict(set)
    records=set()
    l,r,b,t=border(k)
    trials=vis=0
    overlaps=0
    special=set()
    for M,a,v in trips(k):
        trials+=1
        need(not(a+36>2212)if k=='6b'else a+20<1876,'separate')
        for d,x,g,q in verifyCellsF(k,M):
            vis+=1
            # 6b: top is sealed from every admissible origin; y above
            # the upper wall is retained in the scan but not in the model.
            if k=='6b' and g>1381:
                need(g>=1392,'outside');continue
            if x<l or x>r:
                externalF(k,d,x,g)
                records.add((d,x,g,q));continue
            need(all(not (a<x<c and g<z<=g+22)for a,c,z in shelves(k)),('high slat',k,x,g))
            need(all(not (a<x<c and g-20<=z<=g+20)for a,c,z in bounces(k)),('spring',k,x,g))
            if q=='post_H':
                need(k=='s0'and d==-1 and a>=1801 and x==a+20 and g==1328,'undercut')
                special.add((a,x));continue
            if k=='s0'and g==1368:
                need((d,x,q)in [(-1,1780,'rock'),(1,1804,'rock')] and 1761<=a<=1807,'H')
                overlaps+=1;continue
            need(x%8==4,'aligned')
            # The current true exit does not depend on a motor being
            # active on the other rail in a specific phase. Union only.
            fc[v].add((d,x,g,q))
    need((trials,vis)==((3185,127465)if k=='6b'else(8722,268546)),'coverage')
    return {v:sorted(els)for v,els in sorted(fc.items())},dict(trials=trials,sweeps=vis,
           mouths=sorted(records),under=sorted(special),H=overlaps)
def liftF():
    # Real hurtbox, not the displayed y or pose.
    c=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    s=(KB/'Spikes.cs').read_text(encoding='utf-8-sig')
    need('new Hitbox(8f, 4f, -4f, -6f)' in c and
        c.index('foreach (PlayerCollider component2')<c.index('level.EnforceBounds(this);'),'late check')
    for st in ('if (player.Speed.X >= 0f)','if (player.Speed.Y >= 0f && player.Bottom <= Bottom)',
              'new Hitbox(3f, size, -3f)','new Hitbox(size, 3f, 0f, -3f)'):need(st in s,'spike')
    need(any((v['x'],-v['y'],v['height'])==(2176,1160,8)for v in case('6b','spikesLeft')),'side')
    need(any((v['x'],-v['y'],v['width'])==(1872,1432,8)for v in case('s0','spikesUp')),'lip')
    # Static support of both spikes, not attached to a travelling motor.
    need(not atW(2173,1152)and not atW(1876,1431)and atW(1876,1432),'base')
    need(2172+4>2176-3 and 1152+6<=1160 and 1432+2<1432+3,'overlap')
    # First 3 body movements before the fourth wall-speed check. If
    # unassisted on day 1, no rise until a jump. Even with boost 50:
    rise=Fraction(5,2)*(105+50)*dtw+Fraction(1001,1000)
    cold=Fraction(5,2)*(105+2)*dtw+Fraction(1001,1000)
    need(rise<8 and cold<6 and 3*(105+2)*dtw+Fraction(1001,1000)<7,'gaps')
    # A V influence on the low H underpass in s0 would need an impossible
    # descent through the tall curtain while the stored lift is valid.
    count=0
    for x in range(1869,1884):
        for y in range(1296,1432):need(not atW(x,y),'stair');count+=1
    need(1432-11*10>1320 and oldPressure.waits(.16)==10 and
          (185+40)*dtw<4,'low H')
    # Moving under a parked H through a low opening stays crouched after
    # the actual conversion and until the next principal sweep.
    need(all(atW(x,1328) for x in range(1732,1853))and
        all(not atW(1731,g)for g in range(1324,1342)),'glide')
    need(1328+6<1368-32 and 1732+8<1760-4,'underside')
    mech={}
    for k,r,s,t0,t1 in [('6b',10,7,203,53),('s0',7,9,40,153)]:
        need((260+t0)*dtw*Fraction(5,4)<r and(260+t1)*dtw*Fraction(5,4)<s,'reverse envelope')
        mech[k]=[r,s]
    return dict(widths=mech,rise=str(rise),under=str(cold),lowFence=count)
@cache
def fixedF(k,d,x,g):
    n=(10 if d<0 else 7)if k=='6b'else (7 if d<0 else 9)
    need(all(not atW(x+d,y)for y in range(g-4,g+8)),('rise',k,x,g,d))
    return reverseF(k,d,x,g,(),n)
def insideCreditF(k,f,v,m,w):
    # m is the range of vertical markers which can still be seen
    # before the fourth check, including both update orders.
    d,x,g,q=w
    if k=='6b':
        if q=='post_rock':
            need((d,x)==(1,2228)and g==v and 1198<=v<=1202,'late')
            return 'late'
        if 0<=f<=42:return 'grant'
        if 88<=f<=180:return 'grant'
        if q=='V':
            need((d,x)==(1,2212) and g==1192 and min(m)>g+6 and max(m)-16<g+2,
                 ('side V',f,v,w,min(m),max(m)))
            need(all(y-16<g+j+6 and g+j<y for y in m for j in range(-4,7)),'V wall')
            need(x-7>2160+32+4 and
                 all(atW(t,y,11)for t in range(x-7,x+1)for y in range(g-2,g+7)),'reverse V')
            return 'side'
        need(q=='rock','other')
        if (x,g)==(2172,1152):
            fixedF(k,d,x,g)
            need(d==1,'forward only')
            return 'death'
        if x==2228:
            need(d==1 and g==v and min(m)>=1203 and
                 all(not atW(x+1,y)for y in range(min(m),v+8)),'pocket')
            need(all(not insideQ(k,g-u,((2212,2260,v,16,'V'),),x+1,6)for u in range(1,5)),'floor')
            reverseF(k,d,x,g,(),7)
            return 'pocket'
        if x==2252:
            need(d==1 and g<=1202 and g>=1160,'eastern wall')
            need(all(not atW(x+1,y)for y in range(1147,1264)),'wall')
            need(all(atW(x-j,y)for j in range(0,8)for y in range(g-2,g+7)if y<=1202),'reverse')
            need(max(m)<=1208 and min(m)>=1160,'travel')
            return 'eastern'
        # All other cold aligned impacts have neither H nor V close
        # enough to displace even a reversing body. No new surge upward.
        need(x+10<=2092 or x-7>=2260 or g>1211,'remote')
        fixedF(k,d,x,g)
        return 'floor'
    # s0 horizontal credit handled separately. V calendar treats every
    # f in the head and every fast-rising f as an available activation.
    if 10<=f<=27 or 113<=f<=194:return 'grant'
    if q=='V':
        need((d,x,g)==(1,1876,1432)and g+4<v and v-56<g+2,'spiked V')
        need(all(v-56<g+j+6 and g+j<v for j in range(-4,5)),'static spike')
        return 'death'
    need(q=='rock','fixed')
    if x==1884 and g==v:
        need(d==-1 and min(m)>=1392 and max(m)+11<1432,'top')
        need(all(not atW(1883,y)for y in range(min(m)-4,max(m)+12)),'overhang')
        reverseF(k,d,x,g,(),7)
        return 'deck'
    if x==1884:
        need(g==1336 and d==-1 and min(m)>=1392,'capped')
        need(1884-3>1876 and 1884+3<1900,'squish')
    if x==1820 or x==1772:need(g<=1320 and g+5+11<=1336,'under')
    if x==1852 and g==1328:need(1852-9>=1828,'east')
    if x in (1732,1756,1804):need(x==1732 or g>=1408,'left')
    # no moving-side contact before first departure except the deck/ceiling.
    need((x,g)==(1884,1336)or x+7<=1876 or x-9>=1900 or g+11+7<=1336,'V')
    need(g>=1408 or x+7<=1756 or x-9>=1828 or g<=1320,'H')
    if x==1964:need(d==-1 and g==1488,'crumble left')
    fixedF(k,d,x,g)
    return 'fixed'
def proofDriveF(k,pack):
    G,r=pack
    days=lawF()['C'if k=='6b'else 'V']
    mask=specF()['C']if k=='6b'else specF()['S'][0][1]
    need(k=='6b'or mask==specF()['S'][1][1],'V shared')
    marked=set();census=collections.Counter()
    for f,D in enumerate(days):
        m=tuple(y for t in range(f,f+6)for y in days[t%219])
        for v in D:
            for w in G[v]:
                ans=insideCreditF(k,f,v,m,w)
                census[ans]+=1
                if ans not in ('late','grant'):continue
                for age in (range(1,11)if ans=='late'else(1,)):
                    for plus in (0,1):marked.add(f+1+plus-age)
    need(all(any(a<=s<=b for a,b in mask)for s in marked),('mask',k,rangesW(sorted(marked))))
    return dict(summary=r,faces=sigF([[v,d,x,g,{'V':0,'rock':1,'post_rock':2}[q]]
                  for v,arr in G.items()for d,x,g,q in arr]),classify=dict(sorted(census.items())),
                mask=mask,priced=rangesW(sorted(marked)))
def driveF():
    return {k:proofDriveF(k,sweepF(k))for k in ZMOB}
if __name__=='__main__':
    print(liftF())
    for k in ZMOB:print(k,proofDriveF(k,sweepF(k))['classify'])

def rentalF():
    a=lawF()['H'];hf=[p[0]for p in specF()['S']]
    allowed={}
    for (d,x),mask in zip([(-1,1780),(1,1804)],hf):
        for g in range(1364,1377):
            need(not atW(x+d,g),'persistent')
            need(all(atW(x-j*d,g,11)for j in range(0,10)),'low ceiling')
        ff=set()
        for f,h in enumerate(a):
            if not any(1761<=v<=1807 for v in h):continue
            # Allow the first move immediately and five attempts to ride.
            for t in range(f,f+5):
                if any(m-4<x<m+20 and d*(q-m)<0 for m in a[t%219]for q in a[(t+1)%219]):
                    ff.add(f)
        JJ={f+p for f in ff for p in (0,1)}
        need(all(any(l<=j<=r for l,r in mask)for j in JJ),'outward ride')
        allowed[x]=[rangesW(sorted(ff)),rangesW(sorted(JJ)),mask]
    need(allowed[1780][1]==[[75,140]] and allowed[1804][1]==[[2,19]],'motor')
    return allowed
~~~~~~

<a id="src-flint-echo-py"></a>
## flint_echo.py

[回到本节](README.md)

~~~~~~python
"""Check daily capacities without generating a greedy request sequence;
separately price ALL suffixes backwards, in the opposite transfer direction.
"""
from flint_drive import *
@cache
def daysAuditF(mask,first,early):
    # 12 ring-buffer lanes T[y]=max(T[y-1],T[y-12]+1) when day y allowed.
    # Each column is an independent origin. The terminal time is constructive.
    R=np.arange(-218 if first else 0,31)
    T=np.zeros((12,len(R)),np.int16)
    p=np.array([any(x<=i<=z for x,z in mask) for i in range(219)])
    out=[]
    for c in range(1 if first or not early else 12):
        T.fill(0)
        k=[c-12 if early else -1]
        for y in range(c if early else 18,31+219*(N+1)):
            delta=y-R
            allowed=(delta>=0)&p[delta%219]
            if early and y<18:allowed[:]=True
            b=y%12
            T[b]=np.maximum(T[b-1],T[b]+allowed)
            if T[b].max()>=len(k):
                need(T[b].max()==len(k),'one per date')
                k.append(y)
                if len(k)>N:break
        need(len(k)==N+1,'capacity')
        out.append(k)
    a=startsF(mask,first,-1 if early else 18)
    need(np.array_equal(a,out),'origins')
    return out
def simultaneousF(choices,first):
    # Count both motors' *individual* capacity by each day, not a split DP.
    z=np.arange(0,219*(N+2))
    available=[]
    for h,v in choices:
        a=daysAuditF(h,first,False)[0];b=daysAuditF(v,first,False)[0]
        available.append(np.searchsorted(a[1:],z,'right')+np.searchsorted(b[1:],z,'right'))
    maxready=np.maximum.reduce(available)
    rows=[]
    for c in range(1 if first else 12):
        maxall=len(range(c,18,12))+maxready
        # independently close by earlier capacity: from any earlier cutoff
        # add one per twelve further slots; use the previous block restriction.
        r=[c-12]
        days=np.zeros(12,dtype=int)
        for d in range(c,len(maxall)):
            i=d%12
            days[i]=min(maxall[d],days[i]+1)
            if days[i]==len(r):
                r.append(d)
                if len(r)>N:break
        rows.append(r)
    need(rows==parallelF(choices,first),'parallel')
    return rows
def roomEchoF(k,first,computed):
    # For every possible duration and carry-out allowance, price the
    # prefix ended by the last-window boundary, then fill as many
    # requests as possible in the free terminal strip.
    spec=specF()
    if k in spec:
        G=(simultaneousF(spec[k],first)if k=='S'else daysAuditF(spec[k],first,True))
    else:G=[[q+12*(i-1) for i in range(N+1)]for q in range(1 if first else 12)]
    res=[]
    for c,r0 in enumerate(G):
        need(r0[0]==c-12,'start')
        g=np.array(r0)
        z=np.arange(g[-1]+30)[:,None]
        mx=z-12+np.arange(12)
        ready=np.searchsorted(g[1:],np.minimum(z-17,mx),side='right')
        start=np.maximum(z-16,g[ready]+12)
        count=ready+np.maximum(0,1+(mx-start)//12)
        count=np.where(c-12>mx,-1,count)
        if k not in spec:count=np.minimum({'J':16,'X':4,'Y':5}[k],count)
        a=[]
        for i in range(12):
            need(np.all(np.diff(count[:,i])>=0),'date order')
            v=np.searchsorted(count[:,i],np.arange(N+1))
            v[v==len(count)]=TX;a.append(v)
        res.append(np.stack(a).T)
    b=np.stack(res)
    need(np.array_equal(b,computed),('last window',k,first))
    return b
def transferB(tab,cost):
    # cost[needed after,out] and tables [in,here,out]
    # do the minimization in order requests,carry. Do not call throughF.
    n=tab.shape[0]
    res=np.full((N+1,n),TX,dtype=int)
    for r in range(N+1):
        c=cost[:N+1-r,:]
        z=tab[:,r,:]
        res[r:]=np.minimum(res[r:],(z[None,:,:]+c[:,None,:]).min(axis=2))
    return res
def priceChecksF():
    m=dictionaryF()
    p,A=earlyF(m);z,B=lateF(m)
    M={k:roomEchoF(*k,t)for k,t in m.items()}
    # Independent closure by Floyd-Warshall on real door projection.
    graph=schemeF()['first'];vs=list(graph)+['G'];w={(x,y):(0 if x==y else TX)for x in vs for y in vs}
    for u,g in graph.items():
        for v,d in g:w[u,v]=min(d,w[u,v])
    for r in vs:
        for x in vs:
            for y in vs:w[x,y]=min(w[x,y],w[x,r]+w[r,y])
    for x in graph:
        need(w[x,'G']==p['trailing'][x],'to finish')
        need(p['initial'][x]<=223+w['6',x] and
             p['initial'][x]<=156+max(74,w['6',x])and
             p['initial'][x]<=259+w['1',x] and
             p['initial'][x]<=150+max(111,w['1',x]),'lead')
    need(not any(case(j,'zipMover')and any(e['nodes'][0][0]!=e['x'] for e in case(j,'zipMover'))
          for j,cost in graph['6']),'first cold')
    prices=[];back={}
    for h in range(1,11):
        nxt={};candidates=[]
        for k,edges in graph.items():
            tag=p['tag'][k]
            if h>1:
                best=np.minimum.reduce([back[v]+f for v,f in edges if v in back])
            else:
                best=np.full((N+1,12),TX,dtype=int)
                best[0]=w[k,'G']
            nxt[k]=transferB(M[tag,False],best)
            first=M[tag,True][0,:69,:]
            candidates.append(int((first+best[68::-1]).min())+p['initial'][k])
        back=nxt
        unit=min(candidates)
        need(p['byVisits'][h-1][0]==unit,'path reverse')
        prices.append(unit)
    C={}
    def tail(tags):
        if tags not in C:
            if not tags:
                X=np.full((N+1,12),TX,dtype=int);X[0]=0;C[tags]=X
            else:C[tags]=transferB(M[tags[0],False],tail(tags[1:]))
        return C[tags]
    for word,tags,requests,cap,vector in z['rows']:
        for i,price in enumerate(vector):
            final=tail(tags[i+1:])
            armed=M[tags[i],True][0,:requests+1,:]
            cost=min(TX,int((armed+final[requests::-1]).min()))
            need(cost+(174 if i else 192)==price and price>cap,'opposite')
    return dict(early=p,late=z,reference=prices,tensors={k+str(int(i)):sigF(a)for (k,i),a in m.items()},
                deadline=2886,controls=versionsF(m,p,z))
def versionsF(m,p,z):
    import copy
    # Explicitly restore the counterexample found on the first run.
    g=schemeF()['first']
    old=copy.deepcopy(g)
    old['6'].append(['5a',37])
    u,v=foreF(old)
    terms=['5a','5','6','6zb','6','6zb','6','6a']
    cells=[5,15,4,16,4,16,4,4]
    ticks=[int(m[p['tag'][k],i==0][0,q,11 if i==7 else 0])
           for i,(k,q)in enumerate(zip(terms,cells))]
    need(ticks==[60,194,48,192,48,192,48,37]and u['5a']==193 and sum(cells)==68,'counterexample')
    loss=u['5a']+7*37+sum(ticks)+v['6a']
    need(loss==1311 and loss<1312,'wrong inlet')
    # Mutations to the clock eligibility. Always run the entire affected
    # family in the normal verifier to prevent a bypass on one special word.
    errors={}
    def catch(name,who,target):
        try:who()
        except ValueError as err:
            need(target in str(err),'wrong rejection '+name);errors[name]=str(err)[:144];return
        raise AssertionError('accepted '+name)
    for k in ('S','C'):
        m2=dict(m)
        for f in (False,True):m2[k,f]=np.array([[[max(0,12*j+c-b)for b in range(12)]
            for j in range(N+1)]for c in range(1 if f else 12)],np.int32)
        catch('free '+k,lambda:lateF(m2),'post corridor')
    a=m['C',True].copy();a[0,16,0]+=1
    catch('single tensor value',lambda:roomEchoF('C',True,a),'last window')
    r=dict(m);r['J',False]=tensorF('A',False,specF())
    need(np.any(r['J',False][0,5]>m['J',False][0,5])or
         np.any(r['J',False][0,20]<m['J',False][0,20]),'effect')
    for f in (True,False):r['J',f]=np.minimum(m['J',f],0)
    catch('free script',lambda:earlyF(r),'pre corridor')
    return dict(claimed=loss,payments=ticks,errors=errors)
if __name__=='__main__':
    a=priceChecksF();print(a['reference'],a['controls'])
~~~~~~

<a id="src-flint-funnel-py"></a>
## flint_funnel.py

[回到本节](README.md)

~~~~~~python
"""6a: proof-carrying change of origin; no simulator state is imported."""
import sys
from pathlib import Path
sys.setrecursionlimit(max(14000,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'torch'))
from verify_torch import *
FLINT=Path(__file__).resolve().parent
def prerequisitesF():
    need(sh(TORCH/'certificate.json')=='8448d58f66f5f65fd46a0b2835a84ff74cea175c8d28296df323da4a64a9facb','torch')
    t=cert('torch');h=homeT()
    need(t['beforeRRemaining']==[738,1476]and t['afterR']==2886 and h['guard']['expires']==7000,'chain')
    c=cert('isthmus');p=cert('tunnel6a')
    L=c['late']['table']
    need([n[0]for n in L]==list(range(1097,1211)) and
         all(min(n[2::2])>=48 for n in L),'all deliveries')
    need(c['paths']['cap']==302 and c['paths']['into6c']==[['6c']],'detour')
    extra=min(40+48+40+231,3*37+259)
    need(extra==359 and 31+40+231==302,'pre hold')
    need(h['guard']['next']==738,'early')
    a=2886-738-477-extra
    need(a==1312,'pre nights')
    W=cert('wash6b')['bill'];K=W['toK']
    need(K==157 and K==cert('sluice6')['bill']['toK']and p['cuts']['arrival']==101,'floor')
    r=K+p['cuts']['arrival']+40
    need(r==298 and oldPressure.signed(oldPressure.digits(7000,0,r+20)[-1]),'early charge')
    return dict(hold=extra,left=a,preCold=7000,atK=K,atSixB=r,post=1476)
def funnelF():
    c=prerequisitesF()
    need(border('6a')==(1620,2004,1024,1216)and city['6a']['spawns']==[[1624,-1128],[2000,-1128]],'room')
    adm=cert('passgraph')['geometry']['admission']
    need(adm==[1620,1698,-1202,-1029] and
         all(abs(x-1624)<abs(x-2000)for x in range(adm[0],adm[1]+1)) and
         all(v['type']=='cameraTargetTrigger' for v in city['6a']['triggers']),'spawn choice')
    need(not field('6a')and not bounces('6a')and shelves('6a')==
       [(1636,1668,1128),(1660,1700,1080),(1812,1860,1136)],'board')
    need(all(j['type']in ['jumpThru','refill','wire','spikesUp','spikesRight'] for j in city['6a']['entities']),'actuation')
    count=[0,0,0]
    for z in range(1699,1704):
        for y in range(1059,1240):
            need(not atW(z,y),'D');count[0]+=1
    for h in (6,11):
        for y in range(1091,1144):
            # only the component entered from below. The second (high) hole
            # at x>=1892 is separated to height 1144 even for a crouching body.
            for z in range(1699,1892):
                top=1860 if y+h<=1120 else 1852
                need(atW(z,y,h)==(1732<=z<=top),('mouth',h,z,y))
                count[1]+=1
            for z in range(1853,1892):
                if y+h>1120:need(not atW(z,y,h),'E wedge')
        for y in range(1058,1091):
            # cannot start on the far side of E before entering the funnel
            need(all(not atW(z,y,h)for z in range(1885,1892)),'E wall')
    # At the latest payment day 5, the body either pays the principal
    # somewhere else, or it strikes x=1732 or 1860.
    for s,d in ((1732,-1),(1860,1)):
        need(s%8==4 and all(not a<s<b for a,b,g in shelves('6a')),'wall/plate')
        for g in range(1091,1095+4*3+1):
            for h in (6,11):
                need(atW(s,g,h) and not atW(s+d,g),'contacts')
                for j in range(-4,5):
                    need(not atW(s+d,g+j) or g+j<1091,'ledge')
                for i in range(9):
                    y=g+i
                    if not atW(s,y,h):
                        # Even the full 5-column corner correction cannot
                        # relocate this stopped body above a closing aperture.
                        need(all(not atW(s+k,y,h) for k in range(-5,6)),'roof')
                    need(not atW(s+d,y),'wall')
                    count[2]+=1
    # Reversal cannot be cleared by the far wall before the next check.
    # For the closing ceiling, before first departure the body is still
    # at the wall, hence y+h <=1120 for X=1860.
    for x,d in ((1732,-1),(1860,1)):
        for y in range(1091,1121):
            for h in (6,11):
                if atW(x,y,h):
                    need(all(atW(x-j*d,y,h) for j in range(1,8)),'reverse')
    # Payment events use three distinct moments:
    # D may be shared, last <=1090 precedes the entrant, then nine checks.
    toD=(1119-1058+7)//8
    fromD=(1091-1058+4)//5
    floor=c['atK']+toD-1+fromD+9
    need(floor>=178,'earliest marker')
    # Coarse integer rises up to read 8. A lip on the high board only
    # applies at y>=1130, its drift is even allowed from 1117.
    t=[1095]
    for j in range(8):
        b=t[-1]
        t.append((max(b,1136) if b>=1130 else b)+5+int(b>=1117))
    need(t[-1]<1144,'window')
    # Along high continuity g cannot rise by 4 due to a horizontal corner
    # before reaching the narrowing. There are no supporting posts.
    need(1095+4*3+11<=1120 and 170*dtw<3 and 240*dtw<Fraction(4001,1000),'upticks')
    need((9000-52)*dtw-2>128 and 325*dtw<6,'whole sweep')
    h4=oldPressure.slots.source_bound()[0]
    need(h4['depth']==9 and not h4['frontier'][9] and h4['frontier'][8]==['H1'],'duration')
    # Drop below the threshold on any sample including the inlet.
    small=oldPressure.inc(9000)
    need(small<=11000 and oldPressure.digits(900,23,23)[-1]<9000,'no concurrent new source')
    top=oldPressure.digits(11000,9,9)
    need(top[-1]<14000,'new seed')
    c.update(dict(cells=count,calendar=t,reads=[toD,fromD],rawFloor=floor,floor=178,
         firstCold=c['atSixB']-178-40,cap=c['post']-178,inFund=small,shadow=top,discharge=h4['frontier']))
    need(c['firstCold']==80 and c['cap']==1298,'post')
    return c
if __name__=='__main__':print(funnelF())
~~~~~~

<a id="src-flint-pilot-py"></a>
## flint_pilot.py

[回到本节](README.md)

~~~~~~python
"""calendar sizing probe, not authority"""
from flint_walk import *
import torch_meter as tm,torch_duo as td
from functools import cache
tm.Wt=td.Wt=69
C=tm.C
S0=[([[71,140]],[[21,25],[115,193]]),([[2,19]],[[13,22],[125,193]])]
@cache
def anyN(i,first):
 return np.array([[[max(0,c+12*j-s) if j<=i else 85000 for s in range(12)]for j in range(70)]for c in range(1 if first else 12)],np.int32)
def pilot(C=C,S=S0,fee=4,which=(68,69),start=174):
    M={}
    for initial in (True,False):
        M['C',initial]=tm.mker(C,initial)
        M['S',initial]=td.pairs(S,initial,18,16)
        M['X',initial]=anyN(fee,initial)
    memo={}
    def compute(w):
        if w in memo:return memo[w]
        m=M[w[-1],len(w)==1]
        a=m[0]if len(w)==1 else tm.con(compute(w[:-1]),m)
        memo[w]=a
        return a
    data=[]
    for word,f,h,t in schemeF()['selected']:
        k=word.split()
        U=''.join(dict(s0='S',**{'6b':'C','7':'-'}).get(z,'X')for z in k).strip('-')
        # R through five 7 reads: allow five more at tail of chamber 6c
        sub=[]
        for i in range(len(U)):
            a=compute(U[i:])
            # Any room may be shortened to zero.
            sub.append([(int(a[j].min())+(192 if i==0 else start),i)for j in which])
        data.append((word,U,t,[min(z)for z in zip(*sub)]))
    return data
if __name__=='__main__':
    for v in pilot():print(*v)
~~~~~~

<a id="src-flint-walk-py"></a>
## flint_walk.py

[回到本节](README.md)

~~~~~~python
"""Compile ALL pressure-bearing door words with optimistic time.
No history prior to the first 6 supplies raw speeds. No assumed east route.
"""
from flint_funnel import *
@functools.cache
def schemeF():
    gates=occlusionT()
    r=graphT()['adj']
    all0=set(cert('isthmus')['closures']['pre'])
    early=set(tuple(p)for p in gates['excepted'])|{('6zb','6a'),('6zb','6b'),('7zb','s0'),('7zb','6b')}
    pre={k:[] for k in sorted(all0)}
    for k in pre:
        for v in sorted(r[k]):
            if (v=='1' and k!='2') or (k,v)in early:continue
            if v=='6b':
                need(k=='6a','first east');pre[k].append(['G',40]);continue
            need(v in pre,'closed '+k+' '+v)
            pre[k].append([v,37])
    need([k for k in pre if any(v=='G'for v,f in pre[k])]==['6a'],'last before')
    need('6'not in [u for u,q in pre['6']],'self')
    origin=cert('landmarks')['projection']
    for k in pre:need(sorted('G' if z=='6b'else z for z in origin[k]if (k,z)not in early)==sorted(u for u,p in pre[k]),'pre graph')
    # A lateral check at 6 must have g>1028. Its lower hole,
    # for every possible first drop, sees 5 and never 5a. The only
    # new feet can be from above the lower bound or rebirth.
    l,h,b,t=border('6')
    need(b==1028 and border('5a')[-1]==824,'vertical gap')
    for y in range(b-12,b):
        for d in (6,11):
            need([x for x in range(l,h+1)if atW(x,y,d)]==list(range(1308,1325)),'hole')
            need(all(atW(x,y-4,d)and roomat(x,2*y+d-24)==['5'] and atW(x,1012,d)
                     for x in range(1308,1325)),'5a false')
    need(not case('6','zipMover')and not bounces('6')and min(s[-1]for s in shelves('6'))>1028,'drop')
    pre['6'].remove(['5a',37])
    term=termsT()
    # Already proved unsigned. Keep a 7 from a repeat in 6c separate.
    aft={}
    for name,pkg in term.items():
        acc=[]
        for t,cases in pkg['words'].items():
            for word,base,z in cases:
                need(word.endswith('8 8b 9'),'finish tooth')
                if int(t)==3:need(word=='7 8 8b 9'and base==120,'short 7')
                else:need(base+23>=223,'end room')
                acc.append([word,base])
        aft[name]=acc
    need(7*37>=223,'far')
    # Short words including all spurious edges. We may stop at a broken plate
    # before crossing upward from 7z, or when directly reaching 7.
    exclusion=set(tuple(p)for p in gates['excepted'])
    level=[('cut','6b')];words=[]
    for n in range(2,8):
        a=[w+(z,)for w in level for z in r[w[-1]]if z!='1'and(w[-1],z)not in exclusion]
        level=[w for w in a if w[-1]not in ('7','8z')]
        for w in a:
            if w[-1]not in ('7','7z'):continue
            # Camera fee for all visits already preceding R. Only USE 40
            # for ordinary chapters; lower derivatives also give 37.
            fee=sum(37 if x in ('6zb','s1')else 40 for x in w[:-1])
            arm=w[-1]=='7'
            post=223  # five (or more) cameras plus at least 23 in 8b
            if arm:
                # First 7. Unlike the standard arm, use only the largest
                # height bounds for a former 7z contact.
                if w[-3]!='6b':post=min(post,36+28+23+120)
                else:need(55+28+28+120>=post,'direct from 6b')
            days=1298-fee-(post-200)
            # The side 7z did not need the final five additional credits.
            words.append([' '.join(w),fee,post,days])
    need(collections.Counter(len(w.split())-1 for w,*_ in words)=={3:2,5:10,6:10,7:74},'layers')
    need(all(p+q>=487 for s,p,q,n in words if len(s.split())==8),'seven')
    need(max(t for s,p,q,t in words if len(s.split())==8)==1011,'seven high')
    need(all(set(w.split())<=set('cut 6b 6c s0 s1 6a 7 7z 6 6z 6zb 7zb'.split())for w,c,h,z in words),'short rooms')
    sel=[]
    # Only the body at first 6b appears in the long-shot first 6b->7zb branch.
    for w,p,q,n in words:
        A=w.split()
        if len(A)>7:continue
        if A[2]=='7zb':continue
        if '7zb'in A:continue  # s0 -> 7zb
        need(set(A)<=set(['cut','6b','6c','6a','s0','7z','7']),'remaining')
        need(all(A[i-1]=='6b'for i in range(len(A))if A[i]=='s0'),'entry s0')
        sel.append([w,p,q,n])
    need(len(sel)==14,'count')
    need(min(p+q for w,p,q,n in words if len(w.split())==8 and ('s1'in w or '6zb'in w))>=490,'rare')
    need(1298+20-10*37<=1008 and 1298-8*37<=1008,'long')
    return dict(selected=sel,seven=[v for v in words if len(v[0].split())==8],allshort=[v for v in words if len(v[0].split())<=7],
                first=pre,term=aft)
if __name__=='__main__':
    q=schemeF()
    print(*q['selected'],sep='\n')
~~~~~~

<a id="src-marks-lean"></a>
## Marks.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
namespace Flint

def f (x : Nat) : Nat := (100001*x+99999)/100000 + 360
def m (x : Nat) : Nat := (1201*x+999)/1000

theorem forder {x y : Nat} (h : x ≤ y) : f x ≤ f y := by unfold f; omega
theorem morder {x y : Nat} (h : x ≤ y) : m x ≤ m y := by unfold m; omega
theorem paidLiesLater (x : Nat) : f (m x) ≤ m (f x) := by
  unfold f m
  omega

def progress : Nat → Nat → Nat
  | 0, v => v
  | d+1, v => f (progress d v)

theorem stepMono (d : Nat) {x y : Nat} (h : x ≤ y) :
    progress d x ≤ progress d y := by
  induction d with
  | zero => exact h
  | succ d ih => exact forder ih

theorem concatenate (s t v : Nat) :
    progress s (progress t v) = progress (t+s) v := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg f ih

theorem shift (n v : Nat) : progress n (m v) ≤ m (progress n v) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (forder ih) (paidLiesLater _)

-- j is the number of receipts already accumulated, including padding.
def lastDay (T P j : Nat) := if j = 0 then 0 else T-12*(P-j-1)
def bill (T P : Nat) : Nat → Nat
  | 0 => 340000
  | j+1 => m (progress (lastDay T P (j+1) - lastDay T P j) (bill T P j))

-- If the first transaction predates the burst, the first NEW request
-- only needs to occur after that old transaction. Every two new requests
-- consume 12 activities and the final one must precede the final credit.
theorem receiptDate (T P j t r : Nat) (paid : 1 ≤ j) (left : P ≤ j+r)
    (last : t ≤ T) (ok : 1 ≤ r → t+12*(r-1)+1 ≤ T) :
    t ≤ lastDay T P j := by
  unfold lastDay
  split <;> omega

theorem freshDate (T P j t r a : Nat) (paid : 1 ≤ j)
    (left : P ≤ j+r) (last : t ≤ T) (credit : t ≤ a+10)
    (ok : 1 ≤ r → a+12*r+1 ≤ T) :
    t ≤ lastDay T P j := by
  unfold lastDay
  split <;> omega

theorem markOrder (T P j : Nat) : lastDay T P j ≤ lastDay T P (j+1) := by
  unfold lastDay
  split <;> split <;> omega

-- A trace of actual credit events, not F0 events; insert extra identity
-- marks at day 0 when fewer than P actual credits have been obtained.
inductive Trace (T P : Nat) : Nat → Nat → Nat → Prop where
  | start (x : Nat) (small : x ≤ 340000) : Trace T P 0 0 x
  | pay {k s t x y : Nat} (h : Trace T P k s x) (le : s ≤ t)
      (time : t ≤ lastDay T P (k+1))
      (rate : y ≤ m (progress (t-s) x)) : Trace T P (k+1) t y

theorem dominance {T P k d v : Nat} (tr : Trace T P k d v) :
    d ≤ lastDay T P k ∧ progress (lastDay T P k-d) v ≤ bill T P k := by
  induction tr with
  | start x h => exact ⟨Nat.le_refl _, h⟩
  | @pay k s t x y _ le time rate ih =>
    have z := markOrder T P k
    have days : (t-s)+(lastDay T P (k+1)-t) =
        (lastDay T P k-s)+(lastDay T P (k+1)-lastDay T P k) := by omega
    refine ⟨time, ?_⟩
    apply Nat.le_trans (stepMono _ rate)
    apply Nat.le_trans (shift _ _)
    rw [concatenate, days, ← concatenate]
    exact morder (stepMono _ ih.2)

theorem closing {T P d v x : Nat} (h : 1 ≤ P) (tr : Trace T P P d v)
    (last : x ≤ progress (T-d) v) : x ≤ bill T P P := by
  have e : lastDay T P P = T := by unfold lastDay; split <;> omega
  have b := (dominance tr).2
  rw [e] at b
  exact Nat.le_trans last b

theorem big : bill 1100 68 68 = 122439801194 := by decide +kernel
theorem short : bill 925 69 69 = 125893618441 := by decide +kernel

theorem criterion (v : Nat) (h : v ≤ 127541354303) :
    4473933*v + 256*268435456 < 2147483647*268435456 := by omega
theorem guards (n d v x : Nat) (tr : Trace 1100 68 68 d v)
    (h : x ≤ progress (1100-d) v) (k : n ≤ x) :
    4473933*n + 256*268435456 < 2147483647*268435456 := by
  have v1 := closing (by decide) tr h
  rw [big] at v1
  exact criterion n (by omega)
theorem guardedPair (n d v x : Nat) (tr : Trace 925 69 69 d v)
    (h : x ≤ progress (925-d) v) (k : n ≤ x) :
    4473933*n + 256*268435456 < 2147483647*268435456 := by
  have v1 := closing (by decide) tr h
  rw [short] at v1
  exact criterion n (by omega)

-- Cuts. The physical pinning of the shutter/plate is outside these lemmas.
theorem sixIntoB (x h : Nat) (x0 : x ≤ 1698)
    (v : h = 1128) : x + x < 1624 + 2000 ∧ h = 1128 := by omega
theorem dryHandoff (a b z f : Nat) (price : 157 ≤ z)
    (down : 1119 ≤ 1058+8*a) (up : 1091 ≤ 1058+5*b)
    (days : z+a+b+9 ≤ f+1) : 178 ≤ f := by omega
theorem buyB (k d q e : Nat) (k0 : k ≥ 157) (d0 : d ≥ 101) (q0 : q ≥ 40)
    (e0 : k+d+q ≤ e) : 298 ≤ e := by omega
theorem firstEast (n k : Nat) (due : n+738+k+477 ≤ 2886)
    (tail : 359 ≤ k) : n ≤ 1312 := by omega
theorem shortHand (a : Nat) (due : 738+178+a+477+200 ≤ 2886+5) :
    a ≤ 1298 := by omega
theorem warmAge (q i n t : Nat) (b : n+40+37*q ≤ 1312)
    (d : t+i ≤ n) (hot : 156 ≤ i) (cold : q=0 → 223 ≤ i) : t ≤ 1079 := by omega
theorem goldenAge (q i n t : Nat) (b : n+40+37*q ≤ 1312+20)
    (d : t+i ≤ n) (hot : 170 ≤ i) (cold : q<3 → 279 ≤ i) : t ≤ 1079 := by omega
theorem chamber (c n s j t : Nat) (old : c≤t) (sep : t+12*j≤n+s) :
    c+12*j≤n+s := by omega
theorem emptyVisit (c n s : Nat) (carry : c≤n+s) : c-s ≤ n := by omega
theorem closeTail (n x s : Nat) (last : x+12 ≤ n+s) (early : n ≤ x+16) :
    n ≤ x+16 ∧ x+12-s ≤ n ∧ 12 ≤ 16+s := by omega
theorem countLate (m t n s : Nat) (first : n ≤ t+16)
    (last : t+12*m ≤ n+s) (phase : s≤11) : m≤(16+s)/12 ∧ m≤2 := by omega
theorem displaced (g n u j s : Nat) (bound : g ≤ u)
    (late : u+12*(j+1) ≤ n+s) : g+12*(j+1)-s ≤ n := by omega
theorem creditPrefix (pre spent post bound cell : Nat)
    (base : bound ≤ pre) (sub : cell ≤ spent)
    (price : 1312 < bound+cell+post) : 1312 < pre+spent+post := by omega
theorem transition (left current right next toll remainder : Nat)
    (old : left ≤ current) (pay : right ≤ next)
    (new : remainder ≤ left+toll+right) :
    remainder ≤ current+toll+next := by omega
theorem jointDeadline (p h n t : Nat) (due : n+p+h≤1498)
    (rate : p+h≥487) (enter : 174+t ≤ n) : n ≤ 1011 ∧ t ≤ 837 := by omega
theorem coldPair (n t : Nat) (due : n+200+223 ≤ 1498)
    (spent : 174+t ≤ n) : t ≤ 925 := by omega
theorem many (v t x : Nat) (extra : 11 ≤ v)
    (elapsed : 67*12+1 ≤ t) (buy : 37*(v-1)+40+t+193 ≤ x) :
    1312 < x := by omega
theorem lateMin (n h : Nat) (q : h≥8) (due : n + h*37 ≤ 1298) :
    n ≤ 1002 := by omega
theorem kCharge (x a b c : Nat) (start : x≤1095) (y : a ≤ x+4*3)
    (z : b≤a+3) (w : c≤b+3*3) : a+11 ≤ 1120 ∧ c ≤ 1119 := by omega
~~~~~~

<a id="src-verify-flint-py"></a>
## verify_flint.py

[回到本节](README.md)

~~~~~~python
"""Read-only replay by default. Only a first --write creates the proof artefacts."""
from flint_checks import *
def engineF():
    names='Player Actor Solid Platform Level MapData JumpThru CrumblePlatform DashBlock Spikes StaticMover ZipMover TalkComponent NPC NPC01_Theo LevelLoader HeartGem ForsakenCitySatellite Spring Session'.split()
    h={n:sh(KB/(n+'.cs'))for n in names}
    textc={n:(KB/(n+'.cs')).read_text(encoding='utf-8-sig')for n in names}
    for n,toks in [
          ('NPC01_Theo',['currentConversation == 5','Session.IncrementCounter','currentConversation++;',
                         'theoDoneTalking','Remove(Talker);','entity.StateMachine.State = 0;']),
          ('TalkComponent',['cooldown = 0.1f;','entity.StateMachine.State == 0','entity.OnGround()']),
          ('NPC',['player.StateMachine.State = 11;','player.StateMachine.Locked = true;']),
          ('Player',['wallSpeedRetentionTimer = 0.06f;', 'wallSpeedRetentionTimer -= Engine.DeltaTime;',
                     'Speed.Y *= 0.5f;', 'jumpGraceTimer = 0.1f;','MoveTowardsY(target.Y, 60f',
                     'return base.IsRiding(solid);','if (Ducking)','if (CanUnDuck && Input.Jump.Pressed && jumpGraceTimer > 0f)']),
          ('Actor',['LiftSpeedGraceTime = 0.16f;', 'MoveV(toY - ExactPosition.Y','return CollideCheck(solid, Position + Vector2.UnitY);']),
          ('Level',['if (!Completed && TimerStarted)','Session.Time += ticks;','while (!player.TransitionTo(playerTo, direction)','Session.LevelData.Spawns.ClosestTo(to)']),
          ('JumpThru',['new Hitbox(width, 5f)']),
          ('CrumblePlatform',['while (CollideCheck<Actor>() || CollideCheck<Solid>())']),
          ('DashBlock',['return DashCollisionResults.Rebound;']),
          ('Solid',['GetRiders();','entity.MoveHExact(move);','entity.MoveVExact(move);','entity.SquishCallback']),
          ('Spikes',['Add(pc = new PlayerCollider(OnCollide));'])]:
        for w in toks:need(w in textc[n],('anchor',n,w))
    need(oldPressure.waits(.06)==4 and oldPressure.waits(.1)==6,'bank/coyote')
    sat=textc['ForsakenCitySatellite'];heart=' '.join(textc['HeartGem'].split())
    need('TimerStopped'not in textc['NPC01_Theo']+sat and sat.count('new HeartGem(')==2 and 'IsFake'not in sat,'actor')
    need('bool completeArea = !IsFake && (area.Mode != AreaMode.Normal || area.ID == 9);'in heart
         and heart.count('TimerStopped')==1 and
         'if (completeArea) { level.TimerStopped = true; level.RegisterAreaComplete(); }'in heart,'heart guard')
    need(co.g.SCORE['map']=='Celeste/1-ForsakenCity'and co.g.SCORE['side']=='A','area')
    need([not fake and (side!='A'or room==9)for room,side,fake in
          [(1,'A',False),(1,'A',True),(9,'A',False),(1,'B',False)]]==[False,False,True,True],'mode')
    u=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    need(sh(u)=='20bc808248e38cf072f84f4eb389f8f98e5925d703bcbfa400d9dd44f310c4db','kernel')
    return dict(code=h,lean=sh(u),births=originF(),extra=plateF())
def antecedentF():
    p='torch isthmus tunnel6a sluice6 prism2 wash6b chute7 spindle passgraph surge sieve turn9 landmarks channel6 arcade6 fuse returngate wick'.split()
    for k in ('surge','torch'):
        c=cert(k)
        need(all(sh(P/k/f)==v for f,v in c['code'].items()),'code '+k)
    w=cert('torch')
    need(w['afterR']==w['throughFirst6']==2886 and w['guaranteed']==2626,'start')
    need(w['bill']==cert('wash6b')['bill'],'bill')
    need(json.loads(json.dumps(verifyLedgerT()))==w['ledger'],'term')
    b=dict(main=graphT(),arrows=occlusionT(),ante=underT(),post=chimneyT())
    need(json.loads(json.dumps(b))==w['geometry'],'R')
    need(progS()==cert('surge')['rates'],'S')
    need(homeT()['guard']['next']==738,'first 6')
    return {k:sh(P/k/'certificate.json') for k in p}
def verifyF(write=False,movie=False):
    file=FLINT/'certificate.json';w=FLINT/'trace.json'
    need(not(write and (file.exists()or w.exists())),'sealed')
    parents=antecedentF()
    law=engineF()
    cut=funnelF();words=schemeF();stock=pressureF()
    inactive=dryF()
    activ=driveF()
    subsidy=liftF();hmask=rentalF()
    bill=priceChecksF()
    facts=bill['reference']
    need(min(facts)>cut['left'] and max(stock['preLimit'],max(d-174 for a,b,c,d,Y in bill['late']['rows'] if c==68))<=1100,'closing')
    room=min(min(v)-t for a,b,c,t,v in bill['late']['rows'])
    need(room>=10 and len(bill['late']['rows'])==14,'suffix')
    proof=chan.panes.proofs(write,FLINT,'Marks.lean','Flint')
    need(len(proof)==35,'Lean')
    if write or movie:
        r=traceF();keep(w,r,write)
    u=read(w)
    need(u['terminal']==490790000 and u['marker']==1051 and u['start']==sh(co.g.START) and
         u['source']==sh(co.g.MOVIE)and u['authority']==sh(co.g.EXE),'witness')
    fs='flint_funnel.py flint_walk.py flint_clock.py flint_cells.py flint_drive.py flint_demand.py flint_echo.py flint_checks.py Marks.lean Flint.lean verify_flint.py trace.json first.txt'.split()
    obj=dict(parents=parents,code={v:sh(FLINT/v)for v in fs},engine=law,pre=facts,start=cut,prices=words,
             arithmetic=stock,fixed=inactive,moving=activ,toll=subsidy,rides=hmask,capacity=bill,
             proof=proof,clearance=[min(facts)-cut['left'],room],before=2626,goal=2886,
             bill=cert('wash6b')['bill'],claim='ordinary primary displacement domain for existing cuts only',gameAdvanced=False)
    keep(file,json.loads(json.dumps(obj)),write)
    print('Flint',obj['goal'],obj['bill']['lower'],obj['clearance'],len(proof),sh(file))
if __name__=='__main__':
    s=argparse.ArgumentParser()
    s.add_argument('--write',action='store_true')
    s.add_argument('--movie',action='store_true')
    t=s.parse_args()
    verifyF(t.write,t.movie)
~~~~~~
