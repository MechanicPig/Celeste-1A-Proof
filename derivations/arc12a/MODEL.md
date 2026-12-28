# arc12a · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Arc.lean](Arc.lean) · [Draft.lean](Draft.lean)

- [air.py](#src-air-py)
- [branch.py](#src-branch-py)
- [bypass.py](#src-bypass-py)
- [cold12a.py](#src-cold12a-py)
- [comparator.py](#src-comparator-py)
- [corridor.py](#src-corridor-py)
- [credit.py](#src-credit-py)
- [formal.py](#src-formal-py)
- [intake.py](#src-intake-py)
- [jump.py](#src-jump-py)
- [Ledger.lean](#src-ledger-lean)
- [mixed.cpp](#src-mixed-cpp)
- [mixed.inc](#src-mixed-inc)
- [mutate.py](#src-mutate-py)
- [pass12.py](#src-pass12-py)
- [proto.py](#src-proto-py)
- [replay.py](#src-replay-py)
- [reprice.cpp](#src-reprice-cpp)
- [reset.cpp](#src-reset-cpp)
- [reset.inc](#src-reset-inc)
- [stretch.py](#src-stretch-py)
- [trace.py](#src-trace-py)
- [unpriced.cpp](#src-unpriced-cpp)
- [unpriced.inc](#src-unpriced-inc)
- [verify_arc.py](#src-verify-arc-py)
- [warrant.py](#src-warrant-py)

<a id="src-air-py"></a>
## air.py

[回到本节](README.md)

~~~~~~python
"""Horizontal stretch to the first possible vertical car. X and speed never taken from different prior dates."""
from credit import *
import functools
C=b.arc12.clock11.calendar()['56']
def lift(n):return C['speed'][max(0,n-8)]
def mph(n):return C['high'][max(0,n-8)]
def reach(u):return (u+60)//60
def mul(u):return (1201*u+999)//1000
def push(u,j):return max(u+49+mul(lift(j)),325+mul(mul(lift(j))))
def activation(u,j):return mul(max(240,u+lift(j)))
def arc(x,u,stop=19,bar=3890,goal=4095,gift=4):
    # Upper of each product, held as a list of incomparable pairs.
    front={(0,1):[(x,u)]}
    maxes=[]
    for j in range(1,stop+1):
        tops={}
        def add(y,v,cd,m):
            b=tops.setdefault((cd,m),[])
            if any(z>=y and w>=v for z,w in b):return
            b[:]=[(z,w)for z,w in b if z>y or w>v]
            b.append((y,v))
        for (cd,m),items in front.items():
            for a,z in items:
                if a<bar:
                    hx=min(bar-1,max(a,a+(5 if j<9 else 9)))
                    w=push(z,j)
                    if not cd:add(hx,activation(z,j),11,1)
                    add(hx+reach(w),w,max(0,cd-1),1)
                    add(hx,w,max(0,cd-1),1)
                else:
                    if not cd:add(a,activation(z,j),11,m)
                    add(a+reach(z),z,max(0,cd-1),m)
                    if m:
                        w=push(z,j)
                        add(a+reach(w),w,max(0,cd-1),0)
        front=tops
        y=max(y for a in front.values()for y,w in a)
        maxes.append(y)
        if y>=goal:return (j,maxes)
    return (stop+1,maxes)
def data(v):
    rows=[]
    for r in v:
        for i,(u,x) in enumerate(zip(r[40::2],r[41::2])):
            if x:
                f=min(2792,2703+i*4+4)
                h=next(n for n,v in enumerate(cert('sieve')['upperRooms']['sensor'])if max(f,2744)*1000+v>=2797000)
                rows.append((r[0],i,u,x,f,h))
    return rows
def main(x):
    v=g.read(x)['rows'];m=data(v)
    a=[]
    for t,i,u,r,f,h in m:
        if t+h>80:continue
        l,z=arc(max(3828,r+5),u+3,80-t)
        a.append([t+max(l,h),t,i,u,r,f,h,l,z[-2:]])
    print(min(a));print([min(q for q in a if q[1]==t)for t in sorted({v[1]for v in a})])
if __name__=='__main__':main(file(63,78,20,2))
~~~~~~

<a id="src-branch-py"></a>
## branch.py

[回到本节](README.md)

~~~~~~python
"""Rooms 12/12a: price every arrival mode, not just the fastest projection."""
from warrant import *
from functools import cache
@cache
def emitted(kind):
    return build(63,20,2) if kind=='M' else program(53)
def slope():
    need(motion(53)==g.stone(),'day53')
    ca=motion(63)
    need(ca[2][-1]==1 and ca[-1][-1]==50 and max(r[3]for r in ca)<=3,'low motion')
    maps=[[t,min(t+1,63),motion(min(t+1,63))[-1][-1]]for t in range(38,64,2)]
    # Upper stones: never charge their unaltered positions after a
    # possible change without the following mandatory descent test.
    hits=[]
    for t in range(60,64):
        z=ca[t-60+2][4];n=64-t
        low=2816-z-10-6 # 11-px standing box, 6-px upward test
        cost=n*8+2*(n+1)*3+2*ca[5][4]
        need(low-cost>2730,'high influence')
        hits.append([t,z,n,low,cost,low-cost])
    v=850+27*49
    for i in range(3):v=mul(v)
    need(37+27==64 and 3*12>=27 and 3640+5+reach(v)+5<3821,'late sweep')
    need(2735001+15*4001<2797000 and 2744000+52690<2797000,'late height')
    return dict(layers=maps,high=hits,lateBound=v)
def manifest(log,kind):
    m=kind=='M';d,N,w=(63,78,84)if m else(53,53,39)
    need([log[z]for z in ['T','N','l']]==[d,N,kind],'id')
    proc=emitted(kind)
    need(log['src']==[g.sha(z)for z in proc],'program')
    rows=log['rows']
    need(len(rows)==N and all(r[0]==n and len(r)==w and r[22]>0 for n,r in enumerate(rows,1)),'axis')
    for idx in range(1,10):
        a=rows[-1][idx]
        need((0<=a<=N)and all(z[idx]==(a if z[0]>=a else 0)for z in rows),'date')
    a=rows[-1]
    need(a[1]>=23 and a[5]>=33 and a[2]>=(45 if m else 39),'arm')
    need(not a[4]and all(r[17]<3821 for r in rows),'boundaries')
    need(all(r[10]==0 for r in rows[:min(N,60)]),'early')
    if m:
        need(rows[36][18]<=850 and max(v[19]for v in rows[:59])<2882000,'initial')
        need(all(v[37]<=2400 and v[32]==0 for v in rows),'reservoir')
        # 'after' also matches stopped diagonals (69..78), which DO
        # receive a quote. The other tags never leave their original X.
        need([r[34]for r in rows]==[0]*69+[2781000,2784000]+[2787000]*7,'stuck')
        need('if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}'in proc[0] and
             'if(r>=HI) quote(x,f,p,east);'in proc[0],'quotes')
        need(a[9]==61 and all(v[39] and v[39]<=v[10] for v in rows[60:]),'contact')
        for r in rows:
            pairs=list(zip(r[40::2],r[41::2],strict=True))
            need(len(pairs)==22 and all((u==x==0)or (0<u<=1658 and 3821<=x<=3848)for u,x in pairs),'bands')
            need(bool(r[39])==bool(max(r[41::2]))and max(r[41::2])<=r[36] and max(r[40::2])<=r[35],'counts')
        need(sum(r[39]for r in rows)==1009879 and len(data(rows))==279,'width')
    else:need(a[9]==0,'rebuild')
    return dict(hit=a[1:10],end=a[20:23],st37=rows[36][18],raw=sum(r[10]for r in rows),
                samples=sum(r[39]for r in rows)if m else 0)
def cool(schedules=None):
    s=list(c.schedules())[:62]if schedules is None else schedules
    need(len(s)==62 and s[0][1][:61]==[4001]*10+[3000]*28+[2101]*23,'spent')
    charges=[];worst=[]
    for i,(k,d)in enumerate(s):
        if i:need(d[:61]==([3000]*(i-1)+[1]+[4001]*10+[3000]*61)[:61],'launch')
        a=c.readout(d[:61])
        high=max(max(x[3],x[4],x[6],x[7])for x in a)
        need(high<3019000,'cold escape')
        charges.append([k,high,*a[-1][2:]])
        worst.append(high)
    need(max(worst)==3017008,'edge')
    return dict(rows=charges,minimum=62,worst=max(worst))
def trust(p):
    need([p[k]for k in ('count','peak','zone','threshold')]==[57,4093318,-1,4095000],'stretch')
    need(max(r[2]for v in p['tests']for r in v['rows'])<4095000 and
         len(p['tests'])==len(p['basis'])==p['count'],'first mover')
    need(len(p['cases'])==len(p['assignment'])==137 and p['trips']==279,'ledger')
    for row,i in zip(p['cases'],p['assignment'],strict=True):
        hdr=p['basis'][i]
        need(hdr[4]==row[-1]and all(k>=v for k,v in zip(hdr[:4],row[2:6],strict=True)),'weak domination')
def horizontal(rows):
    a=rank(rows);basis,ids=cover(a)
    tests=[];peak=0;hidden=[]
    for i,(x,u,f,n,q)in enumerate(basis):
        stop=2795000 if q=='side'else 2840000
        z=band(x,u,f,n,local=-1,bonus=1,stop=stop,slack=3100)
        need(len(z)==n and all(r[2]<4095000 for r in z)and n<=17,'reach')
        peak=max(peak,max(r[2]for r in z))
        tests.append(dict(key=i,rows=z))
    # Independent membership of the first-activation test with either
    # h>=2840 on the read, or h>=2795 in an earlier state.
    for t,i,u,x,f,k in data(rows):
        for d,typ,s in ((78-t,'side',2795000),(79-t,'top',2840000)):
            y=max(f,2744)
            if 1000*y+4001*d<s:continue
            need(d>0 and (t,i,max(3828,x+5),u+3,y,d,typ)in a,'missed')
            hidden.append([t,i,typ])
    need(len(hidden)==len(a),'not exact')
    p=dict(count=len(tests),tests=tests,cases=a,assignment=ids,basis=basis,zone=-1,peak=peak,
           threshold=4095000,trips=len(data(rows)))
    trust(p)
    return p
def terms(N=80,cold=62,hot=51,first=54,rebuild=54,reroute=14):
    z=cert('keystone12')['bill']
    need([z['first9'],z['segment'],z['after9'],z['through11'],z['prices11'],z['upper']]==
        [1371,[166,163],[733,791],[344,346],[102,110],2887],'parent prices')
    need(N<=80 and cold<=62 and hot<=51 and first<=54 and rebuild<=54 and reroute<=14,'assumptions')
    ordinary=[69+cold,N+hot]
    arms=[min(ordinary),first+26+15+51,26+rebuild+1+51,52+rebuild+15+51]
    upper=[first,first+26,rebuild+26,rebuild+52]
    limits=[min(arms)-1-u for u in upper]
    need(limits[0]<=76 and max(limits[1:])<=65,'scope')
    alternatives=[160+reroute+37,160+min(first,26+rebuild),160+26+37,5*37+26,6*37]
    common=min(80+min(arms),min(alternatives))
    d=min(z['prices11'])+40+common
    back=min(6+80,3*37)+31+40+common
    east=[min(z['through11'])+min(d,back)+47,344+400,166+582]
    # Preserve the old minimum via the pre-cassette histories, not a
    # claim of a tighter western price based on a direct east prefix.
    west=[121+min(174+min(d,back)+47,174+400,521),135+148+345]
    after=[min(east),163+min(west)];low=z['first9']+min(after)
    bill=dict(z,after12=common,ordinary=d,detour=back,east=east,after9=after,
        westWays=west,lower=low,ms=17*low,gap=2887-low)
    return dict(ordinary=ordinary,arms=arms,limits=limits,alternatives=alternatives,bill=bill)
def invoice(layers,curve,links):
    m=layers['M'];r=layers['R']
    trust(links)
    need(curve['minimum']==62 and m['hit'][-1]==61 and r['hit'][-1]==0,'chamber')
    need(b.loops()==cert('sluice12')['graph']and cert('sluice12')['vertical']['price']==51,'graph')
    p=terms(cold=curve['minimum'])
    k=p['bill']
    need([p['limits'],k['after12'],k['east'],k['after9'],k['lower'],k['ms'],k['gap']]==
         [[76,50,50,24],211,[744,744,748],[744,791],2115,35955,772],'total')
    p['security']=b.old.security(k)
    target=P.parent/'fork1/race_resume/result.json'
    u=read(target)
    need(sh(target)==p['security']['official'] and u['valid']and u['completed']and u['recorded_from_start']and
        [u[key]for key in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==
        [14,'Celeste/1-ForsakenCity','A',2887,490790000],'upper')
    return p
def phase(write=False):
    loads={'M':g.read(M),'R':g.read(R)}
    a={k:manifest(w,k)for k,w in loads.items()}
    b=slope();u=cool();links=horizontal(loads['M']['rows'])
    v=invoice(a,u,links)
    res=dict(maps=a,coverage=b,cold=u,corridor=links,**v)
    print(a,links['count'],links['peak'],v['bill'],flush=True)
    save(Z/'branches.json',res,write)
    return res
if __name__=='__main__':phase('--write'in sys.argv)
~~~~~~

<a id="src-bypass-py"></a>
## bypass.py

[回到本节](README.md)

~~~~~~python
"""Is the cooldown price coordinate actually needed? Retain the exact inherited rule."""
from branch import *
fileBare=Z/'plain-63-78.json'
def no_credit():
    p=program(63)[0]
    _,r,d=emitted('M')
    p=change(p,'static bool hit(int,int,A);','static void quote(int,int,A,int);\nstatic bool hit(int,int,A);')
    p=change(p,'        eastern(x,f,east/1000,r);','''        eastern(x,f,east/1000,r);
        if(r>=HI) quote(x,f,p,east);''')
    return p,r,d
def plain(write=False):
    return compute(63,78,write,'M',no_credit(),fileBare)
if __name__=='__main__':plain('--write'in sys.argv)
~~~~~~

<a id="src-cold12a-py"></a>
## cold12a.py

[回到本节](README.md)

~~~~~~python
"""Price a single restoration gap, before optional large vertical-car assistance."""
from proto import *
HIT=3019000
BIASED=2801001
def leap(z,a):
    x,w,y=z
    return step(x,a,True),step(w,a,False),step(max(y,2979000 if x>=2992000 else 0),a,False)
def readout(ds,start=BIASED,early=2944000,late=2976000):
    # First floor that can restore the dash. 2944 belongs only to the east.
    z=(start,start,0);z2=(0,0,0);hot=0
    out=[]
    for i,a in enumerate(ds):
        if z[0]>=early:z2=tuple(map(max,z2,(2945000,2931000,0)))
        if z[0]>=late and not hot:hot=i
        z=leap(z,4001 if hot else a)
        z2=leap(z2,4001)
        out.append([i+1,a,*z,*z2,hot])
    return out
def fee(data):
    return next((d[0]for d in data if max(d[3],d[4],d[6],d[7])>=HIT),999)
def schedules(avg=3000,extra=0):
    yield 'spent',[4001]*10+[avg]*28+[2101]*32
    for i in range(65):
        yield f'fresh{i}',[4001]*min(i,extra)+[avg]*max(0,i-extra)+[1]+[4001]*10+[avg]*64
def evaluate(avg=3000,extra=0,display=False):
    stats=[]
    for name,ds in schedules(avg,extra):
        data=readout(ds[:70])
        n=fee(data)
        stats.append([n,name,data[n-2],data[n-1]])
    if display:print(min(stats),stats[0])
    return stats
if __name__=='__main__':
    for a in (3000,3001,3170):
        for n in (0,3,8):
            rs=evaluate(a,n)
            print(a,n,min(rs)[:2],rs[0][:2])
    evaluate(display=True)
~~~~~~

<a id="src-comparator-py"></a>
## comparator.py

[回到本节](README.md)

~~~~~~python
"""Second solver with absolute dash deadlines; include eclipsed columns."""
from branch import *
def other(rows):
    # Submit 279 pairs (opening read, pre-sweep band) without deleting
    # any dominated interface or any side that has adequate remaining time.
    probes=[]
    for r in rows:
        for i in range(22):
            off=40+2*i
            if not r[off+1]:continue
            for d,guard in [(78-r[0],2795000),(79-r[0],2840000)]:
                if d>0:probes.append([max(3828,r[off+1]+5),3+r[off],
                      max(2744,min(2792,2707+4*i)),d,guard])
    return probes
def match(price,source=M):
    controls=other(g.read(source)['rows'])
    cal=[[mph(j),lift(j)]for j in range(1,19)]
    # Starting-day recomputation: frontiers first; include an isolated
    # bad overshoot example. It is not a genuine game input.
    canary=[3836,882,2744,17,2795000]
    buf=''.join(' '.join(str(v)for v in line)+'\n' for line in cal+controls+[canary])
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        f,p,d=b.build(Path(tmp),'',buf,(Z/'reprice.cpp').read_text(encoding='utf8'))
        raw=b.wsl(f,p,timeout=115)
    vs=[list(map(int,z.split()))for z in raw.splitlines()]
    need(len(vs)==len(controls)+1,'jobs')
    sample=max(vs.pop());need(sample>=4095000,'positive')
    active=0;top=0;maxima=[];lookup={}
    for key,v in zip(controls,vs,strict=True):
        need(len(v)==key[3] and max(v)<4095000,'uncompressed')
        active+=bool(max(v));top=max(top,*v)
        maxima.append(max(v));lookup[tuple(key)]=v
    for i,(x,u,f,n,k)in enumerate(price['basis']):
        key=(x,u,f,n,2795000 if k=='side'else 2840000)
        a=lookup[key];z=[v[2]for v in price['tests'][i]['rows']]
        if a!=z:print(key,a,z)
        need(a==z,'daily')
    need(top==price['peak']and active==len(price['cases']),'all envelopes')
    return dict(input=d,jobs=len(controls),live=active,peak=top,canary=sample,
                physicalEvents=False,ledger=g.sha(raw),topList=maxima)
if __name__=='__main__':
    v=match(g.read(Z/'branches.json')['corridor'])
    print([v[k]for k in ('jobs','live','peak','canary')])
~~~~~~

<a id="src-corridor-py"></a>
## corridor.py

[回到本节](README.md)

~~~~~~python
"""The corridor between the two cars: permissive monotone calendar."""
from air import *
def reachx(u):return (u*1000+59)//60+2
def tag(n0):return (n0+1)*1000
def band(x,z,h,n,*,local=3868,end=3890,stop=2796000,slack=3170,credit=2000,bonus=2,retain=True):
    # Each half-space starts in an arbitrary cheaper sublabel;
    # same-value maxima on separate axes may not be combined.
    B={(0,1,max(2744000,h*1000)):[(tag(x),z)]}
    rows=[]
    for j in range(1,n+1):
        a=lift(j);U=mul(a);G=49+U;V=325+mul(U);R=tag(3860+mph(j))
        if local<=0:local=-1
        edge=3865+mph(j) if local<0 else local
        D={};top=0;sample=()
        def send(X,Z,H,d,q):
            nonlocal top,sample
            if H+4001*(n-j)<stop:return
            if X>top:top=X;sample=(Z,H,d,q)
            v=D.setdefault((d,q,H),[])
            for x1,z1 in v:
                if x1>=X and z1>=Z:return
            v[:]=[(x1,z1)for x1,z1 in v if x1>X or z1>Z]
            v.append((X,Z))
        for (d,m,H),items in B.items():
          for X,Z in items:
            for x0,h0,big in ((X,H,0),(min(X,tag(edge)),H,1),(min(X,tag(end)),min(2744000,H),1)):
                if x0<=tag(edge) and not big:continue
                if H<=2744000 and x0<min(X,tag(end)) and big:continue
                x0=max(x0,R)if j>=9 else x0
                q=1 if big else m
                def move(u):
                    nx=max(x0,min(x0,tag(end))+1000*bonus)+reachx(u)
                    return max(nx,min(tag(end),nx+6000))
                if not d:send(move(0),Z+U,h0,-1,q)
                t=10 if d<0 else max(d-1,0)
                if d<0:
                    u=max(240,mul(Z))
                    send(move(u),u,h0,t,q)
                send(move(0),Z if retain else 325,h0+4001,t,q)
                u=max(Z,V)
                send(move(u),u,h0+slack,t,q)
                if q:
                    u=max(Z+G,V)
                    send(move(u),u,h0+credit,t,big)
        B=D
        rows.append([j,len(D),top,*sample])
    return rows
def examples(n=79,**kw):
    for t,r,u,h in [(61,3831,779,2739),(62,3833,859,2739),(62,3832,755,2747),(61,3826,624,2747),(63,3834,840,2747),(62,3828,642,2767),(62,3828,571,2771),(64,3832,715,2755),(65,3834,830,2751)]:
        a=band(max(3828,r+5),u+3,h,n-t-1,**kw)
        print(t,h,u,max(a,key=lambda q:q[2]))
if __name__=='__main__':examples()
~~~~~~

<a id="src-credit-py"></a>
## credit.py

[回到本节](README.md)

~~~~~~python
"""Directional speed/clock support function and equal-time height bands."""
from pass12 import *
def build(T,unit,ceil=0,source=None):
    s,r,v=program(T)if source is None else source
    # V_e + C*age, where a fully paid cast has age 11. This coordinate
    # goes through the same maximum and follows the SAME prefix.
    s=change(s,'struct alignas(16) A{','constexpr int PRICE='+str(unit)+';\nstruct alignas(16) A{')
    s=change(s,'        if(hit(stage,key,p))return;', '''        int full=max(p.r,p.sr);
        if(full<=2400){
            int b=full+PRICE*((p.clk&15)-1);
            p.pad[4]=min<int>(p.pad[4]?p.pad[4]:INF,b);
        }
        if(hit(stage,key,p))return;''')
    s=change(s,'        v.pass(a.mayR,a.mayL);','''        v.pass(a.mayR,a.mayL);
        int all=p.pad[4]?p.pad[4]:INF;
        int ordinary=max(325+11*PRICE,all+PRICE+49);
        v.pad[4]=min(INF,ordinary);
        if(source==2)v.pad[4]=INF;''')
    # On F0 the clock-age fee is repaid. The new maximum 130 covers
    # any delayed hop or wallBoost before beforeDashSpeed is copied.
    s=change(s,'            plan(x,f,2,c,false);','''            if(all<INF)c.r=min<int>(c.r,max(205,all-11*PRICE));
            c.pad[4]=INF;
            plan(x,f,2,c,false);''')
    # Proof credit for synthetic tests only: pad[4] empty means untracked.
    s=change(s,'pre.full();start.add(old,pre);advance();','pre.full();pre.pad[4]=INF;start.add(old,pre);advance();')
    s=change(s,'        eastern(x,f,east/1000,r);','''        eastern(x,f,east/1000,r);
        if(r>=HI) quote(x,f,p,east);''')
    s=change(s,'static bool hit(int,int,A);','static void quote(int,int,A,int);\nstatic bool hit(int,int,A);')
    # Each label whose actual clearance might suffice: pre-sweep
    # east speed and full east reach, NOT the speed of a clipped prefix.
    v=change(v,'static bool margin(int,int){return false;}','''static constexpr int slots=22;
static int speeds[slots],rightmost[slots],quotes=0;
static void quote(int x,int f,A p,int reach1000){
    int g=2912-f;
    int j=clamp((g-2700)/4,0,slots-1);
    speeds[j]=max(speeds[j],int(max(p.r,p.sr)));
    rightmost[j]=max(rightmost[j],x+3408+reach1000/1000);
    quotes++;
}
static bool margin(int,int){return false;}''')
    v=change(v,'        e.advance();','''        fill_n(speeds,slots,0);fill_n(rightmost,slots,0);quotes=0;
        e.advance();''')
    v=change(v,'<<o.reachIn<<endl;', '''<<o.reachIn<<' '<<quotes;
        for(int j=0;j<slots;j++)cout<<' '<<speeds[j]<<' '<<rightmost[j];
        cout<<endl;''')
    if ceil:
        # Progressive envelope; right and left static edges of low stone
        # are unchanged. No need to force its common middle to be solid.
        r=board()
        for d in range(38,T+1,ceil):
            r+=layout(board(),motion(min(d+ceil-1,T))[-1][-1])
        v=change(v,'w.read(f);after.read(f);','w.read(f);')
        v=change(v,'if(o.t==38){e.m=after;e.layout();}',f'if(o.t>=38&&o.t<={T}&&(o.t-38)%{ceil}==0){{after.read(f);e.m=after;e.layout();}}')
    return s,r,v
def file(T,n,c,dt):return Z/f'handoff-{T}-{n}-{c}-{dt}.json'
def grind(T,n,c,dt,write=False):
    return compute(T,n,write,'M',build(T,c,dt),file(T,n,c,dt))
if __name__=='__main__':
    for a in sys.argv[1:]:
        if not a.startswith('--'):grind(*map(int,a.split(':')),'--write'in sys.argv)
~~~~~~

<a id="src-formal-py"></a>
## formal.py

[回到本节](README.md)

~~~~~~python
from branch import *
def script(proof,quick=False):
    h=(P/'sluice12/Head.lean').read_text(encoding='utf8')
    # Formalize the second restart, not a fabricated cold-only ceiling
    r='import Init\nset_option maxRecDepth 10000\nset_option maxHeartbeats 60000000\nnamespace Arc\n'
    r+=h[h.index('def board '):h.index('theorem resting ')]
    r+=(Z/'Ledger.lean').read_text(encoding='utf8').strip()+'\n'
    for j in range(1 if quick else 62):
        r+=f'theorem cold{j}Check : pass {j} = true := by decide\n'
    starts=[max(t[2]for t in q['rows'])for q in proof['corridor']['tests']]
    r+='def peaks : List Nat := '+str(starts)+'\n'
    r+='theorem peaksCheck : peaks.length = 57 ∧ (peaks.all (fun h => decide (h < 4095000))) = true := by decide\n'
    names=re.findall(r'^theorem (\w+)',r,re.M)
    r+=''.join('#print axioms '+j+'\n'for j in names)+'end Arc\n'
    return r,names
def lean(proof,write=False,quick=False):
    r,names=script(proof,quick)
    f=Z/('Draft.lean' if quick else 'Arc.lean')
    if write:f.write_bytes(r.encode())
    need(f.read_bytes()==r.encode(),'logic')
    proc=subprocess.run([P.parent/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',f],
        capture_output=True,encoding='utf8',timeout=400)
    report=proc.stdout.strip().splitlines()
    if proc.returncode or proc.stderr or len(names)!=len(report):
        log=Z/('problems-'+str(time.time_ns())+'.log')
        log.write_text(proc.stdout+'\n'+proc.stderr,encoding='utf8')
        print(log.name,proc.stdout[:1320],proc.stderr[:220]);raise ValueError('Lean')
    for n,row in zip(names,report,strict=True):
        need(row.startswith("'Arc."+n+"' ")and 'sorryAx'not in row and 'ofReduceBool'not in row,n)
        if n.endswith('Check'):need('does not depend on any axioms'in row,n)
    return dict(count=len(names),report=report)
if __name__=='__main__':print(lean(g.read(Z/'branches.json'),'--write'in sys.argv,'--quick'in sys.argv)['count'])
~~~~~~

<a id="src-intake-py"></a>
## intake.py

[回到本节](README.md)

~~~~~~python
from corridor import *
def rank(v,cap=79,guard=2795000):
    logs=[]
    for t,i,u,x,f,h in data(v):
        if t>cap:continue
        m=cap-t
        x0=max(3828,x+5)
        n=m-1
        hv=max(2744,f)*1000
        if n>0 and hv+4001*n>=guard:logs.append((t,i,x0,u+3,max(2744,f),n,'side'))
        if hv+4001*m>=2840000:logs.append((t,i,x0,u+3,max(2744,f),m,'top'))
    return logs
def cover(tests):
    # Same or more lenient upper start for every coordinate, longer
    # horizon: the shorter run survives through that day as well.
    def extends(a,b):
        return a[-1]==b[-1]and all(p>=q for p,q in zip(a[2:-1],b[2:-1]))
    pool=sorted(set(r[2:]for r in tests))
    dom=[t for t in pool if not any(u!=t and extends((0,0,*u),(0,0,*t))for u in pool)]
    return dom,[next(j for j,t in enumerate(dom)if extends((0,0,*t),w))for w in tests]
def batches(v,cap=79):
    a=rank(v,cap);d,m=cover(a)
    print(len(a),len(d),flush=True)
    p=[]
    for i,(x,u,f,n,t) in enumerate(d):
        r=band(x,u,f,n,local=-1,bonus=1,stop=2795000 if t=='side'else 2840000,slack=3100)
        p.append((max(w[2]for w in r),d[i]))
        if i%10==0 or p[-1][0]>=4095000:print(i,p[-1],flush=True)
    print(sorted(p,reverse=True)[:10])
    return p
if __name__=='__main__':batches(g.read(file(63,78,20,2))['rows'])
~~~~~~

<a id="src-jump-py"></a>
## jump.py

[回到本节](README.md)

~~~~~~python
"""One-sided free regions and the last charged surface."""
from stretch import *
def run(x0,z0,h0,n,zone=3868,mh=3170,cut=3890,amend=5,target=2797000,short=3170):
    B={(0,1,max(2744000,h0*1000)):[(x0,z0)]}
    rows=[]
    for j in range(1,n+1):
        a=lift(j);U=mul(a);G=49+U;V=325+mul(U);R=3860+mph(j)
        D={};best=0;label=None
        def emit(x,z,h,d,m):
            nonlocal best,label
            if h+4001*(n-j)<target:return
            if x>best:best=x;label=(x,z,h,d,m)
            v=D.setdefault((d,m,h),[])
            if any(X>=x and Z>=z for X,Z in v):return
            v[:]=[(X,Z)for X,Z in v if X>x or Z>z]
            v.append((x,z))
        for (d,m,h),items in B.items():
          for x,z in items:
            for xp,hp,free in ((x,h,False),(min(x,zone),h,True),(min(x,cut),min(2744000,h),True)):
                if xp<=zone and not free:continue
                if h<=2744000 and hp<=2744000 and free and xp<min(x,cut):continue
                y=max(xp,R)if j>=9 else xp
                q=1 if free else m
                def move(u):
                    v=y+reach(u)
                    return max(v,min(cut,v+amend))
                if not d:
                    emit(move(-60),z+U,hp,-1,q)
                t=10 if d<0 else max(d-1,0)
                if d<0:
                    u=max(240,mul(z))
                    emit(move(u),u,hp,t,q)
                emit(move(-60),z,hp+4001,t,q)
                u=max(z,V)
                emit(move(u),u,hp+mh,t,q)
                if q:
                    u=max(z+G,V)
                    emit(move(u),u,hp+short,t,int(free))
        B=D
        rows.append((len(D),best,label))
    return rows
def edgecap(cap,pr=run):
    # only largest input at each pair of t, f; monotone scan
    alltests=data(g.read(file(63,78,20,2))['rows'])
    sel=[]
    for t,i,u,r,f,h in alltests:
        if t+h>cap:continue
        n=cap-t
        if any(y[0]==t and y[1]>i and y[2]>=u and y[3]>=r for y in alltests):continue
        rs=pr(max(3828,r+5),u+3,f,n)
        a=max([w[1]for w in rs[:-1]]+[0])
        sel.append((a,t,i,u,r,f,rs[-1][1]))
    print(cap,len(sel),sum(s[0]>=4095 for s in sel),sorted(sel,reverse=True)[:7])
if __name__=='__main__':
    for a in sys.argv[1:]:edgecap(int(a))
~~~~~~

<a id="src-ledger-lean"></a>
## Ledger.lean

[回到本节](README.md)

~~~~~~lean
-- The base layer model is the pinned Sluice board/ledge envelope.
abbrev Pair := Layer × Layer
def cover (a b : Pair) := le a.1 b.1 ∧ le a.2 b.2
def again (s : Pair) : Layer :=
  if 2944000 ≤ s.1.1 then
     (max 2945000 s.2.1,max 2931000 s.2.2.1,s.2.2.2)
  else s.2
def grant (s : Pair) (d : Nat) := if 2976000 ≤ s.1.1 then 4001 else d
def rise (s : Pair) (d : Nat) : Pair :=
  let e := again s
  (tick s.1 (grant s d), if e.1 = 0 then e else tick e 4001)
def best (s : Pair) := max (win s.1) (win s.2)
def stack (s : Pair) : List Nat → Pair
 | [] => s
 | d::ds => stack (rise s d) ds
theorem monotone {x y : Layer} (p : le x y) {u v : Nat} (t : u ≤ v) :
    le (tick x u) (tick y v) := by
  have q := stronger p u
  unfold le tick at q ⊢
  dsimp only at q ⊢
  unfold wide narrow at q ⊢
  repeat' first | split at * | omega
theorem secondUse {x y : Pair} (p : cover x y) : le (again x) (again y) := by
  unfold cover le at p
  unfold le again
  repeat' first | split | dsimp only | omega
theorem reflex (v : Layer) : le v v := by unfold le; omega
theorem cont (v : Layer) (d : Nat) : le v (tick v d) := by
  have h := every (x:=v.2.1) (d:=d)
  have k := every (x:=max v.2.2 (refund v.1)) (d:=d)
  unfold le tick wide core
  dsimp only; omega
theorem follows {a b : Pair} (p : cover a b) {d : Nat} (u : d ≤ 4001) :
    cover (rise a d) (rise b d) := by
  have h : grant a d ≤ grant b d := by
    unfold grant
    unfold cover le at p
    repeat' first | split | omega
  have s := secondUse p
  unfold cover rise; dsimp only
  refine ⟨monotone p.1 h, ?_⟩
  split
  · split
    · exact s
    · have y := cont (again b) 4001
      unfold le at s y ⊢; omega
  · split
    · unfold le at s; omega
    · exact stronger s 4001

theorem noLoss {a : Pair} (d : Nat) : best a ≤ best (rise a d) := by
  have f := waitLonger (x:=a.1) (grant a d)
  have b := waitLonger (x:=again a) 4001
  have c : win a.2 ≤ win (again a) := by
    unfold win again; split <;> (try dsimp only) <;> omega
  unfold best rise; dsimp only; split <;> omega
theorem growing (a : Pair) (ds : List Nat) : best a ≤ best (stack a ds) := by
  induction ds generalizing a with
  | nil => exact Nat.le_refl _
  | cons d ds ih => exact Nat.le_trans (noLoss d) (ih _)

inductive Chain : Pair → List Nat → Pair → Prop where
 | halt {a ds} : Chain a ds a
 | move {a b c d ds} : d ≤ 4001 → cover b (rise a d) → Chain b ds c → Chain a (d::ds) c
theorem dominate {a b c : Pair} {ds : List Nat} (p : Chain a ds c) (m : cover a b) :
    best c ≤ best (stack b ds) := by
  induction p generalizing b with
  | halt =>
    apply Nat.le_trans _ (growing b _)
    unfold cover le at m; unfold best win; omega
  | @move a e c d ds limit step _ ih =>
    have w := follows m limit
    have x : cover e (rise b d) := by unfold cover le at step w ⊢; omega
    exact ih x

def base : Pair := ((2801001,2801001,0),(0,0,0))
def pulse (i j : Nat) :=
  if i=61 then (if j<10 then 4001 else if j<38 then 3000 else 2101)
  else if j=i then 1 else if i<j ∧ j≤i+10 then 4001 else 3000
def law (i : Nat) := (List.range 61).map (pulse i)
def pass (i : Nat) := decide (best (stack base (law i)) ≤ 3017008)
theorem rejectCold {a c : Pair} {i : Nat} (p : Chain a (law i) c) (m : cover a base)
    (paid : pass i = true) : best c < 3019000 := by
  have h : best (stack base (law i)) ≤ 3017008 := of_decide_eq_true paid
  have k := dominate p m
  omega
theorem lateCheck : wide (wide (wide (wide (wide (wide (wide (wide
    (wide (wide (wide 2920000 5000) 5000) 5000) 5000) 5000) 5000) 5000)
    5000) 5000) 5000) 5000 = 2990000 := by decide
theorem charge {V n price : Nat} (full : V+20*n ≤ price) (ready : 11 ≤ n) :
    V ≤ price-220 := by omega
theorem roll {u v a b price : Nat} (hit : u+20*a ≤ price) (clock : b ≤ 11)
    (next : b ≤ a+1) (speed : v ≤ u+49 ∨ v ≤ 325) :
    v+20*b ≤ max (price+69) 545 := by omega
theorem high {g h t : Nat} (window : 60 ≤ t) (latest : t ≤ 63)
    (baseH : (t = 60 → 2799 ≤ g) ∧ 2797 ≤ g)
    (drop : g ≤ h + 8*(64-t) + 6*(65-t) + 6) : 2730 < h := by omega
theorem shutter {l a k t f : Nat} (late : 64 ≤ t) (via : t ≤ l)
    (gap : t = 64 → 65 ≤ l)
    (h : 1000*f ≤ 2735001+4001*(l-t)) (trigger : k ≤ a)
    (fee : 15 ≤ k ∨ 2797000 ≤ 1000*f+4001*k) : 80 ≤ l+a := by omega
theorem ribbon {h x : Nat} (height : h ≤ 2743000) (i : x ≤ 14) :
    h+3170*x ≤ 2744000+3100*x := by omega
theorem nonnegative {x y v w : Nat} (a : x ≤ y) (b : v ≤ w) :
    x+(1000*v+59)/60+2 ≤ y+(1000*w+59)/60+2 := by omega
theorem shadowGate {t a l : Nat} (paid : l ≤ t)
    (success : 80 ≤ l+a) : 80 ≤ t+a := by omega
theorem short {l k a r : Nat} (init : 54 ≤ l) (low : 69 ≤ l+k) (drive : 80 ≤ l+a)
    (price : r ≤ 76 → k+62 ≤ r ∨ a+51 ≤ r) : 131 ≤ l+r := by omega
theorem rebuild {l r : Nat} (p : 54 ≤ l)
    (q : r ≤ 65 → 52 ≤ r) : 131 ≤ 26+l+r := by omega
theorem portal {t : Nat} (p : 80+131 ≤ t ∨ 160+3+11+37 ≤ t ∨ 160+54 ≤ t ∨
     160+26+37 ≤ t ∨ 185+26 ≤ t ∨ 222 ≤ t) : 211 ≤ t := by omega
theorem allRoutes {n : Nat} (p : 1371+min (344+102+40+211+47)
    (min (344+400) (min (166+582) 791)) ≤ n) : 2115 ≤ n := by omega
theorem billCheck : 2115*17 = 35955 ∧ 2887-2115 = 772 ∧ 2162 ≤ 2192 := by decide
~~~~~~

<a id="src-mixed-cpp"></a>
## mixed.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int fast=0,where=0,allH=0,reachIn=0;int inStep=0,atStep=0,after=0;int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
    int n=0,east=0,west=0,peak=0,side=0,hold=0,opening=0,lane=0,speed=0,maxH=0;
    void note(int&d){if(!d)d=t;}
    bool check(int st,int key,A p){
        int x=3408+key%W,h=2912-key/W%Y;
        if(!t)return false;
        if(st==1){
            int u=max(p.r,p.sr);
            if(x+reach(p.r)/1000+1>=3821){fast=max(fast,u);where=max(where,x+(p.rx+reach(p.r))/1000);}
            if(x>=3815)reachIn=max(reachIn,u);
            allH=max(allH,u);
        }
        int H=h*1000+max(0,2*int(p.cred)-1000);
        if(x>=3821){
            note(exit);n++;
            if(st==1)inStep=max(inStep,H);
            if(st==2)atStep=max(atStep,H);
            if(st==2&&(up(key/N)||stuck(key/N)||key/N==2))after=max(after,H);
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(x<3413||h>=2900)note(guard);
        if(h>=2805)note(broad);
        if(x>=3565&&h>=2752)note(stone);
        if(x>=3621&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(!st){
            if(t>=63&&(x<3625||(h>=2760&&x<=3668)))return true;
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }
            if(x>=3492&&x<=3516&&h>=2750)note(arm);
            if(x>=3480&&x<=3529&&h>=2778)note(lip);
            if((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))note(high);
            peak=max(peak,h);
            if(x>=3480&&x<=3530){side=max(side,h);hold=max(hold,max(int(p.r),int(p.sr)));}
            if(x>=3621&&h<=2730)opening=max(opening,max(int(p.r),int(p.sr)));
            speed=max(speed,max(int(p.r),int(p.sr)));lane=max(lane,x);maxH=max(maxH,H);
        }
        return false;
    }
}o;
static constexpr int slots=22;
static int speeds[slots],rightmost[slots],quotes=0;
static void quote(int x,int f,A p,int reach1000){
    int g=2912-f;
    int j=clamp((g-2700)/4,0,slots-1);
    speeds[j]=max(speeds[j],int(max(p.r,p.sr)));
    rightmost[j]=max(rightmost[j],x+3408+reach1000/1000);
    quotes++;
}
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static bool hit(int st,int key,A p){return o.check(st,key,p);}
int main(int argc,char**argv){
    require(argc==4||argc==5,"board lane n [test]");
    ifstream f(argv[1]);Map w,after;w.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|8388608);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    if(argc==5){ifstream in(argv[4]);e.probes(in);require(in.eof(),"partial");return 0;}
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    A b{};b.clk=1;b.cred=b.down=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(32,216,1),b);}
    else if(l=='S'){
        e.tick=o.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=b.down=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }else{
        require(l=='A'||l=='M'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        if(o.t>=38&&o.t<=63&&(o.t-38)%2==0){after.read(f);e.m=after;e.layout();}
        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        o.fast=o.where=o.allH=o.reachIn=o.inStep=o.atStep=o.after=0;
        fill_n(speeds,slots,0);fill_n(rightmost,slots,0);quotes=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<' '<<o.inStep<<' '<<o.atStep<<' '<<o.after<<' '<<o.fast<<' '<<o.where<<' '<<o.allH<<' '<<o.reachIn<<' '<<quotes;
        for(int j=0;j<slots;j++)cout<<' '<<speeds[j]<<' '<<rightmost[j];
        cout<<endl;
    }
}
~~~~~~

<a id="src-mixed-inc"></a>
## mixed.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=416, Y=264, LO=4, HI=413, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
constexpr int PRICE=20;
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);full();}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static void quote(int,int,A,int);
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        int full=max(p.r,p.sr);
        if(full<=2400){
            int b=full+PRICE*((p.clk&15)-1);
            p.pad[4]=min<int>(p.pad[4]?p.pad[4]:INF,b);
        }
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,39> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==58,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=x<=z.x-4&&z.hits(x+3,y,11);
                a.threeL|=x>=z.x+z.w+4&&z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=x>=z.x+z.w+4&&z.hits(x-i,y,11);
                    a.right|=x<=z.x-4&&z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+40)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        if(r>=HI) quote(x,f,p,east);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            // The actual register survives to the next query.
            // Only the part usable in that query gets a smaller bound.
            if(tick>10&&e<0&&!a.mayL)for(int j=0;j<4;j++)
                v.pad[j]=min<int>(205,v.pad[j]);
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.pad[0]);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        int all=p.pad[4]?p.pad[4]:INF;
        int ordinary=max(325+11*PRICE,all+PRICE+49);
        v.pad[4]=min(INF,ordinary);
        if(source==2)v.pad[4]=INF;
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            if(all<INF)c.r=min<int>(c.r,max(205,all-11*PRICE));
            c.pad[4]=INF;
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){
            if(tick>=38&&tick<=63&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]={3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614};
            if(tick>=38&&tick<=63&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=(x+3408>=3480&&x+3408<=3523)?12:6;
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                pre.full();pre.pad[4]=INF;start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-mutate-py"></a>
## mutate.py

[回到本节](README.md)

~~~~~~python
"""Falsifiable ceilings, guards and counterfactuals. Not game inputs."""
from branch import *
def validation(z):
    failures={}
    def must(n,msg,call):
        try:call()
        except ValueError as ex:
            need(str(ex)==msg,'unexpected failure '+n+': '+str(ex))
            failures[n]=msg;return
        raise ValueError('admitted '+n)
    def row(n,msg,alt,source='M'):
        a=g.read(M if source=='M'else R)
        alt(a)
        must(n,msg,lambda:manifest(a,source))
    def date(x,i,a):
        for r in x['rows']:r[i]=a if r[0]>=a else 0
    row('shift','axis',lambda v:v['rows'].pop(38))
    row('early low','arm',lambda v:date(v,1,22))
    row('early high','arm',lambda v:date(v,2,44))
    row('premature pointer','arm',lambda v:date(v,5,32))
    row('rebuilt exit','early',lambda v:v['rows'][52].__setitem__(10,1),'R')
    row('skip edge','boundaries',lambda v:date(v,4,49))
    row('before cut','initial',lambda v:v['rows'][36].__setitem__(18,851))
    row('upper grip','initial',lambda v:v['rows'][58].__setitem__(19,2882000))
    row('wrong sentinel','reservoir',lambda v:v['rows'][73].__setitem__(37,32767))
    row('omit surge','stuck',lambda v:v['rows'][69].__setitem__(34,0))
    row('early exit','early',lambda v:v['rows'][58].__setitem__(10,1))
    row('lost edge','bands',lambda v:v['rows'][60].__setitem__(41,3830))
    row('lost band','width',lambda v:v['rows'][60].__setitem__(39,v['rows'][60][39]-1))
    row('different law','program',lambda v:v.update(src=g.read(R)['src']))
    def perturb(name,msg,fn):
        v=copy.deepcopy(z['corridor']);fn(v)
        must(name,msg,lambda:trust(v))
    perturb('wrong fee','stretch',lambda v:v.update(threshold=4096000))
    perturb('omit tied input','ledger',lambda v:v['assignment'].pop())
    perturb('latent admission','first mover',lambda v:v['tests'][34]['rows'][-1].__setitem__(2,4095000))
    def damaged(v):
        row=list(v['cases'][0]);row[3]=5000;v['cases'][0]=row
    perturb('bad compression','weak domination',damaged)
    days=list(c.schedules())[:62]
    must('expired power','spent',lambda:cool([('spent',[4001]*10+[3000]*55)]+days[1:]))
    must('no ignition cost','launch',lambda:cool(days[:1]+[('free',[3000]*70)]+days[2:]))
    for key in ('cold','first','rebuild','hot','N','reroute'):
        value={'cold':63,'first':55,'rebuild':55,'hot':52,'N':81,'reroute':15}[key]
        must('lift '+key,'assumptions',lambda:terms(**{key:value}))
    return failures
def pressure():
    raw=c.fee(c.readout([4001]*10+[3000]*60))
    premature=min(c.fee(c.readout(d,late=2944000))for _,d in c.schedules())
    fresh=min(c.fee(c.readout(d))for _,d in c.schedules(extra=3))
    need([raw,premature,fresh]==[61,61,61],'calendar control')
    measures={'primary':terms(),'only cold':terms(N=69),'only active':terms(cold=51),
              'ignore reentry':terms(reroute=11),'old rebuild':terms(rebuild=46),
              'missed day':terms(N=79)}
    prices={k:v['bill']['lower']for k,v in measures.items()}
    need(list(prices.values())==[2115,2104,2104,2112,2108,2114],'marginal')
    nxt={}
    def gate(E=166,F=172,A=178,B=174,T=400,H=582,M=400):
        j=min(E+A,F+B)
        return min(j+M,j+T,E+H,791)
    for k,args in [('only direct12',dict(M=600)),('only late tape',dict(T=600)),
                   ('only 10a',dict(A=600,B=600)),('only short9',dict(E=172)),
                   ('both 9',dict(E=300,F=300)),('ordinary and late',dict(T=600,M=600))]:
        nxt[k]=gate(**args)-gate()
    need(list(nxt.values())==[0,0,4,2,47,4],'next bottlenecks')
    return dict(expiry=raw,bothSides=premature,freeCast=fresh,prices=prices,limits=nxt)
if __name__=='__main__':print(len(validation(g.read(Z/'branches.json'))),pressure())
~~~~~~

<a id="src-pass12-py"></a>
## pass12.py

[回到本节](README.md)

~~~~~~python
"""Swept lower board with permissive fall and a two-observable handoff."""
from proto import *
import tempfile,time,subprocess
from interval import layout,board
from line12 import line
from pilot12 import change,save
def motion(T):
    a=b.arc12.F32;dt=a(b.arc12.dt)
    y=r=u=0;lst=[]
    for t in range(36,T+1):
        u=min(160,a(u+a(500*dt)));r=a(r+a(u*dt));d=round(r);y+=d;r=a(r-d);lst.append([t,u,r,d,y])
    return lst
def program(T):
    s,r,v=line()
    dy=motion(T)[-1][-1]
    need(r==board()+layout(board(),24),'anchor')
    s=change(s,'tick<=53','tick<='+str(T),2)
    v=change(v,'t>=53','t>='+str(T))
    v=change(v,'int inStep=0,','int fast=0,where=0,allH=0,reachIn=0;int inStep=0,')
    v=change(v,'o.inStep=o.atStep=o.after=0;','o.fast=o.where=o.allH=o.reachIn=o.inStep=o.atStep=o.after=0;')
    v=change(v,'int H=h*1000','''if(st==1){
            int u=max(p.r,p.sr);
            if(x+reach(p.r)/1000+1>=3821){fast=max(fast,u);where=max(where,x+(p.rx+reach(p.r))/1000);}
            if(x>=3815)reachIn=max(reachIn,u);
            allH=max(allH,u);
        }
        int H=h*1000''')
    v=change(v,'<<o.after<<endl;','''<<o.after<<' '<<o.fast<<' '<<o.where<<' '<<o.allH<<' '<<o.reachIn<<endl;''')
    return s,board()+layout(board(),dy),v
def compute(T,N,write,l='M',custom=None,out=None):
    with tempfile.TemporaryDirectory(dir=Z)as d:
        m,f,dig=b.build(Path(d),*(custom or program(T)));start=time.monotonic()
        try:raw=b.wsl(m,f,l,str(N),timeout=539)
        except subprocess.CalledProcessError as err:
            (Z/('issue-'+str(time.time_ns())+'.log')).write_text(err.stdout+'\n'+err.stderr,encoding='utf8')
            print(err.stdout[-280:],err.stderr[:280]);raise
        v=[list(map(int,z.split()))for z in raw.splitlines()]
        print('T',T,l,N,round(time.monotonic()-start,1),v[-1][:10],v[-1][20:23])
        print([(r[0],r[11],*r[35:37])for r in v if r[10]][:18])
        q=dict(T=T,N=N,l=l,src=dig,rows=v)
        save(out or Z/f'sweep-{T}-{N}-{l}.json',q,write)
        return q
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        t,n,l=arg.split(':')
        compute(int(t),int(n),'--write'in sys.argv,l)
~~~~~~

<a id="src-proto-py"></a>
## proto.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys, json, math
Z=Path(__file__).resolve().parent
K0=Z.parent/'keystone12'
sys.path.insert(0,str(K0))
import invoice12 as g
from invoice12 import P,need,read,sh,cert,b,atlas,box,K,Q
from arc12 import step
calendar=[u[:4]for u in cert('lock12')['ceiling']['rows']]
v=cert('sluice12')['vertical']['physics']['speed']
def phi(a):
    u=1000*a/60
    k=int(u/1000)
    return int(min(k*1000+2*(u-k*1000)+1.5,1000*(k+1)))
def seq(t,h,d,k=0,plate=2944):
    x=w=h;y=0;start=0
    for i,a in enumerate(d):
        # warmup until all powers granted
        if x>=plate*1000:a=max(a,4001)
        x,w,y=step(x,a,True),step(w,a,False),step(max(y,2979000 if x>=2992000 else 0),a,False)
        if x>=plate*1000 and not start:start=t+i+1
        if max(w,y)>=3019000:return (t+i+1,k, start, x,w,y)
    return (111,k,start)
def test():
    for p,t,h,de in calendar:
        a=min(130,v[p]) if p else 18
        ordinary=[max(120,105+a-max(0,i-22)*14,185-max(0,i-16)*14)for i in range(80)]
        noWB=min(seq(t,h,[4001 if st<=i<st+10 else phi(u)for i,u in enumerate(ordinary)],st)for st in range(45))
        hb=min(seq(t,h,[phi(240) if i<j else phi(max(120,160+a-max(0,i-j-14)*14))for i in range(80)],j) for j in range(11))
        print(p,t,h//1000,a,'fast10',noWB[:3],'strong',hb[:3])
if __name__=='__main__':test()
~~~~~~

<a id="src-replay-py"></a>
## replay.py

[回到本节](README.md)

~~~~~~python
"""Unpriced variant, still subject to the same daily lane, age, and map checks."""
from bypass import *
from comparator import match
def replay():
    log=g.read(fileBare);proc=no_credit()
    need(log['src']==list(map(g.sha,proc))and log['T']==63 and log['l']=='M'and log['N']==78,'plain kernel')
    need('PRICE'not in proc[0]and proc[1:]==emitted('M')[1:],'one-variable comparison')
    m=g.read(M)['rows'];r=log['rows'];n=63
    need(len(r)==78 and all(len(u)==84 and u[0]==j for j,u in enumerate(r,1)),'series')
    need(r[-1][1:10]==m[-1][1:10]and all(u[4]==u[32]==0 and u[37]<=2400 for u in r),'scene')
    need(max(u[19]for u in r[:59])<2882000 and max(max(u[41::2])for u in r)==3849 and
         max(max(u[40::2])for u in r)==1973,'plain measurements')
    need(all(not u[10]for u in r[:60])and all(u[39] and u[39]<=u[10]for u in r[60:]),'aperture')
    a=rank(r);basis,ids=cover(a);costs=[];crest=0
    for i,(x,z,h,d,meth)in enumerate(basis):
        v=band(x,z,h,d,local=-1,bonus=1,stop=2795000 if meth=='side'else 2840000,slack=3100)
        crest=max(crest,max(item[2]for item in v))
        costs.append(dict(rows=v,key=i))
    result=match(dict(basis=basis,tests=costs,peak=crest,cases=a),fileBare)
    print('no price',len(data(r)),len(a),len(basis),crest,result['peak'],flush=True)
    return dict(src=log['src'],code=sh(fileBare),rows=len(data(r)),candidates=len(a),kept=len(basis),jobs=result,
                impact=[[j[0],j[35],k[35]]for j,k in zip(r,m,strict=True)if j[35]or k[35]])
if __name__=='__main__':replay()
~~~~~~

<a id="src-reprice-cpp"></a>
## reprice.cpp

[回到本节](README.md)

~~~~~~cpp
// Reprice every original height/date row, with or without column sharing.
// Time until next cast encoded by an absolute date, not a residual timer.
// For each (timer, height, ticket), sort whole batches before taking a skyline.
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <vector>
#include <cstdint>
using namespace std;
using Pair = pair<int,int>;
using Bank = unordered_map<int64_t,vector<Pair>>;
int64_t indexof(int h,int d,int ticket){return int64_t(h)*128+2*d+ticket;}
int times12(int s){return (1201*s+999)/1000;}
int main(int argc, char**argv){
    if(argc!=2)return 1;
    ifstream f(argv[1]);
    int phase[19]={},force[19]={};
    for(int t=1;t<=18;t++)f>>phase[t]>>force[t];
    int sx,sv,sh,n,stop;
    while(f>>sx>>sv>>sh>>n>>stop){
        Bank prior;
        prior[indexof(sh*1000,0,1)].emplace_back(sx*1000+1000,sv);
        for(int t=1;t<=n;t++){
            Bank next;int best=0;
            const int near=3866000+phase[t]*1000;
            const int kick=times12(force[t]);
            const int fixed=325+times12(kick);
            for(const auto &[key,vs]:prior){
                int day=(key%128)/2;
                auto h=int(key/128);
                for(auto [x,v]:vs)for(int a=0;a<=2;a++){
                    int u=x,y=h;bool ticket=(key&1)||a;
                    if(a==1)u=min(u,near);
                    if(a==2){u=min(u,3891000);y=min(2744000,y);}
                    if(t>=9)u=max(u,near-5000);
                    int birth=day>t+1?day:0;
                    auto send=[&](int delta,int speed,int travel,int deadline,bool b){
                        int high=y+delta;
                        if(high+4001*(n-t)<stop)return;
                        int start=u>=3892000?u:min(3892000,u+1000);
                        int z=start+(1000*travel+59)/60+2;
                        if(z<3891000)z=min(z+6000,3891000);
                        next[indexof(high,deadline,int(b))].emplace_back(z,speed);
                        best=max(best,z);
                    };
                    if(!day)send(0,v+kick,0,t+12,ticket);
                    if(day==t+11){
                        int w=max(240,times12(v));
                        send(0,w,w,birth,ticket);
                    }
                    send(4001,v,0,birth,ticket);
                    send(3100,max(v,fixed),max(v,fixed),birth,ticket);
                    if(ticket){
                        int p=max(v+49+kick,fixed);
                        send(2000,p,p,birth,a!=0);
                    }
                }
            }
            for(auto &[id,pts]:next){
                sort(pts.begin(),pts.end(),greater<>());
                int b=-1,len=0;
                for(auto p:pts)if(p.second>b){
                    b=p.second;pts[len++]=p;
                }
                pts.resize(len);
            }
            cout<<best<<' ';
            prior.swap(next);
        }
        cout<<'\n';
    }
    return f.eof()?0:2;
}
~~~~~~

<a id="src-reset-cpp"></a>
## reset.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int fast=0,where=0,allH=0,reachIn=0;int inStep=0,atStep=0,after=0;int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
    int n=0,east=0,west=0,peak=0,side=0,hold=0,opening=0,lane=0,speed=0,maxH=0;
    void note(int&d){if(!d)d=t;}
    bool check(int st,int key,A p){
        int x=3408+key%W,h=2912-key/W%Y;
        if(!t)return false;
        if(st==1){
            int u=max(p.r,p.sr);
            if(x+reach(p.r)/1000+1>=3821){fast=max(fast,u);where=max(where,x+(p.rx+reach(p.r))/1000);}
            if(x>=3815)reachIn=max(reachIn,u);
            allH=max(allH,u);
        }
        int H=h*1000+max(0,2*int(p.cred)-1000);
        if(x>=3821){
            note(exit);n++;
            if(st==1)inStep=max(inStep,H);
            if(st==2)atStep=max(atStep,H);
            if(st==2&&(up(key/N)||stuck(key/N)||key/N==2))after=max(after,H);
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(x<3413||h>=2900)note(guard);
        if(h>=2805)note(broad);
        if(x>=3565&&h>=2752)note(stone);
        if(x>=3621&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(!st){
            if(t>=53&&(x<3625||(h>=2760&&x<=3668)))return true;
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }
            if(x>=3492&&x<=3516&&h>=2750)note(arm);
            if(x>=3480&&x<=3529&&h>=2778)note(lip);
            if((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))note(high);
            peak=max(peak,h);
            if(x>=3480&&x<=3530){side=max(side,h);hold=max(hold,max(int(p.r),int(p.sr)));}
            if(x>=3621&&h<=2730)opening=max(opening,max(int(p.r),int(p.sr)));
            speed=max(speed,max(int(p.r),int(p.sr)));lane=max(lane,x);maxH=max(maxH,H);
        }
        return false;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static bool hit(int st,int key,A p){return o.check(st,key,p);}
int main(int argc,char**argv){
    require(argc==4||argc==5,"board lane n [test]");
    ifstream f(argv[1]);Map w,after;w.read(f);after.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|8388608);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    if(argc==5){ifstream in(argv[4]);e.probes(in);require(in.eof(),"partial");return 0;}
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    A b{};b.clk=1;b.cred=b.down=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(32,216,1),b);}
    else if(l=='S'){
        e.tick=o.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=b.down=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }else{
        require(l=='A'||l=='M'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        if(o.t==38){e.m=after;e.layout();}
        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        o.fast=o.where=o.allH=o.reachIn=o.inStep=o.atStep=o.after=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<' '<<o.inStep<<' '<<o.atStep<<' '<<o.after<<' '<<o.fast<<' '<<o.where<<' '<<o.allH<<' '<<o.reachIn<<endl;
    }
}
~~~~~~

<a id="src-reset-inc"></a>
## reset.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=416, Y=264, LO=4, HI=413, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);full();}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,39> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==58,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=x<=z.x-4&&z.hits(x+3,y,11);
                a.threeL|=x>=z.x+z.w+4&&z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=x>=z.x+z.w+4&&z.hits(x-i,y,11);
                    a.right|=x<=z.x-4&&z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+40)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            // The actual register survives to the next query.
            // Only the part usable in that query gets a smaller bound.
            if(tick>10&&e<0&&!a.mayL)for(int j=0;j<4;j++)
                v.pad[j]=min<int>(205,v.pad[j]);
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.pad[0]);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){
            if(tick>=38&&tick<=53&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]={3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614};
            if(tick>=38&&tick<=53&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=(x+3408>=3480&&x+3408<=3523)?12:6;
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                pre.full();start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-stretch-py"></a>
## stretch.py

[回到本节](README.md)

~~~~~~python
"""Rightward drive with a proof-friendly open-air strip."""
from air import *
def course(x0,z0,h0,n,zone=3868,mh=3170,goal=4095,prove=False):
    # ceilings x,h,speed. charge=0/1 remaining extra +49.
    # D<0 at F0: allow immediate repayment on next read, then normal
    # values 0..11 indicate time until next possible F0.
    B={(0,1,max(2744000,h0*1000)):(x0,z0)}
    rows=[]
    for j in range(1,n+1):
        a=lift(j)
        U=mul(a);G=49+U;V=325+mul(U);R=3860+mph(j)
        D={};best=0;label=None
        def emit(x,z,h,d,m):
            nonlocal best,label
            if h+4001*(n-j)<2797000:return
            if x>best:best=x;label=(x,z,h,d,m)
            t=d,m,h
            if t in D:
                X,Z=D[t]
                D[t]=max(X,x),max(Z,z)
            else:D[t]=(x,z)
        for (d,m,h),(x,z)in B.items():
            for xp,hp,free in ((x,h,False),(min(x,zone),h,True),(min(x,3889),min(2744000,h),True)):
                if xp<=zone and not free:continue
                if h<=2744000 and hp<=2744000 and free and xp<min(x,3889):continue
                # A speed-limited horizontal carry and endpoint nudge.
                y=xp
                if j>=9 and xp<=R:y=R
                w=min(3890,y+5)
                move=lambda v:max(w,min(y+reach(v)+5,3890),y+reach(v))
                fix=lambda:max(w,y)
                q=1 if free else m
                if not d:
                    emit(fix(),z+U,hp,-1,q)
                t=10 if d<0 else max(d-1,0)
                if d<0:
                    u=max(240,mul(z))
                    emit(move(u),u,hp,t,q)
                emit(fix(),z,hp+4001,t,q)
                u=max(z,V)
                emit(move(u),u,hp+mh,t,q)
                if q:
                    u=max(z+G,V)
                    emit(move(u),u,hp+mh,t,int(free))
        B=D
        rows.append((len(D),best,label))
    return rows
def trials(T=63,N=78,c=20,dt=2,cap=78,verbose=False,model=course):
    raw=g.read(file(T,N,c,dt))['rows']
    tests=data(raw);out=[]
    for t,i,u,r,f,h in tests:
        n=cap-t
        if n<h:continue
        rs=model(max(3828,r+5),u+3,f,n)
        z=max([v[1]for v in rs[:-1]]+[0])
        y=max([v[1]for v in rs]+[0])
        out.append((z,t,i,u,r,f,y))
    if verbose:
        print('eligible',len(out),'bad',sum(z>=4095 for z,*_ in out))
        for t in sorted(set(u[1]for u in out)):
            r=max(q for q in out if q[1]==t)
            if r[0]>3950:print(r)
    return out
if __name__=='__main__':
    for a in sys.argv[1:]:trials(cap=int(a),verbose=True)
~~~~~~

<a id="src-trace-py"></a>
## trace.py

[回到本节](README.md)

~~~~~~python
"""Same slotted films with the new price also asserted on output."""
from branch import *
import spot12 as sp
def probe(rows,wide=False):
    s,r,d=build(63,20,2)
    if wide:r=layout(board(),50)*2
    s=change(s,'pre.full();pre.pad[4]=INF;start.add(old,pre);advance();',
          '''pre.full();pre.pad[4]=max(pre.r,pre.sr)+PRICE*((pre.clk&15)-1);
               a.pad[4]=max(a.r,a.sr)+PRICE*((a.clk&15)-1);
               start.add(old,pre);advance();''')
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        root=Path(tmp);z=root/'moves'
        sp.dk.sl.emit(z,[v for t in rows for v in t])
        m,h,u=b.build(root,s,r,d)
        try:res=b.wsl(m,h,'M','78',z,timeout=100)
        except subprocess.CalledProcessError as exc:
            log=exc.stderr;print(log[:420])
            i=int(log.split('after ')[1].split()[0])
            print(rows[i])
            with (Z/'controls.log').open('a',encoding='utf8')as f:f.write(log+'\n'+str(rows[i])+'\n')
            raise
        need(res.split()==['1','tested',str(len(rows))],'film count')
        return dict(ids=u,count=len(rows),sha=sh(z))
def sample(write=False):
    orig,cold,late=sp.films12();a=cold+late
    expected=cert('keystone12')['controls']
    need(all(expected[k]==v for k,v in orig.items()),'real tapes')
    v=probe(a);need(v['sha']==expected['full']['hash']and len(a)==2972,'same pairs')
    w=probe([x for x in a if 38<=x[1][0]<=63],True)
    job=dict(**orig,whole=v,dynamic=w)
    print(v['count'],w['count'])
    save(Z/'samples.json',job,write)
    return job
if __name__=='__main__':sample('--write'in sys.argv)
~~~~~~

<a id="src-unpriced-cpp"></a>
## unpriced.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int fast=0,where=0,allH=0,reachIn=0;int inStep=0,atStep=0,after=0;int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
    int n=0,east=0,west=0,peak=0,side=0,hold=0,opening=0,lane=0,speed=0,maxH=0;
    void note(int&d){if(!d)d=t;}
    bool check(int st,int key,A p){
        int x=3408+key%W,h=2912-key/W%Y;
        if(!t)return false;
        if(st==1){
            int u=max(p.r,p.sr);
            if(x+reach(p.r)/1000+1>=3821){fast=max(fast,u);where=max(where,x+(p.rx+reach(p.r))/1000);}
            if(x>=3815)reachIn=max(reachIn,u);
            allH=max(allH,u);
        }
        int H=h*1000+max(0,2*int(p.cred)-1000);
        if(x>=3821){
            note(exit);n++;
            if(st==1)inStep=max(inStep,H);
            if(st==2)atStep=max(atStep,H);
            if(st==2&&(up(key/N)||stuck(key/N)||key/N==2))after=max(after,H);
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(x<3413||h>=2900)note(guard);
        if(h>=2805)note(broad);
        if(x>=3565&&h>=2752)note(stone);
        if(x>=3621&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(!st){
            if(t>=63&&(x<3625||(h>=2760&&x<=3668)))return true;
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }
            if(x>=3492&&x<=3516&&h>=2750)note(arm);
            if(x>=3480&&x<=3529&&h>=2778)note(lip);
            if((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))note(high);
            peak=max(peak,h);
            if(x>=3480&&x<=3530){side=max(side,h);hold=max(hold,max(int(p.r),int(p.sr)));}
            if(x>=3621&&h<=2730)opening=max(opening,max(int(p.r),int(p.sr)));
            speed=max(speed,max(int(p.r),int(p.sr)));lane=max(lane,x);maxH=max(maxH,H);
        }
        return false;
    }
}o;
static constexpr int slots=22;
static int speeds[slots],rightmost[slots],quotes=0;
static void quote(int x,int f,A p,int reach1000){
    int g=2912-f;
    int j=clamp((g-2700)/4,0,slots-1);
    speeds[j]=max(speeds[j],int(max(p.r,p.sr)));
    rightmost[j]=max(rightmost[j],x+3408+reach1000/1000);
    quotes++;
}
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static bool hit(int st,int key,A p){return o.check(st,key,p);}
int main(int argc,char**argv){
    require(argc==4||argc==5,"board lane n [test]");
    ifstream f(argv[1]);Map w,after;w.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|8388608);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    if(argc==5){ifstream in(argv[4]);e.probes(in);require(in.eof(),"partial");return 0;}
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    A b{};b.clk=1;b.cred=b.down=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(32,216,1),b);}
    else if(l=='S'){
        e.tick=o.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=b.down=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }else{
        require(l=='A'||l=='M'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        if(o.t>=38&&o.t<=63&&(o.t-38)%2==0){after.read(f);e.m=after;e.layout();}
        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        o.fast=o.where=o.allH=o.reachIn=o.inStep=o.atStep=o.after=0;
        fill_n(speeds,slots,0);fill_n(rightmost,slots,0);quotes=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<' '<<o.inStep<<' '<<o.atStep<<' '<<o.after<<' '<<o.fast<<' '<<o.where<<' '<<o.allH<<' '<<o.reachIn<<' '<<quotes;
        for(int j=0;j<slots;j++)cout<<' '<<speeds[j]<<' '<<rightmost[j];
        cout<<endl;
    }
}
~~~~~~

<a id="src-unpriced-inc"></a>
## unpriced.inc

[回到本节](README.md)

~~~~~~cpp
// Baton: permissive time-indexed controller, based on Stride.
// Every price is independent of witness inputs. The old branch that
// dropped a live varJumpSpeed on F0 is available as a negative control.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
#include <smmintrin.h>
using namespace std;

static void require(bool yes,const char* why){if(!yes){cerr<<why<<endl;exit(3);}}
constexpr int W=416, Y=264, LO=4, HI=413, N=Y*W, Q=213, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24||q==51||q==52;}
bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}
bool locked(int q){return (q>=35&&q<59)||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q<59&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
int age(int q){return stuck(q)?1+(q-59)%10:q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    uint16_t fall,down,leg,pad[5];
    void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);full();}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y,z;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        change=_mm_or_si128(change,_mm_xor_si128(a.z,f));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e,f});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==48 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
static void quote(int,int,A,int);
static bool hit(int,int,A);
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static void bump(int f);
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;if(j>=165)return (j-165)%2;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        if(hit(stage,key,p))return;
        arc++;
        int k=key/N;require(k<53||k>=59,"reserved tier");
        if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/40)+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=m[key];
        bool unseen=testing&&!u.clk;
        if(u.grow(p)){
            if(unseen)touched.push_back(key);
            revised++;
            if(!queued[key]){queued[key]=1;list.push_back(key);}
        }
    }
    void clear_test(){
        for(int k:touched){m[k]={};queued[k]=0;}
        touched.clear();list.clear();
    }
    void all(){
        list.clear();
        for(int i=0;i<int(m.size());++i)if(m[i].clk){
            list.push_back(i);queued[i]=1;
        }
    }
    template<class F> void drain(F op){
        for(int i:list){
            queued[i]=0;
            int x=i%W,f=(i/W)%Y,q=unpack(i/N);
            op(x,f,q,m[i]); if(exact)m[i]={};
        }
        list.clear();
    }
};
struct Box{int x,y,w,h;
    bool hits(int X,int F,int k) const{return x<X+4&&X-4<x+w&&y<F&&F-k<y+h;}
};
struct Map{
    int room,bx,by,left,right,foot,sx,sy,gx,gy;
    vector<Box> plates,spikes,springs,crumble;
    array<string,39> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==58,"bad tiles");}
    }
    bool rock(int x,int f,int h)const{
        for(int y=(f-h+24)/8;y<=(f-1+24)/8;y++)
            for(int i=(x-4+24)/8;i<=(x+3+24)/8;i++)if(tiles[y][i]=='1')return true;
        return false;
    }
    bool plate(int x,int f,int h)const{
        for(auto &b:plates)if(b.hits(x,f,h))return true;
        return false;
    }
    bool onPlate(int x,int f)const{
        for(auto &b:plates)if(b.y==f&&b.hits(x,f+1,6))return true;
        return false;
    }
    bool bot(int x,int f)const{return rock(x,f+1,6)||onPlate(x,f);}
    bool spike(int x,int f)const{
        for(auto &b:spikes)if(b.hits(x,f,6))return true;
        return false;
    }
};
struct Cell{
    int xl=0,xr=0;
    bool barb=false;bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0; bool lip=false,near=false;
    unsigned corner=0;
};
struct Game{
    Map m;
    vector<Cell> cells;
    Table start,prepared,swept;
    vector<pair<int,A>> climb;
    int tick=0,horizon,mode;
    bool won=false;
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
                // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble){
                a.threeR|=x<=z.x-4&&z.hits(x+3,y,11);
                a.threeL|=x>=z.x+z.w+4&&z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=x>=z.x+z.w+4&&z.hits(x-i,y,11);
                    a.right|=x<=z.x-4&&z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+40)
                        a.corner=2047;
                }
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR||x==HI?x:at(x+1,y).xr;
        }
        // Ignore every possible slat/spring band when pricing the
        // remaining vertical distance to the socket. No x cost here.
        for(int f=5;f<Y;f++){
            int d=f-5;
            for(auto &s:m.plates)d-=clamp(f-(s.y-2),0,20);
            for(auto &s:m.springs)d-=clamp(f-(s.y-3),0,22);
            ceiling[f]=max(0,(d*1000-1000+4000)/4001);
        }
    }
    Cell& at(int x,int f){return cells[adr(x,f)];}
    void submit(int x,int f,int q,A p){
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }
        start.add(adr(x,z,q),p);
        // A supporting column does not require nonnegative vy at
        // next read. Never force a refill: include the spent copy.
        if(stock(q))start.add(adr(x,z,q-1),p);
    }
    void rise(int x,int f,int q,A p){
        submit(x,f,q,p);
        auto &a=at(x,max(0,f));
        if(a.spring){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if((riseMin>0||(mode&2097152))&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if((flat(q)&&p.leg==0)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.down=1000;
            corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);
            if(b.lip&&(b.mayR||b.mayL))for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
                rise(clamp(i,LO,HI),j,q,corrected);
            // Horizontal wall correction: dy<=4 instead of normal
            // vertical motion. Failed vertical prealignment permitted.
            for(int d:{-1,1})if(d<0?b.mayL:b.mayR)
                for(int h:{6,11})if(!m.rock(x,f,h)&&m.rock(x+d,f,h))
                    for(int v:{-1,1})for(int i=1;i<=4;i++){
                        int y=f+v*i;
                        if(m.rock(x+d,y,h)||!m.rock(x+d,y-v,h))continue;
                        int k=f;
                        while(k!=y&&!m.rock(x,k+v,h)&&!(v>0&&m.onPlate(x,k)))k+=v;
                        int z=m.rock(x+d,k,h)?x:clamp(x+d,LO,HI);
                        A t=corrected;t.clearWall();rise(z,k,q,t);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)||(stuck(q)&&q<69)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        eastern(x,f,east/1000,r);
        if(r>=HI) quote(x,f,p,east);
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            // The actual register survives to the next query.
            // Only the part usable in that query gets a smaller bound.
            if(tick>10&&e<0&&!a.mayL)for(int j=0;j<4;j++)
                v.pad[j]=min<int>(205,v.pad[j]);
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;
            }
            swept.add(adr(i,f,q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);

        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);
        // If MoveVExact(3) hits the first pixel it may zero a positive
        // residue without changing the physical coordinate.
        if(a.ground)p.cred=max(500,int(p.cred));
        put(f,p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
            A v=p;v.cred=1000;put(f+i,v);
        }
        if(a.drift){
            int n=max(1,air?a.bar:0);
            for(int i=1;i<=n;i++){
                if(at(x,f-i).inside)break;
                if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=!a.barb&&a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.pad[0]);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.lease)v.lease--;
        if(v.late)v.late--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.fall=0;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.fall=0;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            // F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            b.clk+=16*int(charge);
            plan(x,f,source+1,b,flat(source)&&!p.leg);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    if(!(mode&4194304))plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
            }
        }
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.fall=0;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,false);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||(flat(source)&&!p.leg));
        if(canL||canR||launch||align){
            int fixed=(active&&launch?260:205);
            A z=c;z.fall=0;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));
            if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||align)?49:0)));
            plan(x,f,35+charge,z,align);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            z.down=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;
        if(mode&16)start.all();
        start.drain([&](int x,int f,int q,A a){
            if(tick>=38&&tick<=63&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]={3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614};
            if(tick>=38&&tick<=63&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=(x+3408>=3480&&x+3408<=3523)?12:6;
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });
        for(auto [key,a]:climb)rise(key%W,(key/W)%Y,key/N,a);
        climb.clear();
        if(mode&16)prepared.all();
        prepared.drain([&](int x,int f,int q,A a){sweep(x,f,q,a);});
        if(mode&16)swept.all();
        swept.drain([&](int x,int f,int q,A a){vertical(x,f,q,a);});
    }
    void probes(istream& in){
        start.testing=prepared.testing=swept.testing=true;
        int t,x,y,q,last=0,old=0;A a{},pre{};
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,24>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la>>a.fall>>a.down>>a.leg){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                pre.full();start.add(old,pre);advance();
                auto v=start.m[k];
                if((normal(q)||flat(q))&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
                if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg)){
                    cerr<<"sample "<<m.room<<" t="<<t<<" prev "<<old%W<<" "<<old/W%Y<<" "<<old/N<<" now "<<x<<" "<<y<<" "<<q<<" after "<<checks<<endl;
                    print(pre);print(a);print(v);exit(5);
                }
                checks++;
                start.clear_test();prepared.clear_test();swept.clear_test();tops.fill(0);
            }
            pre=a;old=k;last=t;
        }
        cout<<m.room<<" tested "<<checks<<endl;
    }
};
~~~~~~

<a id="src-verify-arc-py"></a>
## verify_arc.py

[回到本节](README.md)

~~~~~~python
"""Offline Arc12a. Never delivers input to a running game."""
from branch import *
from formal import lean
from mutate import pressure,validation
from comparator import match
from bypass import fileBare,no_credit,plain
from replay import replay
import argparse

def compare_modes(ac):
    z=g.read(M)['rows']
    mix=[]
    for t in (61,62):
        w=[j for j in data(z)if j[0]==t]
        x=max(3828,max(q[3]for q in w)+5);u=max(q[2]for q in w)+3
        h=max(2744,max(q[4]for q in w))
        hot=max(a[2]for a in band(x,u,h,78-t,local=-1,bonus=1,stop=2795000,slack=3100))
        need(not any(q[2]+3==u and q[4]==h for q in w)and hot>=4095000,'joint necessary')
        mix.append([t,x,u,h,hot])
    need([v[-1]for v in mix]==[4117714,4151651],'two cuts')
    need(sum(len(z['rows'])for z in ac['tests'])==682,'size')
    return mix

def checked_sources(write):
    files={}
    for name,source in [('mixed',emitted('M')),('unpriced',no_credit()),('reset',emitted('R'))]:
        for ext,text in zip(['inc','map','cpp'],source,strict=True):
            f=Z/(name+'.'+ext)
            if write:f.write_bytes(text.encode())
            need(f.read_bytes()==text.encode(),f.name);files[f.name]=sh(f)
    modules='proto pass12 credit air corridor intake cold12a warrant branch comparator replay bypass mutate formal'.split()
    need(all(Path(sys.modules[m].__file__).resolve().parent==Z for m in modules),'imports')
    for s in [n+'.py'for n in modules]+['trace.py','verify_arc.py','reprice.cpp','Arc.lean','Ledger.lean','samples.json',
             'branches.json',M.name,R.name,fileBare.name]:
        files[s]=sh(Z/s)
    return files

def check(write=False):
    need(__debug__,'plain python')
    par=parent();loc=anchors();geo=geometry();ph=timing()
    res=phase();guards=validation(res);gain=pressure()
    u=res['corridor']
    other=match(u);mixed=compare_modes(u);free=replay()
    need(free['jobs']['peak']==other['peak']==4093318 and free['kept']==56 and
         free['candidates']==137 and other['jobs']==541,'check both')
    print('two kernels',len(guards),other['jobs'],other['peak'],mixed,flush=True)
    proof=lean(res,write)
    need(proof['count']==92,'logical scope')
    tests=g.read(Z/'samples.json')
    need(tests['whole']['sha']==cert('keystone12')['controls']['full']['hash']and
         [tests[k]['count']for k in ('whole','dynamic')]==[2972,674],'controls')
    out=dict(parents=par,files=checked_sources(write),sources=loc,geometry=geo,physics=ph,
             **res,sensitivity=gain,guards=guards,plain=free,uncompressed=other,lostPair=mixed,
             proof=proof,controls=tests,liveGameAdvanced=False)
    f=Z/'certificate.json'
    buf=(json.dumps(out,indent=1,ensure_ascii=False)+'\n').encode()
    if write:f.write_bytes(buf)
    need(f.read_bytes()==buf,'canonical data')
    print('checked',out['bill']['ms'],out['bill']['westMs'],proof['count'],sh(f),flush=True)
    return out
def redo(which):
    if which=='M':grind(63,78,20,2)
    elif which=='R':compute(53,53,False,'R')
    elif which=='no-price':plain()
    else:subprocess.run([sys.executable,Z/'trace.py' if which=='films'else K0/'verify_keystone.py'],timeout=380,check=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--redo',choices=['M','R','no-price','films','parent'])
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    if args.redo:redo(args.redo)
    check(args.write)
~~~~~~

<a id="src-warrant-py"></a>
## warrant.py

[回到本节](README.md)

~~~~~~python
"""Interface verification for 12 + 12a. This does not send live input."""
from intake import *
import re,copy
import cold12a as c
PARENT='4ac1565350ccd13a46164b719de779159f3bbcc0000ab2fb8e7ec9ac4e897456'
M=file(63,78,20,2)
R=Z/'sweep-53-53-R.json'
def parent():
    need(sh(K0/'certificate.json')==PARENT,'Keystone')
    old=cert('keystone12');par=g.lineage()
    need(par==old['parents']and g.anchors()==old['anchors'],'chain')
    for key,digest in old['files'].items():need(sh(K0/key)==digest,'pin '+key)
    replay=g.inspect_all()
    for k,v in replay.items():need(json.loads(json.dumps(v))==old[k],'handoff '+k)
    need(old['bill']['lower']==2104 and old['link']['price']==69,'prices')
    return dict(**par,keystone12=PARENT)
def anchors():
    out=[]
    def items(obj,*keys):
        a=K/(obj+'.cs');s=a.read_text(encoding='utf-8-sig')
        idx=[];t=0
        for k in keys:
            n=s.index(k,t)
            idx.append(1+s.count('\n',0,n));t=n+len(k)
        out.append([obj,sh(a),idx])
    items('ZipMover','private IEnumerator Sequence()', 'if (!HasPlayerRider())',
          'yield return 0.1f;','while (at < 1f)','yield return null;',
          'at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime)','MoveTo(vector);',
          'yield return 0.5f;','while (at < 1f)','yield return null;', 'MoveTo(position);')
    items('Player','public override bool IsRiding(Solid solid)','if (climbTriggerDir != 0)',
          'return base.IsRiding(solid);','private void OnCollideH(','Speed.Y == 0f',
          '!CollideCheck<Solid>(vector2)','!DashCorrectCheck(vector)','MoveVExact(i * num);')
    items('Player','if (onGround && (CollideCheck<Solid, NegaBlock>',
          '!CollideCheck<Spikes>(Position)','RefillDash();',
          'MoveH(Speed.X * Engine.DeltaTime, onCollideH);','MoveV(Speed.Y * Engine.DeltaTime, onCollideV);')
    items('Player','private void NormalEnd()', 'wallBoostTimer = 0f;',
          'wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;', 'private int NormalUpdate()',
          'if (Speed.Y >= 0f && Math.Sign(Speed.X)','ClimbTrigger((int)Facing);',
          'MoveVExact(-i);', 'Speed += LiftBoost;', 'return StartDash();','MoveH(50f * Engine.DeltaTime);',
          'ClimbTrigger(wallSlideDir);', 'private void ClimbBegin()', 'Speed.X = 0f;',
          'Speed.Y *= 0.2f;', 'Position += Vector2.UnitX * (float)Facing;')
    items('Player','private bool DashCorrectCheck(Vector2 add)', 'Collider = hurtbox;',
          'component.DashCorrectCheck(this)', 'private void DashBegin()', 'dashCooldownTimer = 0.2f;',
          'beforeDashSpeed = Speed;', 'Speed = Vector2.Zero;', 'private IEnumerator DashCoroutine()',
          'Vector2 speed = value * 240f;', 'speed.X = beforeDashSpeed.X;', 'Speed.X *= 1.2f;')
    items('Player','public void SuperBounce(float fromY)','MoveV(fromY - Bottom);','RefillDash();',
          'varJumpTimer = 0.2f;','Speed.X = 0f;', 'Speed.Y = -185f')
    items('../Monocle/StateMachine','public override void Update()', 'State = updates[state]();','currentCoroutine.Update();')
    items('Spikes','case Directions.Up:', 'new Hitbox(size, 3f, 0f, -3f);','Add(new LedgeBlocker());', 'SolidChecker = IsRiding')
    items('LedgeBlocker','public bool Blocking = true;', 'public bool DashCorrectCheck(Player player)',
          'Blocking && player.CollideCheck(Entity, player.Position)')
    items('Level','if (player.Right > (float)bounds.Right)','player.Center + Vector2.UnitX * 8f',
          'player.BeforeSideTransition();','player.Bottom > (float)bounds.Bottom')
    items('MapData','GetTransitionTarget(Level level, Vector2 position)', 'return GetAt(position);',
          'bool CanTransitionTo(Level level, Vector2 position)','return !transitionTarget.Dummy;')
    items('Input','public static Vector2 GetAimVector','Assists.ThreeSixtyDashing','float num = value.Angle();')
    items('Level','else if (!Transitioning)','base.Update();','foreach (Entity item4 in base[Tags.TransitionUpdate])','transition.Update();')
    items('Player','normalHurtbox = new Hitbox(8f, 9f, -4f, -11f)','duckHurtbox = new Hitbox(8f, 4f, -4f, -6f)')
    for obj in ('ZipMover','Platform','Solid'):
        file=K/(obj+'.cs')
        need('TransitionUpdate'not in file.read_text(encoding='utf-8-sig'),'camera '+obj)
        out.append([obj,sh(file),[]])
    return out
def timing():
    f=b.arc12.F32;dt=f(b.arc12.dt)
    need([b.arc12.span(t)for t in (.1,.16,.2,.25,.5)]==[6,10,12,15,30],'timers')
    at=0;out=0
    while at<1:at=min(1,f(at+f(2*dt)));out+=1
    need(out==30 and 1+8+out+30>65,'reverse')
    # First k after the player is already here. First upper branch can
    # have at most 76 active reads; a 12 rebuild has fewer still.
    late=[2920000]
    for i in range(11):late.append(step(late[-1],5000,True))
    need(late[-1]<3019000 and 2906+5+5<=2920,'late carrier')
    need(18+16+4==38 and 178-4*14<=123 and 185-14<=178 and
         10*4001<53000 and 13*4001<53000 and 14*4001>=53000,'closure')
    for u,cost in [(185,3170),(123,2101),(240,4001)]:
        q=u*b.arc12.dt+Q(1,2**18)
        need(1000*min(math.ceil(q),2*q-math.floor(q))<=cost,'height')
    need(14*70<=1000 and 178*b.arc12.dt+Q(1,2**18)<3 and
         105*b.arc12.dt+Q(1,2**18)<2 and
         160*b.arc12.dt+Q(1,2**18)<3,'small steps')
    need(C==b.arc12.clock11.calendar()['56'] and
         all(lift(j)==max(C['speed'][:max(0,j-8)+1])and mph(j)==max(C['high'][:max(0,j-8)+1])for j in range(1,19)),'prefix')
    need([lift(18),mph(18)]==[86,8] and 3865+8<3890,'sensor')
    return dict(out=out,last=late,car=[[j,lift(j),mph(j)]for j in range(1,19)])
def geometry():
    _,rooms,attrs,F=atlas()
    v=rooms['12a'];pieces=b.arc12.cliff.geom()
    need(v['x']==3824 and v['width']==320 and v['y']==-3024 and v['height']==344,'12a dimensions')
    need(pieces==cert('lock12')['lateRoom'],'movers')
    spikes=[[s['x'],s['y'],s['width']] for s in v['entities']if s['type']=='spikesUp']
    need(sorted(spikes)==[[3840,-2816,16],[4104,-2840,24]],'mounted')
    need(b.arc12.cliff.notch.inspect()['flat']['placements']==[],'horizontal remote')
    # 6 and 11: exact aligned tops of tiles. The wider scan includes
    # contacts that can be queried by a horizontal wall correction.
    support=[]
    for h in (6,11):
        for top in range(2720,3010,8):
            cols=[x for x in range(3824,4141) if not box(x-4,-top-h,8,h)&F and
                  box(x-4,-top-h+1,8,h)&F]
            if cols:support.append([h,top,min(cols),max(cols)])
    need(all(t<=2736 or t>=2984 for h,t,_,_ in support),'fixed supports')
    need(not box(3861,-2857,242,113)&F and not box(3886,-2857,217,191)&F,'free')
    need(not box(3860,-2758,24,22)&F,'spring clearance')
    # Actor centres in this range cover both true and crouched bodies
    # at a potential side transition; all queried points use the same room.
    probes=[]
    need([k for k,a in rooms.items()if a['x']<=3862 and a['x']+a['width']>3829 and
          a['y']<-2717 and a['y']+a['height']>-2798]==['12a'],'portal range')
    for x in (3821,3853,3854):
        for foot in (2715,2792):
            for h in (6,11):
                u=x+8;y=-foot-h/2
                ids=[k for k,a in rooms.items()if a['x']<=u<a['x']+a['width'] and a['y']<=y<a['y']+a['height']]
                need(ids==['12a'],'portal')
                probes.append([x,foot,h])
    for x in range(3813,3836):
        for h in (6,11):
            for p in range(2715,2796):
                need(bool(box(x-4,-p-h,8,h)&F)==(p<2720 or p>2792-h),'straight')
    # All frames immediately after any first high-stone change before
    # cutoff. Can be pushed down into a solid only from a valid pose.
    stats=[]
    for x0,s,w,count in [(3496,2760,16,50),(3520,2848,24,3),(3592,2816,24,3)]:
        good=bad=0
        for x in range(x0-3,x0+w+4):
            for h in (6,11):
                for j in range(count):
                    if box(x-4,-s+j,8,h)&F:bad+=1;continue
                    need(not box(x-4,-s+j+1,8,h)&F,'squish')
                    need(not any(a['type']=='jumpThru'and -s+j+h+1==a['y']and
                       a['x']<x+4 and x-4<a['x']+a['width']for a in rooms['12']['entities']),'under plate')
                    good+=1
        stats.append([s,good,bad])
    tips=[b.arc12.cliff.notch.corners(F,3592,-2848+j,24,32)for j in range(4)]
    need(all(not v[2]for v in tips),'spike pointer')
    return dict(support=support,spikes=spikes,probes=probes,lower=stats,tips=tips)
if __name__=='__main__':
    print(len(parent()),len(anchors()),timing()['last'][-1],geometry()['lower'])
~~~~~~
