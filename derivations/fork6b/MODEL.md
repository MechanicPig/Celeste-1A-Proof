# fork6b · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Fork.lean](Fork.lean)

- [anchors6.py](#src-anchors6-py)
- [attain.py](#src-attain-py)
- [corner6.py](#src-corner6-py)
- [crest.py](#src-crest-py)
- [dive.py](#src-dive-py)
- [grip6.py](#src-grip6-py)
- [reach6.py](#src-reach6-py)
- [reverse6b.py](#src-reverse6b-py)
- [shift.py](#src-shift-py)
- [verify_fork.py](#src-verify-fork-py)
- [wide.py](#src-wide-py)

<a id="src-anchors6-py"></a>
## anchors6.py

[回到本节](README.md)

~~~~~~python
"""Geometry, timing, ordered source checks, and two live-prefix controls."""
from corner6 import *
from struct import pack,unpack
def mesh():
    m,r,a,F=atlas()
    g=r['6b']
    need([g[k]for k in ['x','y','width','height','spawns','triggers']]==
        [2008,-1384,320,288,[[2016,-1128],[2320,-1304],[2016,-1312]],[]],'room')
    need(a['6b']['windPattern']=='None' and not a['6b']['space'] and not a['6b']['underwater'],'air')
    t={(x,v)for x in range(1976,2200,8)for v in range(1040,1280,8)if (x//8,-v//8)in F}
    bands=[(1128,1128,1976,2032),(1120,1120,1976,2032),
           (1160,1160,2176,2192),(1184,1192,2112,2120),
           (1264,1264,2128,2152),(1272,1272,2008,2016),(1272,1272,2112,2152)]
    need({(x,v)for x,v in t if v>=1120}=={(x,v)for a0,b,x0,x1 in bands for x in range(x0,x1,8)
         for v in range(a0,b+1,8)},'solid rows')
    need(not any(x>=2032 and v<1120 for x,v in t),'pit')
    E=g['entities']
    need(Counter(e['type']for e in E)==dict(zipMover=2,spikesUp=2,spikesRight=2,spikesLeft=2,spikesDown=1,
        jumpThru=4,fakeWall=1),'entities')
    zips=sorted([e['x'],-e['y'],e['width'],e['height'],*e['nodes'][0]]for e in E if e['type']=='zipMover')
    need(zips==[[2096,1152,32,16,2160,-1152],[2216,1160,40,16,2216,-1208]],'movers')
    need(sorted([e['x'],-e['y'],e['width']]for e in E if e['type']=='jumpThru')==
          [[2024,1288,16],[2032,1128,32],[2152,1288,16],[2160,1328,16]],'boards')
    need(sorted([e['x'],-e['y'],e['width']]for e in E if e['type']=='spikesUp')==
          [[2112,1192,8],[2176,1160,16]],'spike footprint')
    for x in range(2109,2124):
        need(x-4<2120 and 2112<x+4,'overlap for no refill')
    # Project solid right edges. From the first lateral arm to the target,
    # the downward correction or upward correction must clear some right
    # edge. Each such displacement lies in the deleted six-column band.
    edgeSet=sorted({x+12 for x,v in t if (x+8,v)not in t and 2087<=x+12<=2189}
        |{2096+32+4})
    need(edgeSet==[2124,2132,2156]and all(b-a>=6 for a,b in zip(edgeSet,edgeSet[1:])),'right relief')
    return dict(bands=bands,blockedCols=edgeSet,entities=E,globalTileSha=digest(sorted(F)))

def source_checks():
    def tokens(file,words):
        path=KB/(file+'.cs')
        text=path.read_text(encoding='utf8')
        start=0;found=[]
        for key in words.split('|'):
            pos=text.find(key,start)
            need(pos>=0,(file,key,found))
            found.append(text.count('\n',0,pos)+1);start=pos+len(key)
        return [file,sh(path),found]
    return [tokens('Player',s)for s in [
     'dashCooldownTimer -= Engine.DeltaTime|!CollideCheck<Spikes>(Position)|RefillDash();|varJumpTimer -=|wallSpeedRetentionTimer > 0f|base.Update();|MoveV(-40f|MoveVExact(3);|MoveH(Speed.X|MoveV(Speed.Y|level.EnforceBounds(this)',
     'public bool TransitionTo(|ZeroRemainderX();|Speed.X = (int)Math.Round(Speed.X);|public void BeforeSideTransition()',
     'public void Jump(bool|jumpGraceTimer = 0f;|Speed.X += 40f|Speed.Y = -105f;|private void SuperJump()|Speed.X = 260f|Speed.X *= 1.25f;|private bool WallJumpCheck|int num = 3;|num = 5;|private void WallJump(|LiftSpeed = solid.LiftSpeed;|Speed.X = 130f|private void SuperWallJump(|Speed.X = 170f * (float)dir;|Speed.Y = -160f;',
     'private void OnCollideH(|Speed.Y == 0f|i <= 4|MoveHExact(Math.Sign(Speed.X))|wallSpeedRetained = Speed.X;|private void OnCollideV(|i <= 4|MoveHExact(i);|Speed.X *= 1.2f;|int num3 = 4;|Math.Abs(Speed.X) < 0.01f|num3 = 5;|Position += new Vector2(k, -1f);|protected override void OnSquish|TrySquishWiggle(data, 3, 5)',
     'private int NormalUpdate|500f * Engine.DeltaTime|0.65f|1000f * num2|Math.Abs(Speed.Y) < 40f|Speed.Y = Math.Min(Speed.Y, varJumpSpeed)|jumpGraceTimer > 0f|WallJumpCheck(1)|private void ClimbBegin|Speed.X = 0f;|i < 2|private void ClimbHop()|Speed.Y = Math.Min(Speed.Y, -120f);',
     'private void DashBegin()|dashCooldownTimer = 0.2f;|dashAttackTimer = 0.3f;|beforeDashSpeed = Speed;|DashDir = Vector2.Zero;|private IEnumerator DashCoroutine()|Vector2 speed = value * 240f;|speed.X = beforeDashSpeed.X;|Speed.X *= 1.2f;|yield return 0.15f;|if (DashDir.Y <= 0f)|Speed = DashDir * 160f;|Speed.Y *= 0.75f;']]+[
     tokens('Actor','movementCounter.X +=|MidpointRounding.ToEven|movementCounter.X -=|public bool MoveHExact|movementCounter.X = 0f;|X += num;|public bool MoveVExact|movementCounter.Y = 0f;'),
     tokens('ZipMover','if (!HasPlayerRider())|yield return 0.1f;|yield return null;|at = Calc.Approach|Ease.SineIn(at)'),
     tokens('Platform','public void MoveH(float moveH)|movementCounter.X += moveH;|if (num != 0)|MoveHExact(num);'),
     tokens('Solid','public bool HasPlayerRider()|entity.LiftSpeed = LiftSpeed;'),
     tokens('Spikes','case Directions.Up:|Collider = new Hitbox(size, 3f, 0f, -3f);'),
     tokens('Input','public static Vector2 GetAimVector|Assists.ThreeSixtyDashing|Math.Sign(value.Y)).SafeNormalize()')]
def numerical():
    import schedule
    q=schedule.clock()
    def single(x):return unpack('f',pack('f',x))[0]
    dt=single(.0166667)
    a=single(single(1000*single(.65))*dt)
    need(10.833<a<10.834 and 8*a<90 and a*dt<.181 and dt==q['dt'],'acceleration')
    def wait(v):
        t=0;v=single(v)
        while v>0:t+=1;v=single(v-dt)
        return t
    need([wait(x)for x in (.1,.15,.2,.3)]==[6,9,12,18],'calendar')
    car=64*(1-math.cos(math.pi*dt))
    need(car<.09 and car/dt<6 and 3*160/single(60)<9,'zip')
    need(1128+3<1132.5 and 2012+10*(404*dt+.001)<2103,'free probe band')
    need(1152.5+2.835+9*4.001<1192.5 and 1152.5+9*4.001<1192.5,'early barrier')
    need(1160.5+23*4.001<1253.5,'last mover')
    need(2012+(484+49*4)*1.21*4*dt+6<2087,'cannot kick off a car in six')
    need(1088*dt<19 and 1088*(dt-1/60)+2**-15<1/60,'speed units')
    return dict(calibration=q,steer=a,firstCar=car)
def constants():
    base=hold.roots()
    a=read(P/'repartition/report.json')
    need(sh(P/'repartition/report.json')=='33cb11bc9ef66b5e535a3b6a78736b2d58ba69caf6e812a9ecd2d43853e9dc29'
      and sh(P/'repartition/low.gz')==a['sources']['low.gz'],'A dates')
    r=read(P/'relay6/certificate.json')
    need(sh(P/'relay6/certificate.json')=='54c64876ea8db2cc735071bc91c674f274e665dc998630749d9cdda3403ac4c3'
        and sh(P/'relay6/rest.gz')=='bf1fbaf8dde97745fdafbcbca955ae03f6074774db43125cc69072e625371c23'
        and sh(P/'relay6/duals.gz')=='15da42090eeef86485ac994d1ca4924c37598c79bd8c7bb2b61af1361fe33d00','W')
    need(all(sh(P/'repartition'/k)==a['sources'][k] for k in ['windows.py','observe_cuts.py','hold.py']),'receipt code')
    W.west()
    return dict(archive=base,sources=source_checks(),numerics=numerical(),geometry=mesh(),
       prior={p:sh(P/'relay6'/p)for p in ['vault.py','duals.py','schedule.py','allgates.py','western.py','spans.py']})
if __name__=='__main__':
    d=constants()
    print(d['numerics'])
~~~~~~

<a id="src-attain-py"></a>
## attain.py

[回到本节](README.md)

~~~~~~python
"""Synthesize a suffix from a vertical calendar and a target pixel for
the first upward corner. Check upper witnesses from physical inputs."""
from dive import *
def ideal(row):
    i,c,g,u,v,m,q=row
    if m=='Normal':a=exactCoast(max(v,0));old=0
    else:
        age=round(18-60*q['dashAttackTimer']);old=11-age;a=above(age)
    vals=[(1+b+j,b,j)for b in range(old,max(len(a),old)+1)for j in range(1,21)
          if g*S+pref(a,b)+pref(U2,j)>=1254*S-S//2]
    return min(vals,default=None)

def promises():
    L=[]
    for r in gate_data():
        i,c,g,u,v,m,q=r
        if g<1172:continue
        z=ideal(r)
        if z is None:continue
        n,b,j=z
        need(n<=30 and c+n>=170,'candidate duration')
        cut=[i,170-n,g,u,v,m,q]
        bound=early(*cut)
        tx=close(cut)
        need(tx[1]!=None and tx[1]<STOP,'east not excluded')
        L.append([i,c,n,b,j,bound[0],tx[1]])
    return L

def proposal(rec,variant=0,key='U,X,Y'):
    i,c,n,b,j,*_=rec
    # Neutral acceleration followed by final right taps. No old attack
    # is needed for an altitude-only answer.
    if variant==0:
        coast=['']*b;finish=['']*(j-17)+['R']*6
    elif variant==1:
        coast=['L']*b;finish=['']*(j-11)
    else:
        coast=['L']*b;finish=['L']*(variant-1)+['R']*(j-11-variant+1)
    tail=coast+[key]*5+['U']*10+finish
    need(len(tail)==n+3,'horizon')
    return edge(i)+g.sim.compress(tail)

def result(i,s):
    marks=W.marks(s);a=s['frames'];t=s['times']
    need(len(marks)==8 and marks[7][0]==W.west()[i][0] and marks[7][2:]==W.west()[i][2],'anchor')
    paid,f=marks[7][:2]
    A=next(z//C for j,(z,r) in enumerate(zip(t,a)) if j>=marks[6][1]-1 and -r[2]<=1080)
    track=[[z//C-paid,*r[1:7]]for z,r in zip(t[f:],a[f:])]
    hit=next((v for v in track if v[1]>=2184 or -v[2]>=1254),None)
    return [paid-A,t[-1]//C-paid,hit,track[-2:]]
def probe(offers):
    return many(offers,result)
def plan(rec):
    i,c,n,b,j,*_=rec
    if b>=7:return proposal(rec,b-3)+['1,J']
    if b>=3:
        return proposal(rec,4 if b==6 and source()[i]['Speed'][0]>=113 else 1)
    return proposal(rec)
def build(write):
    L=promises()
    # Freeze the unsuccessful controls too.
    controls=[(v[0],proposal(v))for v in L]
    controls.extend((v[0],proposal(v,key='U,X'))for v in L if v[1]+v[2]==170)
    controls.extend((v[0],proposal(v,4)+['1,J'])for v in L if v[3]==8)
    tests=probe([(v[0],plan(v))for v in L]+controls)
    wrong=[(v,r)for v,r in zip(L,tests)if not r[2] or r[2][0]!=v[2]+int(v[3]>=7)]
    if wrong:print('unresolved',len(wrong),wrong[:1])
    print('witnesses',keep('dates',tests,write))
if __name__=='__main__':build('--write'in sys.argv)
~~~~~~

<a id="src-corner6-py"></a>
## corner6.py

[回到本节](README.md)

~~~~~~python
"""The remaining discrepancy: first contact at g=1254 integer is not
necessarily the observed z>=1254. Check the terminal sign in addition to X."""
from attain import *
def steer(n):
    # velocity in units of 650/60, summed after movement. Error is bounded
    # separately: in 8 updates input*dt deviations cannot change a unit.
    cells={(0,0)};count=0
    for j in range(n):
        nxt=set()
        for v,x in cells:
            for z in (-1,0,1):
                u=v+(1 if z>0 or z==0 and v<0 else -1 if z<0 or z==0 and v>0 else 0)
                nxt.add((u,x+u));count+=1
        cells=nxt
    a=min(x for u,x in cells if u>=0)
    b=min(x for u,x in cells)
    return [a,b,len(cells),count]
def corners(rows,L):
    R={r[0]:r for r in rows};bands={};marks=[];rejected=[]
    for index,c,n,b,j,*_ in L:
        if b<7:continue
        i,d,g,u,v,m,q=R[index]
        age=round(18-60*q['dashAttackTimer'])
        need(m=='Dash' and c==d and v==170,'not coasting')
        k=10-age
        extra=[i,169-n,g,u,v,m,q]
        z,priceX=close(extra)
        need(priceX is not None and priceX<STOP,'east calendar')
        paths=[]
        for r in range(n):
            h=g*S+pref(above(age),r)+pref(U2,n-1-r)
            if h<1254*S-S//2:continue
            need(r>k and h<1254*S-1000 and n-1-r>11,'free over threshold')
            # Minimum x at F0: k old 170-diagonal movements, then old
            # natural end with vx=113.137..., then maximal braking in air.
            a=r-k
            need(113130-(a-1)*10840>0,'sign')
            x=2012*S+k*u*1000+sum(113130-z*10840 for z in range(a))-3*r
            left=n-1-r-11
            step=steer(left);signed,allneg=step[:2]
            low=x+signed*10834-60
            anysign=x+allneg*10834-60
            need(low>2019*S+S//2 and anysign>2012*S+S//2,'earlier correction')
            paths.append([r,n-1-r,h,x,left,low,anysign])
            if anysign<=2019*S+S//2:rejected.append(i)
        need(paths,'no path?')
        marks.append([i,n,priceX,paths])
        bands.setdefault((g,age),[]).append(i)
    need([len(marks),len(rejected),len(set(rejected))]==[27,27,27] and [(k,len(v))for k,v in sorted(bands.items())]==
        [((1196,9),9),((1199,10),18)],'contact groups')
    return dict(steering=[steer(l)for l in (7,8)],branches=marks,ifIgnoreSign=rejected)
def audit_data(L):
    tracks=readf('dates')
    need(len(tracks)==2901 and len(L)==1284,'proposal count')
    opt=tracks[:1284];sol=[];by=Counter();joint=Counter()
    for (i,c,n,b,j,h,x),(cost,t,hit,tail) in zip(L,opt,strict=True):
        expect=n+int(b>=7)
        need(cost==c and t==expect and hit==tail[-1] and hit[0]==t and hit[1]<2184 and -hit[2]>=1254
            and -tail[0][2]<1254 and x<STOP and h<75210000,'not tight')
        if b>=7:need(1253.5<=-tail[0][2]<1254 and hit[3:5]==[130,-105],'wall tap')
        sol.append([i,c,t,b,j,hit[1:5],tail[0][1:4]])
        by[t]+=1;joint[c+t]+=1
    misses=[[r[2]is None for r in tracks[a:b]].count(True)for a,b in ((1284,2568),(2568,2892),(2892,2901))]
    need(min(joint)==170 and joint[170]==324 and misses==[65,111,9],'negative controls')
    return dict(costs=sorted(by.items()),fromA=sorted(joint.items()),misses=misses,
                rows=sol,sha=digest(sol))
if __name__=='__main__':
    R=list(gate_data());L=promises();q=corners(R,L)
    print(q['steering'],q['branches'][0],audit_data(L)['costs'])
~~~~~~

<a id="src-crest-py"></a>
## crest.py

[回到本节](README.md)

~~~~~~python
"""Upper fork: first integer foot 1254 (a relaxation of the observed z>=1254).
A general movement envelope, instantiated only at checked 6b handovers."""
from reach6 import *
from collections import Counter
from struct import pack,unpack

def gate_data():
    R,T=hold.unpacked('low');old=W.west();Z=source()
    extra=readf('extra')
    need(len(R)==len(Z)==len(old)==len(extra)==18909,'universe')
    for j,(i,ref,e)in enumerate(R):
        a,b,(start,profile)=T[ref[0]]
        h=next(v for y,v in profile[3]if y>=-1080)
        t,f,(x,y,u,vy,m,d,on),_=old[i]
        q=Z[i];jump,lift,last,lt,force=extra[i]
        need(i==j and a<h<b==t-40 and T[ref[1]][0]==t and start[3]<-1080,'6a price')
        need(q['Position']==[x,y]and x==2012 and 1128<=-y<=1205 and q['Speed']==[u,vy]and
            q['movementCounter']==[0,0]and q['jumpGraceTimer']==0 and d==q['Dashes']==1 and q['hopWaitX']==0 and
            q['Engine.FreezeTimer']==0 and q['wallSpeedRetentionTimer']<=0 and q['wallBoostTimer']<=0 and
            q['varJumpTimer']<=.2 and jump in(-105,-52.5)and lift==last==[0,0]and lt<=0 and force==0,'resources')
        dd=q['DashDir']
        need((vy<=170 or (i,t-h,y,u,vy)==(14043,149,-1128,145,175)),'known descent')
        need(0<=u<=484 and -170<=vy and (dd[1]>-.75 or abs(dd[0])>.2) and
             m in ('Dash','Normal')and 0<=169-(t-h)<=30,'intake bounds')
        if y<=-1153:
            need(u<=404 and dd[1]<=0,'old marker')
            if m=='Normal':
                need(q['varJumpTimer']<=0 and u<=256 and vy>=-85,'coast')
            else:
                age=round(18-60*q['dashAttackTimer'])
                need(1<=age<=10 and abs((.3-.0166667*age)-q['dashAttackTimer'])<.000001 and
                    q['varJumpTimer']<=(11-age)/60 and vy in (-170,0)and dd[0]>.7 and
                    ((dd[1]<-.7)==(vy==-170)),'carry')
        yield [i,t-h,-y,u,-vy,m,q]

def early(i,c,g,u,v,m,q,require=True):
    # Unobstructed until a first wall interaction or loss of the high band.
    # No old vertical boosts still active after a carry naturally ends.
    n=169-c
    if m=='Normal':
        a=exactCoast(max(v,0));old=0;h=max(u,240)
    else:
        age=round(18-60*q['dashAttackTimer'])
        old=10-age;h=240
        a=above(age)if v==170 else []
    pre=g*S+pref(a,n)
    need(pre<=72336600,'high peak') # 1205.61 in 1/60000 units
    other=pre+pref([169706]*10+[84853,69853,54853,39853,32353,24853,17353,9853,2353],19)
    need(other<1246*S-S//2,'diagonal')
    # Even give an immediate new F0 instead of waiting through old end.
    offers=[[g*S+pref(a,k)+pref(U2,n-k-1),k] for k in range(n)]
    best,b=max(offers+[[pre,-1]])
    # If a fresh U can already have affected z=1245.5, there were
    # >=10 directional movements with zero X AND the preparatory F0.
    need(pre+pref(U2,9)<1246*S-S//2,'same date')
    free=max(0,n-11)
    u0=max(u,240)
    dx=(1000*min(free,old)*u0+1000*max(free-old,0)*h+3*free)
    need(2012*S+dx<2118*S,'too close to eastern overhang')
    if require:need(best<1254*S-S//2,('early height not rejected',i,c,g,m,best,b))
    return [best,i,n,b,pre,dx,other]

def local():
    # Arithmetic in 1/1000 pixel, deliberately outward.
    cap=1192500
    # Last g<=1192 read k>=10. No new pure-up in the suffix,
    # or already-issued pure-up. Grant a one-time horizontal dash nudge
    # or a Climb realignment on the exit step, and no roof contacts yet.
    none=[cap+4001+(n-1)*2835 for n in range(1,21)]

    fall=[cap+(4001*min(n,10)+sum([2001,1751,1501,1251,1001,751,501,376,251,126][:max(0,n-10)]))for n in range(1,21)]
    # Distinguish a pre-existing U (no new slope after its natural end)
    # from one that will start after k. No future WB until 1245.5.
    fresh=[]
    for n in range(1,21):
        # No preparation read counted as rising. Pre-F0 is <=120.
        row=[]
        for f in range(1,n+1):
            u=min(n-f,10)
            row.append([cap+u*4001+(n-u-1)*2001,u,f])
        fresh.append(max(row))
    need(none[-1]<1253500 and none[16]<1245500 and fall[-1]<1245500,
         'ordinary or active U')
    need(fresh[16][0]<1245500 and cap+9*4001+8*2001<1245500,'first contact')
    # Any branch which reaches the 1246 tooth can only do so late.
    # At 18, the live U has already exhausted its 10 movements.
    close=[[n,fresh[n-1][0]+500+(20-n)*(2667 if n==18 else 4001)]for n in (18,19,20)]
    # Non-U can also gain a half pixel, then at most 2 more non-U steps;
    # never any fresh pure up in this case.
    need(max(v for n,v in close)<1253500 and none[-1]+500<1253500,'roof gain')
    return dict(noU=none,alreadyU=fall,newU=fresh,afterRoof=close)

def summarize(draw=False):
    groups=Counter();H=[]
    for r in gate_data():
        i,c,g,u,v,m,q=r
        if g<=1152:groups['low']+=1;continue
        z=early(*r);H.append(z)
        groups[m]+=1
    dat=[]
    for n in sorted(set(x[2]for x in H)):
        rows=[x for x in H if x[2]==n]
        dat.append([n,len(rows),max(rows)])
    if draw:print(groups,sorted(H,reverse=True)[:4],max(x[4]for x in H),max(x[5]for x in H),local()['afterRoof'])
    return dict(classes=dict(groups),calendar=dat,maxHeight=max(H),highCases=len(H),
        maxPre=max(x[4]for x in H),maxEast=max(x[5]for x in H),maxOblique=max(x[6]for x in H),
        rows=digest(H),late=local())
if __name__=='__main__':summarize(True)
~~~~~~

<a id="src-dive-py"></a>
## dive.py

[回到本节](README.md)

~~~~~~python
"""Project all live clean intakes against one shared continuation contract.
Activity before either low board or lateral band is deliberately cheaper
than the real game. An exposed day here is a proof obligation, not a play."""
from wide import *
STOP=10290             # 2183.5-2012, times 60
def suffix(x,v,r):
    if x<CUT:return 0
    if r>8:return 100000
    return min(CUT+v+1,x)+free(v,r)+1080+(r+1)*30

def tails(x,s,r,spacing=3):
    if r>18:return 100000
    curves=movement(s,spacing)
    return max(suffix(x+u+300,v,r-j)for j,a in enumerate([[(0,s)]]+curves[:r])for u,v in a)
def drift(v,a):return sum(min(240,-v+16*k)for k in range(1,a+1))

def lines(row):
    i,c,g,u,v,m,q=row
    if g<=1132 or q['DashDir'][1]>0:return
    if m=='Normal':
        rem=0;old=0;dx=dy=0;s=max(114,u)
    else:
        rem=round(q['dashAttackTimer']*60)-8
        need(0<=rem<=9 and v in(0,170)and abs(.0166667*(rem+8)-q['dashAttackTimer'])<.000001,'intake age')
        old=rem+1
        # Complete pre-direction in flight, compulsory natural end.
        # At most 9 old moves, then horizontal old end speed=160 (113 on RU).
        a=114 if v else 160
        dx=u*rem+a;dy=-(v*rem+(84 if v else 0));s=a;v=84 if v else 0
    n=169-c
    need(old<n and u*rem+rem<CUT and not (v==170),'skip to old end')
    height=60*(g-1132)-30
    for a in range(n-old+1):
        t=old+a;x=dx+s*a
        y=dy+drift(v,a)
        if y+t>=height:
            # Hand a fully usable open-entry certificate to the suffix
            # from now on, whether or not the real Y has descended yet.
            yield ('low',n-t,x+t,max(240,s))
            break
        yield ('air',n-t,x+t,s)
        for intent in ('D','RD','R'):
            w=0 if intent=='D'else max(170,s) if intent=='RD'else max(240,s)
            p=inc(w) if intent=='RD'else w
            # No stock left in the airborne part. RU is covered by R.
            for k in range(1,n-t):
                count=t+k+1
                y2=y+(240*k if intent=='D'else 170*min(k,10)+240*max(k-10,0)
                      if intent=='RD' else drift(0,max(0,k-10)))
                # On natural release of a straight D, vx is initially
                # zero; a player still in the air can steer thereafter.
                col=x+w*k+count+(90*max(0,k-11) if intent=='D' else 0)
                if y2+count>=height:
                    yield ('low',n-count,col,max(240,p))
                    break
                yield ('air',n-count,col,p)

def grouped(row):
    table={}
    for k,r,x,m in lines(row):
        if (k,r,m)not in table or x>table[k,r,m]:table[k,r,m]=x
    return table

def close(row,spacing=3):
    i,c,g,u,v,m,q=row;n=169-c
    base=price(seed0(row),n,spacing)
    if base<STOP:return ('short',base)
    table=grouped(row)
    if not table:return ('open',None)
    x=0
    for (k,r,s),v in table.items():
        t=suffix(v,s,r) if k=='air' else tails(v,s,r,spacing)
        if t>=STOP:return ('candidate',None)
        x=max(x,t)
    return ('air+board',x)

def stats(spacing=3):
    Z=Counter();mx={};data=[];hot=[]
    for row in gate_data():
        i,c,g,u,v,m,q=row
        kind,x=close(row,spacing)
        key=kind+'-'+('high'if g>=1172 else 'low')
        Z[key]+=1
        if x is not None:mx[key]=max(mx.get(key,(-1,)),(x,i))
        if x is None and g>=1172:hot.append([i,g,u,v,169-c])
        data.append([kind,x])
    return dict(count=dict(Z),extrema=mx,sample=hot[:4],sha=digest(data),n=len(hot))
if __name__=='__main__':print(stats())
~~~~~~

<a id="src-grip6-py"></a>
## grip6.py

[回到本节](README.md)

~~~~~~python
"""NormalUpdate can raise a descending body by 1 or 2 at a wall.
Counterexamples to the withdrawn free-only earliest dates, and a bound on
the first use of that action for every entrance/claimed horizon."""
from anchors6 import *
OLD='e64426f130a4570ed20bd354c584215c541389ef047fe0ae6e9fd72f25049fc8'
# b air moves before F0; right steering count; walljump after Climb.
CASES={1196:(4,3,1),1199:(3,4,0),1200:(3,4,0),1201:(2,5,0),1202:(2,5,0)}
def grip(i,key):
    b,k,j=key
    return edge(i)+g.sim.compress(['R']*b+['U,X,Y']*5+['U']*10+['R']*k+['L']*(10-k)+['L,G']+['R,J']*j)
def challenge(R,L):
    ans=[]
    for i,c,n,b,*_ in L:
        if n+int(b>=7)<26:continue
        y=R[i][2]
        ans.append((i,CASES[y]))
    need(len(ans)==59,'all late flights')
    return ans+[(13393,(5,2,0)),(13380,(2,5,0)),(14139,(2,5,0)),(12522,(3,4,0))]
def replay(R,L,write):
    o=challenge(R,L)
    data=probe([(i,grip(i,k))for i,k in o])
    print('grip challenges',keep('grips',data,write),flush=True)
def single(x):return unpack('f',pack('f',x))[0]
def flight():
    p=(KB/'Player.cs').read_text(encoding='utf8')
    def check(a,b,items):
        t=p[p.index(a):p.index(b,p.index(a)+len(a))]
        idx=0
        for k in items:
            idx=t.index(k,idx)+len(k)
        return p.count('\n',0,p.index(a))+1
    lines=[
        check('private int NormalUpdate()', 'private void ClimbBegin()',[
          'Input.GrabCheck && !IsTired && !Ducking','Speed.Y >= 0f && Math.Sign(Speed.X) != 0 - Facing',
          'ClimbCheck((int)Facing)','i <= 2','ClimbCheck((int)Facing, -i)','MoveVExact(-i)','return 1;',
          'Math.Abs(Speed.Y) < 40f && (Input.Jump.Check || AutoJump)']),
        check('private IEnumerator DashCoroutine()', 'private bool SwimCheck()',[
          'yield return 0.15f;','AutoJump = true;','AutoJumpTimer = 0f;','Speed = DashDir * 160f;',
          'Speed.Y *= 0.75f;','StateMachine.State = 0;']),
        check('if (onGround && StateMachine.State != 1)','if (forceMoveXTimer > 0f)',[
          'AutoJump = false;', 'if (AutoJumpTimer > 0f)','AutoJumpTimer -= Engine.DeltaTime;','AutoJump = false;'])]
    dt=single(.0166667)
    v=120.;zz=[240.]*10+[v]
    while v>0:
        v=single(v-single((450 if abs(v)<40 else 900)*dt))
        zz.append(v)
    need(len(zz)==21 and -.001<zz[-1]<=0 and zz[-2]>7.49,'first non-rising after U')
    # Lower bound needed when the first legal snap would be one, not two.
    low=1202+(39.999+24.999)/60+sum(zz)/60-23*2/60000
    need(low>1252.58 and abs(sum(zz)/60-49.5)<.001,'minimum third case')
    return dict(ys=zz,where=lines,low=low)
def exclude(R,dates):
    # Earliest Normal grab on the underside of the western wall. This is
    # in addition to the free-air envelope. Earlier eastern high contact
    # cannot occur per crest.early. Charge zero after the first grant.
    tags=Counter();exceptions=[]
    for i,c,y,u,v,m,q in R:
        if y<=1152:continue
        d=dates.get(i,170-c)-1
        need(169-c<=d<=30,'horizon')
        if m=='Normal':
            A=exactCoast(max(v,0));old=0
        else:
            age=round(18-60*q['dashAttackTimer']);old=11-age
            A=above(age)if v==170 else []
        # b + 1 F0 + j ; j>=22 to start the Normal read with vy>=0.
        for b in range(old,d-22):
            j=d-1-b
            z=y*S+pref(A,b)+pref(U2,20)
            if z+2*S<1254*S-S//2:
                tags['tooLow']+=1;continue
            # Even if she can first become g=1254, forbid z>=1254. No
            # follow-up can be allowed for these last-movement branches.
            if j==22 and z+2*S<1254*S-60:
                mode='lastBelow'
            elif (y,v,b,j,m)==(1202,55,2,22,'Normal'):
                # g is already 1253 (see flight), so first test i=1.
                need(z+S<1254*S-60,'first fit')
                mode='nearer'
            else:
                # x>=2019.5 and ending vx<=0 required. Can reverse no
                # faster than a per day, hence sum min(t,k-t), k<=12.
                need(y==1202 and v==55 and m=='Normal' and b<=1 and j<=24 and u<=104,'extra contact')
                k=j-12
                run=sum(min(t,k-t)for t in range(1,k+1))
                p=max(2012.5,2012+104*b/60+.001)
                need(p+.181*run+.001<2019.5,'too far')
                mode='side'
            tags[mode]+=1
            exceptions.append([i,d,b,j,z,mode])
    return dict(counts=dict(tags),tests=exceptions)

def audit(R,L):
    oldfile=HERE/'withdrawn'/'certificate.json'
    need(sh(oldfile)==OLD,'archive')
    orig=audit_data(L)
    need(compact(read(oldfile)['local'])==compact(orig),'recreate first failure')
    rows={a[0]:a for a in orig['rows']}
    offer=challenge(R,L);stable=readf('grips');wins=[];control=[]
    need(len(offer)==len(stable)==63,'challenges')
    for slot,((i,(b,k,w)),(c,t,hit,tail))in enumerate(zip(offer,stable,strict=True)):
        v=tail[1-w]
        need(c==R[i][1] and t==b+23+w and v[5]=='Climb' and 1253.5<=-v[2]<1254.5,
             'grip approach')
        if slot>=59:
            control.append([i,b,k,w,v])
            need((i==13393)==(hit is not None),'negative canary')
            continue
        if hit is None:
            need(R[i][2] in (1199,1202),'late miss')
            continue
        need(t==hit[0] and hit==tail[-1] and hit[1]<2184 and -hit[2]>=1254 and
             t<rows[i][2] and c+t>=170,'counterexample')
        wins.append([i,c,rows[i][2],t,b,k,w])
        rows[i]=[i,c,t,b,22,hit[1:5],tail[0][1:4]]
    need(Counter((z[2],z[3])for z in wins)=={(27,25):12,(27,26):1,(29,28):9},'miss matrix')
    allrows=list(rows.values());due={i:r[2] for i,r in rows.items()}
    dates=sorted(Counter(c+n for i,c,n,*_ in allrows).items())
    need(len(rows)==1284 and dates[0]==(170,324),'final dates')
    safety=exclude(R,due)
    book=dict(costs=sorted(Counter(due.values()).items()),fromA=dates,
            misses=orig['misses'],rows=allrows,sha=digest(allrows))
    return due,book,dict(withdrawn=OLD,flight=flight(),audit=safety,changes=wins,controls=control)
if __name__=='__main__':
    R=list(gate_data());L=promises()
    if '--write'in sys.argv:replay(R,L,True)
    _,d,s=audit(R,L)
    print('corrected',d['costs'],d['fromA'],s['audit']['counts'])
~~~~~~

<a id="src-reach6-py"></a>
## reach6.py

[回到本节](README.md)

~~~~~~python
"""Use actual timestamps at A. No summing independently observed minima."""
from pathlib import Path
import sys,math
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'repartition'))
import hold
from hold import W
from observe_cuts import *
import allgates as ag
from duals import edge,U2,exactCoast
from vault import S,pref,above,J
EXTRA='varJumpSpeed currentLiftSpeed lastLiftSpeed liftSpeedTimer forceMoveXTimer'.split()
def readf(k):
    return json.load(gzip.open(HERE/(k+'.gz')))
def keep(k,r,write=False):
    path=HERE/(k+'.gz')
    data=(compact(r)+'\n').encode()
    if write:path.write_bytes(gzip.compress(data,mtime=0))
    need(data==gzip.open(path).read(),k)
    return sh(path)
@lru_cache(None)
def source():
    z=ag.catalog()
    need(len(z)==len(W.west())==18909 and [i for i,p in z]==list(range(len(z))),'origins')
    return dict(z)
def capture(write=False):
    W.west();bank=source()
    def part(h):
        out=[]
        with Batch()as b:
            for start in range(32*h,18909,128):
                jj=list(range(start,min(start+32,18909)))
                q=b.run([req(edge(j))|dict(player=True)for j in jj])
                for j,s in zip(jj,q,strict=True):
                    t,ff,w,_=W.west()[j]
                    p=s['player']
                    need((s['stop'],s['room'])==('done','6b') and s['events'][-1]==[fbase+s['count'],'entered','6b']
                          and s['time']==t*C and s['frames'][-1][1:]==w and ag.opened(s)==bank[j],('ingress',j))
                    out.append([j,[p[k]for k in EXTRA]])
        return out
    with ThreadPoolExecutor(4)as pool:rows=sorted(chain.from_iterable(pool.map(part,range(4))))
    need([i for i,s in rows]==list(range(18909)),'incomplete')
    x=[p for i,p in rows]
    print('gates',len(x),Counter(v[0]for v in x),Counter(compact(v[1:])for v in x).most_common(4))
    print(keep('extra',x,write))
if __name__=='__main__':capture('--write'in sys.argv)
~~~~~~

<a id="src-reverse6b-py"></a>
## reverse6b.py

[回到本节](README.md)

~~~~~~python
"""Independent inverse calculation. No Pareto deletion across different
speeds or clock ages. For each equal discrete state calculate the minimum
remaining X needed to keep an adverse suffix alive."""
from dive import *

@lru_cache(None)
def last(v,r,rearm=True):
    if r==0:return 0
    w=max(325,v+49)
    d=w+1+last(w,r-1,rearm)
    if rearm:d=max(d,1+last(max(205,(1201*v+999)//1000),r-1,False))
    return d
@lru_cache(None)
def same(s):
    v={(0,0,s):0};front=[]
    for age in range(19):
        if age:
            z={}
            for (j,f,u),x in v.items():
                def offer(J,F,w,a):
                    t=(J,F,w)
                    if z.get(t,-1)<a+x+1:z[t]=a+x+1
                a=0 if j==0 else j-1
                b=0 if f==0 else f-1
                offer(a,b,u,u)
                offer(2,b,325,325)
                if not j:offer(2,b,u+49,u+49)
                if not f:offer(a,11,max(205,(u*1201+999)//1000),0)
            v=z
        layer={}
        for (j,f,u),x in v.items():layer[u]=max(x,layer.get(u,-1))
        front.append(list(layer.items()))
    return front

def from_band(v,r):
    # Return the required X gain (1/60 pixel, relative to 2012).
    if r>8:return CUT
    a=max(CUT,STOP-last(v,r)-1080-30*(r+1))
    return a if a<=CUT+v+1 else 10**7

@lru_cache(None)
def threshold(s,n):
    if n>18:return -10**6
    return min(from_band(v,n-j)-dx-300
               for j,layer in enumerate(same(s)[:n+1])for v,dx in layer)

def refute(i,n,X,s):
    return X>=threshold(s,n)
def test(rows):
    possible=0;events=[];prices={};case=Counter();slack=[];primary=[]
    for row in rows:
        i,c,g,u,v,m,p=row
        n=169-c;seed=seed0(row)
        category,z=close(row)
        unknown=refute(i,n,0,seed)
        need(unknown==(category!='short'),'entry fee')
        if not unknown:
            slack.append((threshold(seed,n),i,'first'))
        else:
            # Test the complete set of proposals, not just a day-wise max.
            issued=False
            for k,r,x,s in lines(row):
                issued=True
                due=threshold(s,r)if k=='low'else from_band(s,r)
                if x>=due:
                    possible+=1;break
                slack.append((due-x,i,k))
                if k=='low' and s==240:
                    prices.setdefault(r,due)
                    need(prices[r]==due,'same budget')
                if k=='low':case['board']+=1
                else:case['air']+=1
            else:unknown=not issued
        need(unknown==(z is None),('inverse disagreement',row[:6]))
        events.append([i,n,category,z])
        if z is not None and category=='short':primary.append([i,n,seed,z])
    need(all(last(s,n)==free(s,n) for n in range(9)for s in range(240,1001)),'final calendar mismatch')
    return dict(queries=dict(case),failureOpen=possible,tight=min(slack),
        timeValue240=sorted(prices.items()),compressed=digest(events),full=events)
if __name__=='__main__':
    z=test(list(gate_data()));del z['full'];print(z)
~~~~~~

<a id="src-shift-py"></a>
## shift.py

[回到本节](README.md)

~~~~~~python
"""One-day directional envelope before and after the first X>=2087.
Time in paid movements; 1 horizontal unit = 1/60 px. Displacement headroom
is +1 per move. Two independent computations for the open portion."""
from crest import *
from functools import lru_cache

def inc(v):return (v*1201+999)//1000
@lru_cache(None)
def free(s,h):
    # No jump restriction. May recharge immediately. At most one F0.
    assert 0<=h<=10
    fees=[]
    for when in range(h+1):
        v=s;x=0
        for j in range(h):
            if j==when:
                v=max(205,inc(v));x+=1
            else:
                v=max(325,v+49)
                x+=v+1
        fees.append(x)
    return max(fees)
~~~~~~

<a id="src-verify-fork-py"></a>
## verify_fork.py

[回到本节](README.md)

~~~~~~python
"""Local A->H tests on the West intake. No live game and no new chapter LB.
--full replays A, all intakes and witnesses from the saved chapter start.
--write is only for maintaining the proof certificate."""
from anchors6 import *
import reverse6b,reach6,attain,grip6,subprocess,re
def lean(data):
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=HERE/'Fork.lean'
    t=p.read_text(encoding='utf8')
    a=json.loads(re.search(r'def beforeU : List Nat := (\[.*\])',t)[1])
    need(a==data and json.loads(re.search(r'def ups : List Nat := (\[.*\])',t)[1])==U2,'matching proofs')
    r=subprocess.run([exe,'-DwarningAsError=true',p],capture_output=True,check=True,timeout=80,encoding='utf-8')
    names=re.findall(r'^theorem (\w+)',t,re.M)
    out=r.stdout.strip().splitlines()
    need(len(names)==len(out)==12 and not r.stderr,'Lean')
    for x,y in zip(names,out,strict=True):
        need(y.startswith("'Crossing."+x+"'")and 'sorryAx'not in y and 'ofReduceBool'not in y,'declaration')
        if x.endswith('Check'):need('does not depend on any axioms'in y,x)
    return out
def calendars(R,L):
    # Normalized control time remaining after the *second* charge starts.
    # Inverse envelopes at the elimination deadline, not an equality tape.
    a=[0]*21
    exact={j:n-1 for j,c,n,*_ in L}
    for i,c,g,u,v,m,q in R:
        if g<=1152:continue
        k=exact.get(i,169-c)
        if m=='Normal':A=exactCoast(max(v,0))
        else:A=above(round(18-60*q['dashAttackTimer']))if v==170 else []
        for w in range(k):
            age=min(k-1-w,20)
            a[age]=max(a[age],g*S+pref(A,w))
    peak=[v+pref(U2,j)for j,v in enumerate(a)]
    need(max(peak)==75207548 and max(peak)<1254*S-S//2 and
         max(a)+max(pref(U2,j)for j in range(21))>1254*S-S//2,'time joining')
    return dict(launch=a,peak=peak,lostIfMixed=max(a)+pref(U2,20))
def diag():
    # The lower route is not declared optimal. Eager reuse of the upper
    # contract would misclassify this real birth and the active high case.
    with Batch() as b:
        Y=b.run([req(W.proposed(5477))|dict(rows='all')])
        z=Y[0];E=W.marks(z)
        def one(t):
            j=z['times'].index(t*C)
            return z['frames'][j][1:]
        a=next(t//C for j,(t,f)in enumerate(zip(z['times'],z['frames']))if j>=E[6][1]-1 and -f[2]<=1080)
        Z=[one(t)for t in (1175,1176,1177)]
        need(a==1007 and E[7][:5]==[1149,1242,2012,-1133,425]and 2183.48<Z[1][0]<2183.49 and
             2189<Z[2][0]<2190,'lower comparison')
        return dict(seed=5477,a=a,gate=E[7],comparison=Z)
def straight_down(R,accepted,future):
    # Before a first low handover, straight D permits steering on release.
    # Its displacement is in lines(); its zero label is never used as a
    # terminal velocity: all these offers still fall short of the band.
    part=[(i,169-c) for i,c,l,s,n in accepted if l!='short']
    part.extend((i,n) for i,n,l,s in future if l!='short')
    count=0;top=(-1,)
    for i,n in part:
        for k,r,x,s in lines([i,169-n,*R[i][2:]]):
            if k=='air' and s==0:
                count+=1;top=max(top,(x,i,n,r))
    need(count>0 and top[0]<CUT,'D velocity when crossing')
    dt=unpack('f',pack('f',.0166667))[0]
    need(4096*(dt-1/60)+2**-14<1/60 and (600+49*26)*1.201**3+6<4096,'horizontal rounding')
    return [count,top]
def tally(R,L,target):
    z=summarize();ref=reverse6b.test(R)
    exp=ref.pop('full')
    need(len(exp)==len(R)==18909 and z['highCases']==3577 and z['maxHeight'][0]==75195032,'counts')
    issued=[];unknown=[];labels=Counter()
    for row,res in zip(R,exp,strict=True):
        i,c,g,u,v,m,q=row
        j,n,label,cap=res
        need((j,n)==(i,169-c),'calendar')
        if cap is not None:
            need(0<=cap<10290,'exposure')
            issued.append([j,c,label,cap,target.get(j)])
        else:
            need(g<1172 and j not in target,'missing high price')
            unknown.append([j,c,label])
        labels[label]+=1
    need(len(issued)==4973 and len(unknown)==13936 and len(target)==1284 and
        sum(t[-1]is not None and t[-1]+t[1]==170 for t in issued)==324,'release')
    q=widths()
    need([q[t]for t in range(12,17)]==[509,453,408,349,297],'full width')
    # Check the breakpoint on each side. 600 is a deliberate cap at n=10.
    for n,v in q.items():
        need((v<0 or price(v,n)<STOP)and(v==600 or price(v+1,n)>=STOP),'threshold')
    # Additional cross-check at the extended horizons in the equality proof.
    C=corners(R,L)
    rr=[(a,b,c) for a,b,c,*_ in L]
    future=[]
    for i,c,n in rr:
        # At the actual corrected horizon, including early grip finishes.
        r=R[i];dt=target[i]-1
        probe_row=[i,169-dt,*r[2:]]
        label,cap=close(probe_row)
        need(cap is not None and cap<10290,'extended east')
        future.append([i,dt,label,cap])
    old=reverse6b.test([[i,169-dt,*R[i][2:]]for i,dt,l,x in future])
    need(old['full']==future,'extra horizon')
    for r,u in [((7,18),121284249),((8,19),121486000),((9,18),121520000)]:
        need(min(x[3]for k,n,v,A in C['branches']for x in A if tuple(x[:2])==r)>=u,'steering')
    q2=stats(2)
    need([v[0]for v in q2['sample']]==[2193,2194]and q2['n']==2,'two-step relaxation')
    return dict(vertical=z,reverse=ref,xCap=q,groups=dict(labels),accepted=issued,unresolved=unknown,
                down=straight_down(R,issued,future),
                both=len(issued),signed=C,equalityExtended=future,weakClock=q2)
def run(write,full):
    G=constants()
    if full:
        hold.build('low',False)
        reach6.capture(False)
        attain.build(False)
    R=list(gate_data());L=promises()
    a=calendars(R,L)
    k=lean(a['launch'])
    diag0=diag()
    print('calendar',max(a['peak']),'claim IDs',len(L),flush=True)
    if full:grip6.replay(R,L,False)
    due,records,grip=grip6.audit(R,L)
    s=tally(R,L,due)
    need(len(set(x[0]for x in records['rows']))==len(L),'delivery')
    result=dict(scope='First occurrence inside 6b on direct continuations of original West prefixes only.',
       noNewGameInput=True,notUniversal=True,chapterLB=2072,chapterUB=2887,
       sources=G,files={p.name:sh(p)for p in sorted(HERE.iterdir())if p.suffix in('.py','.gz','.lean')},
       ledger=s,air=a,lean=k,local=records,grip=grip,lowerControl=diag0)
    p=HERE/'certificate.json'
    buf=(compact(result)+'\n').encode()
    if write:p.write_bytes(buf)
    need(p.read_bytes()==buf,'certificate diff')
    print('closed',s['both'],'unknown',len(s['unresolved']),'exact',len(records['rows']),sh(p))
if __name__=='__main__':run('--write'in sys.argv,'--full'in sys.argv)
~~~~~~

<a id="src-wide-py"></a>
## wide.py

[回到本节](README.md)

~~~~~~python
"""Entry contracts: sufficient constraints for ANY input in the continuation.
This version ignores the initial height (initially in the open intake),
timing of the old dash, and even whether a jump key can be pressed."""
from shift import *
CUT=4470 # first X>=2087
@lru_cache(None)
def movement(s,spacing=3):
    # Separate Pareto frontier in each of 3 x 12 clock cells.
    # Phase costs are independent of (x,u) and monotone in both.
    d={(0,0):[(0,s)]};curves=[]
    for step in range(1,19):
        z=defaultdict(list);ex=[]
        for (j,f),points in d.items():
            a=max(0,j-1);b=max(0,f-1)
            for x,v in points:
                z[a,b].append((x+v+1,v))
                z[spacing-1,b].append((x+326,325))
                if not j:z[spacing-1,b].append((x+v+50,v+49))
                if not f:z[a,11].append((x+1,max(205,inc(v))))
        d={}
        for k,r in z.items():
            h=-1;a=[]
            for y,v in sorted(r,reverse=True):
                if v>h:a.append((y,v));h=v
            d[k]=a;ex+=a
        # No clamp: allow a late first approach even if already possible once.
        joint=[]
        for x,v in sorted(ex,reverse=True):
            if not joint or v>joint[-1][1]:joint.append((x,v))
        curves.append(joint)
    return curves

def price(s,n,spacing=3):
    if n>18:return 10**7
    q=movement(s,spacing);cost=0
    for j in range(1,n+1):
        a=[(min(x+300,CUT+v+1),v)for x,v in q[j-1]if x+300>=CUT]
        if not a:continue
        if n-j>8:return 10**7
        cost=max(cost,max(x+free(v,n-j)+1080+(n-j+1)*30 for x,v in a))
    return cost
def widths(top=600):
    a={}
    for n in range(10,19):
        l=-1;r=top+1
        while l+1<r:
            k=(l+r)//2
            if price(k,n)<10290:l=k
            else:r=k
        a[n]=l
    return a
def seed0(row):
    u=row[3];p=row[-1]
    return max(241,u if p['DashDir'][1]<=0 else inc(u))

def classify():
    D=widths();j=Counter();k=Counter()
    for row in gate_data():
        n=169-row[1]
        if row[2]>=1172:k[n]+=1
        elif seed0(row)<=D.get(n,-1):j[n]+=1
    print(D,j,sum(j.values()),sum(k.values()))
if __name__=='__main__':classify()
~~~~~~
