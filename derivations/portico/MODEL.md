# portico · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Portico.lean](Portico.lean)

- [calendar9.py](#src-calendar9-py)
- [check_portico.py](#src-check-portico-py)
- [holes.py](#src-holes-py)

<a id="src-calendar9-py"></a>
## calendar9.py

[回到本节](README.md)

~~~~~~python
"""One-sided time requirements at the 9 to 9b cut. No movies are used.
The clock age a is the one in Spindle, not dashAttackTimer.
"""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;P=D.parent
sys.path.insert(0,str(P/'viaduct'))
from terrain import need,read,sh,ROOT,atlas,box,KB
from functools import lru_cache
BARS=((1928,2048),(2040,2088,2104,2128,2160))
GOAL=2187000
# q = (9 vertical cap, 9b lower activation threshold, west projection)
ANY=(2017000,2088000,0)
WEST=(2017000,2088000,2126000)
OLD=(2022000,2078000,0)
def carrier(b,h,q):
    if not b:return max(h,q[0]) if h>=2014000 else h
    if h>=2118000:return max(h,2126000)
    return max(h,2093000) if h>=q[1] else h
def plate(b,h,q):
    u=carrier(b,h,q)
    z=u
    for i in BARS[b]:
        s=i*1000
        if u>=s-19000:z=max(z,min(u+1000,s+2000))
        if u>=s-7000:z=max(z,min(u+7000,s+2000))
    return max(u,min(z,q[2])) if b and q[2] else z
def advance(b,row,q,allow=True):
    out=[0]*12
    for a,h in enumerate(row):
        if not h:continue
        z=plate(b,h,q)
        j=min(11,a+1)
        out[j]=max(out[j],carrier(b,z+(4001 if a<10 else 3000),q))
        if allow and a==11:out[0]=max(out[0],carrier(b,z,q))
    return out

# Independent inverse formula (one-dimensional monotone predicates).
# Invert max and each saturating grant before minimizing the alternatives.
def undo_grant(y,gate,cap):
    return min(y,gate) if y<=cap else y
def uncar(y,q):
    return undo_grant(undo_grant(y,2118000,2126000),q[1],2093000)
def undo(y,q,delta):
    z=uncar(y,q)-delta
    if not q[2] or z<=q[2]:
        z=min([z]+[max(1000*s-k,z-add) for s in BARS[1] if z<=1000*s+2000
                   for k,add in [(19000,1000),(7000,7000)]])
    return uncar(z,q)
def backward(q,n):
    data=[[GOAL]*12]
    for d in range(1,n+1):
        prev=data[-1];row=[]
        for a in range(12):
            moves=[(min(11,a+1),4001 if a<10 else 3000)]
            if a==11:moves.append((0,0))
            options=[]
            for j,v in moves:
                h=undo(prev[j],q,v)
                def end(x):return carrier(1,plate(1,x,q)+v,q)
                need(end(h-1)<prev[j]<=end(h),'off-by-one in inverse')
                options.append(h)
            row.append(min(options))
        need(all(x<=y for x,y in zip(row,prev)),'not a deadline')
        data.append(row)
    return data

def joint(q):
    nine=[[0]*11+[1913000]];b=[0]*12
    log=[];cuts=[];first=None
    for t in range(77):
        if max(nine[t])>=2048000:
            if first is None:first=t
            for a,h in enumerate(nine[t]):
                if h:
                    v=min(2063000,h)
                    cuts.append((t,a,v))
                    b[a]=max(b[a],v)
        log.append([t,max(nine[t]),max(b)])
        if max(b)>=GOAL:break
        nine.append(advance(0,nine[t],q,t+1>11))
        b=advance(1,b,q)
    need(t<76,'missing control')
    return first,t,log,cuts
def band(z):
    out=[]
    for i,t in enumerate(z):
        if out and out[-1][-1]==t:out[-1][1]=i
        else:out.append([i,i,t])
    return out
def invoice(q):
    first,total,log,offers=joint(q)
    back=backward(q,31)
    gaps=[];boundary=[]
    for t,a,h in offers:
        n=total-t
        if n==0:continue
        need(n<=31 and h<back[n-1][a],'joint feasible before bound')
        gaps.append([t,a,h,back[n-1][a],back[n-1][a]-h])
        if h>=back[n][a]:boundary.append([t,a,h,back[n][a]])
    need(boundary and len(gaps)==12*(total-first),'no relaxed boundary')
    # The inverse need is exact only for the stated generous recurrence.
    # An H even lower than the first interval is charged at the first row.
    table=[]
    for m in range(2012,2064):
        fees=[]
        for a in range(12):
            h=m*1000
            fee=next((d for d in range(31) if back[d][a]<=h),31)
            direct=[0]*12;direct[a]=h
            for j in range(31):
                if max(direct)>=GOAL:break
                direct=advance(1,direct,q)
            else:j=31
            need(fee==j,'independent forward price')
            fees.append(fee)
        table.append(fees)
    bins=[]
    for m,fees in enumerate(table,2012):
        if bins and fees==bins[-1][2]:bins[-1][1]=m
        else:bins.append([m,m,fees,band(fees)])
    need(sum((hi-lo+1)*sum(b-a+1 for a,b,_ in phases) for lo,hi,fees,phases in bins)==624,'bands')
    return dict(tariff=q,first=first,body=total,log=log,gaps=gaps,closest=min(gaps,key=lambda a:a[-1]),
             boundary=boundary,required=back,bands=bins,minimum=min(map(min,table)),at2044=table[2044-2012])
def summary():
    d=invoice(ANY);w=invoice(WEST)
    trials=[[q,*joint(q)[:2]]for q in (OLD,(ANY[0],OLD[1],0),(OLD[0],ANY[1],0),ANY,WEST)]
    need((d['first'],d['body'],d['minimum'],w['first'],w['body'],w['minimum'])==(35,62,23,35,66,27),'changed dates')
    need(trials[0][1:]==[34,59]and min(w['at2044'])==31,'counterfactual')
    return dict(anyDoor=d,west=w,tests=trials)
if __name__=='__main__':
    z=summary()
    for b in (z['anyDoor'],z['west']):
        print(b['body'],b['closest'],len(b['gaps']),len(b['bands']),b['at2044'])
        print(b['bands'][-1])
    print(z['tests'])
~~~~~~

<a id="src-check-portico-py"></a>
## check_portico.py

[回到本节](README.md)

~~~~~~python
"""Rebuild all Portico bands, geometry, scripts, and dominance prices."""
from calendar9 import *
import argparse,json,subprocess,holes,meter
from terrain import dt
S=P/'spindle';K=P/'keystone';U=P/'underpass';M=P/'mull';I=P/'isthmus'
def kernel():
    ln=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    q=subprocess.run([ln,'-DwarningAsError=true',D/'Portico.lean'],text=True,capture_output=True,timeout=60)
    names='cross east pre trigger inversion notJoined price dominance oneSlot bill crossover'.split()
    z=q.stdout.splitlines()
    need(not q.returncode and not q.stderr and 'sorryAx'not in q.stdout and 'ofReduceBool'not in q.stdout and
         len(z)==len(names) and all("'Portico."+k+"'" in v for k,v in zip(names,z)),q.stderr+q.stdout)
    return z
def parents():
    m=read(M/'certificate.json')
    need(all(sh(M/n)==v for n,v in m['code'].items()) and all(sh(P/n)==v for n,v in m['parents'].items()),'Mull')
    need(m['bill']['globalLower']==1671 and m['bill']['optimalRemaining']==110 and m['bill']['priceAfterE']==419 and
         m['bill']['priceAfterW']==540 and m['bill']['upper']==2887,'fees')
    need(read(K/'certificate.json')['underpass']==sh(U/'certificate.json')and
         read(I/'certificate.json')['parents']['spindle']==sh(S/'certificate.json'),'upstream')
    return {p.name:sh(p/'certificate.json')for p in [S,K,U,M,I,P/'viaduct']}
def offers():
    # Independently reconstruct the activation-free interval with a broad
    # temporal clock; level clocks are taken from the accepted meter audit.
    cuts=read(M/'certificate.json')['geometry']['guards']['budget']
    def peak(h):
        # Dynamic programming by absolute last-cast date (instead of countdown).
        # Dated values include potential from an unfinished marked diagonal.
        u={-40:900}
        for t in range(1,h+1):
            u={i:(v*100001+99999)//100000+400 for i,v in u.items()}
            u[t]=(1201*max(v for i,v in u.items() if i<=t-12)+999)//1000
            if t>=13:
                maximum=max(v for i,v in u.items()if i<=t-12)
                u={i:v for i,v in u.items()if i>t-12}
                u[-40]=maximum
        return max(u.values())
    need(all(peak(n)==p for _,_,n,p in cuts),'recursion')
    out=[]
    for g,h in [(1673,19*37),(1798,822)]:
        limit=g-h+20;u=peak(limit)
        need(limit<=996 and u*dt+256<2**31-1,'velocity')
        out.append([g,h,limit,u])
    return out

def charges(z):
    anyDoor=z['anyDoor'];west=z['west']
    need(len(anyDoor['gaps'])==324 and len(west['gaps'])==372 and
          all(u[4]>0 for t in [anyDoor,west] for u in t['gaps']),'meeting')
    m=read(M/'certificate.json')['bill']
    b=read(P/'viaduct/certificate.json')['ledger']
    need(b['first9']==1113 and anyDoor['first']==west['first']==35,'first 9')
    other=[4*37,28+27+21+2*38,35+28+5-2+80,28+27-2+40+28+40]
    g=min(anyDoor['body']+80,*other);w=min(west['body']+80,*other)
    s=b['first9']
    d=s+g+m['priceAfterE'];e=s+w+m['priceAfterW']
    need((g,w,d,e)==(142,146,1674,1799),'chapter ledger')
    return dict(alternatives=other,from9=g,from9West=w,first9=s,firstFork=s+g,
       firstWestIfWest=s+w,lower=min(d,e),ms=17*min(d,e),westLower=e,msIfWest=17*e,officialUpper=2887)
def pricing(z,fee):
    k=read(K/'certificate.json')
    opts=k['coverage']['table']
    need(len(opts)==1036 and k['prices']['WtoE']==121,'table')
    prices=[p[-2]for p in opts];base=max(prices)+1-121
    need(base==1979 and min(prices)==2072 and all(p[-1]==p[-2]-120 for p in opts),'prices')
    rows=[]
    for lo,hi,v,segments in z['west']['bands']:
        need(v==[c for l,u,c in segments for _ in range(l,u+1)] and all(27<=a<=31 for a in v),'labels')
        groups=[]
        for a,b,f in segments:
            # By a particular compatible prefix's arrival. Negative or
            # positive slack only measures the substitution; not suffix cost.
            bill=min(f+40,28+5-2+40,2*37)
            cut=base-bill
            need(max(prices)<cut+bill+121 and sum(p==cut-1+bill+121 for p in prices)==4,'strict ties')
            groups.append([a,b,bill,cut])
        rows.append([lo,hi,groups])
    ready=min(z['west']['at2044'])+40
    need((base-fee['from9West'],base-z['west']['minimum']-40,base-ready)==(1833,1912,1908),'W filters')
    margin=[1968+ready+121-p for p in prices]
    example=read(U/'certificate.json')['example']
    need(example['visits']==[[['9b',1968],['10a',2080]],[['9b',1968],['10',2126],['9b',2205],['10a',2463]]]
       and example['raw']==875 and example['result']==[2895,3278] and
       any(p[:4]==example['tag'] and p[-2]==2080 for p in opts),'west example')
    need(min(margin)==61 and max(margin)==88,'substitution slack')
    return dict(representatives=len(prices),afterW=base,after9=base-fee['from9West'],
          after9b=base-z['west']['minimum']-40,bands=rows,at2044=base-ready,minW=1968+ready,minEIfWest=1968+ready+121,
          matchedSavingsFrom1968=[min(margin),max(margin)],actualExample=2463-2080)
def control():
    z=meter.control()
    need(z==read(I/'certificate.json')['films'],'C# films')
    times=[[x for x in d['doors'] if x[0]in('9','9b','10','10a')] for d in z['examples']]
    o=ROOT/'fork1/race_resume/9b.obs';p=ROOT/'fork1/race_resume/9b.state'
    old=read(o)['obs'];s=read(p)
    player=next(a['f']for a in s['entities']if a['type']=='Celeste.Player')
    need(old['level']['chapterTimeValid'] and old['level']['chapterTimeTicks']==1968*170000 and
         old['player']['pos']==player['Position']==[3564,-2044] and player['movementCounter']==[0,0]and
         player['dashCooldownTimer']<=0 and player['Speed']==[654,90]and
         all(a[1][-1]==1968 and a[0][-1]==1837 for a in times),'real entrance')
    return dict(start=sh(p),obs=sh(o),roomTimes=times)
def negative(z,fee):
    _,_,_,F=atlas()
    from copy import deepcopy
    tests=[]
    def reject(name,fn,expected):
        try:fn()
        except ValueError as e:need(expected in str(e),'wrong response '+name)
        else:raise ValueError(('no counterexample',name))
        tests.append([name,expected])
    reject('open lower shoulder',lambda:holes.activation(F-{(449,-261)}),'unpaid rider')
    reject('new front rock',lambda:holes.ceiling(F|{(422,-250)}),'obstruction')
    reject('open curtain',lambda:holes.wall(F-{(451,-267)},{}),'west wall')
    h=deepcopy(z);h['west']['gaps'][0][-1]=0
    reject('one backwards match',lambda:charges(h),'meeting')
    h=deepcopy(z);h['west']['bands'][-1][2][4]-=1
    reject('merge at a=4',lambda:pricing(h,fee),'labels')
    return tests
def run():
    z=summary();f=charges(z)
    return dict(sources={p:sh(D/p)for p in ('calendar9.py','holes.py','check_portico.py','Portico.lean')},
      parents=parents(),kernel=kernel(),physics=holes.unit(),rangeCheck=offers(),
      calendar=z,fees=f,substitute=pricing(z,f),challenges=negative(z,f),control=control(),liveAdvanced=False)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    k=parser.parse_args();x=run()
    b=(json.dumps(x,indent=1)+'\n').encode()
    f=D/'certificate.json'
    if k.write:f.write_bytes(b)
    need(read(f)==json.loads(b),'certificate drift')
    print(x['fees'],x['rangeCheck'],len(x['challenges']))
    print({a:v for a,v in x['substitute'].items()if a!='bands'})
~~~~~~

<a id="src-holes-py"></a>
## holes.py

[回到本节](README.md)

~~~~~~python
"""Local coverage checks. Use the physical body, not an art bounding box."""
from calendar9 import *
from terrain import dt
import meter
def sources():
    def seq(file,*tokens):
        path=KB/(file+'.cs')
        s=path.read_text(encoding='utf-8-sig');j=-1
        for t in tokens:j=s.index(t,j+1)
        return sh(path)
    a=dict(
      Actor=seq('Actor','protected bool TrySquishWiggle','data.Pusher.Collidable = true;',
                'for (int i = 0; i <= wiggleX; i++)','for (int j = 0; j <= wiggleY; j++)',
                'if (!CollideCheck<Solid>(Position + vector))','Position += vector;','return true;'),
      Solid=seq('Solid','public override void MoveHExact','player.MoveV(1f);','X += move;',
                'entity.MoveHExact(moveH, entity.SquishCallback, this);','entity.MoveHExact(move);'),
      Player=seq('Player','protected override void OnSquish','StateMachine.State != 1','Ducking = true;',
                 'Position = data.TargetPosition;','Position = position;','TrySquishWiggle(data, 3, 5)'),
      ZipMover=seq('ZipMover','if (!HasPlayerRider())','yield return 0.1f;','2f * Engine.DeltaTime','yield return 0.5f;'),
      Level=seq('Level','player.CollideFirst<RespawnTargetTrigger>()?.Target ?? player.Position',
                'Session.RespawnPoint = Session.LevelData.Spawns.ClosestTo(to);','player.OnTransition();'))
    seq('Solid','public Player GetPlayerRider()','if (entity.IsRiding(this))')
    seq('Actor','public virtual bool IsRiding(Solid solid)','return CollideCheck(solid, Position + Vector2.UnitY);')
    seq('Player','public override bool IsRiding(Solid solid)','Position + Vector2.UnitX * (float)Facing',
        'Position + Vector2.UnitX * climbTriggerDir','return base.IsRiding(solid);')
    seq('ChangeRespawnTrigger','Target = SceneAs<Level>().GetSpawnPoint(Target);','session.RespawnPoint = Target;')
    need('RespawnPoint'not in (KB/'Checkpoint.cs').read_text(encoding='utf8'),'checkpoint changes')
    return a

def ceiling(F):
    need(not box(3304,-2024,176,64)&F,'obstruction')
    nr=0;walls=0;lift=0
    # Sweep all stopping columns in the clear corridor. For a horizontal
    # stop, current X stays fixed during the i=0 part of TrySquishWiggle.
    for x in range(3308,3477):
        for f in range(-2015,-1965):
            for ht in (6,11):
                if box(x-4,f-ht,8,ht)&F:continue
                nr+=1
                for d in (-1,1):
                    if not box(x+d-4,f-ht,8,ht)&F:continue
                    walls+=1
                    need(ht==11 and f in (-2015,-2014),'different squish band')
                    need(not box(x-4,-2016-ht,8,ht)&F,'no early wiggle')
                    # Rearmost vertical overlap is the whole 40px car
                    # starting y=-2016. At this y and unchanged x its
                    # horizontal position can no longer obstruct the body.
                    lift=max(lift,f+2016)
    need(walls>0 and lift==2,'vacuous')
    return dict(cells=nr,stops=walls,maxLift=lift,pre=2014000,post=2017000)
def activation(F):
    # A rider from the side probes at most one pixel, or at the feet one
    # downward. Give every offset, even illegally while the car is solid.
    def touches(x,y,h):
        return x+4>3576 and x-4<3600 and y>-2120 and y-h< -2088
    probes=[];least=[]
    for h in (6,11):
        for dx,dy in [(-1,0),(1,0),(0,1),(0,0)]:
            a=b=0
            for x in range(3571,3606):
                for y in range(-2121,-2076):
                    if not touches(x+dx,y+dy,h):continue
                    a+=1
                    if box(x-4,y-h,8,h)&F:continue
                    b+=1;least.append(-y)
                    need(y<=-2088,'unpaid rider')
            probes.append([h,dx,dy,a,b])
    need(min(least)==2088 and not box(3576,-2128,96,40)&F,'onset')
    return dict(samples=probes,minHeight=min(least))
def wall(F,r):
    need(all(box(x-4,y-6,8,6)&F for x in range(3613,3620)
             for y in range(-2207,-2122)),'west wall')
    for y in range(-2196,-2186):
        for h in (6,11):
            need([x for x in range(3564,3877) if not box(x-4,y-h,8,h)&F]==
                list(range(3580,3613))+list(range(3812,3829)),'exit')
    bars=[(t['x'],t['y'],t['width']) for t in r['9b']['entities']if t['type']=='jumpThru']
    need(all(3612+4<=x or y>=-2124 for x,y,w in bars),'high west reward')
    need(sorted({-f for _,f,_ in bars})==list(BARS[1]) and
          sorted({-q['y'] for q in r['9']['entities']if q['type']=='jumpThru'})==list(BARS[0]),'slats')
    need(r['10']['x']+r['10']['width']==r['10a']['x']==3672 and
         r['10']['y']+r['10']['height']==r['10a']['y']+r['10a']['height']==-2192,'owner')
    return dict(checked=7*85,lowestCross=-2122,cut=2126000,slats=bars)
def respawn(r):
    nine=r['9b'];sp=nine['spawns']
    def at(x,y):
        targets=sorted(((u-x)**2+(v-y)**2,v) for u,v in sp)
        need(targets[0][0]<targets[1][0],'respawn tie')
        return targets[0][1]
    # An overshoot of the side seam need not give X=3564. Regardless of X
    # the upper 3608 point loses to the lower one at this height.
    need([3608,-2176] in sp and [3608,-2040] in sp and
         -2063 > (-2176-2040)//2 and min(y for x,y in sp if y!=-2176)==-2160,'side checkpoint')
    need(all(t['type']=='changeRespawnTrigger' and len(t['nodes'])==1 for t in nine['triggers']),'target type')
    dest=[at(*t['nodes'][0])for t in nine['triggers']]
    need(sorted(dest)==[-2128,-2040] and not r['9']['triggers'],'target range')
    # Initial highest respawn at the highest slat. All slat bonuses
    # saturate by H=2162; the parked car is much lower. Even 5 per read.
    need(2162+4*5<2187,'give two boundary reads')
    return dict(near=dest,highest=2160,mask=28,lastBody=5,discount=2)
def unit():
    m,r,a,F=atlas()
    k=read(P/'spindle/certificate.json');s=sources()
    need(all(sh(KB/(n+'.cs'))==x for n,x in k['sources'].items()),'physics changed')
    need(all(k['sources'][n]==v for n,v in s.items()),'source')
    for n in ('9','9b'):
        model=sorted([[q['type'],q['x'],q['y'],q.get('width'),q.get('height'),q.get('nodes',[])]
             for q in r[n]['entities'] if q['type']in ('jumpThru','zipMover','crumbleBlock')])
        need(model==k['sections']['facts'][n],'map')
    need(k['timing']['waits']==[6,9,10,12,30],'mover clock')
    need(meter.framework()==read(P/'isthmus/certificate.json')['clock'],'camera fees')
    old=k['paths']['shortHistories']
    need(all(n not in ('10','10a')or i==2 for n,i in old) and
         k['free9'][-2]<2048000 and len(k['free9'])-1==27 and
         k['freeB'][-2]<2187000 and len(k['freeB'])-1==21,'alternate route')
    return dict(engine=s,ceiling=ceiling(F),activation=activation(F),wall=wall(F,r),respawn=respawn(r))
if __name__=='__main__':
    x=unit()
    print(x['ceiling'],x['activation']['minHeight'],x['wall']['checked'],x['respawn'])
~~~~~~
