# archway10 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Archway.lean](Archway.lean)

- [a10audit.py](#src-a10audit-py)
- [a10base.py](#src-a10base-py)
- [a10bill.py](#src-a10bill-py)
- [a10charge.py](#src-a10charge-py)
- [a10cut.py](#src-a10cut-py)
- [a10dry.py](#src-a10dry-py)
- [a10empirical.py](#src-a10empirical-py)
- [a10focus.py](#src-a10focus-py)
- [a10fracture.py](#src-a10fracture-py)
- [a10grain.py](#src-a10grain-py)
- [a10island.py](#src-a10island-py)
- [a10lease.py](#src-a10lease-py)
- [a10lens.py](#src-a10lens-py)
- [a10loft.py](#src-a10loft-py)
- [a10partial.py](#src-a10partial-py)
- [a10pay.py](#src-a10pay-py)
- [a10probe.py](#src-a10probe-py)
- [a10rearm.py](#src-a10rearm-py)
- [a10roll.py](#src-a10roll-py)
- [a10room.py](#src-a10room-py)
- [a10spike.py](#src-a10spike-py)
- [a10spill.py](#src-a10spill-py)
- [a10step.py](#src-a10step-py)
- [a10taps.py](#src-a10taps-py)
- [a10tier.py](#src-a10tier-py)
- [a10verify.py](#src-a10verify-py)
- [a10wisp.py](#src-a10wisp-py)
- [Gate.lean](#src-gate-lean)
- [verify_archway10.py](#src-verify-archway10-py)

<a id="src-a10audit-py"></a>
## a10audit.py

[回到本节](README.md)

~~~~~~python
"""Small independent integrity checks on support, epochs and the physical map."""
import a10base
from a10bill import *
from a10taps import *
from a10rearm import experiment10
import numpy as np
def audit10wall():
    c=cert('landmarks')['source']['originalCS']
    paths=dict(Player=c['Player'],Level=c['Level'],
        Spikes='96e594472477244c285875a25a8cf7fff513a8c74fcd059550bc301512428ed0',
        Refill='9f3f368b4198fd595cff3cccb15d6ee90772f68b185f5517256392854795bf5b')
    for name,v in paths.items():need(sh(KB/(name+'.cs'))==v,name)
    devices=[q for q in b9t.city['10a']['entities']if q['type']not in ('spikesUp','strawberry','jumpThru')]
    need(devices==[dict(type='refill',id=6,x=3928,y=-2320),
          dict(type='spikesRight',id=17,x=3896,y=-2344,height=16,attrs={'type':'default'})],'objects')
    nums=[]
    for a,b,w,h,r in ((232,80,3,16,[229,238,83,101,106]),(256,96,16,16,[253,275,99,117,122])):
        xx=[i for i in range(0,404) if (i-4<a+w and i+4>a)]
        ys=[[i for i in range(0,241) if i-k<b+h and i-2>b]for k in (6,11)]
        raw=[xx[0],xx[-1],ys[0][0],ys[0][-1],ys[1][-1]]
        need(ys[1][0]==ys[0][0]and raw==r,'screen limits')
        nums.append(raw)
    return dict(sources=paths,devices=devices,screens=nums,clock=crystal10())
def calendars10(action):
    raw={k:payment10(k,action)for k in catalog10()}
    for k in stageNames10():raw[k]=item10(k,action)
    check=['mistb','velvetb','ribb','weaveb','silverb','alpineb','rimeb','irisbb','dew']
    need(list(raw)==['low','startR']+check,'spine')
    need([raw[k]['n']for k in raw]==[45,143]+[169]*9 and [raw[k]['roots']for k in raw]==[9375,1]+[68]*9,'starts')
    need(len(set(t['world']for t in raw.values()))==1,'world')
    for k in ('low','startR'):
        need(not raw[k]['summary']['terminal'] and raw[k]['prior']is None,'isolated run')
    prev=None;masks={}
    for k in check:
        t=raw[k]
        need(t['prior']==prev,'sequence')
        if prev:need(t['masks'][prev]==raw[prev]['masks'][prev],'ledger linked')
        need(bool(t['summary']['terminal'])==(k!='dew'),'support')
        if k!='dew':
            f=gzip.decompress((AA10/(k+'.gz')).read_bytes())
            need(yl.digestH(f)==t['masks'][k][1],'license')
            counts=[];early=None
            for j,(n,a,b)in enumerate(yl.pagesH(f),1):
                p=np.frombuffer(f,'<u4',n,a+4)
                need(len(p)==n and (p[:-1]<p[1:]).all(),'canonical')
                x=p&511;y=(p>>9)&255;q=p>>17
                need(((x>=4)&(x<=404)&(y<=232)&(y>=14)&(q<=74)).all(),'alphabet')
                if early is None and ((x<=68)&(y<=157)).any():early=j
                counts.append(n)
            need(len(counts)==169 and counts[-1]==0 and sum(counts)==t['summary']['support'],'coverage')
            masks[k]=dict(days=counts,firstPortal=early)
        prev=k
    total={h:sum(z['summary'][h]for z in raw.values())for h in ('Cleared','support','red','terminal')}
    need(total['Cleared']==13126218912 and total['support']==120421484,'account')
    return dict(jobs=raw,portals=masks,sums=total)
def archive10():
    candidates=[v for v in A10.iterdir()if v.is_file()and v.suffix in ('.py','.md','.lean')]
    candidates.append(A10/'lean-1798322200886698500.log')
    candidates.extend(v for v in AA10.iterdir()if v.is_file())
    candidates.extend(AT10/j for j in ('lease-before.py','height-first.log','oneA.out','otherA.out','singleA.out',
                    'wisp-first.log','wisp-first-fixed.log','wisp-fixed2.log','wisp-fixed3.log','trace105-0.log',
                    'tail-irisbb-105-0-169.out','tail-irisbb-105-3-169.out','tail-irisbb-105-15-169.out'))
    return {v.relative_to(A10).as_posix():sh(v)for v in sorted(candidates)}
def evidence10(a):
    geo=geometry10();d=dryA10()
    need(d['entry']==[['8b','9']] and d['gate'][11]==2185006,'final deposit')
    ctrl=validate10extra(a=='test')
    plate=casesA10()
    needle=replay10a()
    x=[tape10(True),tape10(False)]
    smaller=short10(a)
    arms=experiment10(a)
    diag=[]
    for nm in ('singleA','oneA','otherA'):
        w=(AT10/(nm+'.out')).read_text().splitlines()
        diag.append(next(int(l.split()[1])for l in w if l.startswith('Goal ')))
    need(diag==[153,150,150],'unearned advance')
    return dict(geometry=geo,devices=audit10wall(),arrival=d,tapSamples=x,ladder=smaller,challenge=arms,
        spikeCases=plate,probes=needle,replays=ctrl,unsafeDates=diag)
def assemble10():
    p=parentA10();v=market10(170,144)
    file=ROOT/'fork1/race_resume/result.json';f=read(file)
    need(v['recorded']==sh(file)and f['valid']and f['completed']and f['recorded_from_start']and
         f['paid_game_ticks']==2887 and f['native_ticks_100ns']==490790000 and f['map']=='Celeste/1-ForsakenCity'
         and f['side']=='A'and f['slot']==14,'feasible')
    need(v['arms']==[[917,939,1044,1079,1050,1229,1032],[962,1007,1112,1015,986,1165,968]],'bills')
    bill=v['bill']
    need(v['schedule']['through']==[413,413,442,438,465,442]and [bill[k]for k in
        ('first9','lower','ms','gap','west','optimal','upper')]==[1651,2568,43656,319,2613,False,2887],'report')
    prec={k:sh(A10.parent/k/'certificate.json')for k in
          ['harbor9','shuttle10','hem','thimble','cleft12','landmarks','flintlock','bubblegate']}
    return dict(**v,parents=prec)
if __name__=='__main__':
    t=calendars10('read')
    print(t['sums'],[v['firstPortal']for v in t['portals'].values()],assemble10()['bill']['ms'])
~~~~~~

<a id="src-a10base-py"></a>
## a10base.py

[回到本节](README.md)

~~~~~~python
"""Archway. Lateral passage below a tooth, upward revisit without the side screen.
Use local map and the proved update superset. No game calls or inherited sim blobs."""
from pathlib import Path
import sys
A10=Path(__file__).resolve().parent
sys.path.insert(0,str(A10.parent/'harbor9'))
from h9order import *
AT10=A10/'trial';AT10.mkdir(exist_ok=True)
AA10=A10/'checks';AA10.mkdir(exist_ok=True)
def w10(s,b=15):
    c=chan.inject
    s=standC(safeW(tiltL(zeroF(s,b&7))))
    if b&8:
        s=c(s,'x>=253&&x<=275&&y>=97&&y<=122)a.charged=1;',
            'x>=253&&x<=275&&y>=99&&y<=(a.leg?122:117))a.charged=1;')
    return s
def stage10(name,entry,report=True):
    pieces=name.split(':')
    k=pieces[0];spec=pieces[1]
    n,m,s=entry(spec)
    prior=AT10/(pieces[2]+'.bin')if len(pieces)>2 else None
    t=b9.trialsH(k,n,m,s,arms=False,lens=k.endswith('b'),hist=k.endswith('h'),prior=prior,
              folder=AT10,footprint=terrain10(),timeout=488)
    if report:
        summary10(k)
    return t
def summary10(k):
    raw=(AT10/(k+'.out')).read_text()
    z=b9.stripH(k,raw)
    print(k,'open',next((l[:97] for l in raw.splitlines()if l.startswith(('Goal','excluded','root '))),'-'),
          'layers',len(z),'peak',max(max(v[1:5])for v in z),
          'active',sum(x[4]for x in z),'hits',sum(z[-1][15:]),flush=True)
def run10(seq,entry):
    for j in seq:
        if ':'in j:stage10(j,entry)
        else:summary10(j)
class Gates10:
    # Distinct coarse observations at three physical cuts.
    @staticmethod
    def alt(s):
        return between(s,'    census(0,x);','    trans[2]++;',r'''    if(x>=228&&g>=2344)census(0,317-x);
    if(x<=164&&g>=2296)census(1,317-x);
    if(x<=164&&x>=100&&g<=2283)census(2,317-x);
    if(x<=83)census(3,g);
    if(x<=83&&a.charged)census(4,g);
    if(x<=68&&g>=2267)census(5,g);
    if(x<=68&&g>=2267&&a.charged)census(6,g);
    if(x<=68&&g>=2320)census(7,g);
    if(x<=68&&g>=2320&&(a.charged||a.high||a.attack))census(8,g);
    if(x<=68&&g>=2380)census(9,g);
''')
def ticks10(k):
    raw=(AT10/(k+'.out')).read_text()
    rows=b9.stripH(k,raw)
    return [next((v[0] for v in rows if v[i+5]),0) for i in range(10)]
~~~~~~

<a id="src-a10bill-py"></a>
## a10bill.py

[回到本节](README.md)

~~~~~~python
"""Ask how much a longer first ascent or a cold-interface lemma could
really earn. Not an upgrade until ALL premises have been checked."""
from a10cut import *
def parentA10():
    j=H9/'certificate.json'
    need(sh(j)=='1118568f12f31577f8f36993cb350f914ca9d6ff00ae3318253e1a7bfd09ddd0','Harbor')
    v=read(j)
    need(v['bill']['lower']==2557 and v['delta']==12 and v['to11']==[402,402,406,402,429,406],'source')
    return v
def figures10(noReset,reset,cold):
    p=parentA10()
    trial=min(noReset,26+reset)+40
    after=min(trial,80+178,111+102)
    take=[v+after if cold or i<2 else v+174 for i,v in enumerate(p['lower'])]
    need(p['tail']==[199,199,174,174,174,174] and p['lower']==[203,203,232,228,255,232],'partitions')
    return dict(direct=trial,price=after,through=take,improve=min(take)-min(p['to11']))
def market10(noReset,reset):
    p=parentA10()
    m=figures10(noReset,reset,True)
    z={
        'motion_only':figures10(noReset,reset,False),'entry_only':figures10(159,133,True),
        'skip_spawn':figures10(noReset,133,True),'skip_first':figures10(159,reset,True),
        'ceiling':figures10(187,164,True)}
    need([z[q]['improve'] for q in z]==[0,0,0,0,14],'joint sensitivity')
    old=p['bill'];a=[v[:] for v in p['arms']]
    gain=m['improve']
    need(min(a[0])==a[0][0]==402+169+288+47,'transfer')
    a[0][0]+=gain
    start=old['first9']
    closing=list(map(min,a));rise=start+closing[0]
    need(rise==old['lower']+gain and start+closing[1]==old['west']==2613,'increase')
    billing=dict(old,after9=closing,lower=rise,ms=17*rise,gap=2887-rise)
    off=[[s,t,c+(gain if s=='10a' else 0),r,d-(gain if s=='10a' else 0)]for s,t,c,r,d in p['official']]
    need([sum(v[j]for v in off)for j in [2,3,4]]==[rise,2887,2887-rise],'amounts')
    return dict(schedule=m,ablation=z,rates=[noReset,reset],prior=old,arms=a,bill=billing,
          official=off,recorded=p['recorded'],gameAdvanced=False)
if __name__=='__main__':
    print('counterfactual only')
    for n in [163,165,168,170,173,176]:
        v=market10(n,n-26)
        print(n,v['schedule']['through'],v['schedule']['improve'])
~~~~~~

<a id="src-a10charge-py"></a>
## a10charge.py

[回到本节](README.md)

~~~~~~python
"""Adversarial check: does the exit rely on spending the
same red crystal a second time? The room is static otherwise."""
from a10room import *
def once10(s):
    need('inline bool bouncing(int,int){return false;}' in s,'free bit')
    return chan.inject(s,'    if(x>=253&&x<=275&&y>=99&&y<=(a.leg?122:117))a.charged=1;',r'''    if(x>=253&&x<=275&&y>=99&&y<=(a.leg?122:117)&&!a.charged&&!(a.kick&128)){
        Sky w=a;w.charged=1;w.kick|=128;
        settle(x,y,q,w);
    }''')
def active10(spec):
    n,m,s=room10(spec)
    # One event and an optional old body, not a mandatory pickup.
    return n,m,once10(s)
if __name__=='__main__':run10(sys.argv[1:],active10)
~~~~~~

<a id="src-a10cut-py"></a>
## a10cut.py

[回到本节](README.md)

~~~~~~python
"""Discrete projections which separate the final ascent from the east.
Checks the whole mouth, not just a frequently observed shaft jump."""
from a10dry import *
def geometry10():
    ref=cert('shuttle10')
    plan=picture10()
    # Source uses tuples for support cells; round-trip only for that schema.
    need(json.loads(json.dumps(plan))==ref['cuts'],'physical graph')
    need(json.loads(json.dumps(audit_pins()))==ref['reverse'],'inverse')
    need(yl.digestH(terrain10().encode())==ref['closure']['map'],'same geometry')
    at=b9t.atW
    barrier=0
    for k in [6,11]:
        for h in range(2267,2416):
            need(not any(at(x,h,k)for x in range(3733,3748)),'divider')
            barrier+=15
        for h in range(2267,2272):
            need(all(at(x,h,k)for x in range(3708,3733)),'portal')
        foot=2272-k
        need(all(at(x,foot,k)and not at(x,foot+1,k)for x in range(3733,3748)),'opening class')
    # Check every last-rise foot. No vertical awards within the curtain;
    # an upper slat could be reachable later.
    for x,h,w in plan['boards']:
        need(h+6<2267 or h-19>2271,'slat')
    crystal=plan['items'][0]
    need(crystal==[3928,2320] and crystal[1]-8-11+1>2271,'refill')
    openings={str(k):2272-k for k in (6,11)}
    f=read(AA10/'low.entry.json')
    need(f['roots']==25*5*(4+1+7*10) and f['n']==45 and not f['summary']['terminal'],'curtain price')
    return dict(openings=openings,divider=barrier,cross=[3708,3732,2267,2271],tops=plan['boards'],other=crystal,roots=f['roots'])
def dates10():
    # Check how an observation disappears in an actual search compared
    # with merely strengthening the price of the final ascent.
    d={}
    for name in ['roomy','riseh','driph','riseR','riseA','onlyA','full','spend','u1','u3','u5','u8','diag']:
        r=AT10/(name+'.out');h=b9.stripH(name,r.read_text())
        goal=min([int(t.split()[1])for t in r.read_text().splitlines()if t.startswith('Goal ')]+[32767])
        d[name]=dict(sweep=sh(r),ticks=ticks10(name),hit=None if goal==32767 else goal,
                 peak=max(max(u[1:5])for u in h),active=sum(u[4]for u in h))
    return d
if __name__=='__main__':print(geometry10())
~~~~~~

<a id="src-a10dry-py"></a>
## a10dry.py

[回到本节](README.md)

~~~~~~python
"""Do not reprice just the two shortest word types. Take the last
entry to the entire {9,9b,9c} subgraph, no bound on earlier revisits."""
from a10pay import *
def dryA10():
    adj=cert('bubblegate')['cut']['adj']
    active={'9'}
    for _ in range(len(adj)):
        active|={j for k in active for j in adj[k]if j not in ('10','10a')}
    exits=sorted([k,j]for k in active for j in adj[k]if j not in active)
    cluster=('9','9b','9c')
    entry=sorted([k,j]for k in active if k not in cluster for j in adj[k]if j in cluster)
    need(exits==[['9b','10'],['9b','10a']]and entry==[['8b','9']]and '11z' not in active,'frontier')
    need(1813+50+33+1<1899,'old vertical')
    rails=[];boards=[];area={}
    for q in cluster:
        room=b9t.city[q]
        l,r,b,t=b9t.border(q)
        area[q]=[l-4,r+4,b,t]
        need(b+1<=2013,'side rebase')
        for j in room['entities']:
            what=j['type']
            if what=='zipMover':
                need(len(j['nodes'])==1 and j['nodes'][0][1]==j['y'],'horizontal')
                rails.append([q,j['x'],-j['y'],j['width'],j['height'],j['nodes'][0][0]])
            elif what=='jumpThru':boards.append([q,j['x'],-j['y'],j['width']])
            elif what=='spring':
                need(q=='9c' and j['x']==4136 and j['y']==-2104,'not high')
            else:need(what in ('strawberry','spikesUp','spikesRight','spikesLeft','checkpoint','crumbleBlock'),'unexpected mover')
    need(rails==[['9',3312,2016,24,40,3448],['9b',3576,2120,24,32,3640],['9c',3912,2032,32,16,3976]],'movers')
    need(len(boards)==9 and [b for b in boards if b[2]>2128]==[['9b',3808,2160,24]],'maximum')
    need(area=={'9':[3240,3560,1908,2088],'9b':[3560,3880,2012,2192],'9c':[3880,4200,2012,2192]},'lateral cuts')
    for i,k in enumerate(cluster):
        for j in cluster[i+1:]:
            need(area[k][1]<=area[j][0],'vertical exit cannot enter another column')
    # A first hit can be above a moving surface after a one-shot
    # squeeze and a main step. The resulting envelope has no directional
    # assumption. Side remainders reset to zero; the potential does not rise.
    height=[2134000]
    need(2126000+7000+1<=height[0] and 2129000+4001<=height[0],'first assignment')
    for _ in range(12):
        h=max(2134000,height[-1])
        for _,x,s,w in boards:
            if s<=2128:continue
            if h>=(s-19)*1000:h=max(h,min((s+1)*1000,h+(7000 if h>=(s-6)*1000 else 1000)))
        height.append(h+4001)
    f=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    dt=f(float(cert('landmarks')['source']['unitDelta']))
    clock=[f(.16)]
    for i in range(10):clock.append(f(clock[-1]-dt))
    prior=cert('hem')['dry']
    need(prior['upper']==height and prior['grace']==clock,'same last-event window')
    need(height[11]==2185006<2187000 and clock[10]<0<clock[9],'expired')
    return dict(active=sorted(active),entry=entry,exits=exits,area=area,rails=rails,boards=boards,gate=height,clock=clock)
if __name__=='__main__':
    h=dryA10()
    print(h['exits'],h['entry'],h['gate'][-2],h['clock'][-1])
~~~~~~

<a id="src-a10empirical-py"></a>
## a10empirical.py

[回到本节](README.md)

~~~~~~python
"""Signed side-spike challenge, both control and branch poison.
Use the integer body, not the rendered centre or the raw terminal velocity."""
from a10probe import *
def slice10a():
    g=qbase.g;m=b9.m
    enter=g.join(g.ROW[:15],enter_after_last=True)
    w=g.sim.expand(g.ROW[15])
    inputs=[g.sim.compress(w[:77]+['L,J']*6+['L']+['L,J'if (k>>i)&1 else 'L'for i in range(5)])for k in range(32)]
    room=m.bat('10a',[dict(inputs=u,time=True,player=True)for u in inputs])
    chapter=g.runs([dict(inputs=enter+u,stop_on_room=False,time=True,player=True)for u in inputs])
    p=len(g.sim.expand(enter))
    rows=[]
    for k,(u,r,v)in enumerate(zip(inputs,room,chapter,strict=True)):
        need(len(r['frames'])==89 and r['frames']==v['frames'][p:]and v['stop']==r['stop']and
            r['time']==80*170000 and v['time']==(2072+80)*170000,'same controls')
        need(v['player']['Position']==r['player']['Position'],'body')
        x,y=r['player']['Position']
        need(x==3901 and r['frames'][-2][1]>3904 and r['frames'][-2][3]<-270,'entry direction')
        need(bool(r['events'])==(r['stop']=='death'),'empty event list')
        need(r['stop']==('death'if y+2424>=83 else'done'),'signed hazard')
        rows.append([k,x,y,r['stop'],r['frames'][-1][2]])
    need({r[2]for r in rows}=={-2343,-2342,-2341} and rows[10][2]==-2342 and rows[0][2]==-2341,'threshold')
    return dict(cases=inputs,measures=rows)
def challenge10a(shift=0):
    n,m,s=spiny10('0/169.0.46.3')
    if shift:s=chan.inject(s,'x<=238&&y>=83&&y<=106','x<=238&&y>='+str(83+shift)+'&&y<=106')
    s=between(s,'    Tank u,v;src=&u;dst=&v;launch();','}\n#endif',r'''    Tank u,v;src=&u;dst=&v;
    day=80;
    for(int y=81;y<=83;y++)for(int sign:{-1,0,1})for(int q:{N,F}){
        u.wipe();v.wipe();Sky a{};
        a.vx(sign*277*XS);a.vy(0);a.zeroX();a.zeroY();a.tall();a.clk=q==F?0:12;
        use(a);settle(237,y,q,a);
        cout<<y<<" "<<sign<<" "<<q<<" "<<dst->z.size()<<endl;
    }
''')
    with tempfile.TemporaryDirectory(dir=AT10)as temp:
        d=Path(temp);h=d/'g';h.write_bytes(terrain10().encode())
        out=wsl(chan.hall.compile(d,s),h,str(n),str(m),'0')
    q=[list(map(int,x.split()))for x in out.splitlines()]
    need(len(q)==18 and all(v==int(y<83+shift or (sign>0 and w==0))for y,sign,w,v in q),'cut')
    return dict(stamp=yl.digestH(s.encode()),table=q)
def casesA10():
    u=slice10a()
    z=[challenge10a(i)for i in (0,-1,1)]
    rejected=[]
    for data in z:
        xx={y:v for y,sign,w,v in data['table']if w==0 and sign==-1}
        rejected.append([k for k,x,y,s,h in u['measures']if bool(xx[y+2424])!=(s=='done')])
    need(not rejected[0] and 10 in rejected[1]and 0 in rejected[2],'single-pixel mutations')
    return dict(**u,probes=z,wrong=rejected)
if __name__=='__main__':
    a=casesA10()
    print(a['wrong'])
~~~~~~

<a id="src-a10focus-py"></a>
## a10focus.py

[回到本节](README.md)

~~~~~~python
"""Falsifiable tail probes only. Use an authenticated partial red sweep;
discard all packets unusable for a success at the split. Memoize masks by bytes,
not by the names given to experiments."""
from a10roll import *
def focus10(s,mode):
    # Alternative joins, still one-way supersets. The low thirty and
    # two upper bits are sufficient for the controller invariants.
    if not mode:return s
    return chan.inject(s,'    return key;',r'''
    if(day>=106){
        constexpr int FOCUS10=TOKEN;
        bool late=x<=70&&y<=158;
        if((late&&(FOCUS10&1))||(!late&&(FOCUS10&2))){
            // hash as optional split, NOT an equality test.
            K t=a.clk*13+a.jump;
            t=t*11+a.high;
            t=t*2+bool(a.half);
            t=t*3+int(a.leg)+2*int(a.i1)-1;
            t=t*4+bool(a.wr[0])+2*bool(a.wl[0]);
            t=t*4+bool(a.attack)+2*bool(a.refund);
            t=t*3+int(a.r<0)+2*int(a.l<0);
            t=t*3+int(a.d>=0)+int(a.u<=0);
            t=t*77+(14400+int(a.u))/400;
            t=t*81+(14400+int(a.d))/360;
            t=t*15+(a.ay/251);
            t=t*15+(a.by/251);
            if((FOCUS10&8)&&!late){
                t=t*67+clamp((a.l+600)/41,0,66);
                t=t*4+a.ax/901;
                t=t*4+a.bx/901;
            }
            if((FOCUS10&4)&&late){
                t=t*29+clamp((a.l+1000)/70,0,28);
                t=t*8+a.ax/451;t=t*8+a.bx/451;
            }
            t^=t>>27;
            key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(K(uint32_t(t))<<30);
        }
    }
    return key;'''.replace('TOKEN',str(mode)))
def focusCase10(spec):
    mode,opt=spec.split(':')
    n,m,s=lens10(opt)
    return n,m,focus10(s,int(mode))
def tail10(t,mode,prior='irisbb',stop=169):
    v=read(AA10/(prior+'.entry.json'))
    for r in v['stages']:
        if t==r['hi']:break
    else:raise ValueError('missing split')
    blob=AT10/f'live{t}.relay'
    s=AT10/(prior+'.bin')
    need(sh(blob)==r['to'] and sh(s)==v['masks'][prior][1],'frontier and mask')
    n,m,src=focusCase10(str(mode)+':'+v['options'])
    a=bound10(src,True)
    a=chan.inject(a,'    claimed=0;',r'''    claimed=0;
    size_t n=0;
    for(auto &z:src->z){
        K k=z.id;
        if(!z.prev&&liveMask[stamp(X(k),Y(k),phase(k),z.a)]==unsigned(open-1))
            src->z[n++]=z;
    }
    src->z.resize(n);''')
    a=between(a,'    if(support.empty()||parent){','\n}\nvoid early(',r'''    if(exits==1)cout<<"alarm "<<day<<endl;''')
    tic=time.monotonic()
    with tempfile.TemporaryDirectory(dir=AT10)as tmp:
        p=Path(tmp);g=p/'g';g.write_bytes(terrain10().encode());exe=chan.hall.compile(p,a)
        need(sh(g)==v['world'],'room')
        try:tx=wsl(exe,g,str(n),str(m),'0','-',s,str(t+1),str(stop),blob,p/'stay',timeout=365)
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
            log=AT10/f'focus-{mode}-{time.time_ns()}.log'
            log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(log.name,str(ex.stderr)[:121],str(ex.stdout)[-100:],flush=True)
            raise
        rows=rowset10(tx,t,stop)
        h=AT10/f'tail-{prior}-{t}-{mode}-{stop}.out'
        if h.exists():need(tx==h.read_text(),'repeat')
        else:h.write_bytes(tx.encode())
        print(h.name,round(time.monotonic()-tic,1),rows[0][1],sum(r[4]for r in rows),max(max(r[1:5])for r in rows),[v for v in tx.splitlines() if v.startswith('alarm')],tx.splitlines()[-1],flush=True)
if __name__=='__main__':
    t,*args=map(int,sys.argv[1:])
    for mode in args:tail10(t,mode)
~~~~~~

<a id="src-a10fracture-py"></a>
## a10fracture.py

[回到本节](README.md)

~~~~~~python
"""Bounded scalar proof reader. Recolor from scratch; prove that
closing and reopening a layer has not inherited an unearned permission."""
from a10spill import *
def split10run(k,fn,opt,prior,publish,dates,act='read',locked=None):
    n,m,s=fn(opt)
    b=[0,*dates,n]
    need(act in ('read','test','mark') and all(l<r for l,r in zip(b,b[1:])),'segments')
    val=(act=='mark');target=AA10/(k+'.entry.json')
    need(not val or not target.exists(),'archived')
    start=time.monotonic()
    prog=bound10(s,True)
    code=AA10/(k+'.cpp')
    yl.depositH(code,prog.encode(),val)
    trail=[];rows=[];masks={};terms=[]
    with tempfile.TemporaryDirectory(dir=AT10)as temp:
        p=Path(temp);f=p/'g';grid=terrain10();f.write_bytes(grid.encode())
        def sheet(r):
            if not r:return '-'
            file=AA10/(r+'.gz');dst=p/(r+'.bin')
            if r==k and val and not file.exists():
                buf=(AT10/(r+'.bin')).read_bytes()
                file.write_bytes(gzip.compress(buf,compresslevel=2,mtime=0))
            v=gzip.decompress(file.read_bytes())
            dst.write_bytes(v)
            u=list(yl.pagesH(v))
            need(len(u)==n and not u[-1][0],'span')
            masks[r]=[sh(file),sh(dst),sum(y[0]for y in u)]
            if r==prior:
                old=read(AA10/(r+'.entry.json'))
                need(old['masks'][r]==masks[r]and old['world']==sh(f)and old['n']==n and old['summary']['terminal']>0,'prior')
            return dst
        params=[f,str(n),str(m),'0',sheet(k if publish else None),sheet(prior)]
        exe=chan.hall.compile(p,prog) if act!='read'else None
        h=None
        for i,(l,r)in enumerate(zip(b,b[1:])):
            record=AA10/(k+f'-{r}.out')
            incoming=h
            if act=='read':
                tx=record.read_bytes().decode()
                h=read(target)['stages'][i]['to']
            else:
                a=p/f'slot{l}';z=p/f'slot{r}'
                try:tx=wsl(exe,*params,str(l+1),str(r),a,z,timeout=452)
                except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
                    log=AT10/f'rebuild-{k}-{time.time_ns()}.log'
                    log.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
                    print(log.name,str(err.stderr)[:128],str(err.stdout)[-120:],flush=True)
                    raise
            more=rowset10(tx,l,r)
            if act!='read':
                if incoming:
                    need(sh(a)==incoming,'reopened')
                    a.unlink()
                h=None
                if r!=n:
                    with z.open('rb')as v:need(struct.unpack('<II',v.read(8))==(r,more[-1][4]),'frontier')
                    need(z.stat().st_size==8+64*more[-1][4],'stride')
                    h=sh(z)
            need(bool(h)==(r!=n)and (not h or len(h)==64),'edge')
            join10(rows,more)
            last=tx.splitlines()[-1].split()
            need(len(last)==10 and last[::2]==['Cleared','red','tainted','support','terminal'],'last')
            summary=dict(zip(last[::2],map(int,last[1::2]),strict=True))
            terms.append(summary)
            yl.depositH(record,tx.encode(),val)
            t=dict(lo=l+1,hi=r,source=incoming,to=h,first=more[0][1],last=more[-1][4],counts=summary,receipt=sh(record))
            if exe:print(k,l+1,r,round(time.monotonic()-start,1),t['last'],summary['Cleared'],summary['terminal'],flush=True)
            trail.append(t)
    summary={name:sum(w[name]for w in terms)for name in terms[0]}
    packed='\n'.join(' '.join(map(str,z))+' 'for z in rows)+'\n'+' '.join(a+' '+str(v)for a,v in summary.items())+'\n'
    d=b9.decodeP(k,n,s,m,prior,masks,prog,grid,packed,publish)
    need(bool(d['summary']['terminal'])==bool(publish)and d['peak'] and d['summary']==summary,'expected')
    d.update(options=opt,roots=rows[0][1],layers=sum(v[4]for v in rows),stages=trail)
    f=AA10/(k+'.out')
    if val and publish:need(rows==b9.stripH(k,(AT10/(k+'.out')).read_text()),'both traversals')
    if locked:
        ref=read(AA10/(locked+'.entry.json'))
        need(rows==b9.stripH(locked,(AA10/(locked+'.out')).read_text())and d['summary']==ref['summary'],'locked monolithic')
    yl.depositH(f,packed.encode(),val)
    yl.keep(target,d,val)
    return d
def short10(act):
    return split10run('ladder',loft10,'45.6.0.3.0',None,False,[11,21,38],act,'low')
if __name__=='__main__':
    print(short10(sys.argv[1])['summary'])
~~~~~~

<a id="src-a10grain-py"></a>
## a10grain.py

[回到本节](README.md)

~~~~~~python
"""Favor distinct value queries rather than rebuild the uniform key at
each layer. Sectors not active in a query keep all actions and coarse joins."""
from a10spike import *
from a10charge import once10
def habits10(tag):
    # Core: distinguish live momentum from a deposit, retain clock at tall
    # collisions, and varjump life where speed can still change the price.
    base=r'''
    flags|=1+2;
    int west=max(int(a.l),int(a.wl[0]));
    bool climb=x<=68&&y<158;
    bool low=(x<=142&&y>=108);
    bool fall=(x<229&&x>=92&&y<=157);
    bool ridge=(x>=226&&y<140);
    bool porch=day<=44&&x>=145;
    (void)channel;(void)west;(void)climb;(void)low;(void)fall;(void)ridge;(void)porch;
'''
    if tag&1:base+=r'''
    if(porch){
        flags|=128+8+256;
        if(day<=26){flags|=4096+16;key|=K(a.high)<<58;}
        if(channel>540)flags|=32;
        if(x>172)key|=K(bool(a.grace))<<61;
    }'''
    if tag&2:base+=r'''
    if(ridge){
        flags|=16+256+8+128;
        key|=K(a.high)<<58;
        if(day>=46&&west>=780){
            key|=K(min(51,1+(west-780)/45))<<49;
            key|=K(a.d>=0)<<47;
        }
        if(west>=780||y<100)flags|=4;
        if(x>=248&&x<=279)flags|=4096;
    }'''
    if tag&4:base+=r'''
    if(fall||low){
        flags|=16+8+128+4;
        key|=K(a.high)<<58;
        if(west>=540)key|=K(min(63,1+(west-540)/42))<<49;
        if(west||a.wl[0])key|=K(a.l>=0)<<57;
        if(y>104)flags|=256+4096;
    }'''
    if tag&8:base+=r'''
    if(climb){
        flags|=16+8+128+256;
        key|=K(a.high)<<58;
        if(!low)key|=K(a.ay/600)<<49;
        if(y<=106)flags|=4096;
    }'''
    if tag&16:base+=r'''
    if((fall||ridge)&&west>=780&&a.u>=0){
        key|=K(a.jump>4)<<61;
        key|=K(a.wl[0]>a.l)<<57;
        if(west>=1300)flags|=4096;
    }
    if(x<=218&&y>=70&&y<=190&&a.l>=700&&a.d>4000)
        key|=K(min(26,(a.d-4000)/400))<<42;
    '''
    if tag&32:base+=r'''
    if(day<=66&&x>=207&&x<=246){
        flags|=8+128+256+16;
        if(channel>=630)flags|=32;
        key|=K(a.high)<<58;
    }'''
    if tag&64:base+=r'''
    if(fall||ridge||low){
        key|=K(bool(a.refund))<<56;
        key|=K(a.d>=0)<<47;
        if(x>220&&a.attack)key|=K(a.ay/900)<<34;
        if(y<88&&day>=48)key|=K(a.jump>8)<<55;
    }'''
    return base+'\n'
def grain10(plan):
    value,act,grid,*args=map(int,plan.split('.'))
    s=room10(f'{value}.0.46.3')[2]
    su.rules['arch'+str(grid)]=habits10(grid)
    s=su.pcode(s,'arch'+str(grid))
    if act&1:s=right10(s)
    if act&2:s=coupons10(s,5)
    if act&4:s=once10(s)
    return value,(args+[64])[0],s
if __name__=='__main__':run10(sys.argv[1:],grain10)
~~~~~~

<a id="src-a10island-py"></a>
## a10island.py

[回到本节](README.md)

~~~~~~python
"""Scope of the first transfer over the east ridge.
What budget buys a high crossing with a usable westward impulse?"""
from a10pay import *
def sideA(s):
    # An upper bound in signed chart units only; east/north powers
    # are recorded on the same day as the crossing, never earlier.
    return chan.inject(s,'    if(x>=228&&g>=2344)census(0,317-x);',r'''    if(x<=227&&(x<148||g>=2267)){
        int west=max(int(a.l),int(a.wl[0]));
        census(0,317-x);census(1,g);census(2,y);
        census(3,west+1);
        if(a.charged)census(4,west+1);
        if(a.mark)census(5,west+1);
        if(a.d>0)census(6,west+1);
        if(q<=C&&a.charged)census(7,west+1);
        if(q==S)census(8,west+1);
        if(g>=2350)census(9,west+1);
        return;
    }
    ''').replace('    if(x<=164&&g>=2296)census(1,317-x);','    /* eastern approach */')
def wallA(spec):
    day,full=spec.split('/',1)
    n,m,s=room10(full)
    s=sideA(s)
    s=between(s,'    if(x<=164&&x>=100&&g<=2283)census(2,317-x);','    trans[2]++;','')
    # Keep the original full budget during height checks, end the
    # diagnostic after the date of interest.
    s=chan.inject(s,'    const int n=stopAt-day;',f'    const int n={n}-day;')
    need('min(f,zone)'in s and 'zone=0'in s,'no early screens')
    return int(day),m,s
def showA(k):
    rows=b9.stripH(k,(AT10/(k+'.out')).read_text())
    for j in rows:
        if j[5]:print(k,j[0],317-j[5],j[6],2424-j[7],*[(z-1)//6 if z else '-' for z in j[8:15]],flush=True)
if __name__=='__main__':
    for entry in sys.argv[1:]:
        if ':'in entry:stage10(entry,wallA)
        showA(entry.split(':')[0])
~~~~~~

<a id="src-a10lease-py"></a>
## a10lease.py

[回到本节](README.md)

~~~~~~python
"""Single-use velocity setters. Retain the option to decline at every
read; consumption is separate from still facing an as yet unresolved wall.
Use signs as exact key fields, NEVER take componentwise max of two enums."""
from a10room import *
def coupons10(s,law):
    c=chan.inject
    # Only applicable without springs/changing blocks.
    need('inline bool bouncing(int,int){return false;}'in s,'no spring')
    if law&1:
        s=c(s,'void bank(int x,int y,int q,Sky b){',r'''void afterRefund(int x,int y,int q,Sky b);
void bank(int x,int y,int q,Sky b){
    if(b.refund){
        int sig=b.refund>>4;
        if(sig!=2){auto r=b;r.refund=0;r.vx(130*XS);afterRefund(x,y,q,r);}
        if(sig!=1){auto l=b;l.refund=0;l.vx(-130*XS);afterRefund(x,y,q,l);}
        b.refund=(b.refund&15)>1?b.refund-1:0;
    }
    afterRefund(x,y,q,b);
}
void afterRefund(int x,int y,int q,Sky b){''')
        s=c(s,'    if(b.refund)b.reverse(130*XS);\n    b.refund=dec(b.refund);','    /* paid before retention */')
    if law&2:
        need(law&1 and 'flags|=4096' not in s and '4096+' not in s and
            'flags|=256+4096'not in s,'reserve 55/56')
        # 1: restore to the right, 2: to the left. Raw 12 at an
        # entrance / ambiguous climbing grip still covers both.
        s=c(s,'z=b;z.i1=shortWall;z.refund=12;','z=b;z.i1=shortWall;z.refund=12+(k?32:16);')
        s=c(s,'z=active;z.i1=shortWall;z.refund=12;','z=active;z.i1=shortWall;z.refund=12+(k?32:16);')
        # Move the one standC key out of the way. For law 2 restrict
        # to base mode / 64 before generating a program.
        s=c(s,'    return key;',r'''    key|=K(a.refund>>4)<<55;
    return key;''')
        s=c(s,'req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");',
            'req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk)&&(a.refund>>4)==(b.a.refund>>4),"projection");') if '"projection"'in s else s
    if law&4:
        s=c(s,'    if(b.hop){\n        b.reverse(100*XS);\n        if(!t.can1[0]&&!t.can1[1])b.hop=0;\n    }',
          r'''    if(b.hop){
        for(int sign:{1,-1}){
            Sky h=b;h.hop=0;h.vx(sign*100*XS);
            afterHop(x,y,q,h);
        }
        // A merged packet may not have any pending write, and
        // an actual opposite sign/downfall cancels without changing vx.
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    afterHop(x,y,q,b);
}
void afterHop(int x,int y,int q,Sky b){
    use(b);auto&t=at(x,y);''')
        s=c(s,'void bank(int x,int y,int q,Sky b){',
            'void afterHop(int x,int y,int q,Sky b);\nvoid bank(int x,int y,int q,Sky b){')
    if law&8:
        s=c(s,'    return key;',r'''    key|=K(bool(a.refund))<<52;
    key|=K(bool(a.hop))<<53;
    return key;''')
    return s
def setting10(plan):
    mask,a=plan.split('/',1);mask=int(mask)
    n,m,s=room10(a)
    if mask&2:need(a.split('.')[1]=='0'and m in(0,64),'no overlap')
    return n,m,coupons10(s,mask)
if __name__=='__main__':run10(sys.argv[1:],setting10)
~~~~~~

<a id="src-a10lens-py"></a>
## a10lens.py

[回到本节](README.md)

~~~~~~python
"""Exact last-ascent socket keys. Use the controller's high bits as
a mixed-radix classroom at only the already screened part of the route.
Key collisions outside never delete an action; exact bits remain exact."""
from a10fracture import *
def optic10(s,laws):
    insert=''
    if laws&1:
        insert+=r'''
    if(x<=70&&y<=158){
        K k=a.high;
        k=k*12+a.jump;
        k=k*2+bool(a.half);
        k=k*13+a.clk;
        k=k*2+bool(a.attack);
        k=k*3+int(a.d>=0)+int(a.u<=0);
        k=k*3+int(a.leg)+2*int(a.i1)-1;
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+int(a.r<0)+2*int(a.l<0);
        k=k*19+(a.ay/200);
        k=k*2+bool(a.hop);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(k<<30);
        req(k<(K(1)<<32),"western key");
    }'''
    if laws&2:
        insert+=r'''
    if(x>=67&&x<=141&&y>=119){
        K k=a.clk;
        k=k*2+bool(a.attack);
        k=k*3+int(a.leg)+2*int(a.i1)-1;
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*21+clamp(a.d/720,0,20);
        k=k*19+a.ay/200;
        k=k*34+clamp(1+(a.l-900)/48,0,33);
        k=k*2+bool(a.high);
        k=k*2+bool(a.jump);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(k<<30);
        req(k<(K(1)<<32),"throat key");
    }'''
    if laws&4:
        insert+=r'''
    if(x>=130&&x<=243&&y<=128&&day>=64){
        K k=a.clk;
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*11+clamp(a.d/1440,0,10);
        k=k*2+bool(a.attack);
        k=k*4+(a.i1?2:0)+(a.leg?1:0);
        k=k*70+clamp(1+(a.l-660)/29,0,69);
        k=k*4+(a.ay/901);
        k=k*5+min(4,a.jump/3);
        k=k*2+int(a.high!=0);
        k=k*3+clamp((int(a.ax)+1)/1201,0,2);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(k<<30);
        req(k<(K(1)<<32),"return key");
    }'''
    if laws&8:
        insert+=r'''
    if(x>224&&y<121&&day>=51){
        K k=a.clk;
        k=k*3+(a.r<0)+2*(a.l<0);
        k=k*4+bool(a.wr[0])+2*bool(a.wl[0]);
        k=k*3+int(a.leg)+2*int(a.i1)-1;
        k=k*3+(a.d>=0)+(a.u<=0);
        k=k*2+bool(a.attack);
        k=k*2+bool(a.jump);
        k=k*15+a.high;
        k=k*48+clamp(1+(a.l-780)/37,0,47);
        k=k*6+(a.ay/601);
        k=k*6+(a.bx/601);
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|(k<<30);
        req(k<(K(1)<<32),"eastern key");
    }'''
    return chan.inject(s,'    return key;',insert+'\n    return key;')
def lens10(spec):
    tag,grid=spec.split('/')
    n,m,s=grain10(grid)
    return n,m,optic10(s,int(tag))
def splitPilot10(name,params,mask,f=grain10,cut=(22,39,54,69,88,105,119,138)):
    return trial10path(name,params,mask,f,cut)
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,params,mask=a.split(':')
        splitPilot10(k,params,mask,lens10)
~~~~~~

<a id="src-a10loft-py"></a>
## a10loft.py

[回到本节](README.md)

~~~~~~python
"""Reopen at the LAST upward curtain of the western shaft, independently
of how often the player may have dived back through the hole. Grant a
larger set of initial resources than any payment ever requires."""
from a10base import *
HEAD10=r'''constexpr char entryType='Y';
void launch(){
    blank=false;
    for(int x=44;x<=68;x++)for(int y=153;y<=157;y++){
        if(rock(x,y))continue;
        Sky a{};a.either();a.charged=1;a.freeX();a.freeY();
        a.fresh(HI);
        for(int j=0;j<4;j++)a.wr[j]=a.wl[j]=HI;
        a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;a.grace=5;
        a.clk=12;a.jump=a.half=11;a.high=14;a.kick=0;
        a.u=170*YS;a.d=240*YS;
        for(int k=0;k<2;k++){
            a.mark=k;
            if(TYPES&1){
                src->put(address(x,y,N,a,0),a,0);
                src->put(address(x,y,C,a,0),a,0);
            }
        }
        if(!(TYPES&2))continue;
        a.vy(0);a.mark=0;a.clk=0;
        a.charged=REFUND;
        src->put(address(x,y,F,a,0),a,0);
        for(int r=1;r<=10;r++){
            auto b=a;b.clk=r;
            src->put(address(x,y,R,b,0),b,0);
            src->put(address(x,y,L,b,0),b,0);
            b.u=170*YS;b.d=0;
            src->put(address(x,y,B,b,0),b,0);
            b.u=0;b.d=170*YS;b.mark=1;
            src->put(address(x,y,S,b,0),b,0);
            b.mark=0;b.vx(0);b.zap();
            b.d=240*YS;
            src->put(address(x,y,D,b,0),b,0);
            b.vy(240*YS);src->put(address(x,y,U,b,0),b,0);
            b.vy(0);src->put(address(x,y,T,b,0),b,0);
        }
    }
}
'''
def loft10(arg):
    n,form,code,kind,mode=map(int,arg.split('.'))
    s=w10(section10(n,kind=3,mode=mode).source)
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',
        HEAD10.replace('TYPES',str(kind)).replace('REFUND',str(int(not(form&1)))))
    s=chan.inject(s,'    if(y>232)return;',r'''    if(y>157||x>68)return;''')
    s=Gates10.alt(s)
    s=chan.inject(s,'    const int g=2424-y;',r'''    const int g=2424-y;
    if((2410-g)*1000>4001*(stopAt-day)+21000)return;''')
    if code&1:s=chan.inject(s,'    return key;',r'''    key|=K(a.high)<<58;
    key|=K(a.jump)<<49;
    key|=K(a.d>=0)<<47;
    return key;''')
    if code&2:s=chan.inject(s,'    return key;',r'''    key|=K((a.u+14400)/480)<<33;
    key|=K(a.ay/600)<<53;
    return key;''')
    if code&4:s=chan.inject(s,'    return key;',r'''    key|=K(bool(a.half))<<61;
    key|=K(a.leg)<<55;
    key|=K(a.clk)<<38;
    return key;''')
    if form&2:
        s=chan.inject(s,'            b.u=170*YS;b.d=0;', '            b.charged=0;b.u=170*YS;b.d=0;')
        s=chan.inject(s,'            b.u=0;b.d=170*YS;', '            b.charged=1;b.u=0;b.d=170*YS;')
        s=chan.inject(s,'            b.vy(240*YS);src->put','            b.charged=0;b.vy(240*YS);src->put')
        s=chan.inject(s,'            b.vy(0);src->put','            b.charged=1;b.vy(0);src->put')
    if form&4:
        s=chan.inject(s,'a.charged=1;\n        src->put(address(x,y,F,a,0),a,0);','a.charged=0;\n        src->put(address(x,y,F,a,0),a,0);a.charged=1;')
    return n,mode,s
if __name__=='__main__':run10(sys.argv[1:],loft10)
~~~~~~

<a id="src-a10partial-py"></a>
## a10partial.py

[回到本节](README.md)

~~~~~~python
"""Authenticated replay of a single red interval for diagnostics."""
from a10roll import *
def partial10(k,l,r):
    v=read(AA10/(k+'.entry.json'))
    a=AT10/f'live{l}.relay';b=AT10/f'live{r}.relay'
    item=next(t for t in v['stages']if t['lo']==l+1 and t['hi']==r)
    need(not b.exists()and sh(a)==item['source'],'start')
    f,s,p,u,d=stageNames10()[k];n,m,src=f(s)
    prog=bound10(src,True)
    grid=terrain10()
    claim=AT10/(k+'.bin');prior=AT10/(p+'.bin')
    need(sh(claim)==v['masks'][k][1] and sh(prior)==v['masks'][p][1] and
        prog.encode()==(AA10/(k+'.cpp')).read_bytes(),'original recurrence')
    with tempfile.TemporaryDirectory(dir=AT10)as tmp:
        t=Path(tmp);exe=chan.hall.compile(t,prog)
        x=t/'g';x.write_bytes(grid.encode());need(sh(x)==v['world'],'base')
        raw=wsl(exe,x,str(n),str(m),'0',claim,prior,str(l+1),str(r),a,t/'out',timeout=452)
        need(sh(t/'out')==item['to']and yl.digestH(raw.encode())==item['receipt'],'relay')
        (t/'out').rename(b)
    print(k,l,r,sh(b))
if __name__=='__main__':partial10('irisbb',88,105)
~~~~~~

<a id="src-a10pay-py"></a>
## a10pay.py

[回到本节](README.md)

~~~~~~python
"""Pay an untrusted proposal with forward bad-color propagation on every arc.
No result depends on a frozen movie inheriting its simulated player state."""
from a10charge import *
from a10tier import throat10
def catalog10():
    from a10grain import grain10
    return dict(
        low=(loft10,'45.6.0.3.0',None,0),
        startR=(room10,'143.0.46.4',None,0),
        mistb=(room10,'169.0.46.3',None,1),
        velvetb=(room10,'169.s.46.3','mistb',1),
        ribb=(room10,'169.r.46.3','velvetb',1),
        weaveb=(room10,'169.c.46.3','ribb',1),
        silverb=(room10,'169.w.46.3','weaveb',1),
        alpineb=(grain10,'169.1.15','silverb',1),
    )
def payment10(k,role,labels=catalog10):
    f,options,prior,publish=labels()[k]
    n,m,s=f(options);world=terrain10()
    scalar=yl.redH(s)
    need(role in ('read','test','mark'),'option')
    write=role=='mark'
    seal=AA10/(k+'.entry.json')
    need(not write or not seal.exists(),'committed '+k)
    path=AA10/(k+'.cpp')
    out=AA10/(k+'.out')
    yl.depositH(path,scalar.encode(),write)
    masks={}
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(dir=AT10)as tmp:
        p=Path(tmp);g=p/'g';g.write_bytes(world.encode())
        def attach(t):
            if not t:return '-'
            src=AA10/(t+'.gz')
            if write and k==t and not src.is_file():
                src.write_bytes(gzip.compress((AT10/(k+'.bin')).read_bytes(),compresslevel=2,mtime=0))
            raw=gzip.decompress(src.read_bytes())
            c=p/(t+'.map');c.write_bytes(raw)
            b=list(yl.pagesH(raw))
            need(len(b)==n and b[-1][0]==0,'labels '+k)
            masks[t]=[sh(src),sh(c),sum(a[0]for a in b)]
            if t==prior:
                v=read(AA10/(t+'.entry.json'))
                need(v['n']==n and v['world']==sh(g) and v['masks'][t]==masks[t] and
                  v['summary']['terminal']>0,'parent '+k)
            return c
        params=[g,str(n),str(m),'0',attach(k if publish else None),attach(prior)]
        if role=='read':raw=out.read_bytes().decode()
        else:
            try:
                exe=chan.hall.compile(p,scalar)
                raw=wsl(exe,*params,timeout=508)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
                log=AT10/f'emit-{k}-{time.time_ns()}.log'
                log.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
                print(log.name,str(exc.stderr)[:120],str(exc.stdout)[-134:],flush=True)
                raise
    obj=b9.decodeP(k,n,s,m,prior,masks,scalar,world,raw,publish)
    need(obj['peak']>0 and bool(publish)==bool(obj['summary']['terminal']),'alarm')
    rows=b9.stripH(k,raw)
    need(all(a[4]==b[1]for a,b in zip(rows,rows[1:]))and all(min(t)>=0 for t in rows),'continuity')
    if write and publish:
        need(rows==b9.stripH(k,(AT10/(k+'.out')).read_text()),'scalar directions')
    obj.update(options=options,roots=rows[0][1],layers=sum(v[4]for v in rows))
    yl.depositH(out,raw.encode(),write)
    yl.keep(seal,obj,write)
    if role!='read':print(k,round(time.monotonic()-t0,2),obj['summary']['Cleared'],obj['peak'],obj['summary']['terminal'],flush=True)
    return obj
if __name__=='__main__':
    mode,*args=sys.argv[1:]
    for name in args:payment10(name,mode)
~~~~~~

<a id="src-a10probe-py"></a>
## a10probe.py

[回到本节](README.md)

~~~~~~python
"""A cheap falsification at the portal before rebuilding larger tables.
The zero input and three neighboring roots are genuine chapter-prefix continuations."""
from a10grain import *
import weft10 as w10ref
def real10a():
    g=qbase.g;m=b9.m
    batch=['1','1,R','1,L','1,G','1,J']
    origins=list(m.bat('10a',[dict(inputs=[v],time=True,player=True)for v in batch]))
    enter=g.join(g.ROW[:15],enter_after_last=True)
    direct=g.runs([dict(inputs=enter+[q],stop_on_room=False,time=True,player=True)for q in batch])
    data=[]
    for a,u,v in zip(batch,origins,direct,strict=True):
        need(len(u['frames'])==1 and len(v['frames'])==1+len(g.sim.expand(enter)) and
            u['frames']==v['frames'][-1:]and v['time']==2073*170000,'actual origin')
        need(u['player']['hopWaitX']==0 and v['player']['hopWaitX']==0,'no current lease')
        data.append([a,u['frames'][0]])
    need(data[0]==['1',[3146,3815,-2198.75,0,-105,'Normal',1,0]],'first')
    return dict(controls=data,states=[sh(g.START),sh(m.game('10a'))],time=2073,scene='10a')
def gate10a(s):
    s=chan.inject(s,'for(int x=148;x<=164;x++){','for(int x=151;x<=151;x++){')
    return chan.inject(s,'        drive();',r'''        drive();
        if(day==1){
            size_t one=0,same=0;
            for(auto &b:dst->z){
                auto a=b.a;
                if(X(b.id)==151&&Y(b.id)==225&&phase(b.id)==N&&a.charged){
                    same++;
                    if(a.ax>=1800&&a.bx>=1800&&a.u>=6300&&a.d>=-6300&&a.r>=0&&a.l>=0&&a.ay>=900&&a.by>=2700)one++;
                }
            }
            cout<<src->z.size()<<" "<<dst->z.size()<<" "<<same<<" "<<one<<endl;
            return 0;
        }''')
def models10a():
    # Reconstruct old *proposer* precisely. Never a premise of any lower price.
    a=(A10/'a10lease.py').read_text(encoding='utf8')
    i=a.index('        // A merged packet')
    j=a.index('\n    }\n    afterHop',i)
    bad=a[:i]+'        if(!t.can1[0]&&!t.can1[1])return;'+a[j:]
    need(bad==(AT10/'lease-before.py').read_text(encoding='utf8'),'saved sample')
    n,m,current=setting10('5/169.0.46.3')
    i=current.index('        // A merged packet')
    j=current.index('\n    }\n    afterHop',i)
    old=current[:i]+'        if(!t.can1[0]&&!t.can1[1])return;'+current[j:]
    return [('greedy',old),('guarded',current),('generous',room10('169.0.46.3')[2])]
def replay10a():
    live=real10a()
    profiles={}
    for k,s in models10a():
        tool=gate10a(s)
        with tempfile.TemporaryDirectory(dir=AT10)as tmp:
            t=Path(tmp);f=t/'a';f.write_bytes(terrain10().encode())
            lines=wsl(chan.hall.compile(t,tool),f,'169','64','0','-','-')
        a=list(map(int,lines.split()))
        need(len(a)==4 and a[0]==4 and (a[-1]>0)==(k!='greedy'),'zero coverage '+k+' '+lines)
        profiles[k]=dict(code=yl.digestH(tool.encode()),read=a)
    need(sh(AT10/'oneA.out')==sh(AT10/'otherA.out'),'matching original scope')
    return dict(real=live,models=profiles)
if __name__=='__main__':print(replay10a())
~~~~~~

<a id="src-a10rearm-py"></a>
## a10rearm.py

[回到本节](README.md)

~~~~~~python
"""Controlled intervention: grant the very same optional permit but
allow reuse. The historical bit is left in the address; no partition removed."""
import a10base
from a10roll import *
def experiment10(a):
    f,options,prior,pub,cuts=stageNames10()['dew']
    n,m,s=f(options)
    w=read(AA10/'dew.entry.json')
    need(not pub and n==169 and prior=='irisbb','design')
    program=bound10(s,True)
    # Leave every bit and every branch intact; vary eligibility only.
    alt=chan.inject(program,'&&!a.charged&&!(a.kick&128)){','&&!a.charged&&true){')
    alt=between(alt,'    if(support.empty()||parent){','\n}\nvoid early(',r'''    if(exits==1)cout<<"Alarm "<<day<<endl;''')
    need(yl.digestH(program.encode())==w['code'],'control')
    code=AA10/'rearm.cpp'
    new=a=='mark'
    need(not new or not code.exists(),'archive challenge')
    yl.depositH(code,alt.encode(),new)
    legs=[];out=[];previous=None;alarms=[]
    with tempfile.TemporaryDirectory(dir=AT10)as u:
        d=Path(u);g=d/'g';g.write_bytes(terrain10().encode());p=d/'only'
        p.write_bytes(gzip.decompress((AA10/'irisbb.gz').read_bytes()))
        need(sh(p)==w['masks']['irisbb'][1] and sh(g)==w['world'],'prior')
        exe=chan.hall.compile(d,alt)if a!='read'else None
        for j,b in enumerate(w['stages']):
            lo=b['lo'];hi=b['hi'];h=AA10/f'rearm-{hi}.txt'
            if exe:
                t=time.monotonic()
                try:raw=wsl(exe,g,str(n),str(m),'0','-',p,str(lo),str(hi),d/f'x{j}',d/f'x{j+1}',timeout=390)
                except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as err:
                    (AT10/f'rearm-exception-{time.time_ns()}.log').write_text(str(err.stdout)+'\n'+str(err.stderr),encoding='utf8')
                    raise
                if j:need(previous==sh(d/f'x{j}'),'incoming')
                previous=None if hi==n else sh(d/f'x{j+1}')
                raw+='link '+str(previous)+'\n'
                yl.depositH(h,raw.encode(),new)
                print('rearmed',hi,round(time.monotonic()-t,1),raw.splitlines()[-2],flush=True)
            raw=h.read_bytes().decode()
            need(raw.splitlines()[-1].startswith('link '),'link')
            v=raw.splitlines()[-2].split()
            need(v[::2]==['Cleared','red','tainted','support','terminal']and v[3:8:2]==['0']*3,'unconstrained')
            alarms.extend([int(x.split()[1])for x in raw.splitlines()if x.startswith('Alarm ')])
            z=rowset10(raw,lo-1,hi)
            join10(out,z)
            legs.append([lo,hi,sh(h),int(v[1]),int(v[-1])])
    base=b9.stripH('dew',(AA10/'dew.out').read_text())
    first=next((j for j,v in enumerate(out,1)if v!=base[j-1]),0)
    need(first>30 and first<120,'pre-contact agreement')
    return dict(source=sh(code),legs=legs,first=first,alarms=alarms,terminal=sum(r[-1]for r in legs))
if __name__=='__main__':
    print(experiment10(sys.argv[1])['alarms'])
~~~~~~

<a id="src-a10roll-py"></a>
## a10roll.py

[回到本节](README.md)

~~~~~~python
"""Parallel proposal/forward comparison uses no empirical player states."""
from a10lens import *
SET10=(22,39,54,69,88,105,119,138)
def stageNames10():
    return {
      'rimeb':(grain10,'169.1.63','alpineb',True,(22,39,54,69,88,115)),
      'irisbb':(lens10,'7/169.1.63','rimeb',True,SET10),
      'dew':(lens10,'7/169.5.15','irisbb',False,SET10),
    }
def item10(k,a):
    f,s,p,u,d=stageNames10()[k]
    return split10run(k,f,s,p,u,d,a)
if __name__=='__main__':
    a,*ks=sys.argv[1:]
    for k in ks:print(item10(k,a)['summary'],flush=True)
~~~~~~

<a id="src-a10room-py"></a>
## a10room.py

[回到本节](README.md)

~~~~~~python
"""Install a lower price for the last ascent; every pre-ascent
relaxation has to include that action time on the SAME successful trace."""
from a10loft import *
def rise10(s,n):
    inc=n-38
    need(0<=inc<=16,'clock edge')
    c=chan.inject
    s=c(s,'        if(n<38)return;',f'        if(n<{n})return;')
    s=c(s,'        if(n<wet[g-2192]+37)return;',f'        if(n<wet[g-2192]+{n-1})return;')
    s=c(s,'            if(n<one[q1][g-2192]+52)return;',f'            if(n<one[q1][g-2192]+{52+inc})return;')
    s=c(s,'        int k=n-37;',f'        int k=n-{n-1};')
    s=c(s,'    if(x>=84){',f'''    if((x>68||g<2267)&&n<={n})return;
    if(x>=84){{''')
    return s
def adapt10(s,f):
    # Split only in those sectors where the optimization can use
    # up an unopened dash. Do not change the gesture language.
    if f&1:s=chan.inject(s,'    return key;',r'''    if(x>222&&y<=142){
        key|=K(bool(a.attack))<<48;
        key|=K(bool(a.wl[0]))<<33;
        key|=K(a.d>=0)<<47;
        key|=K(a.jump>0)<<37;
    }
    return key;''')
    if f&2:s=chan.inject(s,'    return key;',r'''    if(x<=128&&day>=82){
        key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
        key|=K(a.high)<<58;
        key|=K(bool(a.attack))<<48;
        key|=K(a.ay/900)<<49;
    }
    return key;''')
    if f&4:s=chan.inject(s,'    return key;',r'''    if(x>=145&&day<43){
        key|=K(a.d>=0)<<47;
        key|=K(bool(a.attack))<<48;
        key|=K(bool(a.jump))<<37;
        key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    }
    return key;''')
    return s
def room10(spec):
    n,k,h,kind,*args=spec.split('.')
    n=int(n);kind=int(kind);h=int(h)
    mode,bits=((list(map(int,args)))+[0,64])[:2]
    base='-'if k[0]=='0'else {'s':'silk10','r':'rib10','c':'loom_d','w':'stitch10'}[k[0]]
    z=ascend10(n,kind,bits,key=None if base=='-'else base,
            mut=collar if kind in [1,2,3]else None)
    s=w10(z.source)
    s=adapt10(rise10(Gates10.alt(s),h),mode)
    return n,bits,s
if __name__=='__main__':run10(sys.argv[1:],room10)
~~~~~~

<a id="src-a10spike-py"></a>
## a10spike.py

[回到本节](README.md)

~~~~~~python
"""Is the price of crossing being computed using a stationary grab on
the front of the side spike? Only post-motion collision, not distance."""
from a10lease import *
def right10(s):
    # 10a only: the one 16px Right at X=3896, Y=-2344.
    # In an ambiguous tall-only collision do NOT trim the short body's west
    # speed; if both postures overlap, the same sign condition applies.
    return chan.inject(s,'    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}',r'''    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    if(x>=229&&x<=238&&y>=83&&y<=106){
        if(a.r<=0||q==F){
            if(y<=101||!a.i1)return;
            a.leg=0;
        }else if(y<=101||!a.i1)a.l=cl(a.l,0);
    }''')
def spiny10(arg):
    f,spec=arg.split('/',1);f=int(f)
    n,m,s=room10(spec)
    if f:s=coupons10(s,f)
    return n,m,right10(s)
if __name__=='__main__':run10(sys.argv[1:],spiny10)
~~~~~~

<a id="src-a10spill-py"></a>
## a10spill.py

[回到本节](README.md)

~~~~~~python
"""Short transactions for long static proofs. Transfer all 64-byte
records. The untrusted proposal can stream its own reverse DAG to temporary
storage. The proof path NEVER reads that DAG, only the suggested sets."""
from a10grain import *
import shutil
SPILL10=r'''
string root10;
template<class V>void store10(ofstream& f,const V& v){
    uint64_t n=v.size();
    f.write((char*)&n,8);f.write((char*)v.data(),n*sizeof(typename V::value_type));
}
template<class V>void read10(ifstream& f,V& v){
    uint64_t n;f.read((char*)&n,8);req(f.good()&&n<(1ULL<<32),"bad field");
    v.resize(n);f.read((char*)v.data(),n*sizeof(typename V::value_type));req(f.good(),"restore arc");
}
void spill(int t){
    auto &q=dag[t];ofstream f(root10+".shard"+to_string(t),ios::binary);
    req(f.good(),"open shard");store10(f,q.plane);
    for(auto &v:q.edge){store10(f,v.start);store10(f,v.wide);store10(f,v.link.v);}
    f.close();req(f.good(),"close shard");q=Layer{};
}
void load10(int t){
    auto &q=dag[t];ifstream f(root10+".shard"+to_string(t),ios::binary);
    req(f.good(),"missing shard");read10(f,q.plane);
    for(auto &v:q.edge){read10(f,v.start);read10(f,v.wide);read10(f,v.link.v);}
    req(f.peek()==EOF,"arc boundary");
}
'''
ENTRY10=r'''    int open=atoi(argv[7]),close=atoi(argv[8]);
    req(open>=1&&open<=close&&close<=stopAt,"span");
    static_assert(sizeof(Spot)==64 && has_unique_object_representations_v<Spot>);
    if(open!=1){
        ifstream restore(argv[9],ios::binary);
        uint32_t start[2];restore.read((char*)start,8);
        req(restore.good()&&start[0]+1==unsigned(open)&&start[1]<32000000,"intake");
        src->wipe();src->z.resize(start[1]);
        restore.read((char*)src->z.data(),sizeof(Spot)*start[1]);req(restore.good()&&restore.peek()==EOF,"checkpoint");
    }
'''
FINAL10=r'''    if(close!=stopAt){
        ofstream f(argv[10],ios::binary);
        uint32_t dest[2]={unsigned(close),unsigned(src->z.size())};
        f.write((char*)dest,8);f.write((char*)src->z.data(),sizeof(Spot)*dest[1]);f.close();
        req(f.good(),"checkpoint write");
    }
'''
def bound10(src,check):
    c=chan.inject
    need('void launch()'in src and 'openDay(*src);'in src and '50000' not in src[:20],'static')
    s=yl.redH(src)if check else src
    s=c(s,'    Tank u,v;src=&u;dst=&v;launch();',r'''    req(argc==11,"staging");Tank u,v;src=&u;dst=&v;
    if(atoi(argv[7])==1)launch();''')
    # masks(): read old days in lockstep, but don't count them twice.
    steps=('    for(day=1;day<open;day++)masks();\n    claimed=0;\n'if check
        else '    root10=argv[1];req(recordArcs&&!history,"tape");\n    for(day=1;day<open;day++)selectDay();\n')
    s=c(s,'    for(day=1;day<=stopAt;day++){',ENTRY10+steps+'    for(day=open;day<=close;day++){')
    if check:
        s=c(s,'    if(!support.empty()){\n        uint32_t tail=',FINAL10+'''    if(close==stopAt&&!support.empty()){
        uint32_t tail=''')
    else:
        s=c(s,'void finishArcs(size_t end){',SPILL10+'void finishArcs(size_t end){')
        s=c(s,'        auto &z=dag[t];','        load10(t);auto &z=dag[t];')
        s=c(s,'        if(dst->z.empty()&&!recordArcs)break;','        spill(day);')
        s=c(s,'    if(recordArcs)finishArcs(src->z.size());',FINAL10+'    if(close==stopAt)finishArcs(src->z.size());')
    return s
def rowset10(text,l,r):
    b=[list(map(int,t.split()))for t in text.splitlines()if t and t[0].isdigit()]
    need([q[0]for q in b]==list(range(l+1,r+1)) and all(len(q)==20 for q in b),'dates')
    return b
def join10(rows,more):
    previous=rows[-1][15:]if rows else [0]*5
    for z in more:
        if rows:need(rows[-1][4]==z[1],'resume')
        z[15:]=[u+v for u,v in zip(previous,z[15:],strict=True)]
        rows.append(z)
def trial10path(k,options,prior,fn,dates,repeat=False):
    n,m,src=fn(options)
    b=[0,*dates,n]
    need(all(a<c for a,c in zip(b,b[1:])),'spans')
    prog=bound10(src,False)
    post=AT10/(k+'.out');lens=AT10/(k+'.bin')
    need(repeat or not post.exists()and not lens.exists(),'separate output')
    now=time.monotonic();heads=[];tails=[];rows=[];pressure=[]
    with tempfile.TemporaryDirectory(dir=AT10)as tmp:
        p=Path(tmp);a=p/'g';a.write_bytes(terrain10().encode());pending=p/'ledger'
        exe=chan.hall.compile(p,prog)
        for l,r in zip(b,b[1:]):
            need(shutil.disk_usage(tmp).free>5200*2**20,'space before span')
            try:
                output=wsl(exe,a,str(n),str(m),'0',pending,(AT10/(prior+'.bin'))if prior else '-',
                     str(l+1),str(r),p/f'x{l}',p/f'x{r}',timeout=480)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as ex:
                log=AT10/f'proposal-{k}-{time.time_ns()}.log'
                log.write_text(str(ex)+'\n'+str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(log.name,str(ex.stderr)[:187],str(ex.stdout)[-151:],flush=True)
                raise
            join10(rows,rowset10(output,l,r))
            if r<n:need((p/f'x{r}').stat().st_size==8+64*rows[-1][4],'relay')
            if l:(p/f'x{l}').unlink() # private used relay only
            for line in output.splitlines():
                if line.startswith('Goal '):heads.append(line)
                if line.startswith(('V ','root ')):tails.append(line)
            tot=sum(q.stat().st_size for q in p.glob('g.shard*'))
            pressure.append([l+1,r,tot])
            print(k,l+1,r,rows[-1][4],tot//2**20,round(time.monotonic()-now,1),len(heads),flush=True)
        need(len(tails)==n+1 and tails[-1].startswith('root '),'all reverse slices')
        packed='\n'.join([' '.join(map(str,r))+' 'for r in rows]+heads+tails)+'\n'
        if repeat:
            need(pending.read_bytes()==lens.read_bytes() and rows==b9.stripH(k,post.read_text()) and
                 [q for q in post.read_text().splitlines()if q.startswith(('V ','root ','Goal '))]==heads+tails,'monolithic equality')
        else:
            pending.rename(lens)
            post.write_bytes(packed.encode())
    print('proposal',k,heads[:1],tails[-1],lens.stat().st_size,flush=True)
    return pressure
~~~~~~

<a id="src-a10step-py"></a>
## a10step.py

[回到本节](README.md)

~~~~~~python
"""Ask for the premium of different landing histories BEFORE
expending a main prefix sweep on a particular condition."""
from a10tier import *
def step10(plan):
    group,cap,high,precision=plan.split('.')
    n,m,s=throat10(f'{group}.{cap}.{precision}')
    s=chan.inject(s,'for(int y=153;y<=157;y++)',f'for(int y={2424-int(high)};y<=157;y++)')
    if group[0]=='n':s=chan.inject(s,'a.u=170*YS;','a.u=160*YS;')
    if group[0]=='u':
        s=chan.inject(s,'a.vy(240*YS);',r'''a.vy(240*YS);
        if(y==153)a.ay=1;''')
    return n,m,s
if __name__=='__main__':run10(sys.argv[1:],step10)
~~~~~~

<a id="src-a10taps-py"></a>
## a10taps.py

[回到本节](README.md)

~~~~~~python
"""Keep the refill lease as an EXACT label on each of the old 824 observed arcs.
No simulated player state is imported into a room solver."""
import a10base
from a10verify import *
def crystal10():
    # Work in binary32, with the project clock for a normal time-rate step.
    f=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    dt=f(float(cert('landmarks')['source']['unitDelta']))
    a=[f(2.5)]
    while a[-1]>0 and len(a)<=152:a.append(f(a[-1]-dt))
    need(len(a)==151 and a[145]>0>=a[150],'delay')
    old=terrain10()
    need('inline bool bouncing(int,int){return false;}'in lens10('7/169.5.15')[2],'no springs')
    return dict(duration=a,dt=dt,delay=len(a)-1,latestContact=169-47,terrain=yl.digestH(old.encode()))
def tape10(tight=True):
    z=read(A10.parent/'shuttle10'/'lens.json')
    samples=[]
    for i,r in enumerate(z['samples']):
        a=r[:];p=a[0]
        need(len(a)==72 and not a[33]and not a[68],'reserved bit')
        if p>50:a[33]=128
        if p>=50:a[68]=128
        samples.append(a)
    # All four variations at d=50 really consume the crystal.
    fired=[i for i,v in enumerate(samples)if v[68]!=v[33]]
    need(fired==[205,206,207,208]and all(samples[i][31]==0 and samples[i][66]==1 for i in fired),'activation')
    n,m,s=lens10('7/169.5.15')
    if not tight:s=chan.inject(s,'&&!(a.kick&128)){','&&false){')
    s=w10ref.co.video.probe_code(s)
    s=chan.inject(s,'if(w.y<=EV){','if(w.y<=13){')
    s=chan.inject(s,'&&z.a.covers(w.a)','&&z.a.kick==w.a.kick&&z.a.covers(w.a)')
    with tempfile.TemporaryDirectory(dir=AT10)as tmp:
        p=Path(tmp);a=p/'g';r=p/'input';a.write_bytes(terrain10().encode())
        r.write_bytes(''.join(' '.join(map(str,[i,*v]))+'\n'for i,v in enumerate(samples)).encode())
        out=wsl(chan.hall.compile(p,s),a,r,str(m),'all')
    fails=[int(r.split()[1])for r in out.splitlines()if r.startswith('miss ')]
    t=out.splitlines()[-1].split()
    if not(t[::2]==['tested','miss','terminal']and t[1::2]==['824',str(len(fails)),'0']and fails==([]if tight else fired)):
        h=AT10/f'rejected-tap-{time.time_ns()}.log'
        h.write_bytes(out.encode())
        print(h.name,t[:6],fails[:8],flush=True)
        raise ValueError('tap state')
    return dict(prog=yl.digestH(s.encode()),reads=t[1],fail=fails,history=yl.digestH(out.encode()))
if __name__=='__main__':
    x=crystal10();print(x['dt'],x['delay'],x['duration'][-2:])
    print(tape10(True));print(tape10(False))
~~~~~~

<a id="src-a10tier-py"></a>
## a10tier.py

[回到本节](README.md)

~~~~~~python
"""Conditional last-ascent lower bounds by receipt at the curtain.
Dates after incoming U are relative to dash direction, not to frame count."""
from a10loft import *
def throat10(opt):
    typ,limit,f,*q=opt.split('.')
    n,m,s=loft10(limit+'.6.'+f+'.3.'+(q[0]if q else '0'))
    s=between(s,"constexpr char entryType=","#ifndef PROFILE",r'''constexpr char entryType='H';
void launch(){
    blank=false;
    for(int x=44;x<=68;x++)for(int y=153;y<=157;y++){
        if(rock(x,y))continue;
        Sky a{};a.either();a.freeX();a.freeY();
        for(int j=0;j<4;j++)a.wr[j]=a.wl[j]=HI;
        a.fresh(HI);
        a.clk=12;a.jump=a.half=11;a.high=14;a.kick=0;
        a.u=170*YS;a.d=240*YS;a.attack=a.extra=a.i2=18;
        a.hop=1;a.grace=5;a.refund=12;a.charged=1;
        OFFER
    }
}
''')
    if typ[0]=='u':
        days=int(typ[1:])
        body=f'''a.charged=0;a.vx(0);a.zap();a.vy(240*YS);
        for(int j={days};j<=10;j++){{a.clk=j;src->put(address(x,y,U,a,0),a,0);}}'''
    elif typ=='b':
        body='''a.charged=0;a.u=170*YS;a.d=0;
        for(int j=1;j<=10;j++){a.clk=j;src->put(address(x,y,B,a,0),a,0);}'''
    elif typ[0]=='n':
        code=int(typ[1:])
        body=''
        if code&1:body+='a.charged=0;'
        if code&2:body+='a.high=0;'
        if code&4:body+='a.attack=0;'
        if code&8:body+='a.u=120*YS;'
        if code&16:body+='a.fresh(325*XS);'
        body+='''for(int b:{0,1}){a.mark=b;
        src->put(address(x,y,N,a,0),a,0);src->put(address(x,y,C,a,0),a,0);}'''
    else:raise ValueError(typ)
    return n,m,chan.inject(s,'        OFFER',body)
if __name__=='__main__':run10(sys.argv[1:],throat10)
~~~~~~

<a id="src-a10verify-py"></a>
## a10verify.py

[回到本节](README.md)

~~~~~~python
"""Static coverage witnesses. Positive tests can falsify, but are
not presumed exhaustive. Keep them separate from the calendar receipts."""
from a10empirical import *
from a10roll import *
def origin10(case,data,negative=0):
    n,m,s=case
    prog=w10ref.co.video.probe_code(s)
    prog=chan.inject(prog,'if(w.y<=EV){','if(w.y<=13){')
    if negative:prog=chan.inject(prog,'    if(a.charged&&a.clk==12){','    if(false&&a.charged&&a.clk==12){')
    with tempfile.TemporaryDirectory(dir=AT10)as u:
        d=Path(u);g=d/'a';t=d/'table'
        g.write_bytes(terrain10().encode())
        t.write_bytes(''.join(' '.join(map(str,[i,*v]))+'\n' for i,v in enumerate(data)).encode())
        out=wsl(chan.hall.compile(d,prog),g,t,str(m),'all')
    e=out.strip().splitlines()[-1].split()
    value=list(map(int,e[1::2]))
    if e[::2]!=['tested','miss','terminal'] or value!=[824,153*negative,0]:
        p=AT10/f'first-refusal-{time.time_ns()}.log'
        p.write_text(out,encoding='utf8')
        print(p.name,value,out[:270])
        raise ValueError('coverage disagreement')
    return dict(check=yl.digestH(prog.encode()),observed=value)
def validate10extra(force=False):
    path=A10.parent/'shuttle10'/'lens.json'
    data=read(path)
    need(sh(path)==cert('shuttle10')['films']['source'],'old controls')
    if force:yl.keep(path,w10ref.official10())
    runs={'control':room10('169.0.46.3'),
          'side':grain10('169.1.15'),
          'grained':lens10('7/169.1.63')}
    check={k:origin10(v,data['samples'])for k,v in runs.items()}
    check['absent']=origin10(runs['side'],data['samples'],1)
    return dict(original=sh(path),tests=check,date=data['fees'],case=data['stats'])
if __name__=='__main__':
    if sys.argv[1:] == ['--origin']:print(validate10extra(True))
    else:print(validate10extra())
~~~~~~

<a id="src-a10wisp-py"></a>
## a10wisp.py

[回到本节](README.md)

~~~~~~python
"""Trace a *spurious* counterexample, not a player. Keep BOTH ends
of two velocity intervals and both fractional offsets for one trail."""
# Initialize the inherited proof chain at the top, not at the bottom
# of the (already deep on Windows CPython) instrumented import tree.
import a10base
from a10focus import *
def wisp10(t=105,mode=0):
    n,m,s=focusCase10(str(mode)+':7/169.1.63')
    f=AT10/f'live{t}.relay'
    c=chan.inject
    s=c(s,'    Tank u,v;src=&u;dst=&v;launch();','    Tank u,v;src=&u;dst=&v;')
    s=c(s,'    for(day=1;day<=stopAt;day++){',ENTRY10+'''    for(day=1;day<open;day++)selectDay();
    size_t n=0;
    for(auto &z:src->z){
        K k=z.id;
        if(!z.prev&&liveMask[stamp(X(k),Y(k),phase(k),z.a)]==unsigned(open-1))
            src->z[n++]=z;
    }
    src->z.resize(n);stories.resize(open);
    req(close==stopAt,"trace");
    for(day=open;day<=stopAt;day++){''')
    s=between(s,'void record(){','constexpr char entryType=',r'''vector<vector<Spot>> stories;
void record(){
    stories.push_back(src->z);
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    unsigned j=victory;
    for(int k=day;k>0&&!stories.at(k).empty();k--){
        auto z=stories.at(k).at(j);j=z.prev;
        auto i=z.id;auto a=z.a;
        cout<<"s "<<k-1<<" ";print(i,a);
        cout<<" "<<int(a.high)<<" "<<int(a.leg)<<" "<<int(a.i1)<<" "<<a.bx<<" "<<a.by<<"\n";
    }
}
''')
    with tempfile.TemporaryDirectory(dir=AT10)as u:
        p=Path(u);h=p/'g';h.write_bytes(terrain10().encode());exe=chan.hall.compile(p,s)
        v=wsl(exe,h,str(n),str(m),'1','-',AT10/'irisbb.bin',str(t+1),str(n),f,'-',timeout=399)
    (AT10/f'trace{t}-{mode}.log').write_bytes(v.encode())
def wispout(t,mode):
    for r in reversed((AT10/f'trace{t}-{mode}.log').read_text().splitlines()):
        if r.startswith('Goal '):print(r)
        if r.startswith('s '):
            d,x,y,q,c,a,r,l,u,b,wr,wl,g,att,ax,ay,m,j,h,i,st,dk,bx,by=map(int,r.split()[1:])
            print('%3d %3d %4d %s%s%-2d x[%4d;%4d] g[%4d;%4d] W%-3d g%-1d J%-2d u%-2d %d%d'%(d,x,2424-y,'NCFUBRSDTL'[q],c,a,-l//6,r//6,-b//60,u//60,wl//6,g,j,i,st,dk))
if __name__=='__main__':
    t,mode=map(int,sys.argv[1:3])
    if len(sys.argv)<4:wisp10(t,mode)
    wispout(t,mode)
~~~~~~

<a id="src-gate-lean"></a>
## Gate.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
namespace Archway

/- A last block exists even if the same gate was crossed arbitrarily
   many times. The index is for completed player updates. -/
theorem lastBlock (inside : Nat → Prop) (n : Nat)
    (start : ¬ inside 0) (fin : inside n) :
    ∃ a, a < n ∧ ¬ inside a ∧ ∀ k, a < k → k ≤ n → inside k := by
  induction n with
  | zero => exact False.elim (start fin)
  | succ n ih =>
    by_cases h : inside n
    · obtain ⟨a,ha,hb,hc⟩ := ih h
      refine ⟨a,by omega,hb,?_⟩
      intro k l r
      by_cases t : k = n+1
      · rw [t]; exact fin
      · exact hc k l (by omega)
    · exact ⟨n,by omega,h,fun k l r => by
        have t : k = n+1 := by omega
        rw [t]; exact fin⟩

theorem ascent (k p : Nat) (outside : k < p) (left : 46 ≤ p-k-1) :
    47 ≤ p-k := by omega
theorem divider (g g' : Nat) (before : g ≤ 2266)
    (after : 2267 ≤ g') (step : g' ≤ g+5) :
    2267 ≤ g' ∧ g' ≤ 2271 := by omega
theorem overlap (all a b c : Nat) (cost : a + b + c ≤ all + 2)
    (fall : 16 ≤ b) (high : 46 ≤ c) : a + 60 ≤ all := by omega
theorem wet (all b c : Nat) (cost : b + c ≤ all + 1)
    (high : 46 ≤ c) : b + 45 ≤ all := by omega

-- The time from first touch (inclusive) through second touch includes
-- all respawn decrements even with the optimistic within-read ordering.
theorem oneUse (p q n : Nat) (starts : 1 ≤ p) (clock : p + 150 ≤ q+1)
    (far : q+47 ≤ n) (short : n ≤ 169) : False := by omega
theorem relaxedUse (q n : Nat) (clock : 123 ≤ q)
    (far : q+47 ≤ n) (short : n ≤ 169) : False := by omega

/- The resource bit distinguishes two future languages. At a first
   relevant credit the non-taking alternative is still permitted. -/
def pick (unused need : Bool) : Bool := unused && need
theorem lease (u n : Bool) :
    (pick u n = true ↔ u = true ∧ n = true) := by
  cases u <;> cases n <;> decide
theorem noDouble (u a b : Bool) (taken : pick u a = true) :
    pick (u && !(pick u a)) b = false := by
  rw [taken]; cases u <;> cases b <;> decide

-- A t-indexed projection may be reused without equating residual times.
theorem survives (goal : Nat) (bad keep : Nat → Prop)
    (direct : ∀ i, i < goal → ¬keep i → bad (i+1))
    (merge : ∀ i, i < goal → bad i → bad (i+1))
    (alarm : ¬bad goal) : ∀ i, i < goal → keep i := by
  intro i lim
  apply Classical.byContradiction
  intro miss
  have persists : ∀ j, i < j → j ≤ goal → bad j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro a b
      by_cases eq : i=j
      · subst j; exact direct i lim miss
      · exact merge j (by omega) (ih (by omega) (by omega))
  exact alarm (persists _ lim (Nat.le_refl _))

theorem fullChain (allowed : Nat → Prop) (k : Nat) (root : allowed 0)
    (step : ∀ i, i < k → allowed i → allowed (i+1))
    (last : ¬ allowed k) : False := by
  have h : ∀ i, i ≤ k → allowed i := by
    intro i
    induction i with
    | zero => exact fun _ => root
    | succ j ih =>
      intro hj
      exact step j (by omega) (ih (by omega))
  exact last (h _ (Nat.le_refl _))
theorem complementary {X : Type} (A B R : X → Prop)
    (left : ∀ x, R x → A x) (right : ∀ x, R x → B x) :
    ∀ x, R x → A x ∧ B x := fun x h => ⟨left x h, right x h⟩

/- Horizontal last-deposit accounting for any number of visits before
   the first E, before W. Side changes from within the band are weak. -/
def roof (h : Nat) : Nat :=
  if 2141000 ≤ h then max h (min 2161000 (h + if 2154000 ≤ h then 7000 else 1000))
  else h
def step (h : Nat) : Nat := roof (max 2134000 h) + 4001
def hmax : Nat → Nat
  | 0 => 2134000
  | n+1 => step (hmax n)
theorem mono (a b : Nat) (e : a ≤ b) : step a ≤ step b := by
  unfold step roof
  repeat' split
  all_goals omega
theorem stay (a : Nat) : a ≤ step a := by
  unfold step roof
  split <;> omega
theorem envelope (h : Nat → Nat) (n : Nat)
    (first : h 0 ≤ 2134000)
    (update : ∀ i, i < n → h (i+1) ≤ step (h i)) : h n ≤ hmax n := by
  induction n with
  | zero => exact first
  | succ n ih =>
    have u := ih (fun i hi => update i (by omega))
    exact Nat.le_trans (update n (by omega)) (mono _ _ u)
theorem extra (a b : Nat) (le : a ≤ b) : hmax a ≤ hmax b := by
  induction b with
  | zero =>
    have t : a=0 := by omega
    rw [t]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (stay _)
theorem dryLimit : hmax 11 = 2185006 := by decide
theorem notLive (a n : Nat) (hi : 2187000 ≤ a) (t : a ≤ hmax n) :
    11 < n := by
  by_cases h : 11 < n
  · exact h
  · have w := extra n 11 (by omega)
    have s := dryLimit
    omega
theorem oldV : 1813+50+33+1 < 1899 := by decide

-- Ledger. Cases are necessary charges, not proposed routes.
theorem direct (cost : Nat)
    (groups : 170 ≤ cost ∨ (∃ n, 144 ≤ n ∧ 26+n ≤ cost)) :
    210 ≤ cost+40 := by omega
theorem detour (cost : Nat)
    (groups : 210 ≤ cost ∨ 80+178 ≤ cost ∨ 111+102 ≤ cost) :
    210 ≤ cost := by omega
theorem sixWords (cost : Nat)
    (cases : 203 ≤ cost ∨ 203 ≤ cost ∨ 232 ≤ cost ∨ 228 ≤ cost ∨
      255 ≤ cost ∨ 232 ≤ cost) : 413 ≤ cost+210 := by omega
theorem after (fee : Nat) (east : 413 ≤ fee) :
    917 ≤ fee+169+288+47 := by omega
theorem route (g : Nat) (arms :
    917 ≤ g ∨ 939 ≤ g ∨ 1044 ≤ g ∨ 1079 ≤ g ∨ 1050 ≤ g ∨ 1229 ≤ g ∨ 1032 ≤ g ∨
    962 ≤ g ∨ 1007 ≤ g ∨ 1112 ≤ g ∨ 1015 ≤ g ∨ 986 ≤ g ∨ 1165 ≤ g ∨ 968 ≤ g) :
    2568 ≤ 1651+g := by omega
theorem receipt (n : Nat) (t : n ≤ 2886) (bound : n ≥ 2568) :
    43656 ≤ 17*n ∧ n < 2887 ∧ 2887-n ≤ 319 := by omega
theorem oldCase : 228+174=402 ∧ 203+min (26+133+40) 210=402 := by decide
~~~~~~

<a id="src-verify-archway10-py"></a>
## verify_archway10.py

[回到本节](README.md)

~~~~~~python
"""All calculations are local. Default reads scalar certificates, reruns
geometry, real control tests, composition and Lean. --check also rebuilds
each forward proof. Reverse DAGs and live snapshots are never needed."""
import a10base
from a10audit import *
def main10(mode):
    val=mode=='write';path=A10/'certificate.json'
    need(not val or not path.exists(),'write-once')
    a='test' if mode=='check'else 'read'
    out=calendars10(a)
    print('calendar',out['sums'],flush=True)
    proofs=chan.panes.proofs(False,A10,'Gate.lean','Archway')
    need(len(proofs)==26,'formal statements')
    info=evidence10(a);change=info['challenge']
    print('conditional Lean',len(proofs),'rearm compared to permanent',change['first'],change['alarms'],change['terminal'],flush=True)
    need(change['alarms']==[167] and change['terminal']==31499,'isolated change')
    x=assemble10()
    result=dict(**x,**out,witness=info,lean=proofs,files=archive10())
    if mode!='preview':yl.keep(path,result,val)
    j=x['bill']
    print(mode if mode=='preview'else sh(path),j['lower'],j['ms'],j['gap'],j['west'],flush=True)
if __name__=='__main__':
    cmd=sys.argv[1:]
    if cmd and cmd[0]=='--jobs':
        for k in cmd[1:]:
            if k in catalog10():payment10(k,'test')
            elif k=='ladder':print(short10('test')['summary'])
            elif k=='rearm':print(experiment10('test')['alarms'])
            else:print(item10(k,'test')['summary'])
    else:
        need(cmd in ([],['--write'],['--preview'],['--check']),'usage')
        main10(cmd[0][2:]if cmd else'read')
~~~~~~
