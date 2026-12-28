# endheight · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Center.lean](Center.lean)

- [castcut.py](#src-castcut-py)
- [center.py](#src-center-py)
- [check.py](#src-check-py)
- [contacts.py](#src-contacts-py)
- [data.py](#src-data-py)
- [families.py](#src-families-py)
- [frontier.py](#src-frontier-py)
- [height.cpp](#src-height-cpp)
- [obligations.py](#src-obligations-py)
- [price.py](#src-price-py)
- [reentry.py](#src-reentry-py)
- [refine.py](#src-refine-py)

<a id="src-castcut-py"></a>
## castcut.py

[回到本节](README.md)

~~~~~~python
"""CEGAR on a disjunction of ALL first- and second-cast times/directions.

We split semantic events, not a library of input words. All original
movement before/between events still goes through the height interpreter.
Intervals in this file refer to active updates; idle paid menu updates
cannot buy extra physical displacement. The no-new-cast branch is real.
"""
import argparse,concurrent.futures,gzip,hashlib,json,subprocess,tempfile
from pathlib import Path
from price import HERE,compile,controls,audit,need,sha,read,wslpath,fixture,header,call
from refine import once
INF=240
def source():
    s=(HERE/'height.cpp').read_text(encoding='utf-8')
    s=once(s,'struct B {','struct B {\n int castCount=0;')
    s=once(s,'int v=(int)((k/128)/160);','k/=3;int v=(int)((k/128)/160);')
    s=once(s,'out.try_emplace(key(x,i,cd,m,j,v,a.q,a.lock,a.hold),a)',
           'out.try_emplace(key(x,i,cd,m,j,v,a.q,a.lock,a.hold)*3+a.castCount,a)')
    s=once(s,'int reason=0;','int reason=0;int LO[2]={0,0},HI[2]={240,240},DIR[2]={7,7};')
    s=once(s,'if(cd==0&&s.q){','int slot=s.castCount;bool open=slot>=2||(time>=LO[slot]&&time<=HI[slot]);\n   if(cd==0&&s.q&&open){')
    s=once(s,'B a=b;a.q=0;a.r={};','B a=b;a.castCount=std::min(2,slot+1);a.q=0;a.r={};')
    s=once(s,'   if(cl){\n    impulses','   if(slot<2&&time>=HI[slot])return;\n   if(cl){\n    impulses')
    # Only apply the direction restriction to the FIRST pending aim.
    # All early cancels remain available in all bins, a safe overlap.
    s=once(s,'if(launch||m==FLAT)for','if((launch||m==FLAT)&&(!launch||s.castCount!=1||(DIR[0]&1)))for')
    s=once(s,'if(launch||m==UP)for','if((launch||m==UP)&&(!launch||s.castCount!=1||(DIR[0]&2)))for')
    s=once(s,'if(launch||m==DOWN)for','if((launch||m==DOWN)&&(!launch||s.castCount!=1||(DIR[0]&4)))for')
    s=once(s,'  if(a.X==-1){','  if(a.X==-2){cin>>s.LO[0]>>s.HI[0]>>s.DIR[0]>>s.LO[1]>>s.HI[1];continue;}\n  if(a.X==-1){')
    return s
def build(tmp,x=1,y=4):
    s=source();cpp=tmp/'cast.cpp';cpp.write_text(s,encoding='utf-8');b=tmp/'cast'
    subprocess.run(['wsl.exe','--exec','g++','-O3','-std=c++17',f'-DXSPLIT={x}',f'-DSTRIPE={y}',
                    wslpath(cpp),'-o',wslpath(b)],check=True,timeout=60)
    return b,hashlib.sha256(s.encode()).hexdigest()
def windows(spec):
    # Starts after the common 11-update seam cooldown. The last interval
    # must have *unbounded upper end*, not a forced dash at the deadline.
    a=list(map(int,spec.split(',')));need(a==sorted(set(a)) and a and a[0]>=12,'window')
    return [(i,j) for i,j in zip([12]+[z+1 for z in a],a+[INF])]
def reqbox(p,h,L,U,D,A,B):
    return f'-2 {L} {U} {D} {A} {B}\n'+header(p,h)
def run(tag,h,w,dirs,second,jobs,x,y,save):
    a=next(a for a in controls() if a['head']==tag and a['kind']=='terminal')
    cells=[];ss=windows(second) if second else [(0,INF)]
    for L,U in windows(w):
        for D in ((1,2,4) if dirs and U<INF else (7,)):
            for A,B in ss:
                # If two casts ACTUALLY occur, the second cannot precede
                # the first by less than 12. A cell that forces an
                # impossible finite second date is deliberately empty.
                if B<INF and B<L+12:continue
                cells.append((L,U,D,A,B))
    basis=sha(HERE/'height.cpp')
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        b,cs=build(Path(t),x,y)
        # Positive controls at their actual first/second dates check
        # classification as well as the physical transition inclusion.
        rc=controls()+json.loads(gzip.decompress((HERE/'contacts.json.gz').read_bytes()))['cases']
        tests=[]
        for z in rc:
            starts=[i+1 for i,r in enumerate(z['steps']) if r[6]==3]
            T1=starts[0] if starts else INF;T2=starts[1] if len(starts)>1 else INF
            d=7
            if T1<len(z['steps']):
                step=z['steps'][T1]
                if step[9]==2:
                    aim=step[-2][1];d=1 if aim==0 else 2 if aim<0 else 4
            # A down-diagonal aim while grounded can already have been
            # converted to flat in this observation. Allow BOTH in this
            # positive test; enumeration below never omits either label.
            if d==1:d|=4
            tests.append(f'-2 {T1} {T1} {d} {T2} {T2}\n'+fixture(z))
        good,_=call(b,''.join(tests))
        need(len(good)==len(rc) and not any(good),('a true constrained word was lost',[(i,n) for i,n in enumerate(good) if n][:6]))
        def price(cell):
            v,l=call(b,reqbox(a['params'],h,*cell),['info'],timeout=300)
            why=int(l.split('stopKind=')[-1].strip())
            return dict(first=list(cell[:2]),aim=cell[2],second=list(cell[3:]),L=v[0],why=why)
        rows=[]
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            for r in pool.map(price,cells):rows.append(r);print(tag,r,flush=True)
    need(sha(HERE/'height.cpp')==basis,'base changed')
    # Every (first,second) date including "none", and every ultimate aim,
    # must still be in an issued, priced box. A first update doing an
    # early jump cancel instead is over-covered by all compatible aims.
    for f in list(range(12,h+1))+[INF]:
        for k in list(range(f+12,h+1))+[INF]:
            for d in (1,2,4):
                need(any(l<=f<=u and aa<=k<=bb and d&dd for l,u,dd,aa,bb in cells),'gap in the split')
    L=min(z['L'] for z in rows)
    result=dict(head=tag,g=a['g'],U=len(a['steps']),activeHorizon=h,base=basis,source=cs,
                x=x,y=y,intervals=rows,splitLower=L,traceChecks=sum(len(z['steps']) for z in rc))
    if save:(HERE/save).write_text(json.dumps(result,indent=1)+'\n',encoding='utf-8')
    print('split envelope',tag,L,'cover',len(rows),'cells unable to finish by deadline',sum(r['L']>h for r in rows))
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('head');p.add_argument('--h',type=int,default=46)
    p.add_argument('--windows',default='14,17,20,24,28');p.add_argument('--dirs',action='store_true')
    p.add_argument('--second');p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--x',type=int,default=1);p.add_argument('--y',type=int,default=4);p.add_argument('--save')
    a=p.parse_args();run(a.head,a.h,a.windows,a.dirs,a.second,a.jobs,a.x,a.y,a.save)
~~~~~~

<a id="src-center-py"></a>
## center.py

[回到本节](README.md)

~~~~~~python
"""Actual two-root centre coupling. Neutralize only the 40 already-paid
transition samples on the cheap prefix. Never use an edited player state."""
import argparse,gzip,hashlib,itertools,json,random,tempfile
from data import HERE,ROOT,EXE,START,plan,words,req,runs,need,read,sha,sim
from price import f32
def pword(tag):
    hd=ROOT/'fork1/kemap'/(tag+'.head');w,t=plan(hd,words())
    need(int(w[-1].split(',')[0])==40,'not a full outgoing transition')
    return w[:-1]+['40'],t
def signature(r):
    p=r['player']
    fields=('Position','movementCounter','Speed','Dashes','Stamina','StateMachine.State',
            'jumpGraceTimer','varJumpTimer','varJumpSpeed','wallSpeedRetentionTimer','wallBoostTimer',
            'forceMoveXTimer','DashDir','dashCooldownTimer','hopWaitX','onGround')
    return (r['stop'],r['detail'],r['room'],[(k,p[k]) for k in fields])
def run(write):
    names=('3900_0_0_0','3900_1_0_0');pw=[pword(n) for n in names];heads=[w for w,_ in pw]
    roots=runs([dict(req(p),track=['Strawberry','JumpthruPlatform']) for p in heads]);A,B=[r['player'] for r in roots]
    need([r['time']//170000 for r in roots]==[2834,2840],'lost prefix price')
    dif={k:[A[k],B[k]] for k in A if A[k]!=B[k]}
    allowed={'PreviousPosition','flash','StrawberryCollectResetTimer','forceMoveX','dashRefillCooldownTimer',
             'wallSpeedRetained','dashAttackTimer','gliderBoostTimer','wasTired','highestAirY','dashStartedOnGround',
             'playFootstepOnLand','dashTrailTimer','dashTrailCounter','canCurveDash','lowFrictionStopTimer',
             'beforeDashSpeed','framesAlive'}
    need(set(dif)==allowed,'changed boundary fields: '+str(set(dif)^allowed))
    need(roots[0]['digestWorld']==roots[1]['digestWorld'],'different terminal world')
    for r in roots:
        f=r['frames'][-1][0]
        live={k:v[-1][1:] for k,v in r['tracked'].items() if v and v[-1][0]==f}
        need(live=={'Celeste.JumpthruPlatform@end#1':[3888,-3048]} and
             not any(e[1] in ('collect','death','restart','save_quit') for e in r['events']),
             'unsafe follower or platform assumption')
    # Actual installed-project Everest patch, NOT a simulator-internal
    # hook. The user's nominated simulator maintainer identified this
    # field; independently check the named patch and its read guards.
    ep=ROOT.parents[2]/'Everest/Celeste.Mod.mm/Patches/Player.cs'
    et=ep.read_text(encoding='utf-8-sig')
    need(all(t in et for t in ('framesAlive < int.MaxValue','framesAlive >= 8','framesAlive < 6','GetLevelSet() != "Celeste"'))
         and min(A['framesAlive'],B['framesAlive'])>=8,'review Everest lifetime guard')
    for p in (A,B):
        need(p['Position']==[3900,-3033] and p['movementCounter']==[0,0] and p['Speed']==[0,-105] and
             p['AutoJump'] and p['StateMachine.State']==0 and p['DashDir']==[0,-1] and
             p['forceMoveXTimer']==p['wallBoostTimer']==p['hopWaitX']==p['wallSpeedRetentionTimer']==0 and
             p['Dashes']==1 and p['Stamina']==110 and p['currentLiftSpeed']==[0,0] and p['liftSpeedTimer']<=0 and
             p['MInput.Current']==p['MInput.Previous']==[] and p['varJumpTimer']==p['dashCooldownTimer']==0.2,
             'wrong centre conditions')
    # All 729 horizontal sequences: alternating new jump key + some grabs
    # actively challenge the asserted NO-kick prefix, not all-release tests.
    vals=[];xpos=set();fmin=999;fmax=-999
    pats=list(itertools.product(('L','','R'),repeat=6))
    for i in range(0,len(pats),96):
        batch=[]
        for pre in heads:
            group=[]
            for s in pats[i:i+96]:
                raw=[','.join(a for a in [move,('K' if j%2 else 'J'),('G' if (i+j)%3==0 else '')] if a)
                     for j,move in enumerate(s)]
                group.append(req(pre+sim.compress(raw)))
            batch.append({'batch':group})
        a,b=runs(batch)
        for s,t in zip(a['results'],b['results'],strict=True):
            p=s['player'];y=f32(p['movementCounter'][1])
            need(signature(s)==signature(t) and p['Position'][1]==-3048 and 0.4999<y<0.5 and
                 p['Speed'][1]==-105 and p['Stamina']==110 and t['time']-s['time']==6*170000,
                 'a steering/jump pattern separates the centre or misses the sixth boost')
            xpos.add(p['Position'][0]);vals.append([p['Position'][0],p['movementCounter'][0],p['Speed'][0],y])
    # Same-everything tests include new F0s on the first available update,
    # extended walking through the expiry, alternative jump buffers, and
    # both real complete end words. They test the coupling; do not prove it.
    probes=[t for _,t in pw]
    rng=random.Random(3900)
    for j in range(112):
        first=[rng.choice(['L','R','','R,J','L,K','G,J','G,K','R,G,J','L,G,K']) for _ in range(11)]
        n=12+(j%10);raw=first+[rng.choice(['R','L',''])]*(n-12)+[rng.choice(['R,X','U,X','R,D,Z','U,Z'])]
        raw += [rng.choice(['R','R,U','R,D','L','J','K','R,G,J','U,G']) for _ in range(11)]
        raw += ['R']*5+['R,U,X']*5+['R,G,J']+['R']*13+['R,D,X']*6+['R']*20
        probes.append(sim.compress(raw))
    for j in range(0,len(probes),38):
        one,two=runs([{'batch':[req(p+w) for w in probes[j:j+38]]} for p in heads])
        for u,v in zip(one['results'],two['results'],strict=True):
            need(signature(u)==signature(v) and v['time']-u['time']==6*170000,'different priced future')
    # Near-neighbour negative controls. A single-pixel shift lets the
    # long (5 px) pure-up arm reach while the feet are still below the lip.
    neighbors=[]
    for x,d in ((3899,'L'),(3901,'R')):
        rs=runs([req(pword(f'{x}_{k}_0_0')[0]+[f'5,{d}',f'1,{d},J']) for k in (0,1)])
        raw=[r['player']['Speed'] for r in rs]
        need(raw[0][1]==-105 and raw[1]==[170 if d=='L' else -170,-160],'missing neighbouring WB')
        neighbors.append([x,d,raw])
    p=roots[0]['player']
    results=runs([req(h+w) for h in heads for _,w in pw])
    need(all(r['detail']=='end_city' for r in results),'the replacement is not a complete upper witness')
    pay=[(r['time']-roots[j//2]['time'])//170000 for j,r in enumerate(results)]
    need(pay[:2]==pay[2:],'replacement cost')
    quotient=[]
    for x in range(3892,3909):
        g=min(x-3892,3908-x);f=next((i for i,dx in enumerate((0,0,1,1,2,3),1) if g<=4+dx),19)
        groups={}
        for k in range(19):groups.setdefault(tuple(f<=i<k for i in range(1,7)),[]).append(k)
        quotient.append(dict(x=x,earliest=None if f==19 else f,ttl=[[v[0],v[-1]] for v in groups.values()]))
    need(sum(len(z['ttl']) for z in quotient)==91,'wrong timer partition')
    rec=dict(roots=names,tails=['40','40'],headSHA=[sha(ROOT/'fork1/kemap'/(n+'.head')) for n in names],
             snapshot=sha(START),sim=sha(EXE),g=[2834,2840],differences=dif,xRange6=[min(xpos),max(xpos)],
             footAt6=[-3048,vals[0][-1]],steeringWords=len(vals),steerSHA=hashlib.sha256(json.dumps(vals).encode()).hexdigest(),
             worldDigest=roots[0]['digestWorld'],EverestPatchSHA=sha(ep),cleanUpTimerClasses=quotient,
             otherControls=len(probes),neighbors=neighbors,completeSuffixTicks=pay)
    path=HERE/'center.json'
    if write:path.write_text(json.dumps(rec,indent=1)+'\n',encoding='utf-8')
    need(read(path)==json.loads(json.dumps(rec)),'different centre controls')
    print('centre',rec['xRange6'],rec['footAt6'],pay,'neighbours',neighbors)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--write',action='store_true');run(a.parse_args().write)
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Quick proof audit: recompute source-coupled finite checks and replay the
box-inclusion relation on all 146 published films. Long price regeneration
commands are listed separately so each run has a bounded duration."""
import argparse,gzip,hashlib,json,math,os,subprocess,tempfile
from fractions import Fraction as F
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from price import HERE,ROOT,OUT,compile,controls,audit,read,sha,need,wslpath,call,fixture,f32
from castcut import source as cast_source
from refine import source as fine_source
from obligations import active_dates,inside
def geometry():
    g=read(ROOT/'fork1/race_resume/end.state')['solids'];ox,oy=g['origin']
    def tile(x,y):return int(g['rows'][(y-oy)//8][(x-ox)//8])
    def col(x):
        return next(h for k,h in ((3856,-8),(3888,0),(3912,192),(3960,0),(3968,-8),
                                  (3976,-16),(4024,-32),(4048,-24),(4064,-16),(4200,-8)) if x<k)
    # Includes padded rows below the room, not just map-file solids.
    checked=0
    for x in range(3844,4078):
        hard=min(col(xx) for xx in range(x-4,x+4))
        for f in range(-170,36):
            for h in (6,11):
                if f-h>29:continue
                aliveGeom=any(tile(xx,yy) for xx in range(x-4,x+4) for yy in range(f-3048-h,f-3048))
                need(aliveGeom==(f>hard),'unexpected ceiling or side hole')
                checked+=1
    print('native integer body/terrain cases',checked)
def numeric():
    dt=F.from_float(f32(.0166667));Q=128;S=8
    # All published main-label horizons <=52, incoming magnitudes <=325.
    # Even the extremal "every update adds 40 before every 1.201" bound
    # is within this finite safe range. Floating intermediate rounding
    # operates on velocity*dt and the *relative* remainder, not world X.
    vmax=(325+52*40)*F(1201,1000)**5
    need(vmax<6100 and 6100*abs(dt-F(1,60))+F(1,2**14)<F(1,Q),'free H step outward margin')
    need((325+80*40)*F(1201,1000)**8<16600 and
         16600*abs(dt-F(1,60))+F(1,2**12)<F(1,Q),'wide fallback margin')
    need(F(2,2**22)<F(1,2**20) and F(12,2**20)<6*145*dt-F(29,2),'six-boost strict margin')
    need(F(10833,1000)<F.from_float(f32(f32(1000*f32(.65))*float(dt)))<F(10834,1000),'air bound')
    need(31+30-2==59>54 and 296*170000==50320000,'clock')
def invoices():
    model=sha(HERE/'height.cpp');base=read(HERE/'labels-1x8.json');ref=controls()
    initial={r['head']:r for r in ref if r['kind']=='terminal'}
    need(base['solver']==model and base['controls']==sha(OUT) and len(initial)==56,'base')
    totals={r['head']:r['g']+r['L'] for r in base['rows']}
    witness={n:r['g']+len(r['steps']) for n,r in initial.items()}
    need(min(witness.values())==2887 and min(totals.values())==2872,'base joint cut')
    for nm in ('frontier-2877.json','frontier-2879.json'):
        pp=HERE/nm
        if not pp.exists():
            need(nm=='frontier-2879.json','missing first frontier');continue
        d=read(pp);need(d['baseSHA']==sha(HERE/'labels-1x8.json') and d['source']==hashlib.sha256(fine_source(d['v']).encode()).hexdigest(),'frontier basis')
        if 'prior' in d:need(d['priorSHA']==sha(HERE/d['prior']),'prior changed')
        for b in d['bills']:
            for nm,row in zip(b['tag'],b['rows'],strict=True):
                a=initial[nm];need(row==[a['g']-b['start']]+a['params'],'detached arrival')
                totals[nm]=max(totals[nm],min(a['g']+44,b['Labs']))
        need(totals==d['pairedTotals'] and min(totals.values())==d['LB'] and
             all(totals[n]<=witness[n] for n in totals),'unpaired total')
    cuts=read(HERE/'central-stage2.json')
    need(cuts['parentSHA']==sha(HERE/'central-stage1.json') and
         read(HERE/'central-stage1.json')['parentSHA']==sha(HERE/'cast-central.json'),'cut chain')
    for nm in ('cast-central.json','cast-regular.json','cast-east.json','central-stage1.json','central-stage2.json'):
        c=read(HERE/nm);need(c['base']==model and c['source']==hashlib.sha256(cast_source().encode()).hexdigest(),'stale split')
        h=c['activeHorizon'];counts=[]
        for f,k,d in active_dates(h):
            cover=[row['L'] for row in c['intervals'] if inside(row,f,k,d)]
            need(len(cover)==1,'lost or doubled schedule');counts.append(cover[0])
        need(min(counts)==c['splitLower'],'wrong open minimum')
        if 'openTriples' in c:need(sum(x<=h for x in counts)==c['openTriples'],'wrong remaining schedules')
    fam=read(HERE/'families.json');rq=read(HERE/'reentry.json');cc=read(HERE/'center.json')
    need(fam['basis']==rq['baseSHA']==model and rq['saveFamilyL']==59 and rq['intervalSpawnL']==31 and
         cc['completeSuffixTicks']==[54]*4 and sum(len(x['ttl']) for x in cc['cleanUpTimerClasses'])==91,'wrong secondary basis')
    print('all 56 paired bounds',min(totals.values()),min(witness.values()),'central schedule obligations',
          cuts['openTriples'],'/',cuts['dateAimTriples'])
def binary_checks(tmp,mut):
    a=controls();c=read_gz('contacts.json.gz')['cases'];b=compile(tmp)
    audit(b,a+c)
    if mut:
        n=next(z for z in a if z['head']=='3892_1_0_0' and z['kind']=='terminal')
        broken=compile(tmp,extra=['-DOMIT_OVERSHOOT']);v,_=call(broken,fixture(n))
        need(v==[len(n['steps'])],'overshoot regression undetected')
        n=next(z for z in c if any(s[9]==1 for s in z['steps']))
        broken=compile(tmp,extra=['-DOMIT_CLIMB']);v,_=call(broken,fixture(n))
        fail=next(i for i,s in enumerate(n['steps'],1) if s[9]==1)
        need(v==[fail],'climb regression undetected')
        print('omission canaries: skipped-over goal and first real Climb both rejected')
    z=tmp/'unit.cpp';unit=tmp/'unit'
    # Import the actual kernel before its CLI driver; renaming "main"
    # would remove the C++ standard's implicit successful return.
    src=(HERE/'height.cpp').read_text(encoding='utf-8')
    need(src.count('\nint main(')==1,'changed kernel/CLI split')
    z.write_text(src.split('\nint main(')[0]+
        '\nint main(){ for(int lo=-8200;lo<=8200;lo++)for(int w:{0,1,317})for(int v:{-1040,-800,800,1040})'
        '{B a{};a.ul=lo;a.uh=lo+w;resetOption(a,v);assert(a.ul==min(v,lo)&&a.uh==max(v,lo+w));} }\n',encoding='utf-8')
    subprocess.run(['wsl.exe','--exec','g++','-O2','-std=c++17',wslpath(z),'-o',wslpath(unit)],check=True,timeout=45)
    subprocess.run(['wsl.exe','--exec',wslpath(unit)],check=True,timeout=30)
def read_gz(n):return json.loads(gzip.decompress((HERE/n).read_bytes()))
def checking(mut):
    geometry();numeric();invoices()
    sp=spec_from_file_location('old_endvalue_checker',ROOT/'optimality/endvalue/check.py');mod=module_from_spec(sp);sp.loader.exec_module(mod)
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        tmp=Path(t);env=dict(os.environ,PYTHONUTF8='1',LEAN_PATH=t)
        mod.lean(['-o',tmp/'End52.olean',ROOT/'optimality/end52/End52.lean'],env)
        print(mod.lean([HERE/'Center.lean'],env),end='')
        binary_checks(tmp,mut)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mutants',action='store_true');checking(p.parse_args().mutants)
~~~~~~

<a id="src-contacts-py"></a>
## contacts.py

[回到本节](README.md)

~~~~~~python
"""Independent hard-contact controls, purposely NOT speedrun witnesses.
Force costly dead-end climbs, kicks, releases, delayed descents and the
newly modelled sideways-slip branch. Public simulator, unchanged heads."""
import argparse,collections,gzip,json
from data import HERE,ROOT,EXE,START,srow,req,runs,need,plan,words,sha,sim
from price import controls
P=HERE/'contacts.json.gz'
def schedules():
    roots={a['head']:a for a in controls() if a['kind']=='terminal'}
    for name,pre,side in (('3896_0_0_0',20,'R'),('3896_0_0_0',0,'L'),
                           ('3895_1_0_0',0,'R'),('3893_0_1_0',0,'L'),
                           ('3908_0_0_1',9,'R'),('3901_0_0_0',20,'R')):
        a=roots[name]
        h=sim.expand(a['word'])[:a['raw'][pre-1]] if pre else []
        op='L' if side=='R' else 'R'
        for j,w in enumerate((
            [f'48,{side},G','28,U,G',f'18,{side}'],
            [f'46,{side},G','9,U,G','1,J,G',f'14,{side},J',f'12,{op},G'],
            [f'45,{side},G','8,U,G',f'1,{op},G,J','11,J','1,U,X','7,U','1,R,G,K','12,R,K'],
            [f'46,{side},G','10,U,G','22,D,G','14,U,G',f'10,{side}'],
            [f'39,{side}',f'1,{side},D,X',f'8,{side},D',f'13,{side},G','17,U,G','12,R'],
            [f'48,{side},G','5,U,G',f'1,{side},Z',f'4,{side}',f'1,{side},G,J','8,R','1,D,X','6,D','12,R,G'],
            [f'40,{side}',f'1,{side},J',f'8,{side},J',f'1,{side},D,X',f'8,{side},D',
             f'1,{side},G,K','18,K,G',f'12,{side},G','12,U,G'],
        )):
            yield a,f'{pre}-{side}-{j}',sim.compress(h)+w
def make():
    items=[];ws=words();todo=list(schedules())
    for i in range(0,len(todo),5):
        rq=[]
        for a,_,w in todo[i:i+5]:
            pre,_=plan(ROOT/'fork1/kemap'/(a['head']+'.head'),ws);raw=sim.expand(w)
            rq.append({'batch':[req(pre+sim.compress(raw[:j])) for j in range(1,len(raw)+1)]})
        for (a,tag,w),res in zip(todo[i:i+5],runs(rq),strict=True):
            prev=a['g']*170000;steps=[];cuts=[];extras=[]
            for j,r in enumerate(res['results'],1):
                need(r['ok'] and not r['warnings'] and r['room']=='end','wrong contact room')
                if r['time']==prev:continue
                need(r['time']-prev==170000,'not one paid step')
                prev=r['time'];p=r['player'];steps.append(srow(r));cuts.append(j)
                extras.append([p['hopWaitX'],p['lastClimbMove'],p['StateMachine.State'],p['onGround']])
                if r['stop']!='done':break
            items.append(dict(head=a['head'],headSHA=a['headSHA'],kind='wall/'+tag,
                              params=a['params'],g=a['g'],word=w,raw=cuts,steps=steps,extras=extras))
        print('contact samples',min(i+5,len(todo)),'/',len(todo),flush=True)
    h=collections.Counter(s[9] for a in items for s in a['steps'])
    hh=collections.Counter(r[0] for a in items for r in a['extras'])
    need(h[1]>0 and h[2]>0,'contact generator missed actual climb or dash')
    return dict(rootSHA=sha(START),simSHA=sha(EXE),cases=items,states=sorted(map(list,h.items())),hop=sorted(map(list,hh.items())))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');x=ap.parse_args()
    d=make()
    if x.write:P.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    need(d==json.loads(gzip.decompress(P.read_bytes())),'contact corpus changed')
    print(d['states'],d['hop'])
~~~~~~

<a id="src-data-py"></a>
## data.py

[回到本节](README.md)

~~~~~~python
"""Regenerate true paid player traces only from original inputs and public C# serve.
No snapshot patches; separate primary witnesses and off-path controls."""
import argparse,gzip,hashlib,json,math,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/endmotion'))
from testmotion import FPATH,EXE,START,nleft,req,runs,need,read,sha,plan,words,sim
from probes import plans
OUT=HERE/'controls.json.gz'
def srow(r):
    p=r['player'];st=p['StateMachine.State'];direction=p['DashDir'];pending=st==2 and direction==[0,0]
    mode=(3 if pending else 5 if direction[1]>0 else 4) if st==2 else (2 if direction[1]>0 and direction[0]!=0 else 1)
    return [*p['Position'],*p['movementCounter'],p['beforeDashSpeed'][0] if pending else p['Speed'][0],p['Speed'][1],
            mode,max(0,nleft(p['dashCooldownTimer'])-1),p['Dashes'],st,p['wallSpeedRetained'],nleft(p['wallSpeedRetentionTimer']),
            nleft(p['jumpGraceTimer']),nleft(p['varJumpTimer']),p['varJumpSpeed'],nleft(p['wallBoostTimer']),
            p['wallBoostDir'],p['dashAttackTimer'],direction,p['Stamina']]
def make():
    d=json.loads(gzip.decompress(FPATH.read_bytes()));lookup=words();items=[]
    group=[(a['head'],'terminal',lookup[a['head']][1]) for a in d['cases']]
    group.extend((h,f'counter/{dire}/{delay}',w) for h,dire,delay,w in plans())
    for i in range(0,len(group),6):
        requests=[];meta=[]
        for name,tag,w in group[i:i+6]:
            hd=ROOT/'fork1/kemap'/(name+'.head');prefix,_=plan(hd,lookup);raw=sim.expand(w)
            meta.append((hd,name,tag,w))
            requests.append({'batch':[req(prefix+sim.compress(raw[:j])) for j in range(len(raw)+1)]+[req(prefix+['1'])]})
        for (hd,name,tag,w),result in zip(meta,runs(requests),strict=True):
            rs=result['results'][:-1];neutral=result['results'][-1];root=rs[0];p=root['player'];fee=root['time']//170000;prev=root['time'];rows=[];cuts=[]
            need(fee*170000==prev and root['room']=='end' and not root['transitioning'],"entry time")
            need(p['Speed']==[0,-105] and p['movementCounter']==[0,0] and
                 p['Position'][1]==-3033 and p['Stamina']==110 and p['Dashes']==1 and p['AutoJump'] and
                 p['dashCooldownTimer']==p['varJumpTimer']==0.2 and p['hopWaitX']==0 and
                 p['currentLiftSpeed']==[0,0] and p['liftSpeedTimer']<=0 and p['jumpGraceTimer']==p['forceMoveXTimer']==0
                 and p['DashDir'][1]<0,"unexpected inherited state")
            for j,v in enumerate(rs[1:],1):
                need(v['ok'] and not v['warnings'] and v['room']=='end',"literal check")
                if v['time']==prev:continue
                need(v['time']-prev==170000,"unexpected step")
                prev=v['time'];rows.append(srow(v));cuts.append(j)
                if v['stop']!='done':break
            if tag=='terminal':need(v['stop']=='cutscene' and v['detail']=='end_city' and len(rows)==lookup[name][0]['achieved'],"not the witness")
            boost=p['wallBoostDir'] if p['wallBoostTimer']>0 else 0
            age=nleft(p['wallSpeedRetentionTimer'])
            rt=math.ceil(abs(p['wallSpeedRetained']))*(1 if p['wallSpeedRetained']>=0 else -1) if age else 0
            # A first motionless rising update with the full slat boost
            # while the foot starts 15 below the top certifies standing.
            n=srow(neutral)
            need(neutral['ok'] and not neutral['warnings'] and neutral['time']==root['time']+170000 and
                 n[5]==-105 and n[9]==0,"not a neutral standing probe")
            standing=int(abs(n[1]+n[3]+3035.41667)<.001)
            params=[p['Position'][0],nleft(p['dashAttackTimer']) if p['DashDir']==[0,-1] else 0,boost,p['moveX'],rt,age,standing]
            items.append(dict(head=name,headSHA=sha(hd),kind=tag,g=fee,params=params,
                              word=w,raw=cuts,steps=rows))
        print("height controls",min(i+6,len(group)),"/",len(group),flush=True)
    return dict(simSHA=sha(EXE),rootSHA=sha(START),cases=items)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');a=parser.parse_args()
    d=make()
    if a.write:OUT.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    need(d==json.loads(gzip.decompress(OUT.read_bytes())),"different control")
    print("traces",len(d['cases']),sum(len(a['steps']) for a in d['cases']))
~~~~~~

<a id="src-families-py"></a>
## families.py

[回到本节](README.md)

~~~~~~python
"""Union-price whole entrance boxes and a time-labelled lower envelope.
Geometric reachability of every proposed entrance is NOT assumed."""
import argparse,concurrent.futures,json,tempfile
from pathlib import Path
from price import HERE,OUT,compile,controls,call,need,sha,read
def make_box(xs,atk,boost,cap,shape='free',standing=0):
    out=[]
    for x in xs:
        rs=[0]
        if cap:
            if shape=='free' or 3908-x<=shape:rs.append(cap)
            if shape=='free' or x-3892<=shape:rs.append(-cap)
        # A live ± value is represented by an interval ending at that
        # magnitude, with independently optional expiry on any of 0..4 checks.
        for r in rs:
            for bd in ((1,-1) if boost else (0,)):
                out.append([0,x,atk,bd,bd,r,4 if r else 0,standing])
    return out
def suite():
    xs=range(3892,3909)
    for name,sl in [('west',range(3892,3896)),('midW',range(3896,3898)),('middle',range(3898,3902)),
                    ('midE',range(3902,3906)),('east',range(3906,3909))]:
        yield name+'-clean',make_box(sl,0,False,0),42
    for name,atk,bo,cap,sh in [('clean',0,False,0,'free'),('oldUp',18,False,0,'free'),
       ('refund',0,True,0,'free'),('all170',18,True,170,'free'),('near325',18,True,325,3),
       ('flush325',18,True,325,0),('free325',18,True,325,'free')]:
        yield name,make_box(xs,atk,bo,cap,sh),41
    rows=[a for a in controls() if a['kind']=='terminal'];lo=min(a['g'] for a in rows)
    yield '56-timed-from-'+str(lo),[[a['g']-lo]+a['params'] for a in rows],43
def bill(b,j):
    name,r,h=j;raw=f'-1 {h} {len(r)}\n'+''.join(' '.join(map(str,x))+'\n' for x in r)
    v,log=call(b,raw,['info'],timeout=240)
    kind=int(log.split('stopKind=')[-1].strip());need(kind in (0,1,2,3) and len(v)==1,'price truncated')
    return dict(group=name,seedBoxes=len(r),deadline=h,L=min(44,v[0]),reportedHit=kind)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--jobs',type=int,default=3);a=p.parse_args()
    basis=sha(HERE/'height.cpp')
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        b=compile(Path(t));d=[]
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            for v in pool.map(lambda j:bill(b,j),suite()):d.append(v);print(v,flush=True)
    need(basis==sha(HERE/'height.cpp'),'source changed')
    r=dict(basis=basis,controls=sha(OUT),bands=d)
    dest=HERE/'families.json'
    if a.write:dest.write_text(json.dumps(r,indent=1)+'\n',encoding='utf-8')
    need(read(dest)==r,'changed entrance bands')
~~~~~~

<a id="src-frontier-py"></a>
## frontier.py

[回到本节](README.md)

~~~~~~python
"""Goal-directed lower-bound refinement with paid arrival costs. Every pool
is a UNION of authentic prefixes at their own actual dates. Members can
have different true V; no equality assumption occurs in the update."""
import argparse,collections,concurrent.futures,gzip,hashlib,json,tempfile
from pathlib import Path
from price import HERE,read,sha,controls,audit,call,need
from refine import build
def price_group(b,group,target):
    start=min(a['g'] for a in group);h=target-start-1
    rs=[[a['g']-start]+a['params'] for a in group]
    text=f'-1 {h} {len(rs)}\n'+''.join(' '.join(map(str,r))+'\n' for r in rs)
    ans,l=call(b,text,['info'],timeout=340)
    need(len(ans)==1 and 0<=h<=52,'truncated union')
    return dict(tag=[a['head'] for a in group],start=start,cut=target,rows=rs,Labs=start+ans[0],
                why=int(l.split('stopKind=')[-1].strip()))
def make(targets,write,x,y,v,jobs,prior=None,slice_n=None):
    a=controls();heads={z['head']:z for z in a if z['kind']=='terminal'}
    base=read(HERE/'labels-1x8.json');need(base['solver']==sha(HERE/'height.cpp'),'outdated base')
    labels={c['head']:c['g']+c['L'] for c in base['rows']}
    witnesses={c['head']:c['g']+c['U'] for c in base['rows']}
    priorSHA=None
    if prior:
        old=read(HERE/prior);priorSHA=sha(HERE/prior)
        need(old['baseSHA']==sha(HERE/'labels-1x8.json') and set(old['pairedTotals'])==set(labels),'wrong prior')
        for k in labels:
            need(labels[k]<=old['pairedTotals'][k]<=witnesses[k],'invalid prior bound')
            labels[k]=old['pairedTotals'][k]
    bills=[];sweeps=[]
    if slice_n is not None:need(write and 1<=slice_n<=8,'bounded slice requires --write and 1..8 queries')
    cache=HERE/'partial-prices'
    if slice_n is not None:cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        b,src=build(Path(t),x,y,v)
        audit(b,a+json.loads(gzip.decompress((HERE/'contacts.json.gz').read_bytes()))['cases'])
        for target in targets:
            need(target<=min(witnesses.values()),'cannot be a winning cut')
            before=min(labels.values());wanted=[heads[k] for k,p in labels.items() if p<target]
            # The first partition separates widely different bank directions
            # and positions. Split a still-inconclusive union into singles
            # only when doing so can improve the proof.
            groups=collections.defaultdict(list)
            for h in wanted:
                p=h['params'];groups[((p[0]-3892)//3,bool(p[1]))].append(h)
            unresolved=[]
            for pass_,groups_ in enumerate((list(groups.values()),unresolved)):
                groups_=list(groups_)
                tasks={};saved={}
                for i,group in enumerate(groups_):
                    question=dict(source=src,x=x,y=y,v=v,cut=target,
                                  seeds=[[z['head'],z['g'],z['params']] for z in group])
                    name=hashlib.sha256(json.dumps(question,separators=(',',':')).encode()).hexdigest()
                    fn=cache/(name+'.json')
                    if slice_n is not None and fn.exists():
                        old=read(fn);need(old['question']==question,'wrong cached question')
                        saved[i]=old['answer']
                    else:tasks[i]=(group,question,fn)
                indexes=list(tasks) if slice_n is None else list(tasks)[:slice_n]
                with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
                    for i,d in zip(indexes,pool.map(lambda i:price_group(b,tasks[i][0],target),indexes),strict=True):
                        saved[i]=d
                        if slice_n is not None:
                            _,question,fn=tasks[i];tmpfile=fn.with_suffix('.tmp')
                            tmpfile.write_text(json.dumps(dict(question=question,answer=d),separators=(',',':'))+'\n',encoding='utf-8')
                            tmpfile.replace(fn)
                    if slice_n is not None:slice_n-=len(indexes)
                    if len(saved)<len(groups_):
                        print('incomplete, durable bills available',len(saved),'/',len(groups_),'for pass',pass_,
                              '; NO completed threshold result',flush=True)
                        return None
                    for i in range(len(groups_)):
                        d=saved[i]
                        a0=d['start'];L=d['Labs'];bills.append(d)
                        for k in d['tag']:
                            allowed=min(L,heads[k]['g']+44) # even weaker quit cut suffices here
                            labels[k]=max(labels[k],allowed)
                            need(labels[k]<=witnesses[k],'discarded known feasible word')
                        if not pass_ and len(d['tag'])>1:
                            unresolved.extend([[heads[k]] for k in d['tag'] if labels[k]<target])
                        print('front',target,pass_,len(d['tag']),L,flush=True)
            sweeps.append(dict(target=target,needed=len(wanted),before=before,after=min(labels.values()),
                               open=sum(p<target for p in labels.values())))
    report=dict(baseSHA=sha(HERE/'labels-1x8.json'),source=src,x=x,y=y,v=v,targets=targets,
                bills=bills,sweeps=sweeps,pairedTotals=labels,LB=min(labels.values()),UB=min(witnesses.values()))
    if prior:report.update(prior=prior,priorSHA=priorSHA)
    dest=HERE/('frontier-'+str(targets[-1])+'.json')
    if write:dest.write_text(json.dumps(report,indent=1)+'\n',encoding='utf-8')
    need(read(dest)==report,'different paid frontier')
    print('refined labelled bracket',report['LB'],report['UB'],sweeps,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--targets',nargs='+',type=int,default=[2875,2877])
    p.add_argument('--jobs',type=int,default=2);p.add_argument('--x',type=int,default=1);p.add_argument('--y',type=int,default=4)
    p.add_argument('--v',type=int,default=64);p.add_argument('--prior');p.add_argument('--slice',type=int)
    a=p.parse_args();make(a.targets,a.write,a.x,a.y,a.v,a.jobs,a.prior,a.slice)
~~~~~~

<a id="src-height-cpp"></a>
## height.cpp

[回到本节](README.md)

~~~~~~cpp
// An optimistic 2-D abstract interpreter for the static 1A terminal room.
// Uses only the legal input semantics and the measured map.  Each record is
// a union box (never a representative game state).  Coordinates are exact
// position (integer body centre/feet PLUS actor remainder); bounds point out.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int Q=128,S=8,WEST=3844,N=4077-WEST,BOT=192;
#ifndef STRIPE
#define STRIPE 8
#endif
#ifndef XSPLIT
#define XSPLIT 1
#endif
static_assert(STRIPE>=2&&STRIPE<=16&&XSPLIT>=1&&XSPLIT<=4&&Q%XSPLIT==0);
enum {NAT,NOR,DU,CL,CLDU,F0,FLAT,UP,DOWN,MODES};
inline int fd(int a,int b){return a>=0?a/b:-((-a+b-1)/b);}
inline int ce(int a,int b){return -fd(-a,b);}
inline int dec(int a){return a? a-1:0;}
// |clock(dt)-1/60| < 3.5e-8.  One outward 1/128 px covers the product,
// accumulator rounding and that difference for |speed| <= 1400.
inline int dl(int u){return fd(u*Q,S*60)-1;}
inline int dh(int u){return ce(u*Q,S*60)+1;}
inline bool overlap(int a,int b,int c,int d){return a<=d&&b>=c;}
inline int clampmid(int a,int lo,int hi){return max(lo,min(a,hi));}
struct B {
 int xl,xh,yl,yh,ul,uh,vl,vh;
 int q=0,gr=0,hold=0,hv=0,hvhi=0,be=0,bw=0,atk=0,flat=0,lock=0,credits=5,hop=0,firstMask=0,standing=0;
 // >= j+1 future active tests in order east, west (magnitudes in S).
 array<int,8> r{};
};
inline void unite(B& a,const B& b){
 a.xl=min(a.xl,b.xl);a.xh=max(a.xh,b.xh);a.yl=min(a.yl,b.yl);a.yh=max(a.yh,b.yh);
 a.ul=min(a.ul,b.ul);a.uh=max(a.uh,b.uh);a.vl=min(a.vl,b.vl);a.vh=max(a.vh,b.vh);
 a.q|=b.q;a.gr=max(a.gr,b.gr);a.hold=max(a.hold,b.hold);a.hv=min(a.hv,b.hv);
 a.hvhi=max(a.hvhi,b.hvhi);a.lock=min(a.lock,b.lock);a.credits=max(a.credits,b.credits);
 a.hop|=b.hop;a.firstMask|=b.firstMask;a.standing&=b.standing;
 a.be=max(a.be,b.be);a.bw=max(a.bw,b.bw);a.atk=max(a.atk,b.atk);a.flat=max(a.flat,b.flat);
 for(int j=0;j<8;j++)a.r[j]=max(a.r[j],b.r[j]);
}
inline void resetOption(B& b,int speed){b.ul=min(b.ul,speed);b.uh=max(b.uh,speed);}
inline int cvlo(int u){return u<0?fd(1201*u,1000):fd(1200*u,1000);}
inline int cvhi(int u){return -cvlo(-u);}
// Downward closed solid tiles. Heights are relative to the top of the
// one-way bridge at -3048. The slot itself has no hard floor before death.
int terrain(int col){
 if(col<3856)return -8;
 if(col<3888)return 0;
 if(col<3912)return BOT;
 if(col<3960)return 0;
 if(col<3968)return -8;
 if(col<3976)return -16;
 if(col<4024)return -32;
 if(col<4048)return -24;
 if(col<4064)return -16;
 return -8;
}
int floorAt[N+1],sweep[N+1][N+1];bool slat[N+1],slipR[N+1],slipL[N+1];
const int edges[]={3856,3888,3912,3960,3968,3976,4024,4048,4064};
void setup(){
 for(int x=0;x<=N;x++){
  int X=x+WEST;int h=BOT;
  for(int c=X-4;c<X+4;c++)h=min(h,terrain(c));
  floorAt[x]=h;slat[x]=X+4>3888&&X-4<3912;
  for(int e:edges){slipR[x]|=X>=e&&X<e+4;slipL[x]|=X<=e&&X>e-4;}
 }
 for(int i=0;i<=N;i++){
  for(int j=i,h=BOT;j<=N;j++){h=min(h,floorAt[j]);sweep[i][j]=sweep[j][i]=h;}
 }
}
// Keys: actual INTEGER X/subcell, not round(ex) at a tie. Vertical strips
// have shared closed boundaries, deliberately allowing either owner.
struct St{int x,cd,m;};
using Key=uint64_t;
struct Root{int at,X,attack,boost,old,ret,ttl,standing;};
struct Observed{int x,m,cd,d,st,ttl,rt; double ex,ey,u,v;};
// Reach-to-go upper envelope, in integer X pixels.  Over the next i
// updates allow +40 EVERY update, any wall return, and every possible
// 1.201 conversion before every +40. We account for the growth by
// multiplying even future additions. A committed marker gets one extra
// conversion; the first new F0 must still respect cd and cannot multiply
// until the following paid update. +5/step includes integer rounding and
// the largest independent lateral correction (edge slip 4, climb pull 2).
constexpr int VGROUP=16,VGMAX=112;
int reach[81][12][2][VGMAX];
void fillReach(){
 for(int cd=0;cd<12;cd++)for(int mark=0;mark<2;mark++)for(int k=0;k<VGMAX;k++){
  int m=max(325,k*VGROUP);
  for(int i=1;i<=80;i++){
   int mult=mark+(i<cd+2?0:1+(i-cd-2)/12);
   int64_t v=m+40*i;for(int j=0;j<mult;j++)v=(v*1201+999)/1000;
   reach[i][cd][mark][k]=min(10000,(int)(reach[i-1][cd][mark][k]+5+v*16667/1000000));
  }
 }
}
struct Run{
 unordered_map<Key,B> cur,out;int time=0,limit=0;bool hit=false,audit=false;
 bool verbose=false,full=true;int origTime=0,firstOld=0,redeemed=0;bool stand0=true;
 // upper projections besides the full-state goal, to provide refutable
 // progress and diagnostics at checkpoints.
 int rightmost=0;vector<int> peak;
 int reason=0;
 void success(int why){if(!hit)reason=why;hit=true;}
 int dd=0,dx=0,dv=0,dp=0;St parent{};B src{};
 inline static Key key(int x,int sub,int cd,int m,int y,int vg,int q,int lock,int hold){
  Key v=(((x*XSPLIT+sub)*12+cd)*MODES+m)*160+(y+104);
  return ((v*4+vg)*2+q)*16+2*lock+(hold!=0);
 }
 inline static St unpack(Key k){
  int v=(int)((k/128)/160);int m=v%MODES;v/=MODES;return {v/12/XSPLIT,v%12,m};
 }
 inline void put(int x,int cd,int m,B b){
  if(x>=N){success(1);return;}
  // A short proof must not silently discard possible unmodelled movement.
  // Return an optimistic success instead of truncating a very high or
  // numerically large live branch outside the certified arithmetic range.
  if(b.yl< -169*Q||b.ul<-1400*S||b.uh>1400*S){success(b.yl< -169*Q?2:3);return;}
  if(b.yl>36*Q)return; // even the tall body's top is below the death line
  b.yh=min(b.yh,36*Q);
  if(b.xl>b.xh||b.yl>b.yh||b.ul>b.uh||b.vl>b.vh)return;
  assert(x>=0&&x<N&&cd>=0&&cd<=11);
#ifndef NO_TOGO
  if(!audit){
   int h=limit-time,u=max({-b.ul,b.uh,b.r[0],b.r[4],325*S});
   int k=(u+S*VGROUP-1)/(S*VGROUP);
   // The reach table is ONLY used to reject proven-ineligible states.
   // A state whose speed is outside it is left in the main DP.
   if(k<VGMAX&&h>=0&&x+reach[h][cd][m==DU||m==CLDU||m==F0||m==DOWN][k]<N)return;
  }
#endif
  int xa=x*Q-Q/2;
  int i0=clampmid((b.xl-xa)*XSPLIT/Q,0,XSPLIT-1);
  int i1=clampmid((b.xh-xa)*XSPLIT/Q,0,XSPLIT-1);
  int j0=fd(b.yl-Q/2,STRIPE*Q),j1=fd(b.yh-Q/2,STRIPE*Q);
  const int vcut[]={-2000*S,-40*S,0,45*S,2000*S};
  int v0=b.vl<-40*S?0:b.vl<0?1:b.vl<45*S?2:3;
  int v1=b.vh<-40*S?0:b.vh<0?1:b.vh<45*S?2:3;
  for(int i=i0;i<=i1;i++)for(int j=j0;j<=j1;j++)for(int v=v0;v<=v1;v++){
   B a=b;
   a.xl=max(a.xl,xa+i*Q/XSPLIT);a.xh=min(a.xh,xa+(i+1)*Q/XSPLIT);
   a.yl=max(a.yl,j*STRIPE*Q+Q/2);a.yh=min(a.yh,(j+1)*STRIPE*Q+Q/2);
   a.vl=max(a.vl,vcut[v]);a.vh=min(a.vh,vcut[v+1]);
   if(time==dd&&x+WEST==dx&&a.uh>=dv*S&&dp++<6)
    cerr<<" debug parent "<<parent.x+WEST<<"/"<<parent.cd<<"/"<<parent.m<<" y "<<src.yl<<":"<<src.yh
        <<" v "<<src.vl<<":"<<src.vh<<" u "<<src.ul<<":"<<src.uh<<" gc "<<src.gr
        <<" -> "<<m<<" y "<<a.yl<<":"<<a.yh<<" v "<<a.vl<<":"<<a.vh<<" u "<<a.ul<<":"<<a.uh<<"\n";
   auto[it,inserted]=out.try_emplace(key(x,i,cd,m,j,v,a.q,a.lock,a.hold),a);
   if(!inserted)unite(it->second,a);
  }
 }
 static bool canFoot(const B& b,int h){return overlap(b.yl,b.yh,h*Q-Q/2,h*Q+Q/2);}
 // Player.Update has one pre-H jump-through boost and an optional
 // three-pixel ground snap. Both test the OLD integer X. They are not
 // extra fictitious horizontal impulses.
 void pre(int x,B& a,bool isGround,bool postFlat,bool mustStand=false){
  if(!isGround&&slat[x]&&a.vl<=0&&overlap(a.yl,a.yh,Q/2,15*Q+Q/2)){
   bool must=mustStand&&a.vh<=0&&a.yl>Q/2&&a.yh<15*Q+Q/2;
   a.yl-=86; if(must)a.yh-=85;
  }
  if(!isGround&&postFlat){
   for(int h:{floorAt[x],slat[x]?0:BOT})if(h<BOT &&
     overlap(a.yl,a.yh,(h-3)*Q-Q/2,h*Q+Q/2)){
       a.yl=min(a.yl,h*Q);a.yh=max(a.yh,min(h*Q+Q/2,a.yh+3*Q));
   }
  }
 }
 void finishV(int x,int cd,int m,B b,bool slip,bool sale){
  if(x>=N){success(1);return;}
  int lo=b.yl,hi=b.yh;
  int yl=lo+dl(b.vl),yh=hi+dh(b.vh);
  int h0=floorAt[x];
  // Platform collision when a positive request goes through the surface.
  // Grant exact landing as soon as even one member can make contact.
  if(b.vh>0)for(int h:{h0,slat[x]&&h0!=0?0:BOT}){
   if(h==BOT||lo>h*Q+Q/2||yh<h*Q+Q/2)continue;
   B a=b;a.yl=a.yh=h*Q;a.vl=a.vh=0;
   put(x,cd,m,a); // include a tangent last pixel, not yet converted
   if(sale){
    a.ul=cvlo(a.ul);a.uh=cvhi(a.uh);a.flat=18;
    put(x,cd,m==DOWN?FLAT:m==CLDU?CL:NOR,a);
   }
   if(slip&&(slipR[x]||slipL[x]))for(int s:{-1,1}){
    if(!(s>0?slipR[x]:slipL[x]))continue;
    for(int l=0;l<=4;l++){
     int xx=clampmid(x+s*l,0,N);B d=b;
     d.xl=min(d.xl+s*l*Q,xx*Q);d.xh=max(d.xh+s*l*Q,xx*Q);
     d.xl=max(d.xl,xx*Q-Q/2);d.xh=min(d.xh,xx*Q+Q/2);
     d.yl=h*Q-Q/2;d.yh=(h+1)*Q+Q/2;d.vl=min(0,d.vl);
     put(xx,cd,m,d);
    }
   }
  }
  b.yl=yl;b.yh=min(yh,h0*Q+Q/2);
  put(x,cd,m,b); // allow falling through even the one-way on this branch
 }
 // Primary H: free travel, uncorrected impact, horizontal corner
 // correction. H speed is tightly inverted ONLY for the free branch.
 void travel(int x,int cd,int m,B b,bool airflat,bool slips,bool sale){
  int ex0=b.xl,ex1=b.xh,lo=ex0+dl(b.ul),hi=ex1+dh(b.uh);
  // A legal step can skip OVER the goal's first integer cell. This
  // test is independent of whether the free interval contains N itself.
#ifndef OMIT_OVERSHOOT
  if(hi>=N*Q-Q/2&&b.yl<=sweep[x][N]*Q+Q/2){success(1);if(!audit)return;}
#endif
  int qlo=max(0,ce(lo-Q/2,Q)),qhi=min(N,fd(hi+Q/2,Q));
  for(int xx=qlo;xx<=qhi;xx++){
   int XL=max(lo,xx*Q-Q/2),XH=min(hi,xx*Q+Q/2);
   B a=b; a.xl=XL;a.xh=XH;a.yh=min(a.yh,sweep[x][xx]*Q+Q/2);
   if(a.yl>a.yh)continue;
   a.ul=max(a.ul,fd((XL-ex1-1)*60*S,Q)-1);
   a.uh=min(a.uh,ce((XH-ex0+1)*60*S,Q)+1);
   if(a.ul>a.uh)continue;
   finishV(xx,cd,m,a,slips,sale);
   if(hit&&!audit)return;
  }
  for(int d:{-1,1}){
   if((d==1?b.uh:-b.ul)<=0)continue;
   int first=x,last=d==1?min(N-1,qhi):max(0,qlo);
   for(int xx=first;(xx-last)*d<=0;xx+=d){
    int next=xx+d;if(next<0||next>=N)continue;
    if(d>0?next>qhi:next<qlo)continue; // reaching flush isn't yet a collision
    int h=floorAt[next];if(h>=floorAt[xx]||b.yh<h*Q+Q/2||(xx==x&&d==redeemed))continue;
    B a=b;a.xl=a.xh=xx*Q;
    a.yl=max(a.yl,h*Q+Q/2); a.yh=min(a.yh,sweep[x][xx]*Q+Q/2);
    if(a.yl>a.yh)continue;
    int amount=d==1?a.uh:-a.ul;
    for(int i=d==1?0:4,e=i+4;i<e;i++)a.r[i]=max(a.r[i],amount);
    a.ul=a.uh=0;finishV(xx,cd,m,a,slips,sale);
    if(airflat&&b.yl<=(h+4)*Q+Q/2){
     // The only correction in a downward-closed terrain goes up. A
     // zeroed X remainder after the interrupted MoveHExact is eligible.
     B c=b;c.xl=c.xh=next*Q;c.yl=h*Q-Q/2;c.yh=h*Q+Q/2;
     finishV(next,cd,m,c,slips,sale);
    }
   }
  }
  if(lo<=-Q/2){B d=b;d.xl=-Q/2;d.xh=Q/2;d.ul=d.uh=0;finishV(0,cd,m,d,slips,sale);}
 }
 // Monotone endpoint images of all three steering choices. Air/ground
 // friction and the ground duck branch are outward rounded.
 int steer(int u,int d,bool ground,bool upper)const{
  float v=(float)u/S,target=90.0f*d;
  float f=((v>90&&d==1)||(v< -90&&d==-1))?400.f:1000.f;
  float dx=(ground?1.f:.65f)*f*.0166667f;
  float n=v>target?max(target,v-dx):min(target,v+dx);
  return upper?(int)ceil(n*S):(int)floor(n*S);
 }
 void age(B& b){
  b.gr=dec(b.gr);b.be=dec(b.be);b.bw=dec(b.bw);b.atk=dec(b.atk);b.flat=dec(b.flat);
  b.lock=dec(b.lock);
  if(!(b.hold=dec(b.hold)))b.hv=b.hvhi=0;
 }
 // Close enough to probe a solid side on this actor update, including
 // the vertical overlap. Ground and one-way surfaces aren't side walls.
 int wall(int x,int d,int reach)const{
  int h=BOT;
  for(int i=1;i<=reach;i++){int xx=x+d*i;if(xx<0||xx>=N)break;
   if(floorAt[xx]<floorAt[xx-d])h=min(h,floorAt[xx]);
  }return h;
 }
 void impulses(int x,int c,int normalMode,B b,int e,int w,bool dash,bool wb,bool isGround){
  int next=normalMode;
  auto j=[&](int y,int lo,int hi,int be,int bw,B a){
   a.ul=lo;a.uh=hi;a.vl=a.vh=y*S;a.gr=a.atk=a.flat=0;
   a.hold=y== -160?15:12;a.hv=a.hvhi=y*S;a.be=be;a.bw=bw;a.lock=7;
   pre(x,a,isGround,false);travel(x,c,next,a,false,false,false);
  };
  for(int d:{-1,1}){
   int h=d>0?e:w;
   if(h==BOT||b.yh<h*Q+Q/2)continue;
   B a=b;a.yl=max(a.yl,h*Q+Q/2);
   j(-105,-130*d*S,-130*d*S,0,0,a);
   if(wb)j(-160,-170*d*S,-170*d*S,0,0,a);
   // In Normal/Climb, a directed climbjump points into the wall. On
   // a dash also allow the opposite input. Neutral enables one refund.
   if(d==redeemed&&wall(x,d,1)!=BOT)continue;
   j(-105,a.ul,a.uh,d<0?12:0,d>0?12:0,a);
   if(a.credits>0){
    if(!isGround)a.credits--;
    j(-105,a.ul-(dash||d<0?40*S:0),a.uh+(dash||d>0?40*S:0),0,0,a);
   }
  }
 }
 void actions(int x,int cd,int m,B s,bool ground,bool standing){
  int nc=dec(cd);bool entry=m==NAT,cl=m==CL||m==CLDU;
  bool normal=entry||m==NOR||m==DU||cl,launch=m==F0;
  bool marked=m==DU||m==CLDU;
  bool cay=!s.lock&&(ground||s.gr>0),wb=s.atk>0;
  if(ground && cd<=5)s.q=1; // actual refill cannot be earlier
  B b=s;age(b);if(ground){b.gr=6;b.credits=5;}
  int w=wall(x,-1,wb?5:3),e=wall(x,1,wb?5:3);
  // A climber on a static face has zero current X velocity and fixed X;
  // she may still kick on the update after clearing the top of THAT face.
  if(cl){w=wall(x,-1,1)<BOT?-160:BOT;e=wall(x,1,1)<BOT?-160:BOT;b.ul=b.uh=0;}
  if(normal){
   if(cd==0&&s.q){
    B a=b;a.q=0;a.r={};a.hop=a.be=a.bw=0;a.vl=a.vh=0;a.atk=a.flat=18;a.lock=0;
    pre(x,a,ground,true);finishV(x,11,F0,a,false,false);
   }
   if(cl){
    impulses(x,nc,marked?DU:NOR,b,e,w,false,false,ground);
    B a=b;if(w!=BOT){a.ul=-100*S;a.hop|=2;}if(e!=BOT){a.uh=100*S;a.hop|=1;}
    a.vl=min(a.vl,-120*S);a.vh=max(a.vh,80*S);
    pre(x,a,ground,a.flat);travel(x,nc,marked?DU:NOR,a,false,false,marked);
    int h=min(wall(x,-1,1),wall(x,1,1));
    if(h!=BOT&&s.yh>=h*Q+Q/2){a=b;a.yl=max(a.yl,h*Q+Q/2);
     a.vl=min(-45*S,a.vl);a.vh=max(80*S,a.vh);
     pre(x,a,ground,a.flat);finishV(x,nc,m,a,false,marked);}
    return;
   }
   int endm=entry&&cd>1?NAT:(marked?DU:NOR);
   int ul=steer(b.ul,-1,ground,false),uh=steer(b.uh,1,ground,true);
   if(ground){ul=min(ul,b.ul<0?b.ul:0);uh=max(uh,b.uh>0?b.uh:0);} // also duck friction
   b.ul=ul;b.uh=uh;
   impulses(x,nc,marked?DU:NOR,b,e,w,false,wb,ground);
   if(cay){
    B a=b;a.ul-=40*S;a.uh+=40*S;a.vl=a.vh=-105*S;a.hold=12;a.hv=a.hvhi=a.vl;a.lock=7;
    a.gr=a.atk=a.flat=a.be=a.bw=0;pre(x,a,ground,false);
    travel(x,nc,marked?DU:NOR,a,false,false,false);
   }
   // Grab must be non-rising. The optional rise of up to two pixels
   // and pull of 0..2 pixels are included before modelling Climb mode.
#ifndef OMIT_CLIMB
   if(s.vh>=0)for(int d:{-1,1}){
    int h=d>0?e:w;if(h==BOT||s.yh<h*Q+Q/2)continue;
    for(int k=0;k<=2;k++){
     int xx=x+d*k;if(xx<0||xx>=N||wall(xx,d,1)==BOT)continue;
     B a=b;a.ul=a.uh=0;a.vl=0;a.vh=ce(max(0,s.vh),5)+1;
     a.yl=max(a.yl-2*Q,h*Q-2*Q);a.xl+=d*k*Q;a.xh+=d*k*Q;
     a.r={};a.hop=a.be=a.bw=0;pre(xx,a,ground,a.flat);
     finishV(xx,nc,marked?CLDU:CL,a,false,marked);
    }
   }
#endif
   if(entry){b.vl=b.vh=-105*S;}
   else if(!ground){
    // Fastfall only increases the positive terminal cap; wallslide
    // can reduce a falling speed, never create a new ascent.
    int l=b.vl,h=b.vh;
    int dy=h< -40*S||l>=40*S?15*S:7*S;
    b.vl=l<0?min(0,l+dy):min(20*S,max(0,l-16*S));
    b.vh=h<240*S?min(240*S,h+15*S+1):h;
   }
   if(s.hold&&!entry){
    B held=b;held.vl=min(held.vl,s.hv);held.vh=min(held.vh,s.hvhi);
    pre(x,held,ground,s.flat>0);travel(x,nc,endm,held,false,false,marked);
    // Once released, a later press cannot resume this variable jump.
    b.hv=b.hvhi=b.hold=0;
   }
   pre(x,b,ground,s.flat>0,entry&&standing);
   travel(x,nc,endm,b,false,false,marked);return;
  }
  // Jump-through alignment in DashUpdate before checking cancels.
  if((launch||m==FLAT)&&slat[x]&&overlap(b.yl,b.yh,Q/2,6*Q+Q/2))
   b.yl=min(b.yl,-Q/2);
  // Wall cancels before the coroutine expires or makes its first move.
  B k=b;
  if(launch){k.ul=min(k.ul,-240*S);k.uh=max(k.uh,240*S);wb=true;}
  impulses(x,nc,m==DOWN?DU:NOR,k,e,w,true,wb,ground);
  if((launch||m==FLAT)&&cay)for(int d:{-1,1})for(bool duck:{false,true}){
   B a=b;a.ul=a.uh=d*(duck?325:260)*S;a.vl=a.vh=duck?-(105*S)/2:-105*S;
   a.hold=12;a.hv=a.hvhi=a.vl;a.gr=a.be=a.bw=a.atk=a.flat=0;a.lock=duck?4:7;
   pre(x,a,ground,false);travel(x,nc,NOR,a,false,false,false);
  }
  if(launch||m==FLAT)for(int d=launch?-1:1;d<=1;d+=2){
   B a=b;if(launch){a.ul=d<0?min(-240*S,a.ul):max(240*S,a.ul);a.uh=d<0?min(-240*S,a.uh):max(240*S,a.uh);a.atk=0;a.flat=18;}
   if(cd==1){a.ul=-160*S;a.uh=160*S;}
   a.vl=a.vh=0;pre(x,a,ground,true);
   travel(x,nc,cd==1?NOR:FLAT,a,cd!=1,false,false);
  }
  if(launch||m==UP)for(int d=launch?-1:1;d<=1;d++){
   B a=b;
   if(launch){a.ul=d<0?min(-170*S,a.ul):d>0?max(169*S,a.ul):0;
     a.uh=d<0?min(-169*S,a.uh):d>0?max(170*S,a.uh):0;
     a.vl=(d?-170:-240)*S;a.vh=(d?-169:-240)*S;a.atk=d?0:18;a.flat=0;}
   if(cd==1){a.ul=-160*S;a.uh=160*S;a.vl=-120*S;a.vh=0;}
   pre(x,a,ground,false);travel(x,nc,cd==1?NOR:UP,a,false,false,false);
  }
  if(launch||m==DOWN)for(int d=launch?-1:1;d<=1;d++){
   B a=b;
   if(launch){a.ul=d<0?min(-170*S,a.ul):d>0?max(169*S,a.ul):0;
     a.uh=d<0?min(-169*S,a.uh):d>0?max(170*S,a.uh):0;
     a.vl=(d?169:240)*S;a.vh=(d?170:240)*S;a.atk=a.flat=0;}
   if(launch&&ground&&d){
    B z=a;z.ul=cvlo(z.ul);z.uh=cvhi(z.uh);z.vl=z.vh=0;z.flat=18;
    travel(x,nc,FLAT,z,true,false,false);
   }
   travel(x,nc,cd==1?DU:DOWN,a,false,cd!=1,true);
  }
 }
 void expand(St st,B b,bool standing){
  const int x=st.x,cd=st.cd,m=st.m;B s=b;
  // Grant a live refund at its maximum in the appropriate direction.
  bool first=m==NAT&&cd==11;
  if(s.be&&(!first||(s.firstMask&1)))resetOption(s,130*S);
  if(s.bw&&(!first||(s.firstMask&2)))resetOption(s,-130*S);
  if(s.hop&1)resetOption(s,100*S);
  if(s.hop&2)resetOption(s,-100*S);
  // If a one-pixel probe is necessarily open, the old receipt either
  // returns or cancels now. If it is necessarily blocked, no redemption.
  for(int d:{-1,1}){
   int j=d==1?0:4;int h=wall(x,d,1);
   for(int i=0;i<4;i++)s.r[j+i]=i<3&&h!=BOT&&b.yh>=h*Q+Q/2?b.r[j+i+1]:0;
  }
  auto run=[&](B b0,int d){
   redeemed=d;actions(x,cd,m,b0,false,standing);
   if(b0.vh>=0)for(int h:{floorAt[x],slat[x]&&floorAt[x]!=0?0:BOT})
    if(h<BOT&&canFoot(b0,h)){
     B a=b0;a.vl=max(a.vl,0);a.yl=max(a.yl,h*Q-Q/2);a.yh=min(a.yh,h*Q+Q/2);
     actions(x,cd,m,a,true,standing);
    }
  };
  run(s,0);
  for(int d:{-1,1}){
   int h=wall(x,d,1),amt=b.r[d==1?0:4];if(!amt||b.yl>h*Q+Q/2)continue;
   B a=s;a.r={};a.yh=min(a.yh,h*Q+Q/2);
   // Only cap stored: allow all magnitudes up to amt in this sign.
   a.ul=d==1?0:-amt;a.uh=d==1?amt:0;
   // A pending hop can overwrite the just-returned receipt afterwards.
   if(a.hop&1)a.uh=max(a.uh,100*S);if(a.hop&2)a.ul=min(a.ul,-100*S);
   run(a,d);
  }
 }
 void root(Root a){
  int x=a.X-WEST;B b{};b.xl=b.xh=x*Q;b.yl=b.yh=15*Q;b.vl=b.vh=-105*S;
  b.q=1;b.hold=12;b.hv=b.hvhi=b.vl;b.atk=a.attack;
  b.firstMask=a.old==1?1:a.old== -1?2:0;b.standing=a.standing;
  if(a.boost>0)b.be=12;if(a.boost<0)b.bw=12;
  for(int j=0;j<a.ttl;j++)b.r[(a.ret<0?4:0)+j]=abs(a.ret)*S;
  put(x,11,NAT,b);
 }
 bool recordMatches(const St& s,const B& b,const Observed& a)const{
  auto [x,cd,m]=s;
  bool mm=a.st==1?(m==CLDU||(m==CL&&a.m!=2)):a.m==1?(m==NOR||m==NAT||m==DU):
          a.m==2?m==DU:a.m==3?m==F0:a.m==4?m==FLAT:a.m==7?m==UP:m==DOWN;
  double eps=0;
  return x==a.x&&cd==a.cd&&mm && b.q>=a.d && b.xl<=a.ex*Q+eps&&b.xh>=a.ex*Q-eps
   && b.yl<=a.ey*Q+eps&&b.yh>=a.ey*Q-eps&&b.ul<=a.u*S+eps&&b.uh>=a.u*S-eps&&
      b.vl<=a.v*S+eps&&b.vh>=a.v*S-eps&&(!a.ttl||b.r[(a.rt<0?4:0)+a.ttl-1]>=abs(a.rt));
 }
 int batch(const vector<Root>& roots,int h,const vector<Observed>& obs){
  hit=false;reason=0;origTime=0;time=0;limit=h;audit=!obs.empty();
  cur.clear();out.clear();for(auto& a:roots)if(a.at==0)root(a);cur.swap(out);peak.clear();
  for(time=1;time<=h;time++){
   hit=false;out.clear();rightmost=0;
   for(const auto& [key,b]:cur){
    if(time==dd){src=b;parent=unpack(key);}
    expand(unpack(key),b,b.standing);
    if(hit&&!audit)return time;
   }
   if(audit){
    auto z=obs[time-1];
    if(z.x>=N)return hit&&time==h?0:time;
    for(auto it=out.begin();it!=out.end();){
     if(!recordMatches(unpack(it->first),it->second,z)){it=out.erase(it);continue;}
     // One-step attribution: narrow to the literal real pose/velocity.
     // Flags not exported by the test may stay conservatively enabled.
     B& b=it->second;b.xl=floor(z.ex*Q);b.xh=ceil(z.ex*Q);
     b.yl=floor(z.ey*Q);b.yh=ceil(z.ey*Q);
     b.ul=floor(z.u*S);b.uh=ceil(z.u*S);b.vl=floor(z.v*S);b.vh=ceil(z.v*S);b.q=z.d;
     b.r={};for(int j=0;j<z.ttl;j++)b.r[(z.rt<0?4:0)+j]=abs(z.rt);
     it++;
    }
    if(out.empty())return time;
   }
   if(verbose){
    const B* a=nullptr;St ex{};
    for(auto& [k,b]:out){auto st=unpack(k);
      if(!a||st.x>rightmost||(st.x==rightmost&&b.uh>a->uh)){rightmost=st.x;a=&b;ex=st;}
    }
    cerr<<time<<":"<<out.size()<<"@"<<rightmost+WEST;
    if(a)cerr<<"("<<ex.m<<","<<a->uh/S<<","<<a->yl/Q<<":"<<a->yh/Q<<","<<a->r[0]/S<<")";
    cerr<<" ";if(time%5==0)cerr<<"\n";
   }
   for(auto& a:roots)if(a.at==time)root(a);
   cur.swap(out);
  }
  return audit?0:h+1;
 }
};
int main(int argc,char**argv){
 setup();fillReach();Run s;s.verbose=argc>1;if(argc==5){s.dd=atoi(argv[2]);s.dx=atoi(argv[3]);s.dv=atoi(argv[4]);}
 Root a{};int H;
 while(cin>>a.X){
  if(a.X==-1){
   int n;cin>>H>>n;assert(H>0&&H<=80&&n>0&&n<=10000);
   vector<Root> group(n);
   for(auto& b:group)cin>>b.at>>b.X>>b.attack>>b.boost>>b.old>>b.ret>>b.ttl>>b.standing;
   cout<<s.batch(group,H,{})<<endl;if(s.verbose)cerr<<"stopKind="<<s.reason<<"\n";continue;
  }
  cin>>a.attack>>a.boost>>a.old>>a.ret>>a.ttl>>a.standing>>H;
  assert(a.X>=3892&&a.X<=3908&&a.ttl>=0&&a.ttl<=4&&H<=80&&H>=-240);
  vector<Observed> o;
  if(H<0){H=-H;o.resize(H);for(auto& z:o){cin>>z.x>>z.ex>>z.ey>>z.u>>z.v>>z.m>>z.cd>>z.d>>z.st>>z.rt>>z.ttl;z.x-=WEST;}}
  cout<<s.batch({a},H,o)<<endl;if(s.verbose)cerr<<"stopKind="<<s.reason<<"\n";
 }
}
~~~~~~

<a id="src-obligations-py"></a>
## obligations.py

[回到本节](README.md)

~~~~~~python
"""Refine *only still competitive* schedule boxes from a verified intake.
Each parent lower remains available. A pruned row is not a feasible route."""
import argparse,concurrent.futures,hashlib,json,tempfile
from pathlib import Path
from castcut import HERE,INF,source,build,controls,call,reqbox,need,read,sha
def active_dates(h):
    for f in list(range(12,h+1))+[INF]:
        for s in list(range(f+12,h+1))+[INF]:
            for d in (1,2,4):yield f,s,d
def inside(z,f,k,d):
    return z['first'][0]<=f<=z['first'][1] and z['second'][0]<=k<=z['second'][1] and bool(z['aim']&d)
def partition(parent,h,stage):
    first=parent['first'];second=parent['second'];aim=parent['aim']
    if stage==1:
        # Bound-to-beat certificate already closed the late-first tail.
        need(first[1]<INF and first[1]-first[0]<=8,'wide competitive parent')
        rows=[([f,f],d,second) for f in range(first[0],first[1]+1) for d in (1,2,4) if d&aim]
    else:
        need(first[0]==first[1] and second==[0,INF],'already split')
        # First two updates within one dash are counted as part of the
        # first cast, not two successive casts.
        earliest=first[0]+12;cuts=list(range(earliest,min(h,earliest+11)+1,3))
        spans=[[u,min(h,u+2)] for u in cuts]
        spans+=[[spans[-1][1]+1,INF]] if spans else [[earliest,INF]]
        rows=[(first,aim,s) for s in spans]
    return [dict(first=f,aim=d,second=s,parentL=parent['L']) for f,d,s in rows]
def run(src,stage,dest,jobs):
    parent=read(HERE/src);h=parent['activeHorizon'];tag=parent['head'];a=next(a for a in controls() if a['head']==tag and a['kind']=='terminal')
    need(parent['base']==sha(HERE/'height.cpp') and parent['source']==hashlib.sha256(source().encode()).hexdigest(),'unverified parent version')
    inherited=[];tasks=[]
    for row in parent['intervals']:
        if row['L']>h:inherited.append(row)
        else:tasks.extend(partition(row,h,stage))
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        b,cs=build(Path(t),parent['x'],parent['y'])
        def evaluate(slot):
            z=dict(slot);l,u=z['first'];aa,bb=z['second']
            val,lg=call(b,reqbox(a['params'],h,l,u,z['aim'],aa,bb),['info'],timeout=240)
            need(len(val)==1,'lost DP result')
            z.update(rawL=val[0],why=int(lg.split('stopKind=')[-1].strip()),L=max(val[0],z['parentL']))
            return z
        paid=[]
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            for i,z in enumerate(pool.map(evaluate,tasks)):
                paid.append(z)
                if (i+1)%10==0 or i+1==len(tasks):
                    print('priced',i+1,'/',len(tasks),'remain',sum(z['L']<=h for z in paid),flush=True)
    rows=inherited+paid;prices=[]
    for f,s,d in active_dates(h):
        owner=[z for z in rows if inside(z,f,s,d)]
        need(len(owner)==1,('not a disjoint cover',f,s,d,len(owner)))
        prices.append(owner[0]['L'])
    lowest=min(prices);openeds=[z for z in rows if z['L']<=h]
    out=dict(head=tag,g=a['g'],U=len(a['steps']),base=parent['base'],source=cs,x=parent['x'],y=parent['y'],
             activeHorizon=h,parentSHA=sha(HERE/src),intervals=rows,splitLower=lowest,
             pricedThisStage=len(paid),inherited=len(inherited),dateAimTriples=len(prices),openTriples=sum(v<=h for v in prices),
             openBoxes=len(openeds))
    if dest:(HERE/dest).write_text(json.dumps(out,indent=1)+'\n',encoding='utf-8')
    print('exact-date/aim cover',len(prices),'triples;',out['openTriples'],'open in',len(openeds),'boxes; L=',lowest)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('parent');p.add_argument('--stage',type=int,choices=(1,2),required=True)
    p.add_argument('--save');p.add_argument('--jobs',type=int,default=3);a=p.parse_args();run(a.parent,a.stage,a.save,a.jobs)
~~~~~~

<a id="src-price-py"></a>
## price.py

[回到本节](README.md)

~~~~~~python
"""Compile the height abstraction; validate its one-update relation or price entrances."""
import argparse,collections,concurrent.futures,gzip,hashlib,json,math,os,subprocess,sys,tempfile,time
from pathlib import Path
from data import HERE,ROOT,OUT,EXE,START,need,sha,sim,read
from testmotion import wslpath,f32
def header(row,lim):return ' '.join(map(str,row+[lim]))+'\n'
def compile(tmp,xbin=1,ybin=8,extra=()):
    b=tmp/'height'
    subprocess.run(['wsl.exe','--exec','g++','-std=c++17','-O3',f'-DXSPLIT={xbin}',f'-DSTRIPE={ybin}',*extra,
                    wslpath(HERE/'height.cpp'),'-o',wslpath(b)],check=True,timeout=75)
    return b
def call(b,raw,flags=(),timeout=300):
    p=subprocess.run(['wsl.exe','--exec',wslpath(b),*flags],input=raw,text=True,
                     encoding='utf-8',capture_output=True,timeout=timeout)
    if p.returncode:raise RuntimeError((p.returncode,p.stderr[-2600:]))
    return [int(i) for i in p.stdout.split()],p.stderr
def observed(s):
    x,y,rx,ry,u,v,m,cd,d,st,ret,ttl=s[:12]
    if m==4 and s[-2][1]<0:m=7
    rt=(1 if ret>=0 else -1)*math.ceil(abs(f32(ret))*8) if ttl else 0
    return [x,format(x-3844+f32(rx),'.17g'),format(y+3048+f32(ry),'.17g'),
            format(f32(u),'.17g'),format(f32(v),'.17g'),m,cd,d,st,rt,ttl]
def fixture(a):
    return header(a['params'],-len(a['steps']))+''.join(' '.join(map(str,observed(s)))+'\n' for s in a['steps'])
def controls():
    d=json.loads(gzip.decompress(OUT.read_bytes()))
    need(d['simSHA']==sha(EXE) and d['rootSHA']==sha(START),'stale controls')
    need(all(a['headSHA']==sha(ROOT/'fork1/kemap'/(a['head']+'.head')) for a in d['cases']),'source changed')
    return d['cases']
def audit(b,rows):
    vals,_=call(b,''.join(map(fixture,rows)))
    need(len(vals)==len(rows),'missing reply')
    bad=[(a['head'],a['kind'],i,observed(a['steps'][i-1]),a['raw'][i-1])
         for a,i in zip(rows,vals) if i]
    if bad:
        print('first failures (paid index, continuous observed fields, raw index):',bad[:6],flush=True)
        raise ValueError(f'{len(bad)}/{len(rows)} true films fell outside the abstraction')
    print('one-step coverage',len(rows),'films,',sum(len(a['steps']) for a in rows),'paid updates',flush=True)
def price(b,rows,lim,verbose,jobs=1):
    # Labels with the same projected initial uncertainty box share a
    # relaxation, not a concrete upper witness or a physical value.
    ps=sorted(set(tuple(a['params']) for a in rows));known={};d=read(ROOT/'optimality/endmotion/values-K4.json')
    old={c['head']:c for c in d['cases']}
    def calculate(p):
        q,log=call(b,header(list(p),lim),['trace'] if verbose else (),timeout=240)
        return p,q,log
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
      for i,(p,q,log) in enumerate(pool.map(calculate,ps)):
        need(len(q)==1,'missing query');known[p]=q[0]
        print(f'{i+1}/{len(ps)}',p,'=>',q[0],flush=True)
        if verbose:print(log,flush=True)
    prices=[]
    for a in rows:
        c=old[a['head']];v=known[tuple(a['params'])]
        # Allow a save & quit to consume only 30 + (16-2) paid updates;
        # all ordinary transition/reload cycles cost more in this range.
        low=max(c['L'],min(44,v))
        need(c['g']==a['g'] and c['U']==len(a['steps']) and low<=c['U'],'witness below price')
        prices.append(dict(head=a['head'],g=c['g'],intervalL=v,L=low,U=c['U'],previous=c['L']))
    return dict(solver=sha(HERE/'height.cpp'),controls=sha(OUT),lim=lim,rows=prices,
                minimumL=min(a['g']+a['L'] for a in prices),minimumU=min(a['g']+a['U'] for a in prices))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--audit',action='store_true');p.add_argument('--price',action='store_true')
    p.add_argument('--heads',nargs='*',default=[]);p.add_argument('--write',action='store_true')
    p.add_argument('--x',type=int,default=1);p.add_argument('--y',type=int,default=8);p.add_argument('--lim',type=int,default=42)
    p.add_argument('--jobs',type=int,choices=(1,2,3,4),default=1)
    p.add_argument('--verbose',action='store_true');a=p.parse_args()
    allrows=controls()
    if a.heads:allrows=[c for c in allrows if c['head'] in a.heads]
    need(allrows,'empty query')
    basis=sha(HERE/'height.cpp')
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        b=compile(Path(t),a.x,a.y)
        if a.audit or not a.price:
            audit(b,allrows)
            c=json.loads(gzip.decompress((HERE/'contacts.json.gz').read_bytes()))
            need(c['rootSHA']==sha(START) and c['simSHA']==sha(EXE),'stale contact references')
            extra=[z for z in c['cases'] if not a.heads or z['head'] in a.heads]
            if extra:audit(b,extra)
        if a.price:
            r=price(b,[z for z in allrows if z['kind']=='terminal'],a.lim,a.verbose,a.jobs)
            need(r['solver']==basis,'source changed while pricing')
            r.update(xsplit=a.x,ystripe=a.y)
            print('scoped total',r['minimumL'],r['minimumU'])
            if not a.heads:
                dest=HERE/f'labels-{a.x}x{a.y}.json'
                if a.write:dest.write_text(json.dumps(r,indent=1)+'\n',encoding='utf-8')
                need(r==read(dest),'published heights changed')
~~~~~~

<a id="src-reentry-py"></a>
## reentry.py

[回到本节](README.md)

~~~~~~python
"""Price the single fixed respawn of end, then cost a save/continue family.
Uses a genuine save_quit/reenter in the *offline* reference from chapter start.
No game/menu input is sent to the native run; no patched state is loaded."""
import argparse,json,subprocess,tempfile
from pathlib import Path
from data import HERE,ROOT,EXE,START,srow,need,sha,read,plan,words,req,runs,sim
from price import fixture,call,wslpath
menu=['1,P','1,U','1','1,U','1','1,U','1,C']
def get(q):return dict(req(q),stop_on_death=False)
def build(tmp):
    base=(HERE/'height.cpp').read_text(encoding='utf-8')
    old='put(x,11,NAT,b);'
    need(base.count(old)==1,'entry construction changed')
    # First actionable normal state after state 14: allow all legal
    # bindings and ground grace, not just those held in our sample.
    new='b=B{};b.xl=b.xh=x*Q;b.q=1;b.gr=6;put(x,0,NOR,b);'
    cpp=tmp/'fresh.cpp';cpp.write_text(base.replace(old,new),encoding='utf-8');b=tmp/'fresh'
    subprocess.run(['wsl.exe','--exec','g++','-O3','-std=c++17',wslpath(cpp),'-o',wslpath(b)],check=True,timeout=60)
    return b
def run(write):
    hd=ROOT/'fork1/kemap/3896_0_0_0.head';prefix,_=plan(hd,words())
    # Monitor all startup frames as well as the end of the wipe, for
    # movement/edge inputs that could be buffered into the re-entry.
    pats=('','R','R,J','L,G','R,D,X','U,Z')
    requests=[{'batch':[get(prefix+menu+([f'{n},'+k if k else str(n)] if n else []))
                        for n in range(72)]} for k in pats]
    batches=runs(requests);startup=[];ready=None;readyTime=None
    for k,ba in zip(pats,batches,strict=True):
        rs=ba['results'];need(all(q['ok'] and not q['warnings'] for q in rs),'startup error')
        events=[e for e in rs[-1]['events'] if e[1] in ('save_quit','reenter')]
        need([e[1] for e in events]==['save_quit','reenter'],'missing actual quit/continue')
        intro=next(i for i,r in enumerate(rs) if r['player']['StateMachine.State']==14)
        first=next(i for i in range(intro,len(rs)) if rs[i]['player']['StateMachine.State']==0)
        T=rs[first]['time'];p=rs[first]['player']
        need(intro==31 and first==67 and T-rs[0]['time']==31*170000 and
             all(r['time']==T and r['player']['Position']==[3896,-3048] and
                 r['player']['Speed']==[0,0] and r['player']['movementCounter']==[0,0]
                 for r in rs[intro:first+1]),'reentry pose/time mismatch')
        need(p['Dashes']==1 and p['Stamina']==110 and p['hopWaitX']==p['varJumpTimer']==
             p['wallBoostTimer']==p['forceMoveXTimer']==p['dashAttackTimer']==0 and
             p['wallSpeedRetentionTimer']<=0 and p['currentLiftSpeed']==[0,0]
             and p['liftSpeedTimer']<=0,'not a clean spawn')
        need(rs[first+1]['time']==T+170000,'first normal update uncharged')
        startup.append(dict(held=k,departToReenter=events[1][0]-events[0][0],intro=first-intro,
                            readyPaid=T//170000,firstPaidState=rs[first+1]['player']['StateMachine.State']))
        ready=first;readyTime=T
    pre=prefix+menu+[str(ready)]; wordsUsed=[
        ['13,R,Z','1,R,J','4,R,J','1,R,U,X','12,R,U','1,R,G,K','14,R,K','16,R','24,R,U,G','28,R','1,R,X','24,R'],
        ['1,R,D,X','5,R,D','1,R,J','14,R','1,R,U,X','10,R,U','12,R,G,K','20,R,U,G','20,R'],
        ['40,L,G','16,U,G','1,R,J','10,J','1,R,X','20,R'],['65,R'],['5,L','1,L,J','15,L,J','1,L,G,K','35,L,G']]
    cases=[];fin=[]
    for p in wordsUsed:
        raw=sim.expand(p)
        rs=runs([{'batch':[get(pre+sim.compress(raw[:i])) for i in range(1,len(raw)+1)]}])[0]['results']
        prev=readyTime;steps=[]
        for r in rs:
            need(r['ok'] and not r['warnings'] and r['room']=='end','wrong post-quit continuation')
            if r['time']==prev:continue
            need(r['time']==prev+170000,'timer skipped');prev=r['time'];steps.append(srow(r))
            if r['stop']!='done':break
        cases.append(dict(params=[3896,0,0,0,0,0,1],steps=steps))
        if r['detail']=='end_city':fin.append([len(steps),p])
    need(fin,'no complete post-save control')
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        b=build(Path(t));v,log=call(b,''.join(map(fixture,cases))+'3896 0 0 0 0 0 1 43\n',['info'])
        need(len(v)==len(cases)+1 and all(i==0 for i in v[:-1]),('post-load motion disagreement',v))
        L=v[-1]
    old=read(ROOT/'optimality/endmotion/values-K4.json')['spawnLower']
    need(min(i[0] for i in fin)>=max(L,old) and old>=25,'post-save control falsifies relaxation')
    report=dict(simSHA=sha(EXE),headSHA=sha(hd),baseSHA=sha(HERE/'height.cpp'),
                entrancePaid=2834,menu=menu,startup=startup,forcedExitLower=30,allowedFreeAtEndOfIntro=2,
                intervalSpawnL=L,previousSpawnL=old,saveFamilyL=30+max(L,old)-2,
                controls=sum(len(z['steps']) for z in cases),postSaveWitness=min(fin))
    dest=HERE/'reentry.json'
    if write:dest.write_text(json.dumps(report,indent=1)+'\n',encoding='utf-8')
    need(read(dest)==report,'save family invoice changed')
    print('first clean spawn motion',L,'previous',old,'single or repeated save family >=',report['saveFamilyL'],
          'tested post-load active steps',report['controls'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');run(p.parse_args().write)
~~~~~~

<a id="src-refine-py"></a>
## refine.py

[回到本节](README.md)

~~~~~~python
"""Refine ONLY the Bellman partition. The transition kernel in height.cpp
is identical. The original intentionally cheaper partition remains pinned
by its own receipt. --emit saves the fully expanded C++ for inspection."""
import argparse,concurrent.futures,gzip,hashlib,json,re,subprocess,tempfile
from pathlib import Path
from price import HERE,ROOT,compile,controls,audit,sha,read,need,wslpath,header,call
def once(s,a,b):
    need(s.count(a)==1,'base transfer layout changed: '+a[:60]);return s.replace(a,b)
def source(vbin):
    base=(HERE/'height.cpp').read_text(encoding='utf-8')
    need(sha(HERE/'height.cpp')==read(HERE/'labels-1x8.json')['solver'],'unpriced base')
    s=once(base,'int v=(int)((k/128)/160);','k/=4*2*257;int v=(int)((k/128)/160);')
    anchor='auto[it,inserted]=out.try_emplace(key(x,i,cd,m,j,v,a.q,a.lock,a.hold),a);\n   if(!inserted)unite(it->second,a);'
    return once(s,anchor,'''
   // Exhaustive CLOSED speed strips; ties may have two owners. The
   // receipt-cap and grace tags split abstract records (not real states).
   constexpr int unit=VBIN*S;
   auto band=[&](int u){return u<0?-ce(-u,unit):ce(u,unit);};
   int kup=band(a.uh);
   for(int k=band(a.ul);k<=kup;k++){
     B w=a;
     int l=k<0?k*unit:k==0?0:(k-1)*unit;
     int u=k>0?k*unit:k==0?0:(k+1)*unit;
     w.ul=max(w.ul,l); w.uh=min(w.uh,u); if(w.ul>w.uh)continue;
     int retained=max(w.r[0],w.r[4]);
     int rtag=(!retained?0:retained<=170*S?1:retained<=325*S?2:3);
     assert(k>=-128&&k<=128);
     Key nk=key(x,i,cd,m,j,v,a.q,a.lock,a.hold)*257+k+128;
     nk=(nk*2+(a.gr>0))*4+rtag;
     auto[it,inserted]=out.try_emplace(nk,w);if(!inserted)unite(it->second,w);
   }'''.replace('VBIN',str(vbin)))
def build(t,x,y,v):
    s=source(v);cpp=t/'partition.cpp';cpp.write_text(s,encoding='utf-8');b=t/'partition'
    subprocess.run(['wsl.exe','--exec','g++','-O3','-std=c++17',f'-DXSPLIT={x}',f'-DSTRIPE={y}',
                    wslpath(cpp),'-o',wslpath(b)],check=True,timeout=60)
    return b,hashlib.sha256(s.encode()).hexdigest()
def query(b,a,lim):
    z,l=call(b,header(a['params'],lim),['info'],timeout=420);why=int(l.split('stopKind=')[-1].strip())
    need(len(z)==1 and z[0]<=len(a['steps']) and why in (0,1,2,3),'invalid result')
    return dict(head=a['head'],g=a['g'],rawLower=z[0],U=len(a['steps']),reason=why,H=lim,
                peakCells=max(int(n) for n in re.findall(r'\d+:(\d+)@',l)))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--x',type=int,default=1);ap.add_argument('--y',type=int,default=4)
    ap.add_argument('--v',type=int,choices=(16,24,32,48,64,96,128),default=64)
    ap.add_argument('--heads',nargs='+');ap.add_argument('--lim',type=int,default=46);ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--emit');ap.add_argument('--save');a=ap.parse_args()
    if a.emit:Path(a.emit).write_text(source(a.v),encoding='utf-8')
    need(a.heads or a.emit,'specify heads or a generated source')
    if a.heads:
        rc=controls();cc=json.loads(gzip.decompress((HERE/'contacts.json.gz').read_bytes()))['cases']
        with tempfile.TemporaryDirectory(dir=HERE) as t:
            b,src=build(Path(t),a.x,a.y,a.v);audit(b,rc+cc)
            sel=[z for z in rc if z['kind']=='terminal' and z['head'] in a.heads]
            need(len(sel)==len(set(a.heads)),'unknown source head');d=[]
            with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
                for r in pool.map(lambda z:query(b,z,a.lim),sel):d.append(r);print(r,flush=True)
            if a.save:
                p=HERE/a.save;p.write_text(json.dumps(dict(base=sha(HERE/'height.cpp'),source=src,x=a.x,y=a.y,v=a.v,
                                                             data=d),indent=1)+'\n',encoding='utf-8')
~~~~~~
