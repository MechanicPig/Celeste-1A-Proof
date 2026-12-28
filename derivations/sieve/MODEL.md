# sieve · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Sieve.lean](Sieve.lean)

- [check_sieve.py](#src-check-sieve-py)
- [dial.py](#src-dial-py)
- [mint.py](#src-mint-py)
- [pair.py](#src-pair-py)
- [sealclock.py](#src-sealclock-py)
- [sievefilms.py](#src-sievefilms-py)
- [socketcut.py](#src-socketcut-py)
- [spurs.py](#src-spurs-py)
- [sumcut.py](#src-sumcut-py)

<a id="src-check-sieve-py"></a>
## check_sieve.py

[回到本节](README.md)

~~~~~~python
"""A read-only comparison by default. Reprice cold/warm branches;
all durable new labels are replayed individually from the original start."""
from socketcut import *
import argparse,subprocess,json,copy
import dial,sealclock,spurs,sumcut,sievefilms
def kernel():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=subprocess.run([exe,'-DwarningAsError=true',S/'Sieve.lean'],capture_output=True,text=True,timeout=90)
    a=p.stdout.splitlines()
    names=('cooled seals gateBudget splits motor monotone enclose kickoff request descent '
           'common localPrice upperChain total strict special').split()
    need(not p.returncode and not p.stderr and len(a)==len(names) and 'sorryAx'not in p.stdout and
         'ofReduceBool'not in p.stdout and all("'Sieve."+n+"'"in x for n,x in zip(names,a)),p.stdout+p.stderr)
    return a
def replace():
    # Separate module path for the old Sash and Underpass scripts.
    p=subprocess.run([sys.executable,S/'pair.py'],capture_output=True,text=True,encoding='utf8',timeout=120)
    need(not p.returncode,p.stderr)
    u=json.loads(p.stdout)
    need((u['total'],u['strictFromW'],u['feeMargin'],u['savedAt9b2044'],u['savedAt9bAll'],u['length'],u['totals'])==
        (1450,1979,375,61,57,903,[2927,3302]),'bad transfer')
    return u
def challenge(F,r,at,z,b):
    out=[]
    def reject(test,fn,txt):
        try:fn()
        except ValueError as e:need(txt in str(e),('unexpected',test,e))
        else:raise ValueError('missing rejection: '+test)
        out.append(test)
    reject('gap at 5',lambda:geometry(F-{(162,-125)},r,at),'gap')
    reject('gap at 9',lambda:geometry(F-{(413,-242)},r,at),'gap')
    reject('rock in 12',lambda:spurs.masks(r,F|{(430,-335)}),'clutter')
    bad=copy.deepcopy(r);bad['9']['entities'][0]['width']=24
    reject('wrong slat',lambda:geometry(F,bad,at),'upper 9')
    reject('first clock spill',lambda:sealclock.split(1203,1900,2886),'outside split')
    reject('middle clock spill',lambda:sealclock.split(700,1918,2886),'unsafe leg')
    reject('last clock spill',lambda:sealclock.split(750,1697,2886),'unsafe leg')
    reject('one less camera',lambda:sumcut.get(z,dict(uniform=1825)),'uncertified ordinary clock')
    payment=copy.deepcopy(z);payment['minima'][1]=76
    reject('cheap reload',lambda:sumcut.get(payment,sealclock.limits()),'chain')
    need(sealclock.split(1202,1202+1217,1202+1217+1188)[-1][0]==986 and
         b['afterW'][0]==b['afterW'][1] and b['afterE'][1]>b['afterE'][0],'sensitivity')
    need(8*4834+1000+5000+974000<1019000 and
         (7*Q(900)*dt-105)>0,'lost early sketch counterexample')
    need(13*4001+3170>=53000>13*4001,'omitted non-rising request')
    return out+['seventh gravity delta positive','13 fast plus illegal free slow']
def audit():
    _,r,at,F=atlas()
    pred=sumcut.verify_parents()
    k=kernel();phys=physics();geom=geometry(F,r,at);proof=source_bound()
    limits=sealclock.limits()
    z=spurs.audit(r,F)
    b=sumcut.get(z,limits)
    trials=challenge(F,r,at,z,b)
    s=replace()
    obs=sievefilms.replay()
    need(s['root']==obs['root'] and s['sim']==obs['executable'],'different builds')
    files='Sieve.lean socketcut.py sealclock.py dial.py spurs.py sumcut.py mint.py new.json pair.py sievefilms.py check_sieve.py'.split()
    return dict(files={f:sh(S/f)for f in files},parents=pred,physics=phys,kernel=k,
       slot=geom,depth=proof,windows=limits,upperRooms=z,bill=b,relation=s,controls=obs,
       challenges=trials,advancedGame=False)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    data=audit();f=S/'certificate.json'
    obj=json.dumps(data,indent=1,ensure_ascii=False)+'\n'
    if args.write:f.write_bytes(obj.encode())
    need(read(f)==json.loads(obj),'result mismatch')
    print({k:data['bill'][k]for k in ('after11','afterE','afterW','lower','west','cutoffs','unchangedUpper')},
       {k:data['relation'][k]for k in ('feeMargin','total')},'tests',len(data['challenges']))
~~~~~~

<a id="src-dial-py"></a>
## dial.py

[回到本节](README.md)

~~~~~~python
"""Prove universal vertical deadlines by induction on sensor age.
1 tick here is a Player update in a stationary first visit, never
a raw freeze sample. Units of H are 1/1000 px, rounded outward."""
from socketcut import *
import hashlib
RAIL=cert('ridge')['clock']['rail']
def high(d):return 2616000 if d=='11' else 3019000
def initial(d):
    return {'11':2518198,'12a':2801001,'wide':2809000}[d]
def cap(t,delay):return max(0,min(30,t-delay))
def grants(d,i):
    # (eligibility threshold, increment, cap) before continuous rise.
    # h' <= min(h+increment,cap). Hot rail and snap not simultaneous.
    wide=(d=='wide')
    v=5000 if i or wide else 4001
    yield 0,v,10**8
    if d=='11':return
    for s in (2944000,2976000,2984000,2992000):
        yield s-19000,v+1000,s+2000+v
        u=5000 if wide else 4001
        yield s-7000,u+7000,s+2000+u
def arrows(d,t,j,w,delay):
    for i in range(j,min(j+2,cap(t,delay))+1):
        diff=1000*(RAIL[i]-RAIL[j])
        of=(2562000 if d=='11' else 2842000)+1000*RAIL[i]
        follow=diff if w or d=='wide' else 0
        yield i,max(0,w-1),diff,of,follow,list(grants(d,i))
        # ClimbHop writes a pointer and the height of that contact is
        # bounded by the real current top. No board near either top.
        if d!='wide':yield i,12,diff,of,follow,[(0,2001,of+2001)]
def reach(h,b):
    i,w,dd,border,extra,gs=b
    z=max(h,min(h+dd,border))+extra
    return max(min(z+v,lim) for test,v,lim in gs if z>=test)
def want(goal,b):
    i,w,dd,border,extra,gs=b
    # Independent inverse. Never substitute the inverse of free
    # displacement for the inverse of a capped rise.
    t=min((max(goal-v,g) for g,v,lim in gs if lim>=goal),default=None)
    if t is None:return None
    t-=extra
    return t-dd if t<=border else t
def reverse(d,N,delay):
    q={};n=0
    target=high(d)
    for t in range(N,-1,-1):
        prev={}
        for j in range(cap(t,delay)+1):
            for w in range(13 if d!='wide' else 1):
                a=target
                if t<N:
                    for b in arrows(d,t+1,j,w,delay):
                        wantNext=q[b[:2]]
                        h=want(wantNext,b)
                        if h is not None:
                            need(reach(h-1,b)<wantNext<=reach(h,b),'inverse edge')
                            a=min(a,h)
                        else:need(reach(10**7,b)<wantNext,'missing inverse')
                        n+=1
                prev[j,w]=a
        q=prev
    return [q[0,0],n]
def dial(d,delay,inv=True):
    rows=[{(0,0):initial(d)}];n=0
    for t in range(1,45):
        out={}
        for (j,w),h in rows[-1].items():
            for b in arrows(d,t,j,w,delay):
                k=b[:2];out[k]=max(out.get(k,0),reach(h,b));n+=1
        rows.append(out)
        if max(out.values())>=high(d):break
    peaks=[max(z.values()) for z in rows]
    need(max(peaks[:-1])<high(d)<=peaks[-1] and t+3<58,'no finite cut')
    rev=[]
    if inv:
        rev=[reverse(d,k,delay) for k in (t-1,t)]
        need(rev[0][0]>initial(d)>=rev[1][0],'two different answers')
    hashAll=hashlib.sha256(repr([sorted(z.items())for z in rows]).encode('ascii')).hexdigest()
    return dict(deadline=t,peaks=peaks,inverse=rev,edges=n,cells=sum(map(len,rows)),sha=hashAll)
def cold():
    # The old sensor envelope at t=19, NOT the free threshold + a
    # separate full step. Lower spring gets an optimistic 8 px margin.
    cols=[2434000]
    for t in range(1,20):
        h=cols[-1]
        h=max(h,2464000)if h>=2445000 else h
        h+=3170 if t<=11 else 4001
        cols.append(max(h,2464000) if h>=2445000 else h)
    need(cols[18]<2517000<=cols[19]==initial('11') and
         [-x[2]for x in cert('ridge')['early']['layers'][:19]]==cols[1:],'sensor')
    return cols
def delay():
    need(waits(.1)==6 and RAIL==[0,0,0,1,1,2,3,4,6,7,9,10,12,14,16,19,21,24,26,29,32,35,38,41,44,47,51,54,57,61,64],'clock')
    # First possible positive phase: contact in body read k, trigger
    # in the same scene update at the earliest, six decrements, yield
    # null, then first move. Even give one extra scene update.
    lines=[]
    for t in range(41):
        for c in range(t+2): # number of later ZipMover updates through k+t
            phase=min(30,max(0,c-6-1))
            need(phase<=cap(t,6),'phase schedule')
        lines.append(cap(t,6))
    return lines
def compare():
    out={n:dial(n,6 if n!='wide'else 3)for n in ('11','12a','wide')}
    out['oldDelay']={n:dial(n,3,False)['deadline']for n in ('11','12a')}
    return out
~~~~~~

<a id="src-mint-py"></a>
## mint.py

[回到本节](README.md)

~~~~~~python
"""Propose extra delayed refunds; proposals are not proof, see pair.py.
Rerunning without --write compares with the saved word set."""
import sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sash'))
from inlet import *
def stems():
    a=directory()
    return (a[active(3812,'L',0,1,11,0)][:15],
        a[active(3828,'R',0,-1,11,0)][:15]+['4,R'],
        a[active(3814,'L',0,1,11,0)][:13])
def proposals():
    L,R,A=stems()
    # The old west-only state at 3815: drift right then face left.
    yield A+['1,J','2,L,J','1,R,J','2,L,J','7,R,J','1,L,J','1,G,K','1']
    # Previous jump reach: x3812.4055 + 2.1667 is just out of range.
    # Buy two distinct approach residues and a true left-facing catch.
    for root,d in ((L,'L'),(R,'R')):
        for n in range(2,16):
            for first in (n,max(1,n-2),max(1,n-3)):
                for tap in (0,1,2,n-1):
                    h=[('J' if j<first else '')for j in range(n)]
                    for j in range(n-tap,n):h[j]=(d+','+h[j]).strip(',')
                    if d=='R':h=['J'if j<first else '' for j in range(n)]
                    for keep in (1,2,4,8,16):
                        yield root+sim.compress(h)+['1,K','1,G,J']+([str(keep-1)+',J']if keep>1 else [])+['15']
    # Air drift while facing the original wall. Repetitions are used
    # just to locate the price contacts, never to justify pruning.
    for root,d in ((L,'L'),(R,'R'),(A,'L')):
        far='R'if d=='L'else 'L'
        for j in range(3,16):
            for out in range(1,min(j-1,5)+1):
                for inward in range(min(j-out-1,5)):
                    for hold in (1,12):
                        h=['J']+['J']*(j-out-inward-1)+[d+',J']*inward+[far+',J']*out+[d+',J','K,G']
                        if hold>1:h+=['K']*(hold-1)
                        yield root+sim.compress(h)+['14']
def generate():
    defs=sorted(set(map(tuple,proposals())))
    seen={}
    # No transitions here: find dispatch, trim exactly, then replay from
    # the chapter with literal idle inputs over the scene transition.
    def req(p):return dict(inputs=p,player=True,time=True,rows='last',stop_on_room=True)
    for d,x in zip(defs,go(defs,True,req,part=60),strict=True):
        if x['stop']!='room'or x.get('detail')!='10a':continue
        p=x['player']
        if p['wallBoostTimer']<=0 or p['wallSpeedRetentionTimer']>0 or p['dashAttackTimer']>0:continue
        col=p['Position'][0]
        if col not in range(3815,3826)or p['moveX']==p['wallBoostDir'] or p['wasDucking']:continue
        life0=life(p['wallBoostTimer'],charge)
        u=p['wallBoostDir']
        if not 2<=life0<=12 or p['Facing'][0]!=('L'if u==1 else 'R'):continue
        key=active(col,p['Facing'][0],0,u,life0,0)
        raw=x['frames'][-1][0]-readframe-len(sim.expand(HEAD))
        w=sim.compress(sim.expand(d)[:raw])+['40']
        v=(raw,len(w),w)
        if key not in seen or v<seen[key]:seen[key]=v
    print(len(defs),'dispatches tested;',len(seen),'possible tags')
    need(active(3815,'L',0,1,11,0)in seen,'lost manual correction')
    return [[*k,v[2]]for k,v in sorted(seen.items())]
if __name__=='__main__':
    q=generate()
    if '--write'in sys.argv:(D/'new.json').write_bytes((compact(q)+'\n').encode())
    else:need(read(D/'new.json')==q,'different proposals')
~~~~~~

<a id="src-pair-py"></a>
## pair.py

[回到本节](README.md)

~~~~~~python
"""Independent original-prefix validation of each label. Isolate the
modules that use the Sash table from the newer numerical code."""
from mint import *
def proof():
    keys=read(D/'new.json')
    earlier=read(S/'certificate.json')
    need(earlier['proof']['total']==1419 and all(sh(S/n)==v for n,v in earlier['files'].items()),'Sash drift')
    ref=read(D.parent/'switchback/certificate.json')['observedCut']
    md=baseline()
    book={tuple(a[:8]):a[-1]for a in keys}
    need(len(keys)==len(book)==31 and not set(book)&set(directory()),'duplicate')
    need(not set(book)&{tuple(q[:8])for q in earlier['proof']['new']},'old tag')
    # All new labels have no active dash attack, a real delayed refund,
    # a quiet bank and a middle column. Underpass accepts no such refund.
    index=[];paths=[HEAD+p for p in book.values()]
    for k,z,u in zip(book,paths,go(paths,fn=prior.flight,part=6),strict=True):
        sig,hi=interface(md,u,z)
        p=u['player']
        x,f,duck,sign,t,l,code,ul=k
        need(sig==k==active(x,f,0,sign,t,0) and 3815<=x<=3825 and 2<=t<=12 and
            sign=={'L':1,'R':-1}[f] and p['moveX']!=sign and p['wallSpeedRetentionTimer']<=0
            and p['wallBoostDir']==sign and life(p['wallBoostTimer'],charge)==t,'new class')
        cost=price(u)
        index.append([*k,cost,cost+1-121,hi,digest([u['digestPlayer'],u['digestWorld']])])
    special=active(3815,'L',0,1,11,0)
    a=HEAD+book[special];w=HEAD+ref['westWord'];rest=ref['sameSuffix']
    # Retain the failed trial that included 11 extra J samples.
    mistake=a[:len(HEAD)+13]+['11,J']+a[len(HEAD)+13:]
    ua,uw,ta,tw,err=runs([prior.flight(a),prior.flight(w),prior.expanded(a+rest),
            prior.expanded(w+rest),prior.flight(mistake)])
    try:interface(md,err,mistake)
    except ValueError as ex:need(str(ex)=='transfer','changed failed boundary')
    else:raise ValueError('misaligned transfer accepted')
    need(interface(md,ua,a)[0]==interface(md,uw,w,True)[0]==special,'unequal slot')
    need(price(uw)==2462 and price(ua)==2087 and digest([uw['digestPlayer'],uw['digestWorld']])==ref['digest'],'unpriced west')
    def follow(u,v):
        n=len(u['frames']);f=u['frames'][-1][0]
        need(v['stop']=='cutscene'and v['events'][-1][1:]==['cutscene','end_city']and
            v['frames'][:n]==u['frames'] and len(v['frames'])==n+903 and price(v)-price(u)==840,'ending')
        part=lambda rows:[[t-f,*q]for t,*q in rows if t>f]
        return dict(motion=part(v['frames']),events=part(v['events']),
            fees=[x-u['time']for x in v['times'][n:]],
            entities={k:part(l)for k,l in v['tracked'].items()if part(l)})
    leaf=follow(ua,ta)
    need(follow(uw,tw)==leaf and len(leaf['entities'])==9 and
         [leaf['motion'][i][3]for i in (0,1)]==[10.833354,125.66666],'divergence')
    changed=sorted(k for k,v in ua['player'].items()if uw['player'][k]!=v)
    need(set(changed)==set('PreviousPosition StrawberryCollectResetTimer beforeDashSpeed fastJump forceMoveX framesAlive highestAirY lastDashes playFootstepOnLand wallSpeedRetained'.split()),'new reader?')
    def visits(u):return [[n,u['times'][f-readframe-1]//170000]for f,k,n in u['events'] if k=='entered'and f>=3032]
    need(visits(uw)==ref['visits'] and visits(ua)==[['9b',1968],['10a',2087]],'not W-E pair')
    allprices=([q[-2] for q in read(P/'keystone/certificate.json')['coverage']['table']]+
        [q[-2] for q in earlier['proof']['new']]+[q[8]for q in index])
    need(len(allprices)==1450,'table size')
    last=max(allprices)-120
    port=read(P/'portico/certificate.json')['substitute']
    need(port['minW']==1968+71 and port['bands'][0]==[2012,2047,[[0,11,71,1908]]],'from 9b')
    return dict(rows=index,key=list(special),mismatchFields=changed,
        minmax=[min(q[8]for q in index),max(q[8]for q in index)],total=len(allprices),strictFromW=last,
        strictAtPrevious=sum(p<last-1+121 for p in allprices),
        savedAt9b2044=port['minW']+121-max(allprices),savedAt9bAll=1968+67+121-max(allprices),
        feeMargin=price(uw)-price(ua),visits=[visits(ua),visits(uw)],totals=[price(ta),price(tw)],
        suffixHash=digest(leaf),length=len(leaf['motion']),objects=len(leaf['entities']),
        negative=err['events'][-1],sim=sh(EXE),root=sh(START),previous=sh(S/'certificate.json'))
if __name__=='__main__':print(compact(proof()))
~~~~~~

<a id="src-sealclock-py"></a>
## sealclock.py

[回到本节](README.md)

~~~~~~python
"""Pay only for updates on the same side of a measured velocity cut. Sieve."""
from socketcut import *
def steps(g,a,b):
    d={a:0}
    for _ in g:
        for u in list(d):
            for v in g[u]+['1']:d[v]=min(d.get(v,10**5),d[u]+int(v!='1'))
    need(all(d[v]<=d[u]+int(v!='1') for u in d for v in g[u]+['1']),'door metric')
    return d[b]
def peak(s,n):
    cap=price.bounds(n,s)[n]
    return [n,cap,math.floor(2**31-1-cap*dt-256)]
def limits():
    g=cert('landmarks')['projection']
    doors=[steps(g,a,b) for a,b in [('1','6'),('6','9'),('9','10a'),('10a','end')]]
    need(doors==[6,7,2,4],'door counts')
    cameras=[37*t for t in (doors[0],doors[1],doors[2]+doors[3])]
    p=cert('portico')['fees']
    pr=cert('isthmus')['bill']
    # Future charges use no sign-sensitive horizontal bound. The
    # improved Via charge is used only after its entire interval is safe.
    need([pr['first6'],pr['to9'],p['from9'],cert('returngate')['bill']['wide'],pr['post11']]==
         [557,513,142,102,233] and cert('viaduct')['ledger']['mid']==556,'premises')
    head=[0,557,557+556];tail=[513+142+102+233,142-8+102+233,0]
    base=[900,7000,7000]
    horizon=[]
    for seed in base:
        l=price.bounds(1010,seed)
        need(all(a<b for a,b in zip(l,l[1:])),'nonmonotone limit')
        n=max(t for t,b in enumerate(l) if b*dt+256<2**31-1)
        horizon.append(n)
    need(horizon==[1000,986,986],'numeric horizon')
    budgets=[h-20+c+b+a for h,c,b,a in zip(horizon,cameras,head,tail)]
    lim=min(budgets)
    checks=[peak(s,lim+20-c-b-a) for s,c,b,a in zip(base,cameras,head,tail)]
    need(lim==2192 and min(q[-1]for q in checks)>0 and peak(900,1001)[-1]<0,'bounds')
    # Metrics depend on the dates only, not on the split player fields.
    splitCaps=[h+c-20-k for h,c,k in zip(horizon,cameras,(0,8,0))]
    need(splitCaps==[1202,1217,1188],'cuts')
    return dict(doors=doors,cameras=cameras,seeds=base,safeThrough=horizon,otherHead=head,
          otherTail=tail,ceilings=budgets,uniform=lim,checks=checks,splitCaps=splitCaps,
          lastOK=[peak(s,h) for h,s in zip(horizon,base)],
          firstFail=[peak(s,h+1) for h,s in zip(horizon,base)])
def split(g6,g9,finish):
    t=[g6-222+20,g9-g6-259+20+8,finish-g9-222+20]
    need(0<=g6<=g9<=finish and min(t)>=0 and max(t)<=1000,'outside split contract')
    q=[peak(s,k)for s,k in zip((900,7000,7000),t)]
    need(min(z[-1]for z in q)>0,'unsafe leg')
    return q
~~~~~~

<a id="src-sievefilms-py"></a>
## sievefilms.py

[回到本节](README.md)

~~~~~~python
"""Replay each observation from the one original pre-input snapshot."""
import sealclock
from socketcut import *
import tracks,dial
g=tracks.film
def req(path):return dict(inputs=path,stop_on_room=False,time=True,player=True,track=['ZipMover'])
def replay():
    start=read(g.START)['frame']; ctrl=g.join(g.ROW)
    root=g.join(g.ROW[:5],enter_after_last=True)
    edge=g.sim.expand(g.ROW[5])
    def case(k):return root+g.sim.compress(edge[:-k]+['R,J']*k)+['40']
    warm=g.join(g.ROW[:16],enter_after_last=True)+read(g.D/'11.plan')['inputs'][:6]+['9,R,J','27,R','80,R,G']
    asc=g.join(g.rows_from_receipt(ROOT/'continuation/elevator18.head'))
    c,a,b,v,w,u,z=g.runs([req(p)for p in (ctrl,case(1),case(2),case(1)+['7'],case(2)+['7'],warm,asc)])
    need(c['stop']=='cutscene'and c['events'][-1][1:]==['cutscene','end_city']
       and c['time']==2887*170000 and g.SCORE['native_ticks_100ns']==490790000,'root outcome')
    def when(o,f):return o['times'][f-start-1]//170000
    def ready(o,n):return next(t for t,k,j in o['events']if k=='entered'and j==n)
    def interval(o,n):
        f=ready(o,n);return f,when(o,f)
    for x in (a,b):
        need(x['events'][-1]==[1792,'entered','6']and x['time']==818*170000 and
            x['player']['Position']==[1324,-1033] and x['player']['Speed']==[0,-105],'bank roots')
    need(a['frames'][-1]==b['frames'][-1]and a['player']['wallSpeedRetentionTimer']<=0
        and b['player']['wallSpeedRetentionTimer']==.06 and b['player']['wallSpeedRetained']==21.666708,
        'bank counterexample')
    va,vb=v['frames'][-7:],w['frames'][-7:]
    need(va[:-1]==vb[:-1]and va[-1][3]==0 and vb[-1][3]==10.833354 and
         v['times'][-7:]==w['times'][-7:]==[i*170000 for i in (818,818,818,819,820,821,822)],
         'late release')
    fields=['Position','Speed','movementCounter','wallSpeedRetentionTimer','wallSpeedRetained','dashCooldownTimer']
    branches=[{s:m['player'][s] for s in fields} for m in (a,b)]
    t6,g6=interval(c,'6');t9,g9=interval(c,'9')
    need([t6,g6,t9,g9]==[1792,818,2895,1837],'wrong gates')
    paid=[f[0] for f in c['frames'][1:] if when(c,f[0])>when(c,f[0]-1)]
    def left(t,n):return [k for k in paid if k<=t][-n:]
    def right(t,n):return [k for k in paid if k>t][:n]
    queries=[left(t6-40,10),right(t9,8)]
    t12,g12=interval(c,'12')
    need(g12==2484,'wrong low branch')
    queries.append([t12]+right(t12,20))
    raw=g.sim.expand(ctrl);samples=[]
    frames=[t for y in queries for t in y]
    vals=g.runs([dict(inputs=g.sim.compress(raw[:t-start]),stop_on_room=False,player=True,
                      rows='last',time=True)for t in frames])
    for t,j in zip(frames,vals,strict=True):
        p=j['player']
        need(j['frames'][-1]==c['frames'][t-start-1] and j['time']==c['times'][t-start-1],'prefix drift')
        x,y=p['Position'];h=round(1000*(-y-2*min(p['movementCounter'][1],0)))
        samples.append([t,when(c,t),x,y,h,*p['Speed'],p['wallSpeedRetentionTimer'],
            p['wallSpeedRetained'],p['liftSpeedTimer']])
        if t in queries[0]:
            need(1308<=x<=1324 and -1021<=y<=-975 and p['liftSpeedTimer']<=0,'western seal')
        if t in queries[1]:
            need(3276<=x<=3300 and -1945<=y<=-1910 and p['liftSpeedTimer']<=0 and p['dashCooldownTimer']>0,'eastern seal')
        if t in queries[2]:
            import spurs
            lim=max(x0 or 0 for x0 in spurs.pad()['series'][queries[2].index(t)])
            need(h<=lim,'first plateau')
    def motor(o,n,idx,base,sensor,k):
        f,origin=interval(o,n)
        xs=o['tracked']['Celeste.ZipMover@'+n+'#'+str(idx)]
        first=next(t for t,_,y in xs if y<base)
        low=next(t for t,x,y,*_ in o['frames']if t>f and y<=-sensor+.5)
        need(when(o,low)-origin>=k and when(o,first)-origin>=k+9,'early zip')
        seen=[]
        for t,_,y in xs:
            if t<=f or t>first+22:continue
            e=when(o,t)-origin-k
            need(base-y<=dial.RAIL[dial.cap(e,6)],'schedule')
            if t>=first-2:seen.append([t,when(o,t)-origin,int(base-y)])
        return dict(ready=f,first=first,sensor=low,k=k,window=seen)
    arms=[motor(u,'11',17,-2560,2517,19),motor(z,'12a',6,-2840,2797,1)]
    need([e['first']for e in arms]==[3491,3863],'timing control')
    return dict(root=sh(g.START),executable=sh(g.EXE),movie=sh(g.MOVIE),
            checkpoints=samples,placed=branches,drift=[va,vb],actual=sealclock.split(g6,g9,2887),motors=arms)
~~~~~~

<a id="src-socketcut-py"></a>
## socketcut.py

[回到本节](README.md)

~~~~~~python
"""Conditional arithmetic safety windows, not a gameplay policy.
All new certificates use the same world and original chapter as Switchback."""
from pathlib import Path
import sys, math, collections, struct
from fractions import Fraction as Q
S=Path(__file__).resolve().parent;P=S.parent
sys.path.insert(0,str(P/'switchback'))
import price
from makefold import atlas,read,ROOT,sh,need,KB,dt,box
cert=price.cert
f32=lambda x:struct.unpack('<f',struct.pack('<f',x))[0]
def waits(s):
    n=0;t=f32(s)
    while t>0:n+=1;t=f32(t-dt)
    return n
def order(file,tokens):
    a=file.read_text(encoding='utf-8-sig')
    i=0
    for tok in tokens:
        need(tok in a[i:],('sequence',str(file.name),tok))
        i=a.index(tok,i)+len(tok)
def physics():
    mon=KB.parent/'Monocle'
    src=cert('switchback')['physics']['sources']
    need(all(sh(KB/(k+'.cs'))==x for k,x in src.items()),'different controller')
    p=KB/'Player.cs'
    order(p,['if (wallBoostTimer > 0f)','if (moveX == wallBoostDir)','Speed.X = 130f * (float)moveX;',
       'moveX = forceMoveX;', 'climbHopSolid = null;', 'MoveHExact((int)vector.X);',
       'if (wallSpeedRetentionTimer > 0f)','if (Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained))',
       'wallSpeedRetentionTimer = 0f;', 'else if (!CollideCheck<Solid>(Position + Vector2.UnitX * Math.Sign(wallSpeedRetained)))',
       'Speed.X = wallSpeedRetained;', 'wallSpeedRetentionTimer -= Engine.DeltaTime;',
       'if (hopWaitX != 0)','if (Math.Sign(Speed.X) == -hopWaitX || Speed.Y > 0f)',
       'base.Update();','MoveV(-40f * Engine.DeltaTime);','MoveVExact(3);',
       'MoveH(Speed.X * Engine.DeltaTime, onCollideH);','MoveV(Speed.Y * Engine.DeltaTime, onCollideV);'])
    order(p,['public void OnTransition()', 'forceMoveXTimer = 0f;', 'public void BeforeUpTransition()',
       'Speed.X = 0f;', 'varJumpSpeed = (Speed.Y = -105f);','AutoJump = true;', 'dashCooldownTimer = 0.2f;',
       'private void OnCollideH(', 'DuckFreeAt(', 'if (Speed.Y == 0f && Speed.X != 0f)', 'i <= 4',
       'if (wallSpeedRetentionTimer <= 0f)', 'wallSpeedRetained = Speed.X;', 'wallSpeedRetentionTimer = 0.06f;',
       'Speed.X = 0f;', 'private void NormalEnd()', 'wallBoostTimer = 0f;', 'wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;',
       'private void ClimbBegin()', 'Speed.X = 0f;', 'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;'])
    order(KB/'Actor.cs',['movementCounter.X += moveH;', 'MidpointRounding.ToEven','movementCounter.X -= num;',
         'MoveHExact(num,','public bool MoveHExact(','while (moveH != 0)','movementCounter.X = 0f;','X += num;'])
    order(KB/'Level.cs',['UpdateTime();','else if (FrozenOrPaused)','else if (!Transitioning)','base.Update();',
          'foreach (Entity item4 in base[Tags.TransitionUpdate])','transition.Update();'])
    order(KB/'ZipMover.cs',['private IEnumerator Sequence()', 'if (!HasPlayerRider())','yield return 0.1f;',
          'float at = 0f;', 'yield return null;', 'at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime);','MoveTo(vector);'])
    order(mon/'Coroutine.cs',['if (waitTimer > 0f)','waitTimer -=','else','if (enumerator.MoveNext()','waitTimer = (float)enumerator.Current;'])
    ds=[waits(x)for x in (.06,.1,.16,.2,.25)]
    need(ds==[4,6,10,12,15] and dt==Q(f32(.0166667)),'timers')
    return dict(waits=ds,sources={**src,'ZipMover':sh(KB/'ZipMover.cs'),'Coroutine':sh(mon/'Coroutine.cs')})
def rect(F,a,b,lo,hi,pad):
    # a..b = legal physical centers. Check the complete pixel sweep,
    # not just occupied tiles in the entry row. Includes duck recovery.
    need(b-a>6 and a%8==b%8==4,'bad cut')
    n=0
    for f in range(lo-pad,hi+pad+1):
        for h in (6,11):
            need(not box(a-4,f-h,b-a+8,h)&F,('clutter',f,h))
            for x in (a-1,b+1):need(box(x-4,f-h,8,h)&F,('gap',f,h,x))
            n+=b-a+3
    return n
def geometry(F,r,at):
    j=cert('landmarks')
    need(j['firstFrontiers']['6']==[dict(source='5',dest='6',mode='U',floorX=[[1308,1324]],
           readyFloorY=[-1036,-1033],integerProvedBeforeThisFirstGate=True)],'5 outlet')
    for a in ('5','5z'):
        z=j['conditionedRoof'][a]
        need(z['ok'] and z['survivingFootAtLeast']==-1021,'above top')
    need(r['5']['spawns']==[[1056,-752],[1336,-752]] and r['5a']['y']==-824 and
         r['5z']['x']+r['5z']['width']==1024 and r['5']['y']==-1024,'alternative entry')
    # At F=-971 a duck at X=1307 already intersects the last west row.
    a=rect(F,1308,1324,-1021,-975,4)
    need(box(1296,-1048,8,72)<=F and box(1328,-1040,8,64)<=F,'side shoulder')
    # Full old strength even well after LiftBoost itself has expired.
    up=290*dt+Q(1,2**18)
    need(974+5+8*up+1<1019 and up<5,'not enough reads')
    need(852+10+12*5+2*24<975,'direct or following car')
    # 9: upper 8 steps; give a full board drift even before overlap.
    b=rect(F,3276,3300,-1945,-1910,0)
    need(1913+8*(1+3)==1945 and 160*dt+Q(1,2**18)<3 and 40*dt+Q(1,2**18)<1,'shaft 9 reach')
    # Seven full gravity updates can cross zero by a fraction. Debit
    # both late reads, even though AutoJump normally holds the rise.
    grav=900*dt+Q(1,2**16)
    need(-105+6*grav<0<=-105+7*grav<1 and -105+8*grav<16 and
         -1913+2<r['9']['y']+r['9']['height'],'initial motion')
    rows={}
    for n in ('5','5a','5z','8b','9','11','12','12a'):
        need(at[n]['windPattern']=='None' and not at[n]['space'] and not at[n]['underwater'],'air')
        rows[n]=[[e['type'],e['x'],e['y'],e.get('width'),e.get('height'),e.get('nodes')]
                 for e in r[n]['entities']if e['type'] in ('zipMover','jumpThru','spring','fallingBlock','dashBlock')]
    need(all(z[2]>=-896 and all(y>=-896 for x,y in z[5] or []) for z in rows['5']),'upper 5')
    need(rows['9']==[['jumpThru',3272,-1928,32,None,None],['zipMover',3312,-2016,24,40,[[3448,-2016]]],
          ['jumpThru',3424,-2048,24,None,None]],'upper 9')
    need(all(a[1]==a[5][0][0]for a in rows['8b']if a[0]=='zipMover'),'transverse carry')
    need([k for k,z in j['projection'].items() if '9' in z and k in ('8','8b','7','7a','9z')]==['8b'],'front 9')
    return dict(ordinaryTests=a+b,ambient=rows,bands=[[1308,1324,-1021,-975,9],[3276,3300,-1945,-1910,8]],
        topIfOnly8=math.ceil(1000*(974+5+8*up+1)),clock9=[1913+t*4 for t in range(9)])
def age(width,f0,unseal=False):
    # U = unconstrained entry bank, D = live direction pending, H =
    # newly deposited and trapped (possibly exportable at the very end).
    # Fresh finite sources are separately covered by the envelope.
    need(width>=16 and 73*(width+1)<2000,'sweep interval')
    states={'U4','D','X'};layers=[sorted(states)]
    for _ in range(10):
        q=set()
        for k in states:
            if k[0] in 'UH' and int(k[1])>1:q.add(k[0]+str(int(k[1])-1))
            if k[0]=='H' and not unseal:continue
            q.add('H4')
            if f0 and k!='D':q.add('D')
        states=q;layers.append(sorted(q))
    return layers
def source_bound():
    out=[]
    for width,k,new in [(16,9,True),(24,8,False)]:
        layers=age(width,new)
        need(layers[k-1]==['H1'] and not layers[k] and age(width,new,True)[k],'store proof')
        h=price.bounds(k,2000)
        need(h[-1]<7000,'fresh bound')
        out.append(dict(depth=k,frontier=layers[:k+1],fresh=h))
    return out
~~~~~~

<a id="src-spurs-py"></a>
## spurs.py

[回到本节](README.md)

~~~~~~python
"""Link the two lift envelopes across one *shared* height f."""
from socketcut import *
import dial,sealclock
def masks(r,F):
    g=cert('bubblegate')['cut']['adj']
    need(r['11']['y']==r['12']['y']+r['12']['height']==-2680 and
       not r['12']['triggers'] and r['12a']['spawns']==[[3832,-2720]],'reload')
    need([o['type']for o in r['11']['triggers']]==['cameraTargetTrigger'] and
         all(y==-2432 for x,y in r['11']['spawns']),'reload shoulder')
    frame=cert('ridge')['terrain']['sealed']
    for band in [[3549,3571,-2615,-2563],[3453,3467,-2685,-2619],[3565,3579,-2751,-2664],
                 [3625,3635,-2759,-2731],[3813,3835,-2930,-2787]]:
        need(band in frame,'changed ridge')
    # Upper shaft: the final crossing from below F=-2674 is in the
    # mouth. Neither a camera write nor an arbitrary horizontal sweep
    # can skip the pre-state height needed by the final update.
    n=rect(F,3436,3452,-2682,-2669,0)
    need(box(3352,-2680,80,8)<=F and box(3456,-2680,304,8)<=F,'top belt 11')
    need(r['12']['x']<=3436<3452<r['12']['x']+r['12']['width'],'mouth x')
    land=[]
    for f in range(-2677,-2668):
        for step in range(6):
            for h in (6,11):
                q=f-step
                if 2*q-h>=-5360:continue
                need(-2912<=q-h/2-12<-2680,'not an up gate')
                landing=min(q,-2685)
                need(landing==-2685,'earlier pre-state')
                land.append([f,step,h,landing])
    # Extra doors with the free restart-to-1 still present.
    def itineraries(n,k):
        if k==0:return [[n]] if n=='end' else []
        return [] if n=='end' else [[n]+p for v in g[n] for p in itineraries(v,k-1)]
    p4=[itineraries('12',i)for i in range(5)]
    need(p4[:4]==[[],[],[['12','12a','end']],[]] and
        sorted(x[1]for x in p4[4])==['11:E','12a','12z'] and
        all(p[2:]==['12','12a','end']for p in p4[4]),'indirect upper route')
    need(not r['12z']['triggers'] and all(o['type']in ('refill','spikesUp','strawberry','jumpThru','wire')
            for o in r['12z']['entities']),'upper event')
    need('11z' not in g['10'] and sealclock.steps(g,'10','11z')==2,'early cassette')
    return dict(landing=land,checks=n,sockets=p4)
def pad(foot=2685):
    # First 11: Normal after up, cannot run DashUpdate. Give the low
    # plate drift. After that even the first F0 is followed by unlimited
    # fast steps, but never before it is available.
    rows=[[foot*1000,None]]
    for t in range(1,21):
        a,b=rows[-1]
        top=max(a,min(2698000,a+1000))
        coast=top+3000
        shot=None if t<12 else max(a,2698000,(b+4001 if b else 0))
        rows.append([coast,shot])
    def first(s):return next(t for t,x in enumerate(rows)if max(q or 0 for q in x)>=s)
    return dict(series=rows,trigger=first(2749000),ridge=first(2752000))
def up12():
    p=pad()
    need([p['trigger'],p['ridge']]==[19,20] and p['series'][19][1]==2750007 and
         cert('ridge')['terrain']['floors']==[-2752,-2744],'rise')
    # No motion or triggered squish possible before the earliest low
    # opening. A crossing may be shared with both adjacent legs.
    need(24+3<19+waits(.2) and 2751000-3000-4*4001>2730000,'return')
    need(2698000+11*4001<2749000 and 2698000+10*5000<2749000,'cold restart')
    need(pad(2698)['ridge']==18,'ablation: free start')
    return dict(pad=p,free=pad(2698)['ridge'],low=20+5-1,reloaded=12,wide=11)
def start12a():
    # Independent countdown, all possible initial fast remainders,
    # ignore stock, unlimited requests with a zero-rise F0.
    q={i:0 for i in range(11)};out=[0]
    for n in range(1,23):
        r={10:max(q.values())}
        for i,z in q.items():
            r[0]=max(r.get(0,0),z+3170)
            if i:r[i-1]=max(r.get(i-1,0),z+4001)
        out.append(max(r.values()));q=r
    need(out[14]==52690 and 2744000+out[14]<2797000<=2744000+out[15],'residual phase')
    return out
def cost(y,cs,launch):
    result=[]
    for f in range(2680,2793):
        q=max(1,math.ceil(Q(1000*(f-2731),4001)))
        l=y['low']-1+q
        k=next(t for t,g in enumerate(launch)if 1000*max(f+1,2744)+g>=2797000)
        # Touching the sensor on read k does NOT earn us an extra
        # read if the final position of this read is already high.
        h=1000*max(f+1,2744)+launch[k-1]+4001
        need(k>=1 and h<=dial.initial('12a'),'launch overlap')
        normal=k+cs['12a']['deadline']; wide=cs['wide']['deadline']
        aa=l+normal; ab=l+28+wide-2
        ba=28+y['reloaded']-2+normal
        bb=28+y['reloaded']-2+28+wide-2
        result.append([f,l,k,normal,aa,ab,ba,bb])
    return result
def audit(r,F):
    z=masks(r,F)
    first=dial.cold();wait=dial.delay()
    c=dial.compare()
    need([c[n]['deadline'] for n in ('11','12a','wide')]==[19,38,28]and
         c['oldDelay']=={'11':17,'12a':36},'phase control')
    # Restart at (3720,-2432). Grant instant spring height, new dashes
    # from time zero. Through 13 cannot trigger, on t14 below 2521.
    # With the older, more permissive schedule even 8 more updates
    # cannot bring this arbitrary phase-0 player to the ridge.
    restart=2464000+13*4001
    need(restart<2517000 and restart+4001<=2521001 and
         max(cert('ridge')['early']['layers'][t-1][2]*-1 for t in range(19,28))<2616000,'old restart')
    # Deliberately independent of the timing and elevation of 19;
    # grant FULL 2x rail and hot movement plus both order offsets.
    need(2521001+2*1000*dial.RAIL[8]+8*5000<2616000,'reload advance')
    low=up12();launch=start12a()
    table=cost(low,c,launch)
    minima=[min(q[j]for q in table)for j in range(4,8)]
    need(minima==[77,78,77,92],'handoff price')
    return dict(geometry=z,rails=c,first=first,phase=wait,reload=restart,
                before=low,sensor=launch,rows=table,minima=minima)
~~~~~~

<a id="src-sumcut-py"></a>
## sumcut.py

[回到本节](README.md)

~~~~~~python
"""Chapter sums. No value from a feasible-prefix test is a lower bound."""
from socketcut import *
from sealclock import peak
def verify_parents():
    b=cert('switchback')
    need(price.links()==b['parents'] and all(sh(P/'switchback'/n)==h for n,h in b['files'].items()),'stale parent')
    names='switchback ridge sash bubblegate keystone portico spindle returngate mull passage isthmus viaduct arch landmarks'.split()
    return {n:sh(P/n/'certificate.json')for n in names}
def get(z,limits):
    p=cert('portico')['fees'];b=cert('switchback')['bill'];q=cert('passage')['bill']
    rc=cert('ridge')['bill'];turn=cert('keystone')['prices']['WtoE']
    need(b['room']==155 and b['afterE']==[435,435,484] and b['first']==[1255,1259] and
       cert('returngate')['bill']['firstTapeRemaining']==429 and rc['fromFirstE']==345 and
       q['W'][1]==567 and turn==121 and b['camera']['tolls']==[755,835],'history')
    rides=z['rails']
    arm11=19+rides['11']['deadline']+11-1
    ready=min(arm11,28+23-2)+40
    direct=min(z['minima'])+2*40
    indirect=min(4*40,5*37)
    directChain=ready+min(direct,indirect)
    wide=min(4*37,11+rides['wide']['deadline']-4+80)
    retreat=2*37+57+wide
    cost=min(directChain,retreat)
    need([arm11,ready,direct,indirect,wide,retreat,cost]==[48,88,157,160,115,246,245],'chain')
    clean=b['room']+cost+47
    E=[clean,b['room']+8*37,q['E'][2]]
    # W to first 11z: at least two transitions and at least one
    # disjoint paid action before the first. Transfer ends in W.
    W=[turn+min(E),1+2*37+148+rc['fromFirstE']]
    west=p['firstWestIfWest']+min(W)
    lb=min(p['firstFork']+min(E),west)
    need([E,W,lb,west]==[[447,451,484],[568,568],1702,1827],'bad invoice')
    need(west-1<=limits['uniform'],'uncertified ordinary clock')
    # A prefix-only guard when the first 11z comes between 11:E
    # and end. Total cameras to 11:E + at least 8 after it;
    # bound applies ONLY up to the 11:E intake.
    n=west-1-(14+2+8)*37+20
    # If only the first fork price is required, suffice to guard at
    # first fork g<1259, even if later visiting 11z.
    m=1258-15*37+20
    tape=[peak(900,h) for h in [m,n]]
    need(min(s[-1]for s in tape)>0,'special histories')
    # Independent short-budget proof. Direct: no cut needed.
    # W: only the right shaft is needed. Before the shaft we pay
    # no signed movement LB: cameras and the old vertical W price.
    # Do not mix a broken itinerary with a full door discount.
    camera=b['camera']
    need(camera['all']==555 and camera['tolls'][1]-555-40==240
         and p['from9West']==146 and limits['doors'][0:2]==[6,7],'alternative guard')
    # 13*37 alone on the POST side would leave 1051, unsafe.
    # First prove the PRE side. Then the prefix lower bound to 9
    # is justified. Even 557 to 6 plus mere door costs suffices.
    need(peak(7000,west-1-13*37-2*37-240+20)[-1]<0,'lost weak failed budget')
    need(cert('isthmus')['bill']['first6']==557,'lost early price')
    short=[peak(900,lb-1-755+20),
        peak(900,west-1-13*37-146-240+8+20),
        peak(7000,west-1-557-7*37-2*37-240+20)]
    need(all(q[-1]>0 for q in short),'independent short budgets')
    # Local deadlines apply with a checked entrance and ceiling on all
    # live horizontal sources; also with a path covered by all three cuts.
    reject=[2887-min(E),2887-min(W)]
    local=[peak(1201000,2886-k+20)for k in reject]
    need(reject==[2440,2319] and min(s[-1]for s in local)>0,'unprotected local dates')
    # Official guard and diagnostic control. No live action.
    t=read(ROOT/'fork1/race_resume/result.json')
    need(sh(ROOT/'fork1/race_resume/result.json')==b['formal'] and
         [t[k] for k in ('map','slot','side','completed','valid','recorded_from_start','native_ticks_100ns','paid_game_ticks')]==
         ['Celeste/1-ForsakenCity',14,'A',True,True,True,490790000,2887],'formal evidence')
    return dict(arm=arm11,to12=ready,straight=direct,extra=indirect,indirect11=retreat,
                wide12=wide,after11=cost,afterE=E,afterW=W,cassetteBefore=tape,cutoffs=reject,independent=short,
                knownBounded=local,first=b['first'],lower=lb,west=west,lowerMs=lb*17,westMs=west*17,
                unchangedUpper=b['upper'],formal=b['formal'],optimality='open')
~~~~~~
