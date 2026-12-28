# underpass · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Underpass.lean](Underpass.lean)

- [check.py](#src-check-py)
- [find.py](#src-find-py)
- [heads_check.py](#src-heads-check-py)
- [improve.py](#src-improve-py)
- [parked.py](#src-parked-py)
- [probe.py](#src-probe-py)
- [return_bound.py](#src-return-bound-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Short read-only checker by default. --replay actually reruns the two
large offline C# suites; neither mode sends gameplay or reads a live state."""
from heads_check import *
import return_bound

def lean():
    path=B/'Underpass.lean'
    p=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
            '-DwarningAsError=true',str(path)],capture_output=True,text=True,encoding='utf8',timeout=90)
    names='chain prune monotoneTest test order high shaft fall returnPrice gate cuts budget ledger'.split()
    lines=p.stdout.splitlines()
    need(not p.returncode and all(not e in p.stdout+p.stderr for e in ['sorryAx','Lean.ofReduceBool']) and
         len(lines)==len(names) and all("'Underpass."+n+"'" in line for n,line in zip(names,lines)),p.stdout+p.stderr)
    return lines
def assemble(verifyFresh):
    m,old=source()
    if verifyFresh:
        audit(False)
        probe.run(False)
    r=read(B/'replays.json');q=read(B/'probes.json')
    need(r['paths']=={k:sh(B/k) for k in ('heads_check.py','words.json','park.json','probe.py')} and
         r['parents']=={s:sh(DEST/s)for s in ['windows.json','certificate.json']} and
         q['program']==sh(B/'probe.py') and q['words']==sh(B/'words.json') and
         r['root']==q['root']==sh(START) and r['sim']==q['sim']==sh(EXE) and
         not r['liveAdvanced'] and not q['liveAdvanced'],'fresh input or code required')
    word=words()
    paid={(x,f,d,k,l):a for x,f,d,k,l,a,u,h in r['heads']['records']}
    need(len(paid)==len(r['heads']['records'])==1240 and
         all((*tag,0)in paid for tag in word)and
         all((3828,f,d,18,t)in paid for f,d,t in itertools.product('LR',[0,1],range(1,5))),'head coverage')
    tests=q['tests']
    need(len(tests)==1156,'missing tests')
    seen=set()
    for x,f,d,k,s,t,u,v in tests:
        tag=(x,f,d,k)
        need(tag not in seen and tag in word and k>=2 and s==(obs.sig(x,d,k-1)!=obs.sig(x,d,k))
            and len(sim.expand(t))==max(18-k,1),'uncovered comparison')
        need((not s and u==v) or (s and abs(u[2])==170 and u[3]==-160 and v[3]!=-160),'probe')
        seen.add(tag)
    # Verify exact reach masks and interval equivalences independently of min prices.
    # A witness separating adjacent clocks separates *every* pair across that gap.
    splits={(x,f,d,k)for x,f,d,k,s,*_ in tests if s}
    distinguish=0;equals=0
    for x,f,d in itertools.product(COLS,'LR',[0,1]):
        for i,j in itertools.combinations(range(1,19),2):
            testsAt=[t for t in range(i+1,j+1) if (x,f,d,t) in splits]
            need(bool(testsAt)==(obs.sig(x,d,i)!=obs.sig(x,d,j)),'nonconvex clock labels')
            if testsAt:
                t=18-testsAt[0]
                need(i+t<18<=j+t and obs.action(x,d,t)!=None,'wrong separating read')
                distinguish+=1
            else:equals+=1
    # Per-row earliest applicable purchase; do not discard previously cheaper
    # input words. First candidate also checked independently using all new tags.
    cal=return_bound.proof()
    ratio=cal['bill']['WtoE']
    keys=set();prices=[];matched=0;added=0;kept=0
    for x,f,d,i,j,ok,oa in old['classes']:
        need(1<=i<=j<=18 and obs.sig(x,d,i)==obs.sig(x,d,j),'bad interval')
        need((i==1 or obs.sig(x,d,i-1)!=obs.sig(x,d,i)) and
            (j==18 or obs.sig(x,d,j+1)!=obs.sig(x,d,j)),'not maximal')
        labels=[(x,f,d,k)for k in range(i,j+1)]
        need(not keys.intersection(labels),'duplicate');keys.update(labels)
        cost,k=min((paid[(*tag,0)],tag[3])for tag in labels)
        how='grid'
        if oa:
            matched+=1
            if oa<cost:cost,k,how=oa,ok,'window';kept+=1
        else:added+=1
        need(i<=k<=j,'incorrect witness')
        prices.append([x,f,d,i,j,0,k,how,cost,cost+1-ratio])
    need(keys==set(word) and (matched,added,len(splits))==(532,492,956),'gap')
    R=r['wall']['speeds']
    for d in (0,1):
        need(len(R[d])==5 and R[d][0]==R[d][1] and len(set(map(tuple,R[d])))==4,'bad parked quotient')
        for f in 'LR':
            i,= [n for n,row in enumerate(prices)if row[:3]==[3828,f,d] and row[4]==18]
            need(prices[i][3]==17,'charged branch combined')
            if prices[i][-2]>paid[3828,f,d,18,1]:
                a=paid[3828,f,d,18,1]
                prices[i]=[3828,f,d,17,18,0,18,'park1',a,a+1-ratio]
            for life in (2,3,4):
                a=paid[3828,f,d,18,life]
                prices.append([3828,f,d,18,18,life,18,'park',a,a+1-ratio])
    pair=r['pair'];a=pair['cost']
    need(a['early']==2080 and a['late']==2463 and a['delta']==383 and
         a['late']+cal['bill']['East']<2887 and pair['tag']==[3815,'R',0,11] and
         pair['result']==[2895,3278] and pair['raw']==875 and len(pair['tracks'])==9 and
         any(row[:7]==[3815,'R',0,11,11,0,11]and row[-2]==2080 for row in prices),'old or wrong example')
    cutoff=max(t[-1]for t in prices)
    need(len(prices)==1036 and cutoff==1985 and max(paid.values())==2099,'price drift')
    for *_,a,b in prices:need(b+ratio>a and b-1+ratio==a,'non-strict gate')
    summary=dict(parameters=len(word),activeParameters=sum(k<=17 for x,f,d,k in word),
          quiet=len(old['classes']),newQuiet=added,retainedCheaper=kept,atRightWall=12,
          oldLabels=old['stats']['withPark'],total=len(prices),adjacent=len(tests),
          adjacentDifferent=len(splits),allDifferent=distinguish,allSame=equals,
          direct=[min(t[-2]for t in prices),max(t[-2]for t in prices)],
          W=[min(t[-1]for t in prices),cutoff],at9b=cutoff-59,at9=cutoff-135,
          potentialWest=[[g,sum(t[-1]<=g for t in prices)]for g in (1958,1963,1970,1977,1980,1984,1985)])
    print('dominance:',summary,flush=True)
    print('bill:',cal['bill'],flush=True)
    return dict(logic=lean(),assets={s:sh(B/s) for s in ['check.py','return_bound.py',
       'Underpass.lean','replays.json','probes.json']},bound=cal,summary=summary,
       table=prices,example=pair,liveAdvanced=False)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--replay',action='store_true')
    x=ap.parse_args()
    z=assemble(x.replay)
    dst=B/'certificate.json'
    if x.write:dst.write_bytes((compact(z)+'\n').encode('utf8'))
    need(read(dst)==z,'certificate mismatch')
    print('all checks passed',flush=True)
~~~~~~

<a id="src-find-py"></a>
## find.py

[回到本节](README.md)

~~~~~~python
"""Generate potential East representatives *only*, not the dominance proof.
A nomination is kept only as a word for replay from the chapter source.
Run under the Windows project venv with WSL.  Never edits any snapshots."""
from pathlib import Path
import sys, json
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parent/'eastclock'))
import windows as win
from verify import *
BASE=sim.expand(straight)[:38]   # the -2104 board, before the second dash
def local(words,raw=False):
    if raw: return go(words,True,fn=lambda s:dict(inputs=s,stop_on_room=True),part=96)
    return go(words,True,fn=lambda s:dict(inputs=s,stop_on_room=True,rows='last',player=True),part=96)
def add(raw,n,x,j=0):
    return raw+[','.join(t for t in (x,'K' if i<j else '') if t) for i in range(n)]
def schedules(method):
    for n in range(1,7):
      for h in range(10,19):
        if method==0:
            for m in range(16):
                z=BASE+['R']*n+['R,J']*h+['K']
                yield z+['L,K']*m+['R,K']*(32-m)
        if method==1:
            for hold in (1,3,5,7,9,10,11,12):
              for m in range(0,14,2):
                z=BASE+['R']*n+['R,J']*h+['K']
                yield add(add(z,m,'L',hold-1),32-m,'R',hold-1-m)
def consider(samples,bank=None):
    words=(sim.compress(w) for w in samples)
    taken={}; nn=0
    for w,r in zip(samples,local(words,True),strict=True):
        nn+=1
        for i,v in enumerate(r['frames'],1):
            if i<49 or v[6]!=1 or v[5]!='Normal' or not (3811.5<=v[1]<=3828.5 and -2160.5<=v[2]<=-2132):continue
            x=round(v[1])
            q=(x,round(v[2]*256))
            a=sim.compress(w[:i])
            if q not in taken or len(sim.expand(taken[q]))>i:taken[q]=a
    print('approaches',nn,'samples',len(taken),flush=True)
    jobs=[(x,a,z)for (x,_),a in taken.items()for z in 'XZ']
    offers={} if bank is None else bank
    frame=read(D/'9b.state')['frame']
    for (x,a,z),r in zip(jobs,local((a+[f'1,L,{z}','27,U']for x,a,z in jobs)),strict=True):
        if not r['events'] or r['events'][-1][1:]!=['room','10a']:continue
        p=r['player']
        if p['Position'][0]!=x or p['wallSpeedRetentionTimer']>0 or p['wallBoostTimer']>0 or p['hopWaitX']!=0:continue
        n=r['events'][-1][0]-frame
        k=n-len(sim.expand(a))-4
        if k not in range(1,19)or abs(p['dashAttackTimer']-attack(k))>1e-8:continue
        d=int(p['wasDucking'])
        if p['Facing']!='Left':continue
        tag=(x,d,k)
        offer=(n,a,z)
        if tag not in offers or offer<offers[tag]:offers[tag]=offer
    return offers
def show(offers):
    for d in (0,1):
        print(d,'missing',[(x,''.join('0123456789abcdefghij'[k] for k in range(8+d,18) if (x,d,k)not in offers))for x in COLS if not all((x,d,k)in offers for k in range(8+d,18))])
    print('coverage',len(offers),'g range',min(c for c,a,z in offers.values())+2002,max(c for c,a,z in offers.values())+2002,flush=True)
def strike(a,z,k,f):
    j=min(k-1,9)
    return a+[f'1,{f},{z}',f'{j+2},U',f'1,{f}',f'{k-j},U','40']
def store(offers,target='search.json'):
    (DIR/target).write_text(compact([list(k)+list(v)for k,v in sorted(offers.items())]),encoding='utf-8')
def get(target='search.json'):
    return {(x,d,k):(n,a,z)for x,d,k,n,a,z in read(DIR/target)}
if __name__=='__main__':
    b={}
    for stage in map(int,sys.argv[1:]):
        consider(list(schedules(stage)),b)
        show(b);store(b)
~~~~~~

<a id="src-heads-check-py"></a>
## heads_check.py

[回到本节](README.md)

~~~~~~python
"""Full chapter replays for the 1224 quiet and 16 blocked-bank inlets.
The price is read off the simulator clock. Rows in find.py are not evidence.
The old straight and W controls below are both from the unmodified initial
snapshot; no 9b snapshot is used by this verifier."""
from probe import *
import probe
def source():
    m=read(DEST/'certificate.json')
    o=read(HERE/'certificate.json')
    w=read(DEST/'windows.json')
    need(w['parent']==sh(DEST/'certificate.json') and all(sh(DEST/k)==v for k,v in m['checks'].items())
      and all(sh(KB/(k+'.cs'))==h for k,h in m['sources'].items())
      and sh(HERE/'certificate.json')==m['parents']['eastmerge'] and
      [sh(t)for t in (MOVIE,WEST,START,EXE,HERE/'heads.py')]==o['assets'][1:6]
      and sh(HERE/'check.py')==o['assets'][-1] and sh(DEST/'windows.py')==w['code']
      and sh(DEST/'Window.lean')==w['logic'] and SCORE['paid_game_ticks']==2887,'source drift')
    m0,r,a,F=atlas()
    need(prior.codefacts(r,F)==o['code'] and terrain(a,r,F)==m['terrain'] and
         obs.checkmap(F,r)==w['skips'] and obs.partition(m)==(w['classes'],w['stats']),'map or old clock audit')
    need(prior.commitment(read(P/'bubblegate/certificate.json')['cut']['adj'])==o['guard'],'reverse cone drift')
    return m,w
def interests(m,tag,film,word,via=False):
    x,f,d,k,l=tag
    n=len(sim.expand(word));q=film['player'];F=readframe+n;b=film['frames']
    need(film['room']=='10a' and film['stop']=='done' and not film['transitioning'] and
         len(b)==n==len(film['times']) and b[-1][0]==F and
         film['events'][-2:]==[[F-40,'room','10a'],[F,'entered','10a']] and
         film['time']==film['times'][-1]==price(film)*170000 and
         film['times'][-1]-film['times'][-41]==40*170000 and word[-1]=='40' and
         not any(t in ('collect','death','save_quit','cutscene','restart') for i,t,j in film['events']),
         ('not a clean handoff',tag))
    idx=len(sim.expand(HEAD))-1
    need(b[idx]==[3032,3564,-2044,654,90,'Normal',1,0] and film['times'][idx]==1968*170000 and
         [j for i,t,j in film['events']if t=='entered' and i>=3032]==(
         ['9b','10','9b','10a'] if via else ['9b','10a']),'wrong fork')
    peak=max(v[1] for v in b[idx:])
    need(peak<=3836.5 and peak+.501+4<3856-7,'berry')
    live={key:seq[-1][1:] for key,seq in film['tracked'].items() if seq and seq[-1][0]==F}
    need(len(live)==4 and live.get('Celeste.Refill@10a#6')==[3928,-2320],'live objects')
    fixed=m['hotFields']['common']
    expect=set(fixed)|set(m['hotFields']['vary'])|{'fastJump'}
    differences={name for name,v in fixed.items()if q[name]!=v}
    allow={'Input.LastAim','lastAim','moveX','wallSpeedRetentionTimer','canCurveDash'} if l else set()
    need(len(q)==143 and expect==set(q) and differences<=allow,('not in interface',tag,differences))
    need(q['Position']==[x,-2197] and q['Facing'][0]==f and q['wasDucking']==d and q['Speed']==[0,-105] and
         q['DashDir']==[0,-1] and q['Stamina']==110 and q['movementCounter']==[0,0] and q['Dashes']==1 and
         q['framesAlive']>=8 and q['StrawberryCollectResetTimer']<=0 and q['StrawberryCollectIndex']==0 and
         q['wallBoostTimer']<=0 and not q['hopWaitX'] and q['liftSpeedTimer']<=0 and q['forceMoveXTimer']<=0 and
         q['StateMachine.State']==0 and q['AutoJump'] and q['varJumpSpeed']==-105 and
         q['dashCooldownTimer']==q['varJumpTimer']==.2 and q['MInput.Current']==q['MInput.Previous']==[] and
         q['Engine.FreezeTimer']==q['jumpGraceTimer']==0,('actor',tag))
    need(park.cls(q['wallSpeedRetentionTimer'])==l,'lifetime')
    if l:
        need(q['wallSpeedRetained']>0 and x==3828 and q['dashAttackTimer']==0 and k==18,'bank sign')
        v=fp(.06)
        for _ in range(4-l):v=fp(v-fp(.0166667))
        need(fp(q['wallSpeedRetentionTimer'])==v,'wrong float decay')
    else:
        need(fp(q['dashAttackTimer'])==attack(k),('not a U clock',tag))
        # Nominal age is charged updates since F0, not elapsed raw frames.
        stem=b[-41-3-k:-41]
        need(len(stem)==3+k and stem[0][5]=='Dash' and all(v[1:5]==stem[0][1:5] for v in stem[1:4])
             and all(v[3:6]==[0,-240,'Dash'] for v in stem[4:4+min(k-1,10)])
             and film['times'][-41]-film['times'][-41-k-3]==k*170000,('time',tag))
    return live,peak

def replay(m,w):
    cases=[((*tag,0),HEAD+u)for tag,u in sorted(w.items())]
    bank=read(B/'park.json')
    need(len(bank)==16 and set((d,f,t)for d,t,f,s in bank)==set(itertools.product((0,1),'LR',range(1,5))),'missing edge')
    cases.extend([((3828,f,d,18,t),HEAD+u)for d,t,f,u in bank])
    target=None;logs=[];peak=0
    for (tag,u),v in zip(cases,go((word for _,word in cases),fn=prior.flight,part=6),strict=True):
        live,mx=interests(m,tag,v,u)
        if target is None:target=live
        need(target==live,'inconsistent objects')
        peak=max(peak,mx)
        q=v['player']
        logs.append([*tag,price(v),q['wallSpeedRetained'] if tag[-1]else 0,
             digest([v['digestPlayer'],v['digestWorld']])])
        if len(logs)%300==0:print('chapter controls',len(logs),flush=True)
    need((min(t[5]for t in logs),max(t[5]for t in logs))==(2072,2099),'price range')
    return dict(records=logs,maxExactX=peak,objects=target)
def portal(m,w,old):
    tag=(3815,'R',0,11)
    need([3815,'R',0,11,11,None,None] in old['classes'],'not new')
    via=loop[:-2]+['8,R','4']+sim.compress(sim.expand(exitW)[:175])+['11,R,J','1,K','8,L,K','3,R,K','1,R,X','11,U','1,R','2,U','40']
    heads=[HEAD+w[tag],HEAD+via]
    a,b=runs([prior.flight(s)for s in heads])
    for s,z,v in zip(heads,[a,b],[False,True]):interests(m,(*tag,0),z,s,v)
    proof=prior.compare(a,b)
    need((proof['early'],proof['late'],proof['delta'])==(2080,2463,383),'W/E prices')
    whole=runs([prior.expanded(s+TAIL)for s in heads])
    end=[];history=[]
    for u,h,movie in zip(heads,[a,b],whole):
        n=len(sim.expand(u));cut=h['frames'][-1][0]
        need(movie['stop']=='cutscene' and movie['events'][-1][1:]==['cutscene','end_city'] and
            movie['frames'][:n]==h['frames'] and movie['times'][:n]==h['times'] and
            price(movie)==price(h)+815,'not the same continuation')
        history.append([[s,h['times'][i-readframe-1]//170000]for i,e,s in h['events'] if e=='entered' and i>=3032])
        def after(seq):return [[i-cut,*v]for i,*v in seq if i>cut]
        end.append(dict(motion=after(movie['frames']),events=after(movie['events']),
            bills=[t-h['time']for t in movie['times'][n:]],
            entities={k:after(v)for k,v in movie['tracked'].items() if after(v)}))
    need(history==[[['9b',1968],['10a',2080]],[['9b',1968],['10',2126],['9b',2205],['10a',2463]]] and
          end[0]==end[1] and len(end[0]['motion'])==875,'failed transfer')
    return dict(tag=list(tag),cost=proof,inputs=[w[tag],via],visits=history,suffixPrice=815,
          raw=len(end[0]['motion']),tracks={k:len(v)for k,v in end[0]['entities'].items()},
          result=list(map(price,whole)),relative=digest(end[0]))

def right(w,m):
    words={(d,f,l):HEAD+u for d,l,f,u in read(B/'park.json')}
    words.update({(d,f,0):HEAD+w[3828,f,d,18]for d,f in itertools.product([0,1],'LR')})
    queries=[m['probes']['words'][:2],[['7,R','1,R,G,J','5,R,J'],['1,R,G,J','7,R,J','1,R,G,K','4,R,K']]]
    tests=[(tag,a,s)for tag,a in sorted(words.items())for s in queries[tag[0]]+[['1,J']]]
    values={};same={}
    for ((d,f,l),a,s),r in zip(tests,go((a+s for _,a,s in tests),fn=prior.flight,part=6),strict=True):
        j=len(sim.expand(a));y=r['frames'][j:]
        need(r['room']=='10a' and r['stop']=='done' and not r['transitioning'] and len(y)==len(sim.expand(s)),'lost wall')
        if s==['1,J']:
            need(abs(y[0][3])==130 and y[0][4]==-105,'false active U')
            continue
        key=(d,f,max(l,1),tuple(s));outcome=[t[1:] for t in y]
        need(same.setdefault(key,outcome)==outcome,'0 vs 1 WSR lifetime discrepancy')
        values.setdefault((d,f,l),[]).append(y[-1][3])
    profiles=[]
    for d in (0,1):
        one=[values[d,'L',l]for l in range(5)]
        need(all(values[d,'R',l]==one[l]for l in range(5)) and one[0]==one[1] and
            len(set(map(tuple,one)))==4,'timer distinctness')
        profiles.append(one)
    return dict(scripts=queries,speeds=profiles,tests=len(tests))
def audit(write):
    m,old=source();w=words()
    pair=portal(m,w,old);print('matched',pair['visits'],flush=True)
    wall=right(w,m);print('right edge',wall['speeds'],flush=True)
    result=replay(m,w)
    receipt=dict(paths={k:sh(B/k)for k in ('heads_check.py','words.json','park.json','probe.py')},
          parents={s:sh(DEST/s) for s in ['windows.json','certificate.json']},root=sh(START),
          sim=sh(EXE),pair=pair,wall=wall,heads=result,liveAdvanced=False)
    dst=B/'replays.json'
    if write:dst.write_bytes((compact(receipt)+'\n').encode('utf-8'))
    need(read(dst)==receipt,'replay mismatch')
    print('confirmed all 1224 clock cells and 16 right entries')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true')
    audit(ap.parse_args().write)
~~~~~~

<a id="src-improve-py"></a>
## improve.py

[回到本节](README.md)

~~~~~~python
"""Optional reproducible price search. No pruning proof depends on finding
the cheapest word; check.py prices the selected words from START itself."""
from find import *

def top():
    # A landing followed straight away by jump. Tune horizontal thrust.
    seen=set()
    for first in ('R,J','J','L,J'):
      for j in range(17):
        for a in ('R,J','L,J','J'):
          for z in ('R,J','L,J','J'):
            raw=sim.expand(straight)+[first]+[a]*j+[z]*(16-j)
            if tuple(raw) not in seen:seen.add(tuple(raw));yield raw

def exact(p):
    # For the late labels, try steering during the slow portion. Use
    # same board opening as find.py and keep the last axis vertical.
    rows=[];best={}
    cases=[((x,f,d,k),s)for (x,d,k),(n,a,z) in p.items()for f in 'LR'
           for s in [strike(a,z,k,f)]]
    for tag,s in cases:best[tag]=(len(sim.expand(s)),s)
    w=read(DEST/'certificate.json')['walk']
    for x,f,d,k in labels():
        s=buy(w,'east',x,f,d,k)[len(HEAD):]
        k0=(x,f,int(d),k)
        best[k0]=min(best.get(k0,(999,[])),(len(sim.expand(s)),s))
    plans=list(top());power={}
    for s,r in zip(plans,local((sim.compress(s)for s in plans),True),strict=True):
        for j,v in enumerate(r['frames'],1):
            if j<62 or not 3811.5<=v[1]<=3828.5:continue
            if -2186.5<=v[2]<=-2159.5 and v[5]=='Normal':
                for d in [0,1]:
                    k=next((k for k in range(1,9+d) if round(v[2])-4*k <= (-2190 if d else -2187)),0)
                    if k not in range(1,8+d):continue
                    ww=sim.compress(s[:j])
                    # Use actual flight, not fitted height bins for verification.
                    key=round(v[1]),d,round(v[2],2),v[6]
                    power.setdefault(key,(ww,k))
    for (x,d,_,_),(a,k) in power.items():
        for f in 'LR':
            rows.append(((x,f,d,k),a+[f'1,{f},'+('Z' if d else 'X'),str(k+3)+',U','40']))
    for (x,d,k),(n,a,z)in p.items():
        if k<13:continue
        for s in ('R','L'):
            for i in range(1,k-11):
              for h in ('U','R','L'):
                suffix=[s]*i+[h]*(k-12-i)+['U']
                f=next(t for t in reversed(suffix)if t in 'RL')
                path=a+['1,'+f+','+z,'14,U']+sim.compress(suffix)+['40']
                rows.append(((None,f,d,k),path))
    print('tuned nominations',len(rows),flush=True)
    for ((_,f,d,k),s),r in zip(rows,go([s for k,s in rows],True,fn=lambda s:dict(inputs=s,stop_on_room=False,rows='last',player=True,time=True),part=64),strict=True):
        if r['room']!='10a' or r['transitioning'] or r['stop']!='done' or r['events'][-1]!=[r['frames'][-1][0],'entered','10a']:continue
        a=r['player'];x=a['Position'][0]
        tag=x,f,int(d),k
        if tag not in best or a['Facing'][0]!=f or a['wasDucking']!=d or abs(a['dashAttackTimer']-attack(k))>1e-8:continue
        if a['wallSpeedRetentionTimer']>0 or a['wallBoostTimer']>0 or a['hopWaitX'] or a['moveX']:continue
        best[tag]=min(best[tag],(len(sim.expand(s)),s))
    return best

def report(best,file='words.json'):
    need(len(best)==1224,'bad grid')
    # Some approaches start one more dash. Raw length is only a
    # search tie-break, not the paid cost. See heads_check for bills.
    print('proposed inputs',len(best),'maximum raw suffix length',max(n for n,_ in best.values()))
    (DIR/file).write_bytes((compact([list(tag)+[v]for tag,(n,v)in sorted(best.items())])+'\n').encode('ascii'))
if __name__=='__main__':
    report(exact(get()))
~~~~~~

<a id="src-parked-py"></a>
## parked.py

[回到本节](README.md)

~~~~~~python
"""Produce completed words for the right edge. Every letter is a
physical input. No assertion of optimality based on an enumerator."""
from find import *

def cap(book):
    out=[]
    specs={(0,1): [(3827,18,'RRRRRLL'),(3827,18,'RRRRRRR')],
           (0,2): [(3826,18,'RRRRRRL'),(3826,18,'RRRRRRR')],
           (0,3): [(3826,17,'RRRRLL'),(3826,17,'RRRRRR')],
           (0,4): [(3826,17,'URRRRL'),(3825,17,'RRRRRR')],
           (1,1): [(3827,17,'RRRRLL'),(3827,17,'RRRRRR')],
           (1,2): [(3827,17,'URRRRL'),(3827,17,'URRRRR')],
           (1,3): [(3825,18,'RRRRRRL'),(3825,18,'RRRRRRR')],
           (1,4): [(3824,18,'RRRRRRL'),(3824,18,'RRRRRRR')]}
    for (d,t),pairs in specs.items():
        for f,(x,k,z) in zip('LR',pairs,strict=True):
            n,s,key=book[x,d,k]
            need(len(z)==k-11,'control')
            out.append([d,t,f,s+['1,R,'+key,'14,U']+sim.compress(list(z))+['40']])
    return out

if __name__=='__main__':
    (DIR/'park.json').write_bytes((compact(cap(get()))+'\n').encode('ascii'))
~~~~~~

<a id="src-probe-py"></a>
## probe.py

[回到本节](README.md)

~~~~~~python
"""Positive and negative controls for every adjacent clock pair.
Use full chapter inputs in both branches, never reconstructed poses."""
import sys,json
from pathlib import Path
B=Path(__file__).resolve().parent
sys.path.insert(0,str(B.parent/'eastclock'))
import windows as obs
from verify import *
def words():
    w=read(B/'words.json')
    table={(x,f,d,k):u for x,f,d,k,u in w}
    need(len(table)==len(w)==1224 and set(table)==set(itertools.product(COLS,'LR',(0,1),range(1,19))), 'clock coverage')
    return table

def challenges(w):
    for x,f,d,k in sorted(w):
        if k==1:continue
        t=max(18-k,1)
        separating=obs.sig(x,d,k-1)!=obs.sig(x,d,k)
        path=obs.action(x,d,t) or ([f'{t-1},L'] if t>1 else [])+['1,J']
        need((obs.action(x,d,t)!=None and k<=17)==separating and len(sim.expand(path))==t,'bad experiment')
        yield (x,f,d,k),int(separating),path
def endtest(w):
    # Store only last rows. No statement about input equivalence is
    # inferred just from this finite set of observations.
    jobs=list(challenges(w))
    def gen():
        for (x,f,d,k),_,path in jobs:
            for i in (k-1,k):
                yield HEAD+w[x,f,d,i]+path
    def command(a):
        return dict(inputs=a,stop_on_room=False,time=True,rows='last')
    states=iter(go(gen(),fn=command,part=32))
    tests=[]
    for j,((x,f,d,k),split,path) in enumerate(jobs,1):
        t=len(sim.expand(path))
        pair=[next(states),next(states)]
        for i,u in enumerate(pair,k-1):
            target=readframe+len(sim.expand(HEAD+w[x,f,d,i]))
            need(u['stop']=='done' and u['room']=='10a' and not u['transitioning'] and
                 u['events'][-1]==[target,'entered','10a'] and u['frames'][-1][0]==target+t,
                 ('no experiment',x,f,d,k,i,u['events'][-1:],u['frames'][-1]))
        a,b=(m['frames'][-1][1:] for m in pair)
        detail=(x,f,d,k,split,path,a,b)
        need(a!=b if split else a==b,('missed split',detail))
        if split:
            need(abs(a[2])==170 and a[3]==-160 and b[3]!=-160,('not a bounce',detail))
        tests.append(detail)
        if j%256==0: print('adjacent clock pairs',j,flush=True)
    need(next(states,None)==None and len(tests)==1156 and sum(a[4] for a in tests)==956,'wrong count')
    return json.loads(compact(tests))
def regression(w):
    # A real failure in the exploratory steering grammar. Keep as a
    # negative case as well as verifying the two corrected commands.
    a=['2,R','14,R,J','14,R,U,X','1,G,J','3','2,L','1','1,L','2,R','11,R,J','1,K','2,L,K','10,R,K']
    bad=a+['1,R,X','13,U','40']
    fixed=a+['1,R,X','11,U','1,R','1,U','40']
    qs=runs([prior.launch(HEAD+v)for v in (bad,fixed,w[3815,'R',0,10])])
    for m,f in zip(qs,('Left','Right','Right')):
        p=m['player']
        need(p['Position']==[3815,-2197] and p['Facing']==f and not p['wasDucking'] and
             abs(attack(10)-p['dashAttackTimer'])<1e-8 and m['events'][-1][1:]==['entered','10a'],'forced facing')
    return dict(bad=bad,fixed=fixed,faces=[m['player']['Facing']for m in qs],bills=list(map(price,qs)))
def run(write):
    w=words()
    pair=regression(w)
    print('retained first disagreement:',pair['faces'],flush=True)
    tests=endtest(w)
    path=B/'probes.json'
    book=dict(program=sh(Path(__file__)),words=sh(B/'words.json'),sim=sh(EXE),root=sh(START),
         regression=pair,tests=tests,liveAdvanced=False)
    if write:path.write_bytes((compact(book)+'\n').encode('utf8'))
    need(book==read(path),'probe receipt drift')
    print('verified 1156 pairs: 956 splits, 200 equal outputs')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--write',action='store_true')
    run(a.parse_args().write)
~~~~~~

<a id="src-return-bound-py"></a>
## return_bound.py

[回到本节](README.md)

~~~~~~python
"""Tighter W -> first E lower price, independent of prefix matching.
Cost source: ordinary gate convention, per-room two-activity
discount, first already ticking reload which costs >=28.
Units in slow-flight table are *millionths of a pixel*.
"""
from probe import *
from fractions import Fraction as F
from math import ceil
def routes(g):
    # Accept even a free return to room 1.  No use of adjacency list order.
    todo=[('10',0,())]
    visits=set()
    for u,n,h in todo:
        for v in g[u]:
            if v=='1':
                row=('1',n,h)
            else:
                if n==3:continue
                row=(v,n+1,h+(v,))
            if v=='10a':visits.add(row[2])
            elif row not in todo:todo.append(row)
    expected={('9b','10a'),('9','9b','10a'),('11:W','9b','10a')}
    need(visits==expected and not any('9b' in g[j] or '10a' in g[j] for j in ('1','2','3')),
         'altered western paths')
    return [list(t)for t in sorted(visits)]

def flight(dt):
    # Refuse even the relaxed max over all t<=14, all possible F0
    # dates, comparing to 5.5 from rest or 16 from the upper socket.
    # Time 4 is the earliest reset from which to build downward speed.
    need(dt==F(fp(.0166667)) and 0<dt*900-15<F(1,10000),'acceleration')
    err=F(1,2**18)
    need(dt*240+err < F(4001,1000) and (dt*(160+40)+2*err)*3 < F(21,2),'movement')
    out=[]
    for n in range(1,15):
        for k in [0]+list(range(12,n+1)):
            # k=0 means no new cast. F0 itself is charged and motionless.
            a=b=F(0)
            for i in range(1,n+1):
                if k and i>=k:
                    if i>k:
                        a+=F(4001,1000); b+=F(4001,1000)
                else:
                    dv=F(15001,1000)
                    a+=(dv*i-105)*dt+2*err
                    if i>4:b+=dv*(i-4)*dt+2*err
            out.append([n,k,ceil(a*10**6),ceil(b*10**6)])
    lo=max(x[2] for x in out);hi=max(x[3]for x in out)
    need(lo<5500000 and hi<16000000 and
        all([k for n,k,a,b in out if (a,b)[j]==v]==[12]for j,v in enumerate([lo,hi])),'early refund')
    return dict(maxima=[lo,hi],calendar=out)
def rise(a,F0,r,split):
    need([r[q]['y']for q in ('10','9b')]==[-2416,-2192] and
         not box(3576,-2224,40,40)&F0 and box(3568,-2208,8,24)<=F0 and box(3616,-2208,8,24)<=F0 and
         all(box(x-4,y-6,8,6)&F0 for x in range(3613,3620) for y in range(-2196,-2122)),
         'throat or curtain')
    slats=sorted([-v['y']for v in r['9b']['entities']if v['type']=='jumpThru'])
    need(slats==[2040,2088,2088,2104,2128,2160],'wrong slat set')
    need([(t['x'],t['y'],t['width'],t.get('nodes')) for t in r['9b']['entities'] if t['type']=='zipMover']
         ==[(3576,-2120,24,[[3640,-2120]])],'new vertical aid')
    need(a['supports']==[-2176,-2136] and
         [(v['x'],v['y'],v.get('width')) for v in r['10']['entities'] if v['type']=='jumpThru' and v['y']>=-2224]
         ==[(3576,-2208,24)],'other traction')
    fall=[-2180000]
    for _ in range(14):
        h=fall[-1]
        fall.append(max([h]+[min(h+3000,1000*(s+1))for s in a['supports']+[-2120]if h>=1000*(s-3)])+4001)
    need(fall==a['drop9b'] and max(fall[:14])< -2122000,'west drop allowance')
    H=[2126000]
    for _ in range(11):
        h=H[-1]
        choices=[h+5000]
        for s in slats:
            if h>=1000*(s-19):choices.append(min(h+1000,(s+2)*1000)+5000)
            if h>=1000*(s-7):choices.append(min(h+7000,(s+2)*1000)+(4001 if split else 5000))
        H.append(max(choices))
    if split:need(max(H[:11])==2186001 and H[11]>=2187000,'wrong high envelope')
    else:need(H[:-1]==a['return9b'] and H[10]==2187000,'old simultaneous claim')
    return dict(low=fall,high=H)
def proof():
    a=read(P/'spindle/certificate.json');q=a['westFirst']
    z=read(P/'arch/chapter.json');c=read(P/'arch/certificate.json')['rail']
    need(z['arch']==sh(P/'arch/certificate.json') and all(
         sh(P/n/'certificate.json')==h for parent in (a,c) for n,h in parent['parents'].items()) and
         all(sh(KB/(n+'.cs'))==h for n,h in a['sources'].items()),'parent changed')
    m,r,attr,grid=atlas()
    s=read(P/'landmarks/certificate.json');g=read(P/'bubblegate/certificate.json')
    ten=s['conditionedRoof']['9b']
    need(ten['ok'] and ten['upFloorXRanges']==[[3580,3612],[3812,3828]] and
         g['tenRight']['downColumns']==[[3580,3612]] and g['tenRight']['firstDownFootOverrun']<=11
         and a['bill']['coil']==135 and max(a['freeB'][:21])<2187000,'gates')
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    need(all(v in p for v in ('Speed.Y *= 0.2f;','dashCooldownTimer = 0.2f;',
        'if (Math.Abs(DashDir.Y) < 0.1f)','Speed.Y = -160f;','Speed.Y = -105f;',
        'Speed.Y = Calc.Approach(Speed.Y, num, 900f * Engine.DeltaTime);',
        'Speed.Y = Calc.Approach(Speed.Y, target, 900f * num7 * Engine.DeltaTime);',
        'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);','MoveVExact(3);',
        'MoveVExact((int)(entity.Top - Bottom));','if (Speed.Y == 0f && Speed.X != 0f)')),
        'vertical branches')
    graph=g['cut']['adj'];arcs=routes(graph)
    fall=flight(F(s['source']['unitDelta']))
    profile=rise(q,grid,r,True)
    old=rise(q,grid,r,False)
    for f,msg in [(lambda:routes({**graph,'10':graph['10']+['10a']}),'altered western paths'),
                  (lambda:rise(q,grid|{(448,-275)},r,True),'throat or curtain')]:
        try:f()
        except ValueError as e:need(str(e)==msg,'wrong counterexample')
        else:raise ValueError('mutant accepted')
    # With at most three paid doors the first is ordinary 10 and
    # no reset to 1 can rejoin so early. At least 5 player reads
    # before the first gate even in the three-door relaxation.
    direct=min(28,15)+38+min(28,14+11-1)+38
    via=min(direct,5+38+2*37,4*37)
    need(z['E']==409 and z['W']==520 and z['lower']==1581 and z['ifWestFirst']==1692
         and c['bill']['first12']==148 and read(P/'returngate/certificate.json')['tape']['returnPrice']==148
         and read(P/'passage/certificate.json')['bill']['W'][1]==567,'chapter source')
    W=min(via+z['E'],567)
    result=dict(camera=40,discount=2,old=q['firstWToFirstE'],WtoE=via,East=z['E'],West=W,
         fork=z['lower']-z['E'],lower=z['lower']-z['E']+min(W,z['E']),westOnly=z['lower']-z['E']+W,
         lateW=2887-W,upper=2887)
    need((via,W,result['westOnly'],result['lateW'])==(115,524,1696,2363),'transfer fee')
    return dict(sources={n:sh(P/n) for n in ('spindle/certificate.json','arch/chapter.json',
           'arch/certificate.json','returngate/certificate.json','passage/certificate.json')},
           paths=arcs,drop10=fall,profile=profile,withFreeBoost=old['high'],bill=result)
if __name__=='__main__':
    x=proof()
    print(x['bill'],x['drop10']['maxima'],x['profile']['high'])
~~~~~~
