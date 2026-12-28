# arch · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Arch.lean](Arch.lean) · [Final.lean](Final.lean)

- [audit_arch.py](#src-audit-arch-py)
- [cold.py](#src-cold-py)
- [forge.py](#src-forge-py)
- [frontier.py](#src-frontier-py)
- [movies.py](#src-movies-py)
- [rail.py](#src-rail-py)
- [shaft.cpp](#src-shaft-cpp)
- [tail.py](#src-tail-py)

<a id="src-audit-arch-py"></a>
## audit_arch.py

[回到本节](README.md)

~~~~~~python
"""From a chapter start: recheck the arch proof. The large end grids
are priced/rebuilt separately with tail.py; small grids and controls here."""
from forge import *
import argparse,tempfile,gzip
import movies,tail,rail
from fractions import Fraction as F
def sha_bytes(s):return hashlib.sha256(s).hexdigest()
def kernel():
    src=A/'Arch.lean'
    q=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe',
                      '-DwarningAsError=true',src],capture_output=True,encoding='utf8',timeout=90)
    t=q.stdout+q.stderr
    need(q.returncode==0 and all('Arch.'+k in t for k in ['slatMono','mono','enclose','shared','socket','chapter'])
         and 'sorryAx' not in t and 'ofReduceBool' not in t,t[:900])
    return t.strip().splitlines()
def board():
    z=read(D/'12a.state')
    m=read(ROOT/'game/map/Celeste_1-ForsakenCity_A.json')
    r=next(q for q in m['rooms'] if q['name']=='12a')
    grid=z['solids'];ox,oy=grid['origin']
    def at(x,y):return int(grid['rows'][(y-oy)//8][(x-ox)//8])
    tiles=0
    for j,row in enumerate(r['solids'][:20]):
        for i,v in enumerate(row):
            need(int(v!='.')==at(r['x']+8*i,r['y']+8*j),'wrong map')
            tiles+=1
    need(tiles==800 and r['y']==-3024 and z['level']['wind']==[0,0] and not z['level']['inSpace'],'12a')
    bars=sorted((q['x'],q['y'],q['width'])for q in r['entities']if q['type']=='jumpThru' and q['y']<=-2900)
    need(bars==[(3920,-2976,16),(3968,-2976,32),(4016,-2984,16),(4080,-2992,32),(4080,-2944,40)],'upper boards')
    need(set(q['type']for q in r['entities'] if q['y']<=-2900)=={'wire','jumpThru'},'different hazards')
    lips=[]
    for y in range(-3026,-3018):
        for height in (6,11):
            xs=[x for x in range(3828,4141)if not any(at(i,j)for i in range(x-4,x+4)for j in range(y-height,y))]
            need(xs==list(range(3892,3909)),'not just the tube')
    need(all(at(x,y)for x in (3843,4137)for y in range(-3025,-2881)),'outer clamp')
    # For any step from f=0, drop <= 3 downward snap + 5 body.
    # The dormant vertical car cannot affect motion until a real player
    # touch, before which the same bound applies.
    for t in range(23):
        lo=2976-8*t
        if lo<=2841:
            h=lo
            for _ in range(22-t):h+=7+7+7+5
            need(h<3019,'car escape')
        # Very loose check independent of clipping: a path reaching
        # relative f>=90 can rise at most 12 per static step. In fact
        # the short horizon at that boundary has at most 10 steps left.
        if 8*t>=90:need(2976-90+12*(22-t)<3019,'short room')
    need((296*160*2*11*2*12*9*6*2*8*2)<2**45 and
         12*5+2*4<100 and z['engine']['deltaTime']==.0166667,'range')
    return dict(map=sha(ROOT/'game/map/Celeste_1-ForsakenCity_A.json'),tiles=tiles,
                native=sha(D/'12a.state'),boards=list(map(list,bars)))
def solver(b,d):
    raw=movies.stream(d)
    n=sum(len(v[2])-1 for v in d['films'])
    need(len(d['films'])==98 and n==2075 and d['stats']['door']>=12,'control mix')
    for level in (1,2,3,4):
        need(ask(b,[0,level],raw,25)==f"98 {n}",'one-read comparison')
    def price(argv):
        a=ask(b,argv,'',180)
        q=[list(map(int,r.split()))for r in a.splitlines()]
        need(q[0][:2]==argv[:2] and q[0][4]==len(q)-1 and all(len(r)==8 for r in q[1:]),'receipt length')
        return q[0],q[1:]
    count,receipt=price([22,2]);c2,untrimmed=price([18,1,'wide'])
    must=[[t,x,1,0,0,0,0,0]for t,xx in [(17,range(3896,3902)),(18,range(3894,3903))]for x in xx]
    need([r for r in receipt if r[0]<=18]==untrimmed==must,'lost clean columns')
    need([r['X']for r in d['pairs']]==list(range(3896,3902)),'missing early control')
    need(all(r['entry']==2834 and r['end']==2887+int(r['X']>=3900)for r in d['pairs']),'timed pair')
    return dict(rawChecks=n,stream=sha_bytes(raw.encode()),wide=c2,cells=count,doors=receipt)
def windows(doors):
    v={k:tail.oldcheck(k)for k in tail.PROFILES}
    need(v=={'hot':47,'far':50,'wk':48,'r94':52,'r95':52,'r02':52},'changed terminal function')
    prior=read(P/'passage/certificate.json')
    need(prior['minimumAmong56']==2887 and prior['code']['reach.cpp']==sha(SOURCE),'unverified parent')
    earliest={x:prior['exact'][str(x)+'_0_0_0'] for x in range(3896,3902)}
    invoices=[]
    for t,x,st,k,bank,boost,mark,speed in doors:
        if t<=18:
            need(not(k or bank or boost or mark or speed) and st,'not quiet')
            l=earliest.get(x)or v[{3894:'r94',3895:'r95',3902:'r02'}[x]]
            tag='direct'
        elif k:
            need(t>=20 and not(mark or bank or speed or boost),'unexpected U mix')
            need(x>=3898 or (x==3897 and st and t==22),'early western U')
            tag='retained';l=v['far'] if x>=3898 else v['wk']
        else:continue
        need(t+l>=70,'open continuation in tested class')
        invoices.append([t,x,tag,l,2777+t+40+l])
    need(2777+23+40+v['hot']==2887,'late U')
    observed={r['head']:r for r in prior['films']['rows']}
    exact=[]
    for x,tag in ((3895,'hot'),(3896,'hot'),(3897,'wk')):
        row=observed[str(x)+'_1_0_0']
        need(row['params'][1]>0 and row['params'][2]==0 and row['params'][4:]==[0,0,1]
             and row['tail']==v[tag],'lost active U witness')
        exact.append([row['head'],row['g'],v[tag]])
    return dict(prices=v,post=invoices,starts=exact,earliest=17,witnessTotal=2887)
def main(write):
    a=board();p=rail.proof();k=kernel()
    print('geometry, rail, Lean',p['bill'],flush=True)
    controls=movies.bundle()
    raw=(json.dumps(controls,separators=(',',':'))+'\n').encode()
    print('steering',controls['frequencies'],'with',len(controls['films']),'controlled films',flush=True)
    with tempfile.TemporaryDirectory(dir=A)as tmp:
        b,src=build(tmp);s=solver(b,controls)
    payments=windows(s['doors']);test=tail.sanity()
    gz=A/'traces.json.gz'
    names=['forge.py','rail.py','movies.py','shaft.cpp','Arch.lean','audit_arch.py','tail.py','terminal.json']
    data=dict(code={q:sha(A/q)for q in names},passage=sha(SOURCE),generated=src,
              intervals=s,board=a,prices=payments,lean=k,rail=p,controls=sha_bytes(raw),
              formalPairs=controls['pairs'],tailControls=test,liveAdvanced=False)
    final=A/'certificate.json'
    if write:
        gz.write_bytes(gzip.compress(raw,mtime=0))
        final.write_bytes((json.dumps(data,indent=1)+'\n').encode())
    need(read(final)==json.loads(json.dumps(data)) and gzip.decompress(gz.read_bytes())==raw,'different result')
    print('22-step cover',s['cells'],'profiles',payments['prices'],'BOTH upper controls and rejection checks passed')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    main(p.parse_args().write)
~~~~~~

<a id="src-cold-py"></a>
## cold.py

[回到本节](README.md)

~~~~~~python
"""Second check of the sixth-update universal Ordinary gate, and new bill."""
import argparse,hashlib,json,math,tempfile
from fractions import Fraction as Q
from tail import A,P,read,need,sha,FLAGS,compile_mode,ask,text,items,coverage
from testmotion import f32
from data import nleft
ARGS=[39,5,-1,0,1]
def price(log):
    records=log.strip().splitlines()
    need(len(records)==4,'missing cold pass')
    for i,r in enumerate(records):
        c=r.split()
        need(len(c)==17 and c[0]==str(i+1) and c[1::2]==
            'first cells peak keep visits accepted digest traced'.split(),'unparsed pass')
        first,cells,peak,left,visits,added,sig,tests=map(int,c[2::2])
        need(first==[36,37,39,0][i] and 0<=left<=cells and 0<peak<=cells and
             not tests and (first or not left),'wrong cutoff')
    return dict(source=hashlib.sha256(text('cold').encode()).hexdigest(),
                args=ARGS,flags=FLAGS,releaseAt=6,records=records,lower=40)
def envelope():
    dt=Q(f32(.0166667)); e=Q(1,2**20)
    need(Q(180)*dt-2*e>3 and Q(170)*dt+2*e<3,'three-column test')
    need(Q(900)*dt+Q(1,2**15)<Q(15001,1000),'gravity')
    need(-105+5*Q(15001,1000)<-29 and (5*145+40)*dt+11*e<Q(29,2),'sixth sweep')
    top=15-(6*105-15*Q(15001,1000))*dt+6*e
    need(top<9,'no-drift upper')
    slack=[]
    for n in range(6):
        extra=sum(15*n-j*Q(15001,1000) for j in range(n))
        lower=15-(6*145-extra)*dt-12*e
        test=Q(1,2)-Q(1,4096)+Q(n*(n+1),8)
        need(test<=lower,('vertical slice',n,test,lower))
        slack.append(float(lower-test))
    checked=[];observations=[]
    for a in items():
        if a['params'][1] or len(a['steps'])<6:continue
        s=a['steps'][5]
        x,y,rx,ry,u,v,m,c,q,st,w,life,g,j,js,b,d,atk,(ax,ay),sta=s
        h=y+3048+ry
        need(3892<=x<=3908 and -105<=v<=-29 and abs(u)<=180 and h<=9 and any(
             -105+15*n<=v<=-105+15*(n+1) and h>=.5-1/4096+n*(n+1)/8 for n in range(6)),'six-read envelope')
        need(not life or abs(w)<=280 and (x>=3905 if w>0 else x<=3895),'side of escrow')
        need(q==1 and not st and not g and c==5 and (not j or js==-105) and
             m in (1,2) and 0<=b<=12,'stage')
        checked.append([a['head'],a['kind']]);observations.append([x,h,u,v,w if life else 0])
    need(len(checked)>=40,'not enough real control points')
    return dict(minResidualGap=min(slack),top=float(top),films=len(checked),
                extreme=[list(v)for v in zip(map(min,zip(*observations)),map(max,zip(*observations)))])
def connect():
    arch=read(A/'certificate.json')
    old=arch['rail']['bill']
    need(old['first11E']==232 and old['firstE']==407 and old['lower']==1579,'arch bridge')
    p=read(A/'cold-grid.json')
    need(p==price('\n'.join(p['records'])),'different grid')
    h=read(A/'terminal.json')['hot'];need(h['lower']==47,'U branch')
    E=min(139+232+(min(40,47)-2),435,484)
    W=min(111+E,567);L=1172+min(E,W)
    need((E,W,L)==(409,520,1581),'transfer')
    return dict(arch=sha(A/'certificate.json'),grid=sha(A/'cold-grid.json'),
                terminal=sha(A/'terminal.json'),code=sha(A/'cold.py'),cold=envelope(),
                lower=L,lowerMs=17*L,upper=2887,ifWestFirst=1172+W,
                E=E,W=W,winLimitWest=2886-W,winLimitEast=2886-E,
                remainingCold=list(range(19,70-40)),fromSlat=[2777+40+19+40,2887])
def main(write,compute):
    if compute:
        with tempfile.TemporaryDirectory(dir=A)as folder:
            b,d=compile_mode('cold',folder)
            print('regression',coverage(b),flush=True)
            records=price(ask(b,ARGS,''))
            need(records['source']==d and records==read(A/'cold-grid.json'),'mismatch')
    report=connect()
    f=A/'chapter.json'
    if write:f.write_bytes((json.dumps(report,indent=1)+'\n').encode())
    need(report==read(f),'stale audit')
    print(report['cold'],report['lower'],report['upper'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('--compute',action='store_true')
    args=p.parse_args();main(args.write,args.compute)
~~~~~~

<a id="src-forge-py"></a>
## forge.py

[回到本节](README.md)

~~~~~~python
"""Build the near-slat outer simulator. Shared types and FP endpoints
come from Passage, not from the game binary. All map cells are from
the actual 12a room (including the padded rows)."""
from pathlib import Path
import sys,subprocess,hashlib,json
A=Path(__file__).resolve().parent
P=A.parent;ROOT=P.parent
sys.path.insert(0,str(P/'passage'))
from price_passage import wslpath,need,read,sha,FLAGS,SOURCE,ask
D=ROOT/'fork1/race_resume'
def headers():
    s=SOURCE.read_text(encoding='utf8')
    def part(a,b):return s[s.index(a):s.index(b,s.index(a))]
    mat=read(D/'12a.state')['solids']
    need(mat['origin']==[3792,-3056] and mat['cellWidth']==mat['cellHeight']==8
         and all(len(v)==48 for v in mat['rows']),'12a grid')
    tables='const string rows[]={'+','.join(json.dumps(r)for r in mat['rows'])+'};\n'
    common=part('// A forward','int hard[')+part('struct I{','struct Set{')
    common=common.replace('int x,m,cd,q','int f=0,x,m,cd,q')
    common=common.replace('hold=max(hold','gr=max(gr,a.gr);hold=max(hold')
    phys=part(' static float steer',' void kicks(')+part(' void gravity(',' void wallhold(')
    phys=phys.replace('wall(z.x,1,1)!=DEEP||wall(z.x,-1,1)!=DEEP','hit(z.x+1,z.f,1)||hit(z.x-1,z.f,1)')
    return common+tables,(phys+'\n')
def build(tmp):
    p,q=headers()
    s=p+(A/'shaft.cpp').read_text(encoding='utf8').replace('// PORT',q)
    name=Path(tmp)/'vault.cpp';b=name.with_suffix('')
    name.write_bytes(s.encode())
    subprocess.run(['wsl.exe','--exec','g++',*FLAGS,wslpath(name),'-o',wslpath(b)],check=True,timeout=75)
    return b,sha(name)
if __name__=='__main__':print(build(A))
~~~~~~

<a id="src-frontier-py"></a>
## frontier.py

[回到本节](README.md)

~~~~~~python
"""Eliminate only supported 12a/end pairs, not every route touching a column."""
import argparse,json,subprocess
from collections import Counter
from cold import connect,read,need,sha,A,P
from tail import oldcheck
def prove():
    c=connect();need(c==read(A/'chapter.json'),'chapter file')
    k=subprocess.run([P.parent/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',
                      A/'Final.lean'],text=True,capture_output=True,timeout=60)
    need(not k.returncode and not k.stderr and 'sorryAx' not in k.stdout and 'ofReduceBool' not in k.stdout and
         k.stdout.count('Arch.Final.')==6,'conditional ledger')
    rec=read(A/'certificate.json')
    slots=rec['intervals']['doors']
    j=P/'passage/price-joint.json'
    prior=read(P/'passage/certificate.json')
    need(prior['evidence']['joint']==sha(j)and prior['minimumAmong56']==2887,'incorrect ancestor')
    joint=read(j)
    ordinary={x:prior['exact'][str(x)+'_0_0_0']for x in range(3896,3902)}
    for x,n in [(3894,'r94'),(3895,'r95'),(3902,'r02')]:ordinary[x]=oldcheck(n)
    active={n:oldcheck(n)for n in ('hot','wk','far')}
    rows=[];pending=[]
    for idx,d in enumerate(slots):
        t,x,st,atk,signed,b,marked,v=d
        options=[(40,'whole')]
        if not marked and not b&4 and b!=3:
            if not b and not signed:
                options.append((active['hot'],'U*'))
                if x>=3898:options.append((active['far'],'U-E'))
                if x==3897 and st:options.append((active['wk'],'U-3897'))
                if st and not atk and x in ordinary:options.append((ordinary[x],'ordinary'))
            for name,q in zip(joint['heads'],joint['roots'],strict=True):
                date,X,w,boost,move,store,ttl,S=q
                if x!=X or st<S or atk>w:continue
                if b and b!=(1 if boost==1 else 2 if boost==-1 else 0):continue
                if signed!=(ttl if store>=0 else -ttl) or v>abs(store):continue
                options.append((53-date,'parent:'+name))
        lower,proof=max(options)
        total=2817+t+lower
        if total<2887:
            need(19<=t<=22 and not atk,'earlier or hot')
            pending.append(idx)
        rows.append([idx,proof,lower,total])
    counts=[]
    for t in range(17,23):
        a=[i for i,r in enumerate(slots) if r[0]==t]
        u=[i for i in a if i in pending]
        counts.append([t,len(a),len(a)-len(u),len(u)])
    return dict(code=sha(A/'frontier.py'),ledger=sha(A/'Final.lean'),log=k.stdout.strip().splitlines(),
          parent=sha(j),chapter=sha(A/'chapter.json'),rows=rows,openIndices=pending,summary=counts,
          openLater=[23,29],slatPrice=c['fromSlat'],liveAdvanced=False)
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('--write',action='store_true')
    args=q.parse_args()
    d=prove();f=A/'frontier.json'
    if args.write:f.write_bytes((json.dumps(d,indent=1)+'\n').encode())
    need(d==read(f),'mismatched frontier')
    print(d['summary'],'pending',len(d['openIndices']))
~~~~~~

<a id="src-movies-py"></a>
## movies.py

[回到本节](README.md)

~~~~~~python
"""Control films for the arch. Regenerate from unedited original start."""
import sys,itertools,tempfile,json,math
from pathlib import Path
from forge import A,P,ROOT,D,sha,read,need
from data import req,runs,sim,srow,START,EXE
from oracle import join,rows_from_receipt
from probe import items,project
TICK=170000
def start():
    official=read(D/'result.json')
    movie=ROOT/official['source'];raw=sim.expand(join(rows_from_receipt(movie)))
    z,=runs([dict(req(sim.compress(raw)),rows='all')])
    want=2777*TICK;i=z['times'].index(want)+1;head=sim.compress(raw[:i])
    need(z['time']==2887*TICK and z['stop']=='cutscene' and z['detail']=='end_city' and
         z['times'][i]==want+TICK and len(raw)>=i+20,'start phase')
    w,=runs([req(head)])
    p=w['player']
    need(w['room']=='12a' and w['time']==want and w['stop']=='done' and
         not w['transitioning'] and p['Position']==[3924,-2976] and p['Speed'][0]==0 and
         0<=p['Speed'][1]<=1 and p['movementCounter']==[-.18055625,-.3333707] and
         not p['wasDucking'] and not p['AutoJump'] and p['currentLiftSpeed']==[0,0]
         and p['StateMachine.State']==0 and p['Dashes']==0 and p['DashDir'][1]<0
         and all(p[k]<=0 for k in ('dashCooldownTimer','dashRefillCooldownTimer','dashAttackTimer',
         'varJumpTimer','wallSpeedRetentionTimer','liftSpeedTimer','forceMoveXTimer',
         'hopWaitX','wallBoostTimer','jumpGraceTimer')),'not expected slat state')
    return head,dict(movie=sha(movie),start=sha(START),sim=sha(EXE),frame=w['frames'][-1][0],
         digest=w['digest'],raw=i,word=sim.compress(raw[i:i+20]),player=srow(w))
def steering():
    for r in itertools.product(('L','R'),repeat=9):
        yield ['10,U,Y','1,L,J']+sim.compress([v+',J' for v in r])
def test_steer(head):
    plans=list(steering())
    out={};freq={}
    for i in range(0,len(plans),64):
        b=plans[i:i+64]
        q,=runs([dict(batch=[req(head+w) for w in b])])
        for w,e in zip(b,q['results'],strict=True):
            need(e['ok'] and not e['warnings'],'steering reference')
            if not any(c[1:]==['room','end'] for c in e['events']):continue
            need(e['time']==2794*TICK,'unexpected exit')
            x=e['player']['Position'][0]
            freq[x]=freq.get(x,0)+1
            if x not in out or len(out[x])>len(w):out[x]=w
    return out,freq
def shot(e):
    p=e['player']
    h=p['hopWaitX']
    v=project(srow(e),1 if h>0 else 2 if h<0 else 0)
    v[1]-=72
    output=any(j[1:]==['room','end'] for j in e['events'])
    return [*v,int(not p['wasDucking']),int(output)]
def pairs(head,entrances):
    answers=[];jobs=[]
    for x,a in sorted(entrances.items()):
        prefix=head+a+['40']
        slot=next(i for i in items()[:56] if i['head']==str(x)+'_0_0_0')
        jobs.extend([req(prefix),req(prefix+slot['word'])])
    results=iter(runs(jobs))
    for x,a in sorted(entrances.items()):
        e,h=next(results),next(results);p=e['player']
        need([e['frames'][-1][0],'entered','end']in e['events'] and
             p['Position']==[x,-3033] and p['Speed']==[0,-105] and
             p['movementCounter']==[0,0] and p['Stamina']==110 and p['AutoJump'] and
             p['forceMoveXTimer']==p['jumpGraceTimer']==p['hopWaitX']==0 and
             p['varJumpTimer']==p['dashCooldownTimer']==.2 and p['Dashes']==1 and not p['wasDucking']
             and p['wallSpeedRetentionTimer']<=0 and p['wallBoostTimer']<=0 and p['liftSpeedTimer']<=0
             and p['dashAttackTimer']<=0 and p['DashDir']==[0,-1],'dirty entry')
        need(e['time']==2834*TICK and h['time']==(2887+(x>=3900))*TICK and
             h['stop']=='cutscene' and h['detail']=='end_city',(x,h['stop'],h['time']//TICK))
        answers.append(dict(X=x,path=a,wait=40,tail=str(x)+'_0_0_0',entry=e['time']//TICK,
                            end=h['time']//TICK,entryDigest=e['digest'],endDigest=h['digest']))
    return answers
def queries(entries):
    for x,j in sorted(entries.items()):
        yield str(x),j
        yield 'delay'+str(x),['1']+j
    for c in ['L','R','']:
        for z in ['X','Z']:
            for d in ['L','L,U','U','R,U','R','D','L,D','R,D']:
                yield z+d+c,['5,'+d+','+z,'4,'+d,'1,J,G'+(','+c if c else ''),'6,G,J','2,L,G,K','8,R,J']
    for i in range(9):
        for b in ['G','L,G','R,G']:
            word=['1,L,J','1,R,K','1,L,G,J','1,L,G,K']*2
            yield b+str(i),word[:i]+['7,'+b,'1,U,Z','4,U','5,L,G,J','4,R','6,G,K']
    for j in range(1,12):
        yield 'corner'+str(j),['4,U,X',str(j)+',U','7,L,J','6,L,G','8,R,K']
def reference(head,entries):
    films=[];stats={};probes=list(queries(entries))
    for i in range(0,len(probes),7):
        pack=probes[i:i+7];jobs=[]
        for tag,w in pack:
            raw=sim.expand(w)
            jobs.append(dict(batch=[req(head+sim.compress(raw[:n])) for n in range(len(raw)+1)]))
        for (tag,w),res in zip(pack,runs(jobs),strict=True):
            rows=[];t=2776*TICK
            for e in res['results']:
                need(e['ok'] and not e['warnings'],'film replay')
                if e['time']==t:continue
                need(e['time']==t+TICK,'non-unit payment')
                t=e['time']
                s=shot(e);rows.append(s)
                k='door' if s[-1] else str(s[6])
                stats[k]=stats.get(k,0)+1
                if s[-1] or len(rows)>=23:break
            films.append([tag,w,rows])
    return dict(films=films,stats=stats)
def stream(d):
    return ''.join(str(len(r)-1)+'\n'+''.join(' '.join(map(str,s))+'\n'for s in r) for _,_,r in d['films'])
def bundle():
    head,startrec=start()
    entries,freq=test_steer(head)
    need(set(entries)==set(range(3896,3902)) and sum(freq.values())==512,'six-column steering')
    return dict(start=startrec,pairs=pairs(head,entries),frequencies=sorted(map(list,freq.items())),
                **reference(head,entries))
if __name__=='__main__':
    d=bundle()
    print(d['frequencies'],d['stats'])
    (A/'challenge.in').write_bytes(stream(d).encode())
~~~~~~

<a id="src-rail-py"></a>
## rail.py

[回到本节](README.md)

~~~~~~python
"""Single first ascent. Integer thousandths of upward potential; never
concatenate independently optimal rider/clock values. No live inputs."""
from pathlib import Path
import sys,itertools,json,math
from fractions import Fraction as F
A=Path(__file__).resolve().parent;P=A.parent
sys.path.insert(0,str(P/'ridge'))
import check as ridge
from terrain import source_map,terrain,clean_guard,timing,read,sh,need,KB
BARS=(2944000,2976000,2984000,2992000)
START=2801001
TARGET=3019000
def edge(n):return max(0,min(30,n-3))
def up(z,i,free=False):
    base=5000 if i else 4001
    fast=base if free else 4001
    best=z+base
    for s in BARS:
        if z>=s-19000:best=max(best,min(s+2000,z+1000)+base)
        if z>=s-7000:best=max(best,min(s+2000,z+7000)+fast)
    return best
def inverse(z,i):
    b=5000 if i else 4001
    v=z-b
    for s in BARS:
        if z-b<=s+2000:v=min(v,max(s-19000,z-b-1000))
        if z-4001<=s+2000:v=min(v,max(s-7000,z-11001))
    return v
def signal(a,j,i,w,p,hop,overdrive=False,free=False):
    d=1000*(p[i]-p[j])
    top=2842000+1000*p[i]
    z=max(a,min(top,a+d))+(d if w or overdrive else 0)
    return min(top,z)+2001 if hop else up(z,i,free)
def pre(goal,j,i,w,p,hop):
    d=1000*(p[i]-p[j]);top=2842000+1000*p[i]
    if hop and goal>top+2001:return None
    z=(goal-2001 if hop else inverse(goal,i))-(d if w else 0)
    return z-d if z<=top else z
def labels(ph,overdrive=False,free=False):
    rows=[{(0,0):START}]
    for t in range(1,37):
        q={}
        for (j,w),a in rows[-1].items():
            for i in range(j,min(j+2,edge(t))+1):
                for hop in (0,1):
                    k=(i,12 if hop else max(0,w-1))
                    h=signal(a,j,i,w,ph,hop,overdrive,free)
                    q[k]=max(q.get(k,0),h)
        rows.append(q)
    return rows
def back(ph,n):
    limits={};checked=0
    for t in range(n,-1,-1):
        q={}
        for j in range(edge(t)+1):
            for w in range(13):
                low=TARGET
                if t<n:
                    for i in range(j,min(edge(t+1),j+2)+1):
                        for hop in (0,1):
                            goal=limits[i,12 if hop else max(0,w-1)]
                            cost=pre(goal,j,i,w,ph,hop)
                            if cost is None:
                                need(signal(4000000,j,i,w,ph,hop)<goal,'false infinite')
                            else:
                                need(signal(cost-1,j,i,w,ph,hop)<goal<=signal(cost,j,i,w,ph,hop),
                                     'inverse of a jump at a height threshold')
                                low=min(low,cost)
                            checked+=1
                q[j,w]=low
        limits=q
    return (limits[0,0],checked)
def proof():
    prev=read(P/'ridge/certificate.json');pr=read(P/'passage/certificate.json')
    g=read(P/'bubblegate/certificate.json')
    r,f,src=source_map()
    need(src==prev['assets'] and terrain(r,f)==prev['terrain'] and
         clean_guard(r,f,g,read(P/'returngate/certificate.json'))==prev['cleanAdmission'],'ridge domain')
    t=timing();p=t['rail']
    need(t==prev['clock'] and t['waits'][2]==12 and
         F(2001,1000)>2+2*(120*F(t['dt'])+F(1,2**18)-2),'frame clock')
    txt=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    need(txt.count('ClimbHop();')==3 and txt.count('climbHopSolid = CollideFirst<Solid>')==1 and
         'Speed.Y = Math.Min(Speed.Y, -120f);'in txt and
         txt.index('MoveHExact((int)vector.X);')<txt.index('private int ClimbUpdate()') and
         'if (Math.Abs(DashDir.Y) < 0.1f)'in txt,'hop/fast step semantics')
    need(ridge.topology(g['cut']['adj'])==prev['order'],'changed door order')
    controls=ridge.controls(p)
    need(controls==prev['controls'],'physical control mismatch')
    rows=labels(p)
    maxima=[max(z.values())for z in rows]
    def first(l):return next(t for t,z in enumerate(l)if max(z.values())>=TARGET)
    rev=[list(back(p,n))for n in (35,36)]
    need(first(rows)==36 and maxima[35]==3018001 and rev[0][0]>START>=rev[1][0],'entry exclusion')
    mutants=[first(labels(p,True,True)),first(labels(p,False,True))]
    need(mutants[0]<mutants[1]<36,'credit separation ineffective')
    # Integer shoulder heights. Retain lower alternatives for the
    # noninteger tape cases; this price is not used for them.
    prices=[]
    old=prev['side']['priceBands']
    for f in range(2680,2793):
        a,= [x for x in old if x[0]<=-f<=x[1]]
        k=math.ceil(F(1000*(2797-max(f+1,2744)),4001))
        l=21+max(1,math.ceil(F(1000*(f-2731),4001)))
        need((a[2],a[5])==(l,k),'cut slip')
        prices.append([f,l,k,k+36,l+k+36])
    need(min(x[-1]for x in prices)==72 and max(x[3]for x in prices)==50,'seam totals')
    need(prev['bill']['first11East']==84 and prev['bill']['throughEnd']==225 and
         pr['bill']['E']==[400,435,484] and pr['bill']['W']==[511,567],'prior cut')
    # 12a reload: 28 plus at least 22 active after final restart, from
    # (3832,-2720) the old k=14.  43 already in Ridge.
    direct=min(72-4+80,4*37)
    after=min(84+direct,2*37+57+104)
    eastern=min(139+after+pr['bill']['terminal'],435,484)
    western=min(111+eastern,567)
    low=pr['bill']['prefix']+min(eastern,western)
    need((direct,after,eastern,western,low)==(148,232,407,518,1579),'bill')
    return dict(parents={d:sh(P/d/'certificate.json') for d in ['ridge','passage','bubblegate','spindle','baton']},
                clock=p,peaks=maxima,cells=sum(map(len,rows)),back=rev,ablate=mutants,prices=prices,
                evidence={name:controls[name]for name in controls if name not in ('cases','entered')},
                bill=dict(first12=direct,first11E=after,firstE=eastern,firstW=western,
                          rejectW=2887-western,rejectE=2887-eastern,lower=low,lowerMs=17*low,
                          westOnly=pr['bill']['prefix']+western,upper=2887))
if __name__=='__main__':
    p=proof()
    print(p['bill'],p['cells'],p['back'],p['ablate'])
~~~~~~

<a id="src-shaft-cpp"></a>
## shaft.cpp

[回到本节](README.md)

~~~~~~cpp

// All positions in native integer x and f = foot + 2976.
// No entry cost is reset in this controller. 1 step = one Player read.
constexpr int X0=3844,F0min=-55,X1=4139,F1=94;
static bool rock[2][360][160];
bool hit(int x,int f,int st){
    assert(x>=3810&&x<4170&&f>=-60&&f<100);
    return rock[st][x-3810][f+60];
}
int ht(int st){return st?11:6;}
bool clearTop(int x,int f,int d){
    int ix=(x+(d==1?4:-5)-3792)/8;
    return rows[(f+80-11)/8][ix]=='0'&&rows[(f+80-7)/8][ix]=='0';
}
void terrain(){
    for(int x=3810;x<4170;x++)for(int y=-60;y<100;y++)for(int st:{0,1}){
        bool b=false;
        for(int i=x-4;i<x+4;i++)for(int j=y-ht(st);j<y;j++)
            b|=rows[(j+80)/8][(i-3792)/8]=='1';
        rock[st][x-3810][y+60]=b;
    }
}
int bar(int x){
    if(x>=3917&&x<=3939)return 0;
    if(x>=3965&&x<=4003)return 0;
    if(x>=4013&&x<=4035)return -8;
    if(x>=4077&&x<=4123)return 32;
    return 400;
}
bool plate(int x,int f){
    return f==bar(x)||(x>=4077&&x<=4115&&f==-16);
}
int drift(int x,int f,int st){
    for(int y:{-16,-8,0,32})if(plate(x,y)&&f>y&&f<y+5+ht(st))return f-y;
    return 0;
}
bool support(int x,int f,int st){return hit(x,f+1,st)||plate(x,f);}
void moveY(State& a,int i){a.f+=i;a.yy.add(i*Q);}
void moveX(State& a,int i){a.x+=i;a.xx.add(i*Q);}
int dec(int k){return k?k-1:0;}
int low(int z){return int(floor((double(z)-R)/Q))+((z-R)%Q!=0);}
int high(int z){return int(floor((double(z)+R)/Q));}
struct Solver{
    int time=0,H=0,level=2;
    bool debug=false,testing=false;
    Map start,nxt;
    int ycap[40];
    uint64_t calls=0;
    map<array<int,7>,int> doors;
    // PORT
    void init(){
        // Safe inverse of a vertical overestimate.  Also check the
        // controller with no such restriction on short horizons.
        for(int r=0;r<=31;r++){
            int k=-43;
            for(int f=-43;f<=128;f++){
                int y=f;
                for(int t=0;t<r;t++){
                    int z=y;
                    for(int b:{-16,-8,0,32}){
                        if(y<=b+19)z=min(z,max(y-1,b-2));
                        if(y<=b+7)z=min(z,max(y-7,b-2));
                    }
                    y=z-5;
                }
                if(y<=-43)k=f;
            }
            ycap[r]=k;
        }
    }
    void finish(State a){
        assert(a.x>=3892&&a.x<=3908);
        int u=max(0,a.wb); // still possible old U
        int mark=(a.m==DIVE||a.m==MARK||a.m==CLM)+2*(a.flat>0||a.m==F0);
        int b=(a.be?1:0)+(a.bw?2:0)+(a.hop?4:0);
        array<int,7> k{time,a.x,a.standing,u,a.bank,b,mark};
        auto i=doors.find(k);int v=int(ceil(max(-a.save.l,a.save.h)));
        if(i==doors.end())doors[k]=v;else i->second=max(i->second,v);
    }
    void store(State a){
        if(!a.xx.good()||!a.yy.good()||a.u.l>a.u.h||a.v.l>a.v.h)return;
        assert(abs(a.u.l)<1500&&abs(a.u.h)<1500&&a.x>=X0&&a.x<=X1&&a.f>=F0min&&a.f<=F1);
        if(hit(a.x,a.f,a.standing))return;
        bool door=a.f<=(a.standing?-43:-46);
        if(door){
            finish(a);
            if(!testing)return;
        }
        if(!testing&&(time>=H||(!debug&&a.f>ycap[H-time])))return;
        calls++;
        // Split by physical column, foot, pose, mode, stock, cooldown,
        // bank sign & duration. Extra precision is optional.
        K base=a.x-X0+1;
        base=base*160+a.f-F0min;base=base*2+a.standing;base=base*11+a.m;
        base=base*2+a.q;base=base*12+a.cd;base=base*9+a.bank+4;
        base=base*6+a.gr;
        base=base*2+bool(a.hold&&a.jumpLo< -150);
        base=base*8+bool(a.be)+2*bool(a.bw)+4*bool(a.hop);
        base=base*2+bool(a.wb);
        const int w=level==0?0:level==1?128:level==2?64:level==3?32:16;
        const int j=level==0?0:level==1?64:level==2?32:level==3?16:8;
        const int lo=w?int(floorf(a.u.l/w)):0,hi=w?int(floorf(a.u.h/w)):0;
        const int left=j?int(floorf(a.v.l/j)):0,right=j?int(floorf(a.v.h/j)):0;
        assert(base<1ull<<45&&lo>=-128&&hi<128&&left>=-64&&right<64);
        for(int k=lo;k<=hi;k++)for(int i=left;i<=right;i++){
            State z=a;
            if(hi!=lo)z.u.clip(k*w,(k+1)*w);
            if(right!=left)z.v.clip(i*j,(i+1)*j);
            nxt.add(((base*256+k+128)*128+i+64),z);
        }
    }
    void bump(State a,int d){
        // V callback at the last clear y, with the V remainder cleared.
        a.yy={a.f*Q,a.f*Q};
        if(d<0){
            for(int s:{-1,1})for(int k=1;k<=5;k++)if(!hit(a.x+s*k,a.f-1,a.standing)){
                if(k==5&&(a.u.h<-.011f||a.u.l>.011f))break;
                State c=a;
                if(c.u.clip(s>0?-.011f:-2000.f,s<0?.011f:2000.f)){
                    moveX(c,s*k);moveY(c,-1);store(c);
                }
                break;
            }
        }else{
            if(a.m>=F0){
               for(int s:{-1,1})for(int i=1;i<=4;i++){
                   if(support(a.x+i*s,a.f,a.standing))continue;
                   State b=a;
                   for(int k=0;k<i;k++){
                      if(hit(b.x+s,b.f,b.standing)){b.center(b.x);break;}
                      moveX(b,s);
                   }
                   if(!support(b.x,b.f,b.standing))moveY(b,1);
                   store(b);break;
               }
            }
            if(a.m==DIVE||a.m==MARK||a.m==CLM){
               a.u.sale();a.m=a.m==DIVE?HORIZ:a.m==CLM?CL:NORM;a.standing=0;
            }
        }
        a.setV(0);a.wb=a.flat=0;store(a);
    }
    void vertical(State a){
        if(a.v.l==0&&a.v.h==0){store(a);return;}
        I dest=shifted(a.yy,a.v);
        int l=low(dest.l),h=high(dest.h);
        for(int d:{-1,1}){
            int last=d==1?h:l;
            State b=a;
            if(!b.v.clip(d>0?0:-250,d<0?0:250))continue;
            for(int f=a.f+d;(last-f)*d>=0;f+=d){
                if(hit(a.x,f,a.standing)||(d>0&&plate(a.x,f-1))){
                    b.f=f-d;bump(b,d);break;
                }
                State z=b;z.f=f;z.yy=dest;
                if(z.yy.clip(f*Q-R,f*Q+R))store(z);
            }
        }
        if(l<=a.f&&a.f<=h){a.yy=dest;a.yy.clip(a.f*Q-R,a.f*Q+R);store(a);}
    }
    void hwall(State a,int d){
        a.center(a.x);
        if(a.m>=F0){
            if(!hit(a.x+d,a.f,0)){
                State c=a;c.standing=0;vertical(c);
            }
            if(a.v.l<=0&&a.v.h>=0){
                for(int i=1;i<=4;i++)for(int s:{-1,1}){
                    if(hit(a.x+d,a.f+i*s,a.standing)||!hit(a.x+d,a.f+(i-1)*s,a.standing))continue;
                    State c=a;c.setV(0);
                    for(int k=0;k<i;k++){
                        if(hit(c.x,c.f+s,c.standing)||(s>0&&plate(c.x,c.f))){c.yy={c.f*Q,c.f*Q};break;}
                        moveY(c,s);
                    }
                    if(!hit(c.x+d,c.f,c.standing))moveX(c,d);
                    vertical(c);
                }
            }
        }
        if(!a.bank){a.bank=d*4;a.save=a.u;}
        a.setU(0);a.wb=a.flat=0;vertical(a);
    }
    void horizontal(State a){
        if(a.m==F0||(a.u.l==0&&a.u.h==0)){vertical(a);return;}
        I dest=shifted(a.xx,a.u,8);
        int l=low(dest.l)+LO,h=high(dest.h)+LO;
        for(int d:{-1,1}){
            int last=d==1?h:l;
            State b=a;
            if(!b.u.clip(d>0?0:-1500,d<0?0:1500))continue;
            for(int x=a.x+d;(last-x)*d>=0;x+=d){
                if(hit(x,a.f,a.standing)){
                    b.x=x-d;hwall(b,d);break;
                }
                State z=b;z.x=x;z.xx=dest;
                if(z.xx.clip((x-LO)*Q-R,(x-LO)*Q+R)&&z.u.clip((z.xx.l-a.xx.h)/float(Q)/dt-.001f,(z.xx.h-a.xx.l)/float(Q)/dt+.001f))vertical(z);
            }
        }
        if(l<=a.x&&a.x<=h){
            a.xx=dest;a.xx.clip((a.x-LO)*Q-R,(a.x-LO)*Q+R);
            if(a.u.clip(-61.f,61.f))vertical(a);
        }
    }
    void afterSnap(State a){
        if(!a.standing&&a.v.h>0&&!hit(a.x,a.f,1)){
            State c=a;c.standing=1;c.v.l=max(c.v.l,0.f);horizontal(c);
        }
        horizontal(a);
    }
    void snap(State a,bool ground,bool flat){
        if(flat&&!ground&&(hit(a.x,a.f+3,a.standing)||plate(a.x,a.f)||plate(a.x,a.f+1)||plate(a.x,a.f+2))){
            State c=a;
            for(int i=0;i<3;i++){
                if(support(c.x,c.f,c.standing)){c.yy={c.f*Q,c.f*Q};break;}
                moveY(c,1);
            }
            afterSnap(c);
            if(a.m==F0)return;
        }
        afterSnap(a);
    }
    void pre(State a,bool ground,bool flat){
        if(hit(a.x,a.f,a.standing))return;
        if(!ground&&a.v.l<=0&&drift(a.x,a.f,a.standing)){
            State c=a;c.v.h=min(c.v.h,0.f);I y=shifted(c.yy,{-40,-40});
            if(y.l<=c.f*Q-R){
               State e=c;
               if(hit(e.x,e.f-1,e.standing))e.yy={e.f*Q,e.f*Q};
               else{e.f--;e.yy=y;e.yy.clip(e.f*Q-R,e.f*Q+R);}
               snap(e,false,flat);
            }
            c.yy=y;if(c.yy.clip(c.f*Q-R,c.f*Q+R))snap(c,false,flat);
            if(a.m!=CL&&a.m!=CLM&&a.v.h<=0)return;
        }
        snap(a,ground,flat);
    }

    void kick(State b,bool ground,bool steering,bool climb){
        if(hit(b.x,b.f,1))return;
        for(int d:{-1,1}){
            bool far=b.wb&&hit(b.x+5*d,b.f,b.standing);
            if(!climb&&!hit(b.x+3*d,b.f,b.standing)&&!far)continue;
            State z=b;
            z.m=(b.m==CLM||b.m==MARK||b.m==DIVE)?MARK:NORM;
            if(climb)z.drop();
            State c=z;c.standing=1;
            if(b.wb||b.m==VERT)launchJ(c,{-170.f*d,-170.f*d},-160,ground,0);
            if(b.m==VERT)continue;
            launchJ(c,{-130.f*d,-130.f*d},-105,ground,0);
            V v=steering?walk(z.u,ground,d):z.u;
            v.add(40.f*d);
            launchJ(z,v,-105,ground,0);
            launchJ(z,steering?walk(z.u,ground,0):z.u,-105,ground,-d);
        }
    }
    void clinging(State a,bool g){
        kick(a,g,false,true);
        State b=a;b.m=a.m==CLM?MARK:NORM;b.drop();b.setU(0);
        pre(b,g,b.flat);
        for(int d:{-1,1}){
            bool prior=false;
            for(int df=-6;df<=6;df++)prior|=hit(a.x+d,a.f+df,1);
            if(!prior)continue;
            State z=b;
            if(!hit(a.x+d,a.f,1)){
                z.setU(d*100);z.setV(-120);pre(z,g,z.flat);
            }else{
                if(clearTop(a.x,a.f,d)){
                    z.setV(-120);z.setU(0);z.hop|=d==1?1:2;
                    pre(z,g,z.flat);
                }
                a.v={-45,80};pre(a,g,a.flat);
                b.v=a.v;pre(b,g,b.flat);
            }
        }
    }
    void dash(State b,bool g,bool jump){
        bool first=b.m==F0;
        int k=drift(b.x,b.f,b.standing);
        if((first||b.m==HORIZ)&&k>0&&k<=6){
            for(int i=0;i<k;i++){
                if(hit(b.x,b.f-1,b.standing)){b.yy={b.f*Q,b.f*Q};break;}
                moveY(b,-1);
            }
        }
        State s=b;if(first)s.setU(0);
        if((first||b.m==HORIZ)&&jump&&!hit(b.x,b.f,1)){
           State z=s;z.m=NORM;z.standing=1;
           for(int d:{1,-1}){
               if(s.standing)launchJ(z,{260.f*d,260.f*d},-105,g,0);
               else launchJ(z,{325.f*d,325.f*d},-52.5f,g,0);
           }
        }
        if(!g||!(first||b.m==HORIZ))kick(s,g,false,false);
        if(first){
           b.flat=0;
           for(int d:{-1,1}){
               V u=d>0?b.u:b.u.neg();
               V diagV{max(dLo,u.l),max(dHi,u.h)};
               State a=b;a.flat=17;a.m=HORIZ;
               a.u={max(240.f,u.l),max(240.f,u.h)};
               if(d<0)a.u=a.u.neg();
               pre(a,g,true);
               a.u=d>0?diagV:diagV.neg();
               if(g){
                   a.u.sale();a.standing=0;pre(a,g,true);
               }else{
                   a.m=DIVE;a.flat=0;a.v={dLo,dHi};pre(a,g,false);
               }
               a=b;a.m=ANGLE;a.u=d>0?diagV:diagV.neg();
               a.v={-dHi,-dLo};pre(a,g,false);
           }
           b.setU(0);b.setV(240);b.m=PLUNGE;pre(b,g,false);
           b.m=VERT;b.wb=17;b.setV(-240);pre(b,g,false);
        }else{
           if(!b.cd){
               if(b.m==VERT){b.setU(0);b.setV(-120);}
               if(b.m==ANGLE){b.u={-113.138f,113.138f};b.v={-84.854f,-84.851f};}
               if(b.m==HORIZ){b.u={-160,160};b.setV(0);}
               b.m=b.m==DIVE?MARK:NORM;
           }
           pre(b,g,b.flat);
        }
    }
    void onFoot(State a,bool g,bool jump){
        if(jump){
            for(int d:{-1,0,1}){
               V u=walk(a.u,g,d);u.add(40*d);launchJ(a,u,-105,g,0);
            }
        }
        if(!g)kick(a,g,true,false);
        for(int d:{-1,0,1}){
            State c=a;c.u=walk(a.u,g,d);gravity(c,g);
        }
    }
    void normal(State b,bool g,bool jump){
        if(!b.standing&&g&&hit(b.x,b.f,1)&&b.u.l<=0&&b.u.h>=0){
            for(int d:{-1,1}){
                bool fit=false;
                for(int i=1;i<=4;i++)if(!hit(b.x+i*d,b.f,1))fit=true;
                if(!fit)continue;
                I r=shifted(b.xx,{d*50.f,d*50.f});
                for(int x:{b.x,b.x+d}){
                    State c=b;c.xx=r;c.setU(0);
                    if(!c.xx.clip((x-LO)*Q-R,(x-LO)*Q+R))continue;
                    if(hit(x,b.f,0))c.center(b.x);else c.x=x;
                    onFoot(c,g,jump);
                }
            }
        }
        onFoot(b,g,jump);
        if(g||(!b.standing&&b.v.h>=0)){
            b.standing^=1;
            if(!hit(b.x,b.f,b.standing))onFoot(b,g,jump);
        }
    }
    void think(State a,bool g){
        if(g&&a.cd<=5)a.q=1;
        bool can=!a.cd&&a.q;
        bool jump=g||a.gr;
        a.cd=dec(a.cd);a.gr=g?5:dec(a.gr);
        a.be=dec(a.be);a.bw=dec(a.bw);a.flat=dec(a.flat);a.wb=dec(a.wb);
        if(!(a.hold=dec(a.hold)))a.relax();
        if(a.m>=F0){dash(a,g,jump);return;}
        if(can){
            State c=a;c.setV(0);c.m=F0;c.q=0;c.cd=11;c.drop();
            c.wb=c.hop=c.flat=c.be=c.bw=0;
            for(c.standing=0;c.standing<=1;c.standing++)pre(c,g,true);
        }
        if(a.m==CL||a.m==CLM){clinging(a,g);return;}
        if(a.standing&&a.v.h>=0){
            for(int d:{-1,1})for(int j=0;j<=2;j++){
                State b=a;moveY(b,-j);
                if(hit(b.x,b.f,1)||!hit(b.x+2*d,b.f,1))continue;
                for(int i=0;i<2&&!hit(b.x+d,b.f,1);i++)moveX(b,d);
                if(!hit(b.x+d,b.f,1))continue;
                b.m=b.m==MARK?CLM:CL;b.drop();b.setU(0);b.v={0,b.v.h*.2f};
                b.be=b.bw=b.hop=0;pre(b,g,b.flat);
            }
        }
        normal(a,g,jump);
    }
    void from(State a){
        if(a.be)a.u.join({130,130});
        if(a.bw)a.u.join({-130,-130});
        auto proceed=[&](State b){
            if((b.hop&1)&&!hit(b.x+1,b.f,b.standing)){b.u.join({100,100});b.hop&=~1;}
            if((b.hop&2)&&!hit(b.x-1,b.f,b.standing)){b.u.join({-100,-100});b.hop&=~2;}
            if(!support(b.x,b.f,b.standing)){think(b,false);return;}
            if(b.v.l<0){State c=b;c.v.h=min(c.v.h,0.f);think(c,false);}
            if(b.v.h>=0){b.v.l=max(b.v.l,0.f);think(b,true);}
        };
        if(!a.bank){proceed(a);return;}
        int d=a.bank>0?1:-1;
        State b=a;b.drop();
        if(d>0?a.u.l<0:a.u.h>0){
            if(d>0)b.u.h=min(0.f,b.u.h);else b.u.l=max(0.f,b.u.l);
            proceed(b);
        }
        if(d>0?a.u.h>=0:a.u.l<=0){
            if(!hit(a.x+d,a.f,a.standing)){b=a;b.u=a.save;b.drop();proceed(b);}
            else{
                a.bank-=d;if(!a.bank)a.drop();
                if(d>0)a.u.l=max(a.u.l,0.f);else a.u.h=min(0.f,a.u.h);
                proceed(a);
            }
        }
    }
    void solve(State a){
        time=0;init();store(a);
        uint64_t visits=0;
        for(time=1;time<=H;time++){
            swap(start,nxt);nxt.reset();
            if(start.a.empty())break;
            visits+=start.a.size();
            cerr<<time<<" "<<start.a.size()<<" sum "<<visits<<" doors "<<doors.size()<<endl;
            if(start.a.size()>4300000)exit(10);
            for(auto& s:start.a)from(s);
        }
        cout<<H<<" "<<level<<" "<<visits<<" "<<calls<<" "<<doors.size()<<endl;
        for(auto& [k,u]:doors){
           for(auto j:k)cout<<j<<" ";
           cout<<u<<"\n";
        }
    }
};

State root(){
    State a{};
    // take the whole subpixel span, initially
    a.center(3924);a.xx.l-=R;a.xx.h+=R;a.f=0;a.yy={-R,R};a.m=NORM;a.standing=1;
    a.q=0;a.cd=0;a.gr=0;a.setU(0);a.v={0,1};
    return a;
}
struct Shot{
    State a{};
    float rx=0,ry=0;
    bool end=false;
    void read(){
        float u,v,w,j;
        cin>>a.x>>a.f>>rx>>ry>>u>>v>>a.m>>a.cd>>a.q>>w>>a.bank>>a.gr>>a.hold>>j
           >>a.be>>a.bw>>a.wb>>a.flat>>a.hop>>a.standing>>end;
        assert(cin);
        double x=(a.x-LO+double(rx))*Q,y=(a.f+double(ry))*Q;
        a.xx={int(floor(x)),int(ceil(x))};a.yy={int(floor(y)),int(ceil(y))};
        a.setU(u);a.setV(v);if(a.bank)a.save={w,w};
        if(a.hold)a.jumpLo=a.jumpHi=j;
    }
    bool covered(const State& z)const{
        if(z.x!=a.x||z.f!=a.f||z.standing!=a.standing)return false;
        if(end)return z.wb>=a.wb&&z.bank==a.bank&&z.be>=a.be&&z.bw>=a.bw&&z.flat>=a.flat&&(z.hop&a.hop)==a.hop;
        return z.m==a.m&&z.cd==a.cd&&z.q==a.q&&z.gr>=a.gr&&z.hold>=a.hold&&
             z.xx.l<=a.xx.l&&z.xx.h>=a.xx.h&&z.yy.l<=a.yy.l&&z.yy.h>=a.yy.h&&
             z.u.l<=a.u.l&&z.u.h>=a.u.h&&z.v.l<=a.v.l&&z.v.h>=a.v.h&&
             z.bank==a.bank&&(!a.bank||(z.save.l<=a.save.l&&z.save.h>=a.save.h))&&
             (!a.hold||(z.jumpLo<=a.jumpLo&&z.jumpHi>=a.jumpHi))&&
             z.be>=a.be&&z.bw>=a.bw&&z.wb>=a.wb&&z.flat>=a.flat&&(z.hop&a.hop)==a.hop;
    }
    static void print(State a){
        cerr<<a.f<<" st"<<a.standing<<" refund "<<a.be<<" "<<a.bw<<" hop "<<a.hop<<" ";show(a);
    }
};
void audit(Solver& v){
    v.testing=true;v.time=0;int n,row=0,steps=0;
    while(cin>>n){
        Shot p;p.read();assert(p.covered(root()));
        for(int i=1;i<=n;i++){
            Shot q;q.read();v.time=i;v.nxt.reset();v.from(p.a);
            if(!any_of(v.nxt.a.begin(),v.nxt.a.end(),[&](auto& x){return q.covered(x);})){
                cerr<<"film "<<row<<" step "<<i<<" exit="<<q.end<<endl;
                Shot::print(p.a);Shot::print(q.a);
                int k=0;for(auto& b:v.nxt.a)if(b.x==q.a.x&&b.f==q.a.f&&++k<=8)Shot::print(b);
                exit(21);
            }
            steps++;p=q;
        }
        row++;
    }
    cout<<row<<" "<<steps<<endl;
}
int main(int argc,char**argv){
   terrain();
   assert(argc>=3);
   Solver v;v.H=atoi(argv[1]);v.level=atoi(argv[2]);v.debug=argc>3;
   assert(v.level>=1&&v.level<=4);
   if(!v.H){audit(v);return 0;}
   assert(v.H>0&&v.H<=22);
   v.solve(root());
}
~~~~~~

<a id="src-tail-py"></a>
## tail.py

[回到本节](README.md)

~~~~~~python
"""Instantiate the final room proof on label *sets*. No reachability
claim on positive abstract rows. All distances are normal player reads."""
from forge import *
import tempfile
from price_passage import seed,coverage,literal,items,inspect
def text(mode):
    s=SOURCE.read_text(encoding='utf8')
    if mode=='plain':return s
    if mode=='disc':return s.replace('level>=7','level>=3')
    need(mode in ('reset','cold'),'unknown refinement')
    old=s[s.index('    // Previous moveX'):s.index('    if(!a.bank){go(a);return;}')]
    s=s.replace(old,"""    refundCase(a);
    // A real refund resets rather than adding to a continuous speed.
    // Allow it independently, but spend both alternate directions.
    if(a.be){State c=a;c.be=c.bw=0;c.setU(130);refundCase(c);}
    if(a.bw){a.be=a.bw=0;a.setU(-130);refundCase(a);}
 }
 void refundCase(State a){
    auto go=[&](State b){
        floorCase(b);
        if(b.hop&1){State c=b;c.hop=0;c.setU(100);floorCase(c);}
        if(b.hop&2){b.hop=0;b.setU(-100);floorCase(b);}
    };
""")
    s=s.replace('level>=7','level>=4')
    if mode=='cold':
        a=s.index('        for(int x=3892;',s.index('if(p.x==-1)'))
        b=s.index('    }else if(p.x==-2)',a)
        s=s[:a]+"""        for(int x=3892;x<=3908;x++)for(int b=-4;b<=4;b++)for(int m:{NORM,MARK}){
           if((b>0&&x<3905)||(b<0&&x>3895))continue;
           for(int n=0;n<=5;n++){
              State z{};z.x=x;z.xx={(x-LO)*Q-R,(x-LO)*Q+R};
              z.yy={R-1024+n*(n+1)*(Q/8),9*Q};
              z.v={-105.f+15*n,min(-29.f,-105.f+15*(n+1))};
              z.u={-180,180};
              z.be=z.bw=z.hold=12;z.hop=3;z.jumpLo=-105;z.jumpHi=0;
              z.q=1;z.cd=5;z.m=m;z.flat=m==MARK?0:18;
              z.bank=b;z.save={b<0?-280.f:0,b>0?280.f:0};
              store(z);
           }
        }
"""+s[b:]
    return s
def compile_mode(mode,tmp):
    cpp=Path(tmp)/('arch-'+mode+'.cpp');exe=cpp.with_suffix('')
    cpp.write_bytes(text(mode).encode())
    subprocess.run(['wsl.exe','--exec','g++',*FLAGS,wslpath(cpp),'-o',wslpath(exe)],timeout=75,check=True)
    return exe,sha(cpp)
PROFILES={
 'hot':('plain',46,5,0,18,47),
 'far':('plain',50,5,0,18,50),
 'wk': ('disc',47,6,3897,18,48),
 'r94':('reset',51,6,3894,0,52),
 'r95':('reset',51,6,3895,0,52),
 'r02':('reset',51,6,3902,0,52)}
def source(tag):
    mode,h,depth,x,k,L=PROFILES[tag]
    if x:
        stream=''
        args=[h,depth+1,x,k,1]
        roots=[[x,k,0,-1,0,0,1]]
    else:
        roots=[[n,k,0,0,0,0,0]for n in range(3892 if tag=='hot'else 3898,3909)]
        stream=str(len(roots))+'\n'+''.join('0 '+' '.join(map(str,p))+'\n'for p in roots)
        args=[h,depth+1,0,0,1]
    return dict(mode=mode,lower=L,args=args,roots=roots,solver=hashlib.sha256(text(mode).encode()).hexdigest(),
                flags=FLAGS,inputSHA=hashlib.sha256(stream.encode()).hexdigest()),stream
def package(tag,log):
    base,_=source(tag);lines=log.strip().splitlines()
    need(1<=len(lines)<base['args'][1],'depth')
    for i,s in enumerate(lines,1):
        k=s.split()
        need(len(k)==17 and k[0]==str(i) and k[1::2]==
               'first cells peak keep visits accepted digest traced'.split(),'malformed receipt')
        first,cells,peak,keep,visits,added,sig,tests=map(int,k[2::2])
        need(cells>=peak>0 and cells>=keep>=0 and tests==0 and
             (first or (i==len(lines) and not keep)),'inconsistent layer')
    need((first or base['args'][0]+1)==base['lower'] and
          (first==0 or (i==base['args'][1]-1 and first==base['args'][0])),'unexpected price')
    return dict(**base,records=lines)
def oldcheck(tag):
    c=read(A/'terminal.json')[tag]
    need(package(tag,'\n'.join(c['records']))==c,'terminal profile mismatch '+tag)
    return c['lower']
def reprice(tag,folder):
    base,raw=source(tag);exe,h=compile_mode(base['mode'],folder)
    need(h==base['solver'],'bad build')
    result=package(tag,ask(exe,base['args'],raw))
    need(result==read(A/'terminal.json')[tag],'different terminal proof')
    print(tag,result['lower'],'verified',flush=True)
def sanity():
    with tempfile.TemporaryDirectory(dir=A)as path:
        out={}
        for m in ['plain','disc','reset']:
            b,h=compile_mode(m,path);out[m]=coverage(b)
        return out
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('cases',nargs='+',choices=list(PROFILES)+['test'])
    with tempfile.TemporaryDirectory(dir=A)as path:
        for tag in p.parse_args().cases:
            if tag=='test':print(sanity())
            else:reprice(tag,path)
~~~~~~
