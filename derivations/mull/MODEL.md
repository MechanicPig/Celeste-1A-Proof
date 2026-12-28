# mull · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Mull.lean](Mull.lean)

- [archmore.py](#src-archmore-py)
- [audit_mull.py](#src-audit-mull-py)
- [cone.cpp](#src-cone-cpp)
- [cost.py](#src-cost-py)
- [replay.py](#src-replay-py)
- [watch.py](#src-watch-py)

<a id="src-archmore-py"></a>
## archmore.py

[回到本节](README.md)

~~~~~~python
"""A conservative upper-slat extension; no imported game states."""
from cost import *
from forge import headers
import tempfile
def code():
    common,physical=headers()
    s=(A/'shaft.cpp').read_text(encoding='utf-8').replace('// PORT',physical)
    a=s.index('                int y=f;')
    b=s.index('k=f;',a)
    s=s[:a]+"""                int h=1000*(1-f);
                for(int t=0;t<r;t++){
                    int z=h+4001;
                    for(int i:{-32,0,8,16}){
                        int u=i*1000;
                        if(h>=u-19000)z=max(z,min(h+1000,u+2000)+4001);
                        if(h>=u-7000)z=max(z,min(h+7000,u+2000)+4001);
                    }
                    h=z;
                }
                if(h>=43000)"""+s[b:]
    s=s.replace('v.H<=22','v.H<=29').replace('v.level>=1','v.level>=0')
    return common+s
def extend(h,l,tag='extra',secs=220):
    with tempfile.TemporaryDirectory(dir=M)as folder:
        exe=solver(folder,code())
        with open(M/(tag+'.doors'),'wb')as out,open(M/(tag+'.log'),'wb')as log:
            r=subprocess.run(['wsl.exe','--exec','timeout',str(secs),wslpath(exe),str(h),str(l)],stdout=out,stderr=log,timeout=secs+5)
    print(tag,r.returncode,(M/(tag+'.log')).read_text()[-320:])
~~~~~~

<a id="src-audit-mull-py"></a>
## audit_mull.py

[回到本节](README.md)

~~~~~~python
"""Certificate assembly. The search logs themselves have a separate
independent reproducibility test (replay.py). No writes to input files."""
from replay import *
from forge import D,SOURCE
import argparse,importlib.util,audit_arch
from copy import deepcopy

T=P/'passage'; V=P/'viaduct'; I=P/'isthmus'; K=P/'keystone'
# Several old programs use the same short module names.
def unique(n,f):
    spec=importlib.util.spec_from_file_location('mull_'+n,f)
    obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj)
    return obj
front=unique('frontier',A/'frontier.py')
films=unique('films',T/'films.py')

def physical():
    w=subprocess.run([sys.executable,M/'watch.py'],encoding='utf8',capture_output=True,timeout=90)
    need(w.returncode==0 and not w.stderr,w.stderr[-1500:])
    return json.loads(w.stdout)

def lean():
    lean=P.parent/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    u=subprocess.run([lean,'-DwarningAsError=true',M/'Mull.lean'],capture_output=True,timeout=90,encoding='utf8')
    names='backward project dominance earliest releases shallow slat exact terminal global budget matched'.split()
    rows=u.stdout.strip().splitlines()
    need(u.returncode==0 and not u.stderr and all(s not in u.stdout for s in ('sorryAx','ofReduceBool'))
         and len(rows)==len(names) and all("'Mull."+n+"'" in z for n,z in zip(names,rows)),u.stderr+u.stdout)
    return rows

def ancestors():
    a=read(A/'certificate.json');p=read(T/'certificate.json')
    need(a['board']==audit_arch.board() and all(sha(A/n)==h for n,h in a['code'].items()) and
         a['passage']==sha(SOURCE) and all(sha(T/n)==h for n,h in p['code'].items()),'stale physics')
    need(all(sha(P/n)==h for n,h in p['parents'].items()) and
         all(sha(T/('price-'+n+'.json'))==h for n,h in p['evidence'].items()),'previous grids')
    f=front.prove()
    need(f==read(A/'frontier.json') and a['prices']==audit_arch.windows(a['intervals']['doors']),'previous labels')
    need(p['spawn']==sha(T/'price-spawn.json') and read(T/'price-spawn.json')['postSave']==59,'spawn')
    v=read(V/'certificate.json');i=read(I/'certificate.json');k=read(K/'certificate.json')
    need(k['base']==sha(V/'certificate.json')and v['base']['ist']==sha(I/'certificate.json')and
         all(sha(V/n)==h for n,h in v['local'].items())and
         all(sha(I/n)==h for n,h in i['impl'].items()) and
         all(sha(P/n/'certificate.json')==h for n,h in v['base']['links'].items()),'skeleton')
    return {str(z.relative_to(P)).replace('\\','/'):sha(z) for z in
           [d/'certificate.json'for d in (V,K,I,A,T)]+[A/'frontier.json',A/'traces.json.gz',A/'terminal.json',
                 A/'chapter.json',A/'frontier.py',A/'Final.lean',A/'cold.py',T/'price-spawn.json',K/'west.py']}

def authentic():
    # Passage stores an additional computed lowerRemaining; reconstruct
    # that decoration before comparing the underlying game data.
    f=films.replay()
    for a in f['rows']:
        a['lowerRemaining']=54 if a['g']==2834 and a['params'][0]>=3900 or a['head']=='3900_1_0_0' else 2887-a['g']
    need(f==read(T/'certificate.json')['films'],'end inputs')
    wins=[a for a in f['rows'] if a['tail']==47]
    need(len(f['rows'])==56 and [a['params'][0] for a in wins]==[3895,3896] and
         all(a['g']==2841 and a['final']==2888 for a in wins),'terminal witness')
    h,rec=movies.start()
    w,=movies.runs([dict(movies.req(h),track=['ZipMover'])])
    need(w['ok'] and not w['warnings'] and w['digest']==rec['digest'] and w['room']=='12a','world')
    f0=next(t for t,event,z in w['events']if event=='room'and z=='12a')
    car=w['tracked']['Celeste.ZipMover@12a#6']
    need(car==[[i,4104,-2840] for i in range(f0+1,rec['frame']+1)] and
         max(r[1] for r in w['frames']if r[0]>=f0)<3925,'prior car')
    rows=[]
    for a in tail.items():
        x,wb,_,_,speed,ttl,_=a['params']
        if wb:continue
        need(not ttl or abs((3908 if speed>0 else 3892)-x)<=3,'new far control')
        for t,s in enumerate(a['steps'][:6],1):
            X,y,_,ry,u,v=s[:6]
            need(3892<=X<=3908 and abs(u)<=(210 if t==1 else 166),'tube control')
            if t==6:
                bank=s[10]if s[11]else 0
                need(.5-1/4096<=y+3048+ry<=9 and -105<=v<=-29 and
                     (not bank or abs(bank)<=202 and (X>=3905 if bank>0 else X<=3895)),'sixth')
                rows.append([a['head'],a['kind'],u,bank])
    need(len(rows)==110,'controls')
    native=read(D/'result.json')
    need(native['side']=='A' and native['slot']==14 and native['valid'] and native['completed']and
         native['recorded_from_start'] and native['native_ticks_100ns']==490790000 and native['paid_game_ticks']==2887,
         'wrong upper')
    return dict(records=len(f['rows']),native=sha(D/'result.json'),direct=f['native'],attained=wins,
        shaftViews=len(car),sixth=len(rows),sixthSignature=digest(json.dumps(rows)),realUpper=2887)

def connect(profiles,old,prior,later):
    # Reconstruct the cover relation without calling cost.group or cost.late.
    need(len(old)==529 and len(later)==3844 and prior['openIndices']==
        [i for i,p in enumerate(prior['rows']) if p[3]<2887],'index')
    cover=[];used=Counter();active=tail.oldcheck('hot')
    def issue(seq,r):
        t,x,st,k,b,w,m,u=r
        need(17<=t<=29 and 3892<=x<=3908 and st in (0,1) and 0<=k<=18 and
            abs(b)<=4 and (b==0)==(u==0)and u>=0 and (not k or not(b or m or w)),'invalid label')
        if t<=22 and seq not in prior['openIndices']:
            a=prior['rows'][seq]
            need(a[0]==seq and a[3]==2817+t+a[2] and a[3]>=2887,'old price')
            return ('parent',seq,a[2])
        if k:
            need(t>=23 and active==47,'U')
            return ('hot',-1,active)
        need(w in (0,1,2),'unpriced resource')
        if t<=22:
            name='independent';clock=t-19
            need(clock>=0 and m==0,'unexpected early type')
        else:
            name=['plainlate','plainmark','plainflat'][m];clock=0
        d=profiles[name];h=d['args'][0]
        need(h-clock>=69-t and d['passes'][-1]['first']==0,'deadline')
        for j,row in enumerate(d['origins']):
            j0,x0,attack,hint,move,v,life,s=row
            if j0!=clock or x!=x0 or k>attack or st<s:continue
            if b!=(life if v>=0 else -life)or u>abs(v):continue
            mask=hint-10 if hint>=10 else {1:1,-1:2,0:0}[hint]
            if w & ~mask or m==1 and not mask&16 or m==2 and not mask&8:continue
            return (name,j,h-clock+1)
        raise ValueError(('missing origin',name,r))
    for i,r in enumerate(old+later):
        t=r[0]
        if i>=len(old) and t<=22:continue
        name,j,l=issue(i,r)
        need(t+l>=70,'budget')
        used[name]+=1
        # Use a negative one-based index for the second table.
        cover.append([i if i<len(old) else len(old)-1-i,name,j,l,2817+t+l])
    need(used==Counter(parent=265,independent=264,hot=1657,plainlate=1188,plainmark=336,plainflat=85),'not total')
    return dict(covered=dict(used),linked=cover,minBill=min(r[-1] for r in cover),lateBill=2817+30+40)

def tube(profiles):
    # Check both signs, all lifetimes and both types of tag at fixed x.
    expected={};ages=Counter()
    for i in ('gap6','pure15','pure23'):
        p=profiles[i]
        need(p['args'][0]==46 and not p['passes'][-1]['first'],'not a refusal')
        for r in p['origins']:
            t,x,k,mask,m,v,n,st=r
            key=(x,0 if n==0 else (n if v>0 else -n),mask-10)
            need(key not in expected and t==k==m==st==0 and (abs(v)==650 if n else not v),'profile')
            expected[key]=i
    for x in range(3892,3909):
        for b in range(-4,5):
            gap=0 if not b else x-3892 if b<0 else 3908-x
            if gap>6:continue
            for mask in ((15,23) if gap<=3 else (0,)):
                k=(x,b,mask)
                name='gap6' if mask==0 else 'pure'+str(mask)
                need(expected.pop(k,None)==name,'missed direction')
                ages[name]+=1
    need(not expected and ages==Counter(gap6=24,pure15=49,pure23=49),'domain')
    p=profiles['positive']
    need(all(a['traced']==4 for a in p['passes']) and p['args'][0]==53,'positive horizon')
    cool=min(profiles[i]['args'][0]+1 for i in ages)
    return dict(roots=dict(ages),cold=cool,hot=tail.oldcheck('hot'),
            ordinary=min(cool,tail.oldcheck('hot'),59,65,74))

def fees(assets,env,slat,cold):
    v=read(V/'certificate.json')['ledger']
    i=read(I/'certificate.json')['bill'];k=read(K/'certificate.json')
    need((v['fork'],i['E'],i['post11'],k['prices']['WtoE'])==(1252,412,233,121),'baselines')
    need(hypotheses(env)==[987,989],'no signed guard')
    l=cold['ordinary']
    E=min(139+i['post11']+l,435,484)
    W=min(k['prices']['WtoE']+E,567)
    lower=v['fork']+min(E,W)
    need([E,W,lower,v['fork']+W]==[419,540,1671,1792],'overall charge')
    table=k['coverage']['table'];best=max(x[-2] for x in table)
    n=best+1-k['prices']['WtoE']
    need(n==1979 and len(table)==1036 and
         all(q[-2]<n+121 for q in table)and sum(q[-2]==n+120 for q in table)==4,'strict price')
    counts=assets['formalPairs']
    local=min(slat['minBill'],slat['lateBill'],2777+3*37,2777+28+37+40+40,2777+17+40+59)
    need(local==min(s['end'] for s in counts)==2887,'unclosed')
    return dict(upper=2887,globalLower=lower,ms=17*lower,westLower=v['fork']+W,
        priceAfterE=E,priceAfterW=W,matchedLastE=n,rows=len(table),ifFiniteNoMatch=[2887-W,2887-E],
        slatStart=2777,optimalRemaining=local-2777,optimalWithPrefix=local,
        fixedPrefixCanBeat2887=local<2887,globalOptimality='open')
def hypotheses(env):
    return [n for b,t,n,u in env['guards']['budget'] if b+20==n+t and n<=1000]

def challenges(profiles,old,prior,later):
    tests=[]
    def bad(label,fn,part):
        try:fn()
        except ValueError as v:need(part in str(v),('wrong failure',label,v))
        else:raise ValueError(('undetected',label))
        tests.append(label)
    def changed(p):
        return connect(p,old,prior,later)
    p=deepcopy(profiles);p['independent']['origins'].pop(0)
    bad('omit early bank',lambda:changed(p),'missing origin')
    p=deepcopy(profiles);p['plainmark']['origins']=[r[:3]+[13]+r[4:] for r in p['plainmark']['origins']]
    bad('erase delayed multiplier',lambda:changed(p),'missing origin')
    p=deepcopy(profiles);p['plainflat']['args'][0]-=1
    bad('undercharge horizontal',lambda:changed(p),'deadline')
    p=deepcopy(profiles);p['gap6']['origins'].pop()
    bad('no distant reversal',lambda:tube(p),'missed direction')
    p=deepcopy(profiles);p['pure23']['passes'][-1]['first']=46
    bad('not empty at equality',lambda:tube(p),'not a refusal')
    p=deepcopy(profiles);p['positive']['passes'][0]['traced']=3
    bad('lost viable tie',lambda:tube(p),'positive horizon')
    bad('truncated rejection',lambda:parse('\n'.join((M/'independent.pass').read_text().splitlines()[:-1]),50,6),'no final verdict')
    return tests
def run():
    names=['cost.py','archmore.py','watch.py','Mull.lean','replay.py','audit_mull.py']
    a=ancestors();env=physical();l=lean()
    z=arch()
    p={j[0]:profile(j[0]) for j in jobspec()}
    old=read(A/'certificate.json')['intervals']['doors']
    prior=read(A/'frontier.json');later=shaft()
    bridge=connect(p,old,prior,later);f=tube(p)
    fault=challenges(p,old,prior,later)
    c=controls();u=authentic()
    return dict(code={n:sha(M/n)for n in names},parents=a,geometry=env,kernel=l,shaft=z,
       profiles=p,tube=f,bridge=bridge,controls=c,replay=u,negative=fault,
       bill=fees(c,env,bridge,f),liveAdvanced=False)
if __name__=='__main__':
    q=argparse.ArgumentParser()
    q.add_argument('--write',action='store_true')
    args=q.parse_args()
    result=run();f=M/'certificate.json'
    body=(json.dumps(result,indent=1,ensure_ascii=False)+'\n').encode()
    if args.write:f.write_bytes(body)
    need(read(f)==json.loads(body),'certificate drift')
    print(result['bridge']['covered'],result['tube'],result['bill'],len(result['negative']))
~~~~~~

<a id="src-cone-cpp"></a>
## cone.cpp

[回到本节](README.md)

~~~~~~cpp
// An optimistic suffix problem. Position units are eighth pixels,
// rounded in favor of the player, including +1/2 at the right boundary.
// Need(t,i,c,l) is the LEAST velocity allowance that might suffice.
// The x-axis is a prefix minimum: free backwards teleport every step.
constexpr int P=8, D=(GO-LO)*P, MAXU=4095;
using Price=uint16_t;
constexpr int keys=12*8+11;
static int idle(int c,int l){return c*8+l;}
static int air(int c){return 95+c;}
struct Cone {
    Price table[MAXT][keys][D+1];
    int spill[D+1];
    bool impulse[D+1];
    int outward(int s,int v) const{
        int after=min(D,s+(P*v+59)/60+1);
        return spill[after];
    }
    void fill(int h){
        for(int i=0;i<=D;i++){
            int b=i;
            impulse[i]=false;
            for(int x=max(LO,LO+(i-1)/P);x<=LO+i/P&&x<GO;++x){
                if(wall(x,1,5)!=DEEP)impulse[i]=true;
            }
            // At a rising platform face a horizontal correction can
            // retain at most the center of the first blocked column.
            for(int x=LO+1;x<GO&&P*(x-LO)<=i;x++)if(hard[x]<hard[x-1])
                b=max(b,P*(x-LO)+P/2);
            // If the foot is no longer blocked when displaced by 1..4,
            // allow the largest positive slip even on nondives.
            for(int x=LO;x<GO&&P*(x-LO)<=i;x++)for(int j=1;j<=4;j++)
                if(roof(x+j)>roof(x))b=max(b,P*(x+5-LO));
            spill[i]=min(D,b);
        }
        for(int k=0;k<keys;k++)for(int i=0;i<=D;i++)table[0][k][i]=i<D?MAXU:0;
        for(int t=1;t<=h;t++)for(int k=0;k<keys;k++){
            auto& before=table[t-1];
            auto& row=table[t][k];
            bool active=k>=96;
            int c=active?k-95:k/8,lock=active?0:k%8,cd=dec(c);
            int stay=active&&cd?air(cd):idle(cd,dec(lock));
            int jumped=idle(cd,7),hyp=idle(cd,4);
            for(int i=0;i<D;i++){
                int l=-1,r=i?row[i-1]:MAXU;
                if(!c)r=min<int>(r,before[air(11)][i]);
                while(l+1<r){
                    int u=(l+r)/2;
                    int w=max(u,205);
                    if(active&&c==11)w=max((1201*u+999)/1000,240);
                    int v=max(u+49,205);
                    // Permit both a stored record and a hyper, but not
                    // a second voluntary dash without another request.
                    int y=max(u,325);
                    if(before[stay][outward(i,w)]<=w||
                       ((!lock||impulse[i])&&before[jumped][outward(i,v)]<=v)||
                       (active&&before[hyp][outward(i,y)]<=y))r=u;
                    else l=u;
                }
                row[i]=r;
            }
            row[D]=0;
        }
    }
    bool allows(const State& a,int t)const{
        int i=min(D,(a.xx.h+R+Q/P-1)/(Q/P));
        int k=a.m>=F0?air(a.cd):idle(a.cd,a.lock);
        int m=(a.m==MARK||a.m==CLM||a.m==DIVE)?1201:1000;
        int u=int(ceil(max({0.,double(a.u.h),double(a.save.h)})*m/1000));
        return u>=table[t][k][i];
    }
};
static Cone cone;
~~~~~~

<a id="src-cost-py"></a>
## cost.py

[回到本节](README.md)

~~~~~~python
"""Last-room profiles for the g2777 local question. All data from our
own traces and the proven overapproximation, no live state, no game I/O."""
import sys, json, hashlib,subprocess
from pathlib import Path
M=Path(__file__).resolve().parent
sys.path.insert(0,str(M.parent/'arch'))
import tail
from tail import A,P,text,need,sha,wslpath,FLAGS,read,ask,coverage
def group(i=0):
    slots=read(A/'certificate.json')['intervals']['doors']
    ids=read(A/'frontier.json')['openIndices']
    tab={}
    for idx in ids:
        t,x,st,atk,b,w,cost,v=slots[idx]
        need(not cost and not atk and w<3,'uncovered tag')
        if i and t!=i:continue
        a=0 if not w else 1 if w==1 else -1
        r=(t-19,x,0,a,-1,b,st)
        tab[r]=max(tab.get(r,0),v)
    return [[u,x,h,g,k,v if b>=0 else -v,abs(b),st] for (u,x,h,g,k,b,st),v in tab.items()]
def input_for(z):
    return str(len(z))+'\n'+''.join(' '.join(map(str,x))+'\n'for x in z)
def compose(mode='reset'):
    s=text(mode)
    x=(M/'cone.cpp').read_text(encoding='utf-8')
    s=s.replace('struct Root{',x+'\nstruct Root{')
    s=s.replace('    openSide=0;','    if(!testing&&!cone.allows(a,lim+1-time))return;\n    openSide=0;')
    s=s.replace('    assert(h>0&&h<MAXT);','    assert(h>0&&h<MAXT);cone.fill(h);')
    return s
def broaden(mode='reset',quick=True):
    s=compose(mode) if quick else text(mode)
    extra="""
    if(p.boost>=10){
        int code=p.boost-10;
        a.be=(code&1)?12:0;
        a.bw=(code&2)?12:0;
        a.hop=(code&4)?3:0;
        a.flat=(code&8)?18:0;
        if(code&16)a.m=MARK;
    }
"""
    s=s.replace('    if(p.life&&p.wsr){',extra+'    if(p.life&&p.wsr){')
    return s
def plain():return broaden(quick=False)
def allX(code,cap,gap=6,lo=3892,hi=3908):
    return [[0,x,0,10+code,0,d*cap,k,0] for x in range(lo,hi+1)
            for d in [-1,0,1] if d==0 or (x-3892 if d<0 else 3908-x)<=gap
            for k in (range(1,5)if d else [0])]
def shaft(t=29):
    return [list(map(int,s.split()))for s in (M/('t%d.doors'%t)).read_text().splitlines()[1:]]
def late(k):
    rows={}
    for t,x,st,atk,b,w,mark,v in shaft():
        if atk or t<23 or mark!=k:continue
        need(w<3 and k in (0,1,2) and ((k==1 and t>=27)or(k==2 and t>=25)or not k),'tag')
        a=(x,b)
        rows[a]=max(v,rows.get(a,0))
    code=[3,19,8][k]
    return [[0,x,0,10+code,0,(1 if b>=0 else -1)*v,abs(b),0]for (x,b),v in sorted(rows.items())]
def screen(quick=True):
    s=broaden(quick=quick)
    a=s.index('    if(a.x>=GO)',s.index(' inline void store(State a)'))
    clip="""    if(!testing&&time>0&&time<=6){
        if(a.x<3892||a.x>3908)return;
        int cap=time==1?390:time==2?240:180;
        if(!a.u.clip(-cap,cap))return;
        if(time==6){
            if(!a.v.clip(-105,-29))return;
            if(!a.yy.clip(R-1024,9*Q))return;
            if(a.bank&&!a.save.clip(-280,280))return;
            if((a.bank>0&&a.x<3905)||(a.bank<0&&a.x>3895))return;
        }
    }
"""
    return s[:a]+clip+s[a:]
def tight(six=220,quick=True):
    s=screen(quick).replace('time==1?390:time==2?240:180','time==1?210:180')
    s=s.replace('a.save.clip(-280,280)',f'a.save.clip(-{six},{six})')
    s=s.replace('if(b.hop&1){','if((b.hop&1)&&(wall(b.x,1,1)==DEEP||b.yy.l<=wall(b.x,1,1)*Q+R)){')
    s=s.replace('if(b.hop&2){','if((b.hop&2)&&(wall(b.x,-1,1)==DEEP||b.yy.l<=wall(b.x,-1,1)*Q+R)){')
    return s
def sealed():
    return tight(202,False).replace('time==1?210:180','time==1?210:166')
def jobs(z,plug=broaden):
    import tempfile,concurrent.futures
    with tempfile.TemporaryDirectory(dir=M)as d:
        exe=solver(d,plug())
        with concurrent.futures.ThreadPoolExecutor(len(z))as pool:
            list(pool.map(lambda item:trial(exe,**item),z))
def solver(tmp,s):
    path=Path(tmp)/'query.cpp'
    path.write_bytes(s.encode())
    out=path.with_suffix('')
    subprocess.run(['wsl.exe','--exec','g++',*FLAGS,wslpath(path),'-o',wslpath(out)],timeout=60,check=True)
    return out
def trial(exe,z,h=50,levels=6,first=1,tag='test',limit=240):
    path=M/(tag+'.pass')
    with open(path,'wb')as out, open(M/(tag+'.log'),'wb')as log:
        p=subprocess.run(['wsl.exe','--exec','timeout',str(limit),wslpath(exe),str(h),str(levels),'0','0',str(first)],
            input=input_for(z).encode(),stdout=out,stderr=log,timeout=limit+6)
    print('code',p.returncode,path.read_text()[-480:],flush=True)
~~~~~~

<a id="src-replay-py"></a>
## replay.py

[回到本节](README.md)

~~~~~~python
"""Exact regeneration of individual offline deadline reports, no game commands.
Nothing here consumes a guessed hidden state. See README for physical coverage.
"""
from cost import *
from price_passage import seed
import archmore,gzip,tempfile,movies
from collections import Counter

def wide():
    return tight(280,False).replace('time==1?210:180','time==1?390:time==2?240:180')

def far():
    return [v for v in allX(0,650,6)
            if v[5] and abs((3892 if v[5]<0 else 3908)-v[1])>3]

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

def jobspec():
    positive,raw=seed('tie')
    yield 'positive',plain,53,3,positive['roots'],raw
    yield 'independent',plain,50,6,group(),None
    for i,(name,t) in enumerate([('plainlate',23),('plainmark',27),('plainflat',25)]):
        yield name,plain,69-t,5,late(i),None
    for i in (15,23):
        yield 'pure'+str(i),sealed,46,6,allX(i,650,3),None
    yield 'gap6',wide,46,7,far(),None

def matrix(name):
    _,make,h,l,z,raw=next(t for t in jobspec() if t[0]==name)
    if raw is None:raw=input_for(z)
    need(raw.startswith(input_for(z)) and len(z)==len(set(map(tuple,z))),'duplicates or missing roots')
    src=make()
    need('cone.' not in src and 'cone.allows' not in src,'unexpected filter')
    return make,h,l,z,raw,src
def parse(log,h,l,pos=False):
    r=[]
    for line in log.strip().splitlines():
        v=('level '+line).split()
        need(len(v)==18 and v[::2]=='level first cells peak keep visits accepted digest traced'.split(),'schema')
        a=dict(zip(v[::2],map(int,v[1::2]),strict=True))
        need(a['level']==len(r)+1<l and a['cells']>=a['peak']>0 and
             0<=a['keep']<=a['cells'] and a['visits']>0 and a['accepted']>0 and
             0<=a['first']<=h and not (r and r[-1]['first']==0),'pass status')
        need(a['traced']==(4 if pos else 0),'witness count')
        r.append(a)
    need(r and ((len(r)==l-1 and r[-1]['first']>0 and r[-1]['keep']>0) if pos else
                (r[-1]['first']==r[-1]['keep']==r[-1]['digest']==0)),'no final verdict')
    return r

def profile(name,execute=False):
    make,h,l,z,raw,src=matrix(name)
    args=[h,l,0,0,1]
    log=(M/(name+'.pass')).read_text(encoding='ascii').strip()
    if execute:
        with tempfile.TemporaryDirectory(dir=M) as tmp:
            b=solver(tmp,src)
            now=ask(b,args,raw,550)
        need(log==now,('different computation',name,now[-240:]))
    table=parse(log,h,l,name=='positive')
    return dict(controller=make.__name__,flags=FLAGS,solver=digest(src),args=args,inputs=digest(raw),
                origins=z,passes=table,report=digest(log))

def arch(execute=False):
    src=archmore.code();args=[29,1];p=M/'t29.doors'
    body=p.read_text(encoding='ascii').strip()
    header=[int(x)for x in body.splitlines()[0].split()]
    v=shaft()
    need(header==[29,1,8937424,615907235,len(v)] and len(v)==3844 and
         len(set(tuple(z[:7])for z in v))==len(v) and all(len(z)==8 for z in v),'door report')
    need(shaft(25)==[x for x in v if x[0]<=25],'short prefix')
    if execute:
        with tempfile.TemporaryDirectory(dir=M)as tmp:
            b=solver(tmp,src)
            now=ask(b,args,'',380)
            need(now==body,'inconsistent exit labels')
    return dict(args=args,solver=digest(src),flags=FLAGS,report=sha(p),short=sha(M/'t25.doors'),
                header=header,perDate=sorted(map(list,Counter(z[0]for z in v).items())))
def controls():
    a=read(A/'certificate.json')
    raw=gzip.decompress((A/'traces.json.gz').read_bytes())
    need(hashlib.sha256(raw).hexdigest()==a['controls'],'authentic traces')
    z=json.loads(raw)
    head,meta=movies.start()
    need(meta==z['start'] and meta['raw']==2984,'slat receipt')
    h=movies.pairs(head,{p['X']:p['path']for p in a['formalPairs']})
    need(h==a['formalPairs']==z['pairs'] and [i['end']for i in h]==[2887]*4+[2888]*2,'positive films')
    with tempfile.TemporaryDirectory(dir=M)as tmp:
        b=solver(tmp,archmore.code())
        s=movies.stream(z);need(digest(s)==a['intervals']['stream'],'shaft controls')
        for level in range(1,5):
            need(ask(b,[0,level],s,30)=='98 2075','slat control')
        v={}
        for fn in (plain,wide,sealed):
            v[fn.__name__]=coverage(solver(tmp,fn()))
    need(len(set(q['stream']for q in v.values()))==1,'control mix')
    return dict(slat=meta,formalPairs=h,shaftControls=digest(s),terminalControls=v)

if __name__=='__main__':
    import argparse
    q=argparse.ArgumentParser()
    q.add_argument('cases',nargs='+',choices=['arch','controls']+[j[0]for j in jobspec()])
    for case in q.parse_args().cases:
        if case=='arch':print(case,arch(True)['header'],flush=True)
        elif case=='controls':print(controls()['terminalControls'],flush=True)
        else:
            t=profile(case,True)
            print(case,len(t['origins']),[r['first']for r in t['passes']],flush=True)
~~~~~~

<a id="src-watch-py"></a>
## watch.py

[回到本节](README.md)

~~~~~~python
"""Independent geometry and rate checks; import the Isthmus tree separately.
All distances are in native pixels, ticks or thousandths as in gates.py."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
M=Path(__file__).resolve().parent
sys.path.insert(0,str(M.parent/'viaduct'))
from terrain import P,KB,ROOT,read,need,atlas,box,sh,dt
import meter,gates

def vertical(r,F):
    z=r['12a']
    bars=sorted((q['x'],q['y'],q['width'])for q in z['entities']if q['type']=='jumpThru'and q['y']<=-2840)
    need(set(q['type']for q in z['entities'])==set('zipMover jumpThru wire spikesUp spring'.split()),'changed car room')
    need(z['spawns']==[[3832,-2720]]and [q['y']for q in z['entities']if q['type']=='spring']==[-2736],'spring')
    cars=sorted((q['x'],q['y'],q['nodes'])for q in z['entities']if q['type']=='zipMover')
    need(cars==[(3840,-2816,[[3896,-2816]]),(4104,-2840,[[4104,-2904]])],'cars')
    need(list(map(list,bars))==read(P/'arch/certificate.json')['board']['boards'],'slats')
    slats=tuple(sorted({-y for x,y,w in bars}))
    need(slats==(2944,2976,2984,2992),'slat levels')
    nr=0
    for h in (6,11):
        shelves=set()
        for f in range(-3014,-2840):
            for x in range(3844,4140):
                nr+=1
                if box(x-4,f-h,8,h)&F:continue
                if box(x-4,f,8,1)&F:shelves.add(f)
        need(shelves=={-2992,-2984},'new floor')
    levels=tuple(sorted(shelves|{-y for y in slats}))
    a=gates.down(-2975,-2886,levels)
    b=gates.down(-2975,-2841,levels)
    c=gates.up(2887,3019,slats,5000)
    need((a,b,c)==(22,33,23) and 2887+12*(29-a)<3019,'unpaid comeback')
    need(all(box(x,y,1,1)&F for x in (3843,4137)for y in range(-3025,-2881)),'side escape')
    for y in range(-3026,-3013):
        for h in (6,11):
            need([x for x in range(3828,4141)if not (box(x-4,y-h,8,h)&F)]==list(range(3892,3909)),'top mouth')
    # Independent table for the H test in archmore.code, in absolute coordinates.
    lim=[]
    H=[1000*(2977-f)for f in range(-43,129)]
    for rem in range(32):
        ok=[h>=3019000 for h in H]
        need(ok==sorted(ok,reverse=True)and any(ok),'monotonicity')
        lim.append(sum(ok)-44)
        H=[gates.above(h,4001,slats) for h in H]
    # lim[r] uses REMAINING time r. The start cannot already be 90
    # below the slat. Intersect with the forward bound at the SAME t.
    down=[-2975000]
    for t in range(29):down.append(gates.below(down[-1],levels))
    feet=[min(2976+(d//1000),lim[29-t]) for t,d in enumerate(down)]
    need(lim[0]==-42 and lim[29]==98 and lim[29-a]==-8 and max(feet)<90,'vertical clamp')
    return dict(checked=nr,freeWalls=13*2*313,solid=sorted(shelves),boards=bars,cars=cars,
                down=[a,b],back=c,limits=lim,intersection=feet)

def speed():
    need(dt==Q(4473933,268435456),'engine timestep')
    eps=Q(1,2**18)
    # Enter the shaft with reset X remainder. No free velocity can
    # exceed 210 (390 in the reverse-super case) on the first sweep.
    need(210*dt-eps>Q(7,2) and 390*dt-eps>Q(13,2),'initial snap')
    need(130*dt-eps>2 and 166*dt-eps>Q(5,2) and 170*dt+eps<3 and 180*dt-eps>3 and
         240*dt-eps>4 and 325*dt+eps<6,'displacement')
    drag=Q(260)*dt-Q(1,1000)
    need(drag>4 and 130-drag+40<166 and 166-drag+40<202,'in-air drag')
    need((650-11-40)*dt-eps>8 and 6*145*dt+12*eps<=15-Q(1,2)+Q(1,4096) and
         5*145*dt+40*dt+11*eps<Q(29,2),'tube')
    need(Q(15)-(6*105-15*Q(15001,1000))*dt+6*eps<9 and -105+5*Q(15001,1000)<-29,'time to floor')
    # Player.Update's sign checks, the only large reversal, and reset order.
    src=KB/'Player.cs';s=src.read_text(encoding='utf-8-sig')
    def order(*xs):
        pos=-1
        for x in xs:pos=s.index(x,pos+1)
    order('if (moveX == wallBoostDir)','if (wallSpeedRetentionTimer > 0f)',
          'Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)','Speed.X = wallSpeedRetained;',
          'if (hopWaitX != 0)','Math.Sign(Speed.X) == -hopWaitX','Speed.X = hopWaitXSpeed;')
    order('private void NormalEnd()','wallBoostTimer = 0f;','wallSpeedRetentionTimer = 0f;','hopWaitX = 0;')
    order('private void SuperJump()','dashAttackTimer = 0f;','wallBoostTimer = 0f;',
          'Speed.X = 260f * (float)Facing;','Speed.X *= 1.25f;')
    order('private int DashUpdate()','if (Math.Abs(DashDir.Y) < 0.1f)','SuperJump();')
    order('public void BeforeUpTransition()','Speed.X = 0f;','varJumpSpeed = (Speed.Y = -105f);','dashCooldownTimer = 0.2f;')
    return dict(dt=str(dt),error=str(eps),player=sh(src),actor=sh(KB/'Actor.cs'),
                limits=[[210,166,202],[390,240,280]])

def velocity(n):
    env={11:900}
    for i in range(1,n+1):
        v={}
        for e,p in env.items():
            z=(p*100001+99999)//100000+400
            j=min(11,e+1);v[j]=max(v.get(j,0),z)
            if e==11:v[0]=(1201*z+999)//1000
        env=v
    return max(env.values())

def guards(r):
    k=read(P/'landmarks/certificate.json')
    v=read(P/'viaduct/certificate.json')
    need(v['base']['links']['landmarks']==sh(P/'landmarks/certificate.json'),'wider graph')
    clk=meter.framework()
    need(clk==read(P/'isthmus/certificate.json')['clock'] and clk['charges']==40,'overlap')
    g=k['projection']
    # Only count separate post-trigger camera activity, never the triggering body read.
    known='2:3 3:4 4:3b 3b:5 5:6 6:6a 6a:6b 6b:6c 6c:7 7:8 8:8b 8b:9 9:9b 9b:10 10:9b 9b:10a 11:12 12:12a 12a:end'.split()
    for x,y in (s.split(':')for s in known):
        need(y in g[x] and not any(t['type'] in ('heartGem','birdForsakenCityGem','cassette')for t in r[x]['entities']),'new case')
    def fee(x,y):return 40 if x+':'+y in known else 37
    def shortest(x,y):
        d={x:0}
        for _ in g:
            for i in list(d):
                for j in g[i]:d[j]=min(d.get(j,100000),d[i]+fee(i,j))
        need(d[x]==0 and all(d[j]<=d[i]+fee(i,j) for i in d for j in g[i]),'missing path')
        return d[y]
    # W branch has to return to 9b to trigger E; include broad graph alternatives.
    w=[shortest('1','9b'),fee('9b','10'),shortest('10','9b'),fee('9b','10a'),shortest('10a','end')]
    need(w==[545,40,40,40,157]and v['clock']['minDoors']==19 and velocity(980)==v['clock']['peak'],'wrong partition')
    horizons=[]
    for limit,toll in ((1670,19*37),(1791,sum(w))):
        n=limit-toll+20
        p=velocity(n)
        need(n<=1000 and p*dt+256<2**31-1,'unchecked conversion risk')
        horizons.append([limit,toll,n,p])
    # This sufficient velocity check must not be extrapolated to the record budget.
    need(velocity(1001)*dt+256>=2**31-1,'review changed boundary')
    return dict(clock=clk,doorList=known,westRoute=w,budget=horizons)

if __name__=='__main__':
    _,r,_,F=atlas()
    print(json.dumps(dict(vertical=vertical(r,F),speed=speed(),guards=guards(r)),separators=(',',':')))
~~~~~~
