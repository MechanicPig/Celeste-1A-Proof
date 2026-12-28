# gantry · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Gantry.lean](Gantry.lean)

- [certify.py](#src-certify-py)
- [check_gantry.py](#src-check-gantry-py)
- [crown.py](#src-crown-py)
- [gantry.cpp](#src-gantry-cpp)
- [haul.cpp](#src-haul-cpp)
- [haul.py](#src-haul-py)
- [Kernel.lean](#src-kernel-lean)
- [ledger.py](#src-ledger-py)
- [lens.py](#src-lens-py)
- [loft.py](#src-loft-py)
- [physical.py](#src-physical-py)
- [quay.py](#src-quay-py)
- [relay.inc](#src-relay-inc)
- [rigfilm.py](#src-rigfilm-py)
- [sensor.py](#src-sensor-py)
- [stepbill.py](#src-stepbill-py)
- [tally.py](#src-tally-py)

<a id="src-certify-py"></a>
## certify.py

[回到本节](README.md)

~~~~~~python
"""Run Lean on two 22-column temporal certificates, not a computed price oracle."""
from stepbill import *
def module(b,entry):
    src=(T/'Kernel.lean').read_text(encoding='utf8')
    s=[src,'set_option maxRecDepth 8192']
    ns='rise bonuses shelfMono portMono fly demand exclude'.split()
    def proof(n,v):
        ns.append(n)
        s.append('theorem '+n+' '+v)
    for n,q in enumerate(b):
        w='true'if n else'false'
        r='west'if n else'east'
        table=',\n  '.join(json.dumps(a,separators=(',',':'))for a in q['need'])
        s.append(f'def {r} : Rows := [\n  {table}]')
        proof(r+'Edges',f': check {w} {r} 33 = true := by decide')
    for i,u in enumerate([entry[-2][15:37],entry[-1][15:37],[2063]*22]):
        h=f'day{47+i}'
        s.append('def '+h+' : List Nat := '+str([1000*x for x in u]))
        for n,r in enumerate(('east','west')):
            d=(29 if not n else 31)-i
            proof(r+h+ 'Rows',f': paid {r} {d} {h} = true := by decide')
    for n,r in enumerate(('east','west')):
        w='true'if n else'false'
        f=77+2*n
        proof(r+'Leg',f'''{{k h t d : Nat}} (p : Can {w} t k h) (j : k < 22) (start : 47 ≤ d)
    (a : d = 47 → h ≤ day47.getD k 0) (b : d = 48 → h ≤ day48.getD k 0)
    (c : 49 ≤ d → h ≤ day49.getD k 0) : {f} ≤ d+t := by
  by_cases x : d = 47
  · have z := exclude {r}Edges p j (a x) (by decide) {r}day47Rows
    omega
  by_cases y : d = 48
  · have z := exclude {r}Edges p j (b y) (by decide) {r}day48Rows
    omega
  have z := exclude {r}Edges p j (c (by omega)) (by decide) {r}day49Rows
  omega'''.replace('(a x) (by decide)',f'(a x) (n:={29+2*n}) (by decide)').replace('(b y) (by decide)',f'(b y) (n:={28+2*n}) (by decide)').replace('(c (by omega)) (by decide)',f'(c (by omega)) (n:={27+2*n}) (by decide)'))
    proof('reset','(n : Nat) (h : 2187000 ≤ 2162000+4001*n) : 33 ≤ 28-2+n := by omega')
    proof('joinResets','(n : Nat) (h : 47+33 ≤ n ∨ 28-2+35+21-2 ≤ n ∨ 2*(28-2)+35+7 ≤ n) : 159 ≤ 80+n := by omega')
    proof('circles','(n : Nat) (h : 37*4+13 ≤ n ∨ 37*4+28 ≤ n ∨ 37*5 ≤ n) : 159 ≤ n := by omega')
    proof('cohort','(n : Nat) (h : 1213+157+487 ≤ n ∨ 1213+159+608 ≤ n) : 1857 ≤ n := by omega')
    proof('replace','(t v k : Nat) (a : 1820 ≤ t) (b : t+159+121 ≤ v) (c : k ≤ 2099) : k < v := by omega')
    proof('dates','(t n : Nat) (a : t ≥ 2243 ∧ t+644 ≤ n ∨ t ≥ 2120 ∧ t+767 ≤ n) : n ≥ 2887 := by omega')
    proof('clocks','(n : Nat) (h : 1857 ≤ n) (u : n ≤ 2887) : 31569 ≤ 17*n ∧ 17*n ≤ 49079 ∧ 2887-1857 = 1030 := by omega')
    s+=['#print axioms '+k for k in ns]+['end Gantry','']
    return '\n'.join(s),ns
def run(b,entry,write=False):
    src,ns=module(b,entry)
    runner=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        f=Path(tmp)/'Gantry.lean';f.write_bytes(src.encode())
        a=subprocess.run([runner,'-DwarningAsError=true',f],text=True,capture_output=True,encoding='utf8',timeout=150)
    u=a.stdout.splitlines()
    if a.returncode or a.stderr:print(a.stdout[:1200],a.stderr[:500],flush=True)
    need(a.returncode==0 and not a.stderr and len(u)==len(ns) and
        all(line.startswith("'Gantry."+k+"'")for k,line in zip(ns,u)) and
        not any(t in a.stdout for t in ('sorryAx','ofReduceBool')),'Lean rejection')
    d=T/'Gantry.lean'
    if write:d.write_bytes(src.encode())
    need(d.read_bytes()==src.encode(),'statement differs')
    return u
if __name__=='__main__':
    a=run([labels(w)for w in (False,True)],read(T/'run-live.json')['rows'],'--write'in sys.argv)
    print(len(a),a[-1])
~~~~~~

<a id="src-check-gantry-py"></a>
## check_gantry.py

[回到本节](README.md)

~~~~~~python
"""Validate stored ledgers. Use ledger.py for complete independent regeneration."""
from tally import *
import argparse,copy,certify,rigfilm,haul
for mod in ledger,physical,crown,inverse,certify,rigfilm,haul:
    need(Path(mod.__file__).resolve().parent==T,('wrong script',mod.__file__))
def inputs():
    parent=cert('thimble');links=parent['parents']
    for k,v in links.items():need(sh(P/k/'certificate.json')==v,('different ancestor',k))
    for name,k in [('thimble','files'),('runnel','files'),('portico','sources'),('reed','files'),
                   ('sieve','files'),('flume','files'),('baton','code')]:
        for f,v in cert(name)[k].items():need(sh(P/name/f)==v,('different source',name,f))
    for a in ('spindle','isthmus','viaduct','keystone'):
        need(cert('portico')['parents'][a]==links[a],('ancestor mismatch',a))
    return dict(**links,thimble=sh(P/'thimble/certificate.json'))
def mutations(a,v,q,back,b,g):
    invalid={}
    def trap(key,code,cb):
        try:cb()
        except (ValueError,RuntimeError,AssertionError)as e:
            need(code in str(e),('wrong failure',key,str(e)[:110]));invalid[key]=str(e)[:135];return
        raise ValueError('accepted '+key)
    for name,tag,t,j,code in [('last paid before arm','pre',24,1,'premotion replay'),
         ('height credit','live',46,17,'upper socket'),('beyond cut','live',46,37,'premature handoff'),
         ('earlier gate','live',45,7,'first release'),('follow date','live',47,14,'follow setup'),
         ('static substituted','static',46,7,'first release'),('different car','ungated',44,7,'first release')]:
        y=copy.deepcopy(v);y[tag]['rows'][t][j]+=1
        trap(name,code,lambda:inventory(a,y))
    z=copy.deepcopy(v);z['live']['source'][0]='changed'
    trap('different binary','wrong binary',lambda:inventory(a,z))
    z=copy.deepcopy(v);del z['spawn']
    trap('missing reload','missing run',lambda:inventory(a,z))
    y=copy.deepcopy(q);y['spawn'][7]=34
    trap('fast reload','rebuild',lambda:prices(y,back,v['live']['rows'],g))
    z=copy.deepcopy(back);z[1]['peak'][0]=28
    trap('copy east to west','join',lambda:prices(q,z,v['live']['rows'],g))
    z=copy.deepcopy(back);m=next(v for x,y,v in z[0]['intervals']if x<=2055<=y);m[2]=29
    trap('give fast shelf','join',lambda:prices(q,z,v['live']['rows'],g))
    graph=copy.deepcopy(g);graph['9'].append('10a')
    trap('new door','free reset',lambda:paths(graph))
    graph=copy.deepcopy(g);graph['9b'].append('9b')
    trap('new loop','new bypass',lambda:paths(graph))
    z=copy.deepcopy(b);z['west']=2193
    trap('extend without proof','ordinary',lambda:windows(z))
    z=copy.deepcopy(b);z['after9'][0]+=500
    trap('additional impulse horizon','local sign',lambda:prior(z,back,g))
    return invalid
def verify(write=False):
    parents=inputs();s=physical.shape()
    g=cert('bubblegate')['cut']['adj']
    v={k:read(ledger.dest(k))for k in tags}
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        p=Path(tmp);a=ledger.build(p)
        q=inventory(a,v)
        z=[inverse.labels(b)for b in (False,True)]
        b=prices(q,z,v['live']['rows'],g)
        bounds=windows(b);offers=prior(b,z,g)
        failures=mutations(a,v,q,z,b,g)
        print('bounds',b['segment'],b['lower'],b['west'],len(failures),flush=True)
        c=rigfilm.pull(p)
        need([u[0]for u in c['sets']]==[540,1412]and c['unique']==437 and
             c['roomPaid']==91 and c['heat'][0]==50 and
             c['sources'][2:]==cert('thimble')['checks']['sources'][2:],'film')
        controls=rigfilm.calibrate(a,p,c)
        print('film',c['unique'],flush=True)
    axioms=certify.run(z,v['live']['rows'],write)
    sources='quay.py haul.py haul.cpp relay.inc crown.py stepbill.py rigfilm.py tally.py physical.py certify.py Kernel.lean Gantry.lean ledger.py check_gantry.py'.split()
    sources+=[ledger.dest(t).name for t in tags]
    return dict(files={f:sh(T/f)for f in sources},parents=parents,physical=s,scans=q,
            calendars=z,logic=axioms,bill=b,clocks=bounds,prior=offers,checks=c,failures=failures,
            rawControls=controls,liveGameAdvanced=False)
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('--write',action='store_true')
    k=arg.parse_args();ans=verify(k.write)
    f=T/'certificate.json';u=json.dumps(ans,ensure_ascii=False,indent=1)+'\n'
    if k.write:f.write_bytes(u.encode())
    need(read(f)==json.loads(u),'certificate mismatch')
    print('verified',ans['bill']['ms'],ans['bill']['westMs'],len(ans['logic']),len(ans['failures']))
~~~~~~

<a id="src-crown-py"></a>
## crown.py

[回到本节](README.md)

~~~~~~python
"""Vertical 9b recurrence. Unit=1/1000 of a pixel. Crossing fee is inclusive."""
from quay import *
from functools import lru_cache
from bisect import bisect_right
S=1000
goal=2187000
plates=[S*v for v in (2040,2088,2104,2128,2160)]
steps=[S*v for v in (2040,2048,2072,2088,2104,2112,2120,2128,2136,2144,2176)]
charges=sorted(set(plates+steps+[2040000]))
def age(k):return k-11 if k>=12 else k
def grant(u):return max(u,2121000)if u>=2118000 else u
@lru_cache(None)
def face(y,west,flat):
    u=grant(y);z=u
    for p in plates:
        if u>=p-19000:z=max(z,min(p+1000,u+1000))
        if flat and u>=p-6000:z=max(z,min(p+1000,u+7000))
    return max(u,min(z,2126000))if west else z
def terrace(m):
    v=m+3000
    for p in steps:
        if m>=p-4000:v=max(v,min(p+1000,m+4001))
    return v
# mode 0: no alignment, ordinary; 1: F0; 2: pure upward;
# 3: first move; 4: other direction (covers cancelled too).
@lru_cache(None)
def move(w,i,h):
    u=face(h,w,i in (3,4))
    return grant(terrace(u) if i==4 else u+[3000,0,4001,4001][i])
def level(h):
    z=grant(h);i=bisect_right(charges,z)
    return min(z,(charges[i-1]if i else 2040000)+1000)
def edges(k,c,stock):
    # recharge substitution restricts the source, never its original.
    for j in range(2 if (not c and age(k)>=5 and stock)else 1):
        avail=c or j or not stock
        if k==11:
            yield 11,int(avail),0,j
            if avail:yield 0,0,1,j
        elif k==0:
            yield 1,c,3,j
            yield 12,c,3,j
        elif k<11:
            # Even give the final age-10 read a full pure-up move.
            yield k+1,int(avail),2,j
        else:
            yield k+1 if k<21 else 11,int(avail),4,j
def flow(y,w,starts=tuple(range(22)),n=32,stock=False):
    v={(i,1):y for i in starts}
    heights=[y]
    for t in range(n):
        z={}
        for (k,c),h in v.items():
            for a,b,i,j in edges(k,c,stock):
                q=move(w,i,level(h)if j else h)
                z[a,b]=max(z.get((a,b),0),q)
        heights.append(max(z.values()))
        v=z
        if heights[-1]>=goal:return t+1,heights
    return n+1,heights
if __name__=='__main__':
    for h in (2040,2050,2053,2056,2058,2060,2063):
        print(h,[(flow(h*1000,w,st,n=37,stock=x)[0])for w in (0,1)for st in (tuple(range(22)),(11,))for x in (False,True)])
~~~~~~

<a id="src-gantry-cpp"></a>
## gantry.cpp

[回到本节](README.md)

~~~~~~cpp
#include "gantry.inc"
struct Meter{
    int t=0,touch=0,front=0,top=0,sill=0,gap=0,stair=0,goal=0;
    int north=0,east=0,pre=0,post=0,far=0;
    long long count=0;
} g;
static bool hit(int r,int key,A){
    if(!g.t)return false;
    int x=key%W+3240,h=2088-key/W%Y;
    g.east=max(g.east,x);
    if(!r){
        g.north=max(g.north,h);
        if(x<=3308)g.pre=max(g.pre,h);
        if(x>=3340)g.post=max(g.post,h);
        if(x>=3420)g.far=max(g.far,h);
        if(x>=3308&&x<=3340&&h>=1966&&h<=2016){
            if(!g.touch)g.touch=g.t;
            if(x==3340&&!g.front)g.front=g.t;
            if(h==2016&&!g.top)g.top=g.t;
        }
    }
    if(x>=3301&&!g.sill)g.sill=g.t;
    if(x>=3420&&!g.gap)g.gap=g.t;
    if(x>=3445&&h>=2048&&!g.stair)g.stair=g.t;
    if(x>=3557){
        g.count++;
        g.goal=g.t;
        return true;
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5,"grid lane updates mode");ifstream src(argv[1]);Map m;m.read(src);
    int n=atoi(argv[3]),mode=atoi(argv[4]);char lane=argv[2][0];
    require(m.bx==3240&&m.by==-2088&&n<=103&&mode>=0&&mode<=2,"map");
    for(int j=9;j<14;j++)for(int i=9;i<12;i++)m.tiles[j+3][i+3]='1';
    auto ptr=make_unique<Game>(m,n,32+(mode==1?16:0));Game& a=*ptr;
    a.start.exact=a.prepared.exact=a.swept.exact=(mode==2);
    a.prepared.stage=1;a.swept.stage=2;
    A z{};z.clk=1;z.rx=z.lx=z.cred=500;z.lease=12;
    if(lane=='R'){
        z.clk=12;a.start.add(adr(m.sx,m.sy,1),z);
    }else{
        if(lane!='U')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)a.start.add(adr(i,m.foot,36),z);
    }
    vector<array<int,14>> out;
    while(a.tick<n&&!g.goal){
        g.t=a.tick+1;
        a.advance();require(!a.won,"roof");
        out.push_back({g.t,g.touch,g.front,g.top,g.sill,g.gap,g.stair,g.goal,g.north,g.east,g.pre,g.post,g.far,int(a.start.list.size())});
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<a.rows<<" "<<g.count<<endl;
    for(auto &v:out){for(int k:v)cout<<k<<' ';cout<<endl;}
}
~~~~~~

<a id="src-haul-cpp"></a>
## haul.cpp

[回到本节](README.md)

~~~~~~cpp
#include "haul.inc"
struct Meter{
    int t=0,touch=0,front=0,top=0,sill=0,gap=0,stair=0,goal=0;
    int north=0,east=0,pre=0,post=0,far=0,tow=0;
    int mode=0,beforeH=0;
    array<int,22> bound{};
    long long count=0;
} g;
static bool hit(int r,int key,A a){
    if(!g.t)return false;
    int x=key%W+3240,h=2088-key/W%Y,q=key/N;
    g.east=max(g.east,x);
    if(!r){
        g.north=max(g.north,h);
        if(x<=3308)g.pre=max(g.pre,h);
        if(x>=3340)g.post=max(g.post,h);
        if(x>=3420)g.far=max(g.far,h);
        if(x>=3308&&x<=3340&&h>=1966&&h<=2016){
            if(!g.touch)g.touch=g.t;
            if(x==3340&&!g.front)g.front=g.t;
            if(h==2016&&!g.top)g.top=g.t;
        }
        if(a.tow&&!g.tow)g.tow=g.t;
    }
    if(x>=3301&&!g.sill)g.sill=g.t;
    if(x>=3420&&!g.gap)g.gap=g.t;
    if(x>=3445&&h>=2048&&!g.stair)g.stair=g.t;
    if(x>=3557){
        g.count++;
        if(r==1||r==3)g.beforeH++;
        if(!g.goal)g.goal=g.t;
        int k=normal(q)?11:q==2?0:flat(q)?11+age(q):age(q);
        // Completed normal motion gets an immediate next launch even
        // if the actual cooldown is not finished. Position reached
        // before the controller may precede ANY launch.
        int cap=min(2063,h+(r==3?5:!r?0:normal(q)?3:up(q)?5:4));
        for(int i=(r==3?0:k);i<=(r==3?21:k);i++)g.bound[i]=max(g.bound[i],cap);
        return true;
    }
    return false;
}
unique_ptr<Game> setup(Map m,int n,int mode,int first){
    if(first){
        for(int i=0;i<=136;i++)m.crumble.push_back(Box{72+i,72,24,40});
    }else{
        for(int j=9;j<14;j++)for(int i=9;i<12;i++)m.tiles[j+3][i+3]='1';
    }
    auto a=make_unique<Game>(m,n,32|mode);
    a->first=first;
    a->start.exact=a->prepared.exact=a->swept.exact=a->bridge.exact=true;
    a->prepared.stage=1;a->swept.stage=2;a->bridge.stage=3;
    return a;
}
int main(int argc,char**argv){
    require(argc==6||argc==7,"grid lane updates mode first [probe]");ifstream src(argv[1]);Map m;m.read(src);
    int n=atoi(argv[3]),mode=atoi(argv[4]),first=atoi(argv[5]);char lane=argv[2][0];
    require(m.bx==3240&&m.by==-2088&&n<=103,"map");
    if(argc==7){
        auto prog=setup(m,n,mode,first);
        ifstream in(argv[6]);require(bool(in),"probe");
        prog->start.exact=prog->bridge.exact=prog->prepared.exact=prog->swept.exact=false;
        prog->probes(in);
        require(in.eof(),"bad points");return 0;
    }
    auto ptr=setup(m,n,mode,0);
    A z{};z.clk=1;z.rx=z.lx=z.cred=500;z.lease=12;
    if(lane=='R'){
        z.clk=12;ptr->start.add(adr(m.sx,m.sy,1),z);
    }else{
        if(lane!='U')z.attack=18;
        if(lane!='A'){z.saveL(INF);z.saveR(INF);}
        for(int i=m.left;i<=m.right;i++)ptr->start.add(adr(i,m.foot,36),z);
    }
    vector<array<int,38>> out;long long v=0;
    while(ptr->tick<n){
        if(ptr->tick+1==first){
            auto a=setup(m,n,mode,first);
            g.t=0;
            v=ptr->rows;
            ptr->start.drain([&](int i,int f,int q,A z){a->start.add(adr(i,f,q),z);});
            a->tick=ptr->tick;ptr=move(a);
        }
        auto &a=*ptr;
        g.t=a.tick+1;
        g.bound.fill(0);
        g.beforeH=0;
        a.advance();require(!a.won,"roof");
        array<int,38> row{g.t,g.touch,g.front,g.top,g.sill,g.gap,g.stair,g.goal,g.north,g.east,g.pre,g.post,g.far,int(a.start.list.size()),g.tow};
        copy(g.bound.begin(),g.bound.end(),row.begin()+15);
        row[37]=g.beforeH;
        out.push_back(row);
    }
    cout<<int(lane)<<" "<<n<<" "<<mode<<" "<<first<<" "<<ptr->rows+v<<" "<<g.count<<endl;
    for(auto &row:out){for(int k:row)cout<<k<<' ';cout<<endl;}
}
~~~~~~

<a id="src-haul-py"></a>
## haul.py

[回到本节](README.md)

~~~~~~python
"""A calendar of possible supports and carriage, then one-sided reachability."""
from quay import *
def kernel():
    s=monitor()
    s=s[:s.index('    void run(bool fresh)')]+'};\n'
    def sub(a,b,n=1):
        nonlocal s
        need(s.count(a)==n,('haul anchor',a[:48],s.count(a)))
        s=s.replace(a,b)
    sub('HI=316','HI=317')
    sub('>2400?', '>24000?',2)
    sub('vector<Box> plates','int limit=136;\n    vector<Box> plates')
    sub('bool rock(int x,int f,int h)const{','''bool rock(int x,int f,int h)const{
        if(limit<24&&Box{72+limit,72,24-limit,40}.hits(x,f,h))return true;''')
    sub('        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){','''        rebuild();
    }
    void rebuild(){
        fill(cells.begin(),cells.end(),Cell{});
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){''')
    sub('    void clearWall','    uint16_t tow,heat,wake,ready,pad[4];\n    void clearWall')
    sub('struct Pair{__m128i x,y;','struct Pair{__m128i x,y,z;')
    sub('auto change=_mm_or_si128(','''auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(''')
    sub('if(_mm_testz_si128','change=_mm_or_si128(change,_mm_xor_si128(a.z,f));\n        if(_mm_testz_si128')
    sub('Pair{d,e}','Pair{d,e,f}')
    sub('sizeof(A)==32','sizeof(A)==48')
    sub('array<uint16_t,16>','array<uint16_t,24>')
    sub('Table start,prepared,swept;', 'Table start,prepared,swept,bridge;\n    int first=0,dist=0,dx=0;')
    # A hypothetical car position is a wall or support, but while its
    # top overlaps, the attached spikes also overlap the body.
    sub('a.ground=a.charge=true;', '{a.ground=true;if(mode&2048)a.charge=true;}')
    sub('rise(clamp(i,LO,HI),j,q,corrected);','''if(j>=f||((f>=72&&f<=76)&&j>=72)||staticStep(x,f,j))
                    rise(clamp(i,LO,HI),j,q,corrected);''')
    sub('    void vertical(','''    bool staticStep(int x,int f,int j){
        for(int y=f-4;y<=j;y++)for(int d:{-1,1})for(int h:{6,11})
            if(m.rock(x+d,y+1,h)&&!m.rock(x+d,y,h))return true;
        return false;
    }
    void vertical(''')
    sub('if(a.ground&&(a.stand||a.optional))','if(a.ground&&(a.stand||a.optional||a.lip))')
    sub('if(tick>4&&!(mode&131072))','if(!first&&tick>4&&!(mode&131072))')
    sub('if(!(mode&8388608)&&e','if(!(mode&8388608)&&e',2)
    sub('e < -6','e < -(first?11:6)')
    sub('e > 6','e > (first?11:6)')
    sub('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){\n                    if(first)return h;')
    # lift never increases leftward speed. Prepaid deferred multiplier.
    sub('if(v.late)v.late--;','''if(v.late)v.late--;
        bool heat=p.heat;
        if(v.heat)v.heat--;
        if(first&&f>=71&&f<=123&&x>=64&&x<=104+dist)v.heat=12;
        heat=heat||v.heat;''')
    sub('plan(x,f,2,c,false);','''if(heat)c.r=cap(c.r+301);
            plan(x,f,2,c,false);''')
    # Enlarged reach on release from Climb, where only pending
    # refund or HopWaitX can exceed zero at controller entry.
    sub('bool coast=!active||age(source)==10;', '''if(heat&&!active&&rate(source)<=3)c.r=max(457,int(c.r));
        bool coast=!active||age(source)==10;''')
    sub('if(!a.right&&!(mode&8))z.l=0;', '''if(!a.right&&!(mode&8))z.l=0;
            if(heat)z.r=420;''')
    sub('plan(x,f,35+charge,z,active);','''if(heat)z.r=cap(z.r+301);
            plan(x,f,35+charge,z,active);''')
    sub('z.r=z.l=325;', 'z.l=325;z.r=heat?638:325;')
    sub('h.r=h.l=160;plan(x,f,49+charge,h,false);','''h.r=h.l=160;
                        if(heat)h.r=457;
                        plan(x,f,49+charge,h,false);''')
    sub('h.lease=12;h.r=h.l=205;', 'h.lease=12;h.l=205;h.r=heat?506:205;')
    sub('if(heat)h.r=457;', '''if(heat)h.r=457;
                        if(first&&f>=70&&f<=82&&x>=64&&x<=104+dist){
                            if(!(mode&4096))h.tow=32;
                            else if(f==75){
                                if(x==68)h.tow=max<int>(h.tow,2);
                                if(x==148||x==180||x==204)h.tow=32;
                            }
                        }''')
    # A climbing arrival carried to a new X is still near a wall, or
    # permit Climb actions in the whole moved band, including a follow.
    sub('k<=3&&a.near','k<=3&&(a.near||p.tow||(first&&f>=65&&f<=129&&x>=55&&x<=114+dist))',3)
    sub('    void advance(){',(T/'relay.inc').read_text(encoding='utf8')+'\n    void advance(){')
    sub('start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});','''if(first){
            int k=max(0,min(tick-first+1,30));
            dist=min(136,(187*k*k+999)/1000+1);
            dx=min(16,min(dist,(750*k+999)/1000+1));
            if(mode&2)dist=136,dx=16;
            if((mode&4)&&m.limit!=dist){
                m.limit=dist;
                m.crumble.clear();
                for(int i=0;i<=dist;i++)m.crumble.push_back(Box{72+i,72,24,40});
                rebuild();
            }
            start.drain([&](int x,int f,int q,A a){relay(x,f,q,a);});
            bridge.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
        }else start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});''')
    sub('if(mode&2)charge=true;','if(mode&128)charge=true;')
    # Two dated single-use samples; motor contact flags are checked
    # by the motor schedule, not read from the saved film.
    sub('tick=(mode&16777216)?20:0;', 'tick=t-1;')
    sub('require(t==last+1,"gap in sample");','require(last==0&&t>=1&&t<=200,"pair date");')
    sub('y<196','y<=195')
    sub('start.testing=prepared.testing=swept.testing=true;', 'start.testing=prepared.testing=swept.testing=bridge.testing=true;')
    sub('start.clear_test();','bridge.clear_test();start.clear_test();')
    # Early lift uses displacement of the *last move*, not elapsed
    # carriage distance. Grant through current phase even if asleep.
    sub('int first=0,dist=0,dx=0;', 'int first=0,dist=0,dx=0,L=250,E=301;')
    sub('if(mode&2)dist=136,dx=16;', '''if(mode&2)dist=136,dx=16;
            if(mode&8){L=min(250,23*k+2);E=(1201*L+999)/1000;}''')
    sub('c.r+301','c.r+E')
    sub('z.r+301','z.r+E')
    sub('z.r=420','z.r=170+L')
    sub('heat?506:205','heat?205+E:205')
    sub('heat?638:325','heat?325+(5*L+3)/4:325')
    sub('457','(157+E)',2)
    sub('if((p.attack&&a.wall)||(mode&8)){','if(p.attack&&a.wall){')
    sub('int first=0,dist=0,dx=0,L=250,E=301;', '''int first=0,dist=0,dx=0,L=250,E=301;
    int phase(A a)const{return clamp(int(a.wake)-7,0,30);}
    int span(int k)const{return k==0?0:min(136,(187*k*k+999)/1000+1);}
    int move(int k)const{return min(span(k),min(16,(750*k+999)/1000+1));}''')
    sub('if(at(x,z).inside)return;', '''if(at(x,z).inside)return;
        if(x>=68&&x<=100&&f>=72&&f<=122&&!p.wake&&
           (f==72||p.ready||!(mode&1024)))p.wake=1;''')
    sub('A v=p;\n        if(!a.blockedR)', '''A v=p;
        if(v.wake)v.wake++;
        if(v.tow)v.tow++;
        v.ready=normal(source)&&rate(source)<=3;
        int L=(mode&64)?min(250,23*phase(p)+2):this->L;
        int E=(1201*L+999)/1000;
        if(!a.blockedR)''')
    sub('bool in=(x>=64','''int k0=phase(p);
        int dist=(mode&64)?span(k0):this->dist;
        int dx=(mode&64)?move(k0):this->dx;
        int towstep=(mode&4096)?min(dx,move(min(30,int(p.tow)+1))):dx;
        bool in=dx>0&&(x>=64''')
    sub('if(first&&f>=71&&f<=123&&x>=64&&x<=104+dist)', 'if(first&&f>=71&&f<=123&&x>=64&&x<=104+((mode&64)?span(phase(p)):dist))')
    sub('x+direct+dx','x+direct+towstep')
    sub('int east=p.rx+reach(p.r)', '''if((mode&64)&&f>=73&&f<=117&&x<100){
            int limit=68+span(clamp(int(p.wake)-8,0,30));
            if(limit<x)return;
            r=min(r,limit);
        }
        int east=p.rx+reach(p.r)''')
    sub('A z=v;z.r=z.l=205;z.rx=z.lx=1000;\n            for(int i=1;', '''A z=v;z.r=z.l=205;z.rx=z.lx=1000;
            if(mode&512)z.clearWall();
            for(int i=1;''')
    sub('>>ls>>la)', '>>ls>>la>>a.tow>>a.heat>>a.wake)')
    sub('tick=t-1;', 'tick=t-1;require((first>0)==(tick>=25),"probe bank");')
    return s
def build(p):
    inc=p/'haul.inc';inc.write_bytes(kernel().encode());e=p/'haul'
    g=nine(p);f=T/'haul.cpp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',e,capture=False)
    return e,g,[sh(q)for q in (inc,g,f)]
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        a=build(Path(tmp))
        for s in sys.argv[1:]:
            w=trial(a,s)
            for q in w['rows']:
                if q[0]%4==0 or q[0]+3>=len(w['rows']):print(' '.join(map(str,q[:13])),flush=True)
~~~~~~

<a id="src-kernel-lean"></a>
## Kernel.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 50000000
set_option maxRecDepth 1024
namespace Gantry
abbrev Rows := List (List Nat)
def cell (m : Rows) (t k : Nat) : Nat := (m.getD t []).getD k 0
def gift (h low v : Nat) := if low ≤ h then v else 0
def lift (h : Nat) := max h (gift h 2118000 2121000)
def perks (h : Nat) (snap : Bool) : List Nat → Nat
  | [] => h
  | s::ss =>
    let d := gift h (s-19000) (min (s+1000) (h+1000))
    let p := if snap then gift h (s-6000) (min (s+1000) (h+7000)) else 0
    max (max d p) (perks h snap ss)
def shelf (h : Nat) : List Nat → Nat
  | [] => h+3000
  | s::ss => max (gift h (s-4000) (min (s+1000) (h+4001))) (shelf h ss)
def face (w : Bool) (i h : Nat) :=
  let y := lift h
  let b := perks y (i == 3 || i == 4) [2040000,2088000,2104000,2128000,2160000]
  if w then max y (min 2126000 b) else b
def flight (w : Bool) (i h : Nat) :=
  let b := face w i h
  lift (if i = 4 then shelf b [2040000,2048000,2072000,2088000,2104000,2112000,2120000,
    2128000,2136000,2144000,2176000]
    else b + (if i = 0 then 3000 else if i = 1 then 0 else 4001))
def edges (k : Nat) : List (Nat × Nat) :=
  if k = 0 then [(1,3),(12,3)] else
  if k ≤ 10 then [(k+1,2)] else
  if k = 11 then [(11,0),(0,1)] else
  [(if k = 21 then 11 else k+1,4)]
theorem rise {a b x y : Nat} (p : Nat) (d : a ≤ b) (v : x ≤ y) :
    gift a p x ≤ gift b p y := by
  unfold gift; split <;> split <;> omega
theorem both {a b c d : Nat} (l : a ≤ b) (r : c ≤ d) :
    max a c ≤ max b d := by omega
theorem inc {a b : Nat} (s q : Nat) (h : a ≤ b) :
    min (s+1000) (a+q) ≤ min (s+1000) (b+q) := by omega
theorem liftMono {x y : Nat} (u : x ≤ y) : lift x ≤ lift y :=
  both u (rise _ u (Nat.le_refl _))
theorem bonuses {x y : Nat} (h : x ≤ y) (s : Bool) (l : List Nat) :
    perks x s l ≤ perks y s l := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    have f := rise (p-19000) h (inc p 1000 h)
    have v := rise (p-6000) h (inc p 7000 h)
    rw [perks,perks]
    apply both _ ih
    apply both f
    split
    · exact v
    · exact Nat.le_refl _
theorem shelfMono {x y : Nat} (h : x ≤ y) (l : List Nat) : shelf x l ≤ shelf y l := by
  induction l with
  | nil => exact Nat.add_le_add_right h 3000
  | cons p l ih => exact both (rise (p-4000) h (inc p 4001 h)) ih
theorem portMono (w : Bool) (i : Nat) {x y : Nat} (h : x ≤ y) :
    face w i x ≤ face w i y := by
  have g := liftMono h
  have k := bonuses g (i == 3 || i == 4) [2040000,2088000,2104000,2128000,2160000]
  unfold face; dsimp only
  split
  · exact both g (by omega)
  · exact k
theorem fly (w : Bool) (i : Nat) {x y : Nat} (h : x ≤ y) :
    flight w i x ≤ flight w i y := by
  have k := portMono w i h
  unfold flight; dsimp only
  apply liftMono
  split
  · exact shelfMono k _
  · exact Nat.add_le_add_right k _

-- Finish at the roof, with any number of possibly non-maximal steps.
inductive Can (w : Bool) : Nat → Nat → Nat → Prop where
  | done {k h : Nat} : 2187000 ≤ h → Can w 0 k h
  | more {k h i j u n : Nat} : (j,i) ∈ edges k → u ≤ flight w i h →
        Can w n j u → Can w (n+1) k h

def check (w : Bool) (r : Rows) (budget : Nat) :=
  (List.range (budget+1)).all fun b => (List.range 22).all fun k =>
    decide (cell r b k ≤ 2187000) &&
    (if b = 0 then true else (edges k).all fun e =>
      decide (e.1 < 22 ∧ flight w e.2 (cell r b k - 1) < cell r (b-1) e.1))

theorem demand {w : Bool} {r : Rows} {maxB n k h : Nat}
    (verified : check w r maxB = true) (p : Can w n k h)
    (valid : k < 22) {b : Nat} (d : n ≤ b) (s : b ≤ maxB) : cell r b k ≤ h := by
  have test (t j : Nat) (a : t ≤ maxB) (e : j < 22) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp
      (List.all_eq_true.mp verified t (List.mem_range.mpr (by omega))) j (List.mem_range.mpr e))
  induction p generalizing b with
  | done f =>
    exact Nat.le_trans (of_decide_eq_true (test b _ s valid).1) f
  | @more k h i j u n mem small _ ih =>
    have pass := (test b k s valid).2
    rw [if_neg (by omega)] at pass
    have step := of_decide_eq_true (List.all_eq_true.mp pass (j,i) mem)
    have q := ih step.1 (b:=b-1) (by omega) (by omega)
    apply Nat.le_of_not_lt
    intro bad
    have a : h ≤ cell r b k - 1 := by omega
    exact Nat.not_le_of_lt step.2 (Nat.le_trans q (Nat.le_trans small (fly w i a)))

-- 9 entry cap for day 47: code 11 saturates non-dashing actors,
-- codes 2 and 13 are the two differently priced active progress keys.
def paid (r : Rows) (n : Nat) (x : List Nat) :=
  (List.range 22).all fun k => decide (x.getD k 0 < cell r n k)
theorem exclude {w : Bool} {r : Rows} {k h t : Nat} {x : List Nat}
    (ok : check w r 33 = true) (p : Can w t k h) (j : k < 22)
    (u : h ≤ x.getD k 0) {n : Nat} (d : n ≤ 33) (v : paid r n x = true) :
    n < t := by
  have m := of_decide_eq_true (List.all_eq_true.mp v k (List.mem_range.mpr j))
  by_cases b : t ≤ n
  · exact False.elim (Nat.not_le_of_lt m (Nat.le_trans (demand ok p j b d) u))
  · omega
~~~~~~

<a id="src-ledger-py"></a>
## ledger.py

[回到本节](README.md)

~~~~~~python
"""Recompute from the official grid or compare saved time slices."""
from haul import *
import argparse
full=8535628
def job(tag):
    a,t,m,s={'live':('I',48,full,26),'spawn':('R',34,full,21),
             'pre':('I',25,full,0),'preR':('R',20,full,0),
             'static':('I',48,full,0),'ungated':('I',48,15948-64,26),
             'sign':('I',48,15948,26),'extra':('I',47,3660,26)}[tag]
    return f'{a},{t},{m},{s}'
def dest(tag):return T/('run-'+tag+'.json')
def base(tag,a,v):
    k=job(tag)
    lane,n,m,f=k.split(',')
    h,rs=v['header'],v['rows']
    need(v['key']==k and v['source']==a[2],'wrong binary')
    need(h[:4]==[ord(lane),int(n),int(m),int(f)] and len(h)==6 and h[4]>0,'header')
    need(len(rs)==int(n) and all(len(row)==38 and row[0]==i for i,row in enumerate(rs,1)),'ticks')
    t0=0
    for row in rs:
        if not t0 and any(row[15:37]):t0=row[0]
        need(row[7]==t0,'first release')
    r=rs[-1]
    need((r[7]>0 and h[5]>0)or
       (not r[7]and len(rs)==int(n)and h[5]==0 and not any(r[15:])),'end')
    return r
def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('tags',nargs='*');args=parser.parse_args()
    with tempfile.TemporaryDirectory(dir=T)as p:
        a=build(Path(p))
        for tag in args.tags or ['pre','preR','live','spawn','static','ungated','sign','extra']:
            v=trial(a,job(tag))
            z=base(tag,a,v)
            print(tag,[q[15:]for q in v['rows']if q[7]][:4],flush=True)
            if args.write:dest(tag).write_bytes((json.dumps(v,indent=1)+'\n').encode())
            need(read(dest(tag))==v,'changed '+tag)
if __name__=='__main__':run()
~~~~~~

<a id="src-lens-py"></a>
## lens.py

[回到本节](README.md)

~~~~~~python
"""Audit which receiver held the largest relaxed credit. Diagnostic only."""
import haul
from quay import *
def run(p,l):
    a=haul.kernel()
    (p/'haul.inc').write_bytes(a.encode())
    s=(T/'haul.cpp').read_text(encoding='utf-8')
    s=s.replace('static bool hit(','''struct Ray{int r=0,x=0,h=0,q=0,s=0,u=0,heat=0,tow=0,j=0;};
Ray best[116][6];
static bool hit(''')
    s=s.replace('g.east=max', '''if(!r&&g.t<116){
        int k=h<2010?0:(x<3312?1:x<3416?2:x<3445?3:h<2048?4:5);
        auto &u=best[g.t][k];
        if(max(a.r,a.sr)>u.r)u={max(a.r,a.sr),x,h,q,a.sr,a.r,a.heat,a.tow,a.clk};
    }
    g.east=max''')
    s=s[:s.index('    cout<<int(lane)')]+'''
    for(int j=23;j<=g.t;j++){
        cout<<j;
        for(auto v:best[j])cout<<" "<<v.r<<":"<<v.x<<","<<v.h<<","<<v.q<<","<<int(v.s>v.u)<<","<<v.heat<<","<<v.tow;
        cout<<endl;
    }
}
'''
    src=p/'lens.cpp';src.write_bytes(s.encode());exe=p/'lens'
    wsl('g++','-O3','-std=c++20','-msse4.1',src,'-o',exe,capture=False)
    z=wsl(exe,nine(p),*l.split(','))
    print(z)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as d:run(Path(d),sys.argv[1])
~~~~~~

<a id="src-loft-py"></a>
## loft.py

[回到本节](README.md)

~~~~~~python
"""Vertical projection in 9b. No horizontal state pruning."""
from quay import *
from functools import lru_cache
bars=(2040,2088,2104,2128,2160)
roof=2187000
@lru_cache(None)
def floater(x,side,policy):
    if not policy:
        if x>=2118000:return max(x,2126000)
        if x>=2088000:return max(x,2093000)
    if x>=2118000:return max(x,2121000)
    return x
@lru_cache(None)
def plate(x,side,snap,policy):
    z=x
    for v in bars:
        p=v*1000
        if x>=p-19000:z=max(z,min(x+1000,p+(1000 if policy>=2 else 2000)))
        if snap and x>=p-(6000 if policy>=2 else 7000):
            z=max(z,min(x+7000,p+(1000 if policy>=2 else 2000)))
    return max(x,min(z,2126000))if side else z
def forward(h,a,side,policy,limit=48):
    u={a:h};t=0;movie=[(h,a)]
    while max(u.values())<roof and t<limit:
        t+=1;b={}
        for k,y in u.items():
            def give(i,j,lift):
                s=floater(y,side,policy)
                m=plate(s,side,j,policy)
                r=floater(m+lift,side,policy)
                b[i]=max(b.get(i,0),r)
            if policy>=4:
                # k<11 live upward dash; k=11 normal; k=12..21 flat
                d=k-11 if k>11 else k
                if k==0:
                    give(1,True,4001)
                    give(12,True,4001)
                if 1<=k<10:give(k+1,False,4001)
                if 1<=k<=10 or k==11:give(min(k+1,11),False,3000)
                if k>11:
                    w=floater(y,side,policy)
                    m=plate(w,side,True,policy)
                    edge=max([m]+[1000*(h+1) for h in (2088,2112,2120,2128,2136,2176) if m>=(h-4)*1000])
                    j=k+1 if d<10 else 11
                    b[j]=max(b.get(j,0),floater(max(min(m+4001,edge),m+3000),side,policy))
                if k==11:give(0,False,0)
            elif policy<3:
                give(min(11,k+1),True,4001 if k<10 else 3000)
                if k==11:give(0,True,0)
            else:
                # Start a new request, or continue a grant.
                if k<10:give(k+1,k==0,4001)
                # 12..21 are ages 1..10 with NO future pure up lease.
                d=k-11 if k>=12 else k
                if d<10:give(d+12,True,4001)
                else:give(11,d==10,3000 if d>10 else 4001)
                if k==11:give(0,False,0)
        u=b;movie.append(max((h,i)for i,h in b.items()))
    return t,movie
if __name__=='__main__':
    for x in (2040,2048,2053,2058,2063):
        for s in (0,1):
            v=[[forward(x*1000,a,s,p)[0]for a in range(22 if p==4 else 12)]for p in range(5)]
            print(x,s,list(map(min,v)),v[-1])
~~~~~~

<a id="src-physical-py"></a>
## physical.py

[回到本节](README.md)

~~~~~~python
"""Necessary geometry and single-precision timing conditions for the two cars."""
from quay import *
import rails,crown
from fractions import Fraction as Q
def anchors():
    inputs={
        'Player':['float LiftXCap = 250f','climbTriggerDir = 0;','wallSlideDir = 0;',
          'if (climbHopSolid != null && !climbHopSolid.Collidable)','MoveHExact((int)vector.X);','if (wallSpeedRetentionTimer > 0f)',
          'public void BeforeUpTransition()','private bool WallJumpCheck','private void SuperWallJump','public override bool IsRiding(Solid solid)',
          'private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;',
          'if (Speed.Y >= 0f && Math.Sign(Speed.X) != 0 - Facing)','ClimbTrigger(wallSlideDir);','private void ClimbBegin()',
          'private int ClimbUpdate()', 'if (!CollideCheck<Solid>(Position + Vector2.UnitX * (float)Facing))',
          '(ClimbHopBlockedCheck() && SlipCheck(-1f))','else if (SlipCheck())','ClimbHop();',
          'climbHopSolid = CollideFirst<Solid>','climbHopSolidPosition = climbHopSolid.Position;',
          'private bool SlipCheck','return !Scene.CollideCheck<Solid>(vector + Vector2.UnitY * (-4f + addY));',
          'if (component.HopBlockCheck(this))','Math.Abs(DashDir.Y) < 0.1f','Bottom - entity.Top <= 6f'],
        'Platform':['ExactPosition => Position + movementCounter;','MoveStaticMovers(Vector2 amount)','LiftSpeed.X = moveH / Engine.DeltaTime;',
                    'movementCounter.X += moveH;','Math.Round(movementCounter.X)','MoveH(x - ExactPosition.X);'],
        'Actor':['public float LiftSpeedGraceTime = 0.16f;','public bool MoveHExact','movementCounter.X = 0f;'],
        'Solid':['AllowStaticMovers = true;', 'component.IsRiding(this) && component.Platform == null','public Player GetPlayerRider()',
                 'public override void MoveHExact','player.MoveV(1f);','X += move;','MoveStaticMovers(Vector2.UnitX * move);',
                 'entity.MoveHExact(moveH, entity.SquishCallback, this);','entity.LiftSpeed = LiftSpeed;'],
        'ZipMover':['if (!HasPlayerRider())','yield return 0.1f;','while (at < 1f)','yield return null;',
                 '2f * Engine.DeltaTime','Ease.SineIn(at);','MoveTo(vector);','yield return 0.5f;'],
        'Spikes':['new Hitbox(size, 3f, 0f, -3f)','new LedgeBlocker()','new StaticMover','SolidChecker = IsRiding',
                'Directions.Up => CollideCheckOutside(solid, Position + Vector2.UnitY)'],
        'StaticMover':['Entity.Position += amount;'],
        'LedgeBlocker':['Blocking = true;','player.Facing * 8f'],
        'Grid':['public override bool Collide(Vector2 point)','point.X >= AbsoluteLeft','point.X < AbsoluteRight'],
        'Hitbox':['public override bool Collide(Vector2 point)','Monocle.Collide.RectToPoint'],
        'Collide':['public static bool RectToPoint(float','point.X >= rX','point.X < rX + rW','point.Y < rY + rH'],
        'Coroutine':['if (waitTimer > 0f)','waitTimer -=','else','enumerator.MoveNext()']}
    out={}
    for name,terms in inputs.items():
        p=rails.KB/(name+'.cs')
        if not p.exists():p=rails.KB.parent/'Monocle'/(name+'.cs')
        s=p.read_text(encoding='utf-8-sig');i=-1;loc=[]
        for t in terms:
            need(s.find(t,i+1)>=0,('source',name,t))
            i=s.index(t,i+1);loc.append(1+s.count('\n',0,i))
        if name=='ZipMover':need('AllowStaticMovers'not in s,'spike attachment')
        if name=='Player':
            need(s.count('ClimbTrigger(')==6 and s.count('ClimbHop();')==3,'supplier list')
        out[name]=[sh(p),loc]
    for name,h in cert('spindle')['sources'].items():
        need(sh(rails.KB/(name+'.cs'))==h,'parent physics '+name)
    return out
def schedule():
    f=P/'gateway'/'zipaudit.ps1'
    data=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(f)],capture_output=True,text=True,timeout=25,check=True).stdout)
    a=[Q(x['e'])for x in data if x['s']==2]
    dt=Q(cert('switchback')['physics']['dt'])
    need(len(a)==31 and a[0]==0 and a[-1]==1 and cert('spindle')['timing']['waits']==[6,9,10,12,30],'dates')
    # Enclose the unrounded position and its fractional update, on BOTH sides.
    b=[x*136 for x in a];eps=Q(1,64)
    low=[math.ceil(x-eps-Q(1,2))for x in b]
    high=[math.floor(x+eps+Q(1,2))for x in b]
    need(high[:3]==[0,0,1]and all(high[j-1]<=low[j]for j in range(1,31)),'positions')
    def span(k):return min(136,(187*k*k+999)//1000+1) if k else 0
    def jump(k):return min(16,span(k),(750*k+999)//1000+1)
    rows=[]
    for i in range(31):
        prev=max(0,i-1);g=min(250,math.ceil((b[i]-b[prev]+2*eps)/dt))if i else 0
        cap=min(250,23*i+2)
        need(not i or b[i]-b[prev]>2*eps,'backwards')
        dx=high[i]-low[max(0,i-2)]
        need(high[i]<=span(i)and dx<=jump(i) and g<=cap,('curve',i,low[i],high[i],dx,jump(i),g,cap))
        rows.append([i,low[i],high[i],span(i),dx,jump(i),g,cap])
    need(48-19<30 and 34-14<30 and 33<30+30,'return')
    return dict(samples=rows,script=sh(f))
def hops(r,F):
    z=r['9'];hazards=[[b['x'],b['y'],b['width']]for b in z['entities']if b['type']=='spikesUp']
    need([3312,-2016,24]in hazards and not box(3312,-2018,24,3)&F,'mounted')
    need({b['type']for b in z['entities']}=={'jumpThru','zipMover','spikesUp','strawberry'},'other attachment')
    rows=[];n=0;blocked=0
    # Even allow the short body to climb, and ignore extra blockers.
    for d in range(137):
        car=3312+d
        for direction,x in [(1,car-4),(-1,car+28)]:
            for h in (6,11):
                for y in range(-2015,-1976+h):
                    if box(x-4,y-h,8,h)&F or box(x-4,y-1-h,8,h)&F:continue
                    n+=1
                    a=x+4 if direction>0 else x-5
                    def at(j):return (a//8,j//8)in F or car<=a<car+24 and -2016<=j<-1976
                    def slip(k):return not at(y-h+k)and not at(y-h+k+4)
                    if not slip(0):continue
                    spike=x+direction*8+4>car and x+direction*8-4<car+24 and y>-2019 and y-h<-2016
                    if spike and slip(-1):blocked+=1;continue
                    rows.append([d,direction,x,y])
    need(rows==[[0,1,3308,-2013],[80,1,3388,-2013],[80,-1,3420,-2013],[136,1,3444,-2013]],'notch')
    return dict(poses=n,blocked=blocked,exceptions=rows)
def jam(F):
    # Even allow a push to start behind the car, and keep/erase the
    # crumble independently. At a failed horizontal step the actor
    # will be in the LAST clear column, not the first blocked one.
    out=[];count=0
    for i in range(2):
        b=F|(box(3600,-2136,8,8)if i else set())
        for x in range(3564,3669):
            for h in (6,11):
                for y in range(-2119,-2088+h):
                    if box(x-4,y-h,8,h)&b:continue
                    count+=1
                    if not box(x-3,y-h,8,h)&b:continue
                    need(y<=-2118 and not box(x-4,-2120-h,8,h)&b,'new squish')
                    out.append([i,x,y,h])
    need(len(out)==6,'missing stop')
    return dict(pairs=count,stops=out)
def shape():
    _,r,_,F=atlas()
    p=cert('portico')['physics']
    need(p['ceiling']['post']==2017000 and p['activation']['minHeight']==2088 and
         p['respawn']['highest']==2160 and p['respawn']['near']==[-2128,-2040],'old carrier')
    need(all(not r[n]['triggers']for n in ['9'])and
         [(e['type'],e['x'],e['y'])for e in r['9b']['triggers']]==
         [('changeRespawnTrigger',3832,-2152),('changeRespawnTrigger',3616,-2136)],'anchors')
    for n in ('9','9b'):
        ms=sorted([[q['type'],q['x'],q['y'],q.get('width'),q.get('height'),q.get('nodes',[])]
              for q in r[n]['entities']if q['type']in ('jumpThru','zipMover','crumbleBlock')])
        need(ms==cert('spindle')['sections']['facts'][n],'map')
    for x in range(3552,3562):
        for h in (6,11):
            need([y for y in range(-2088,-1991)if not box(x-4,y-h,8,h)&F]==list(range(-2064+h,-2039)),'gate bands')
    need(not any(e['type']=='jumpThru' and e['x']+e['width']>=3548 for e in r['9']['entities']),'late boost')
    need(box(3872,-2128,16,144)<=F,'east seal')
    need(all(box(x-4,y-6,8,6)&F for x in range(3613,3620)for y in range(-2207,-2122)),'west seal')
    surfaces=sorted({-1000*8*y for x,y in F if -2192<=y*8<=-2040 and (x,y-1)not in F})
    need(set(surfaces)|{2120000,2136000}==set(crown.steps),'step rights')
    boards=[[e['x'],e['y'],e['width']]for e in r['9b']['entities']if e['type']=='jumpThru']
    need(sorted({-1000*y for x,y,w in boards})==crown.plates and
          all(y>=-2124 or x>=3616 for x,y,w in boards),'slat scope')
    for a,h,w in boards:
        for b,k,u in boards:
            if a!=b or h!=k:need(abs(h-k)>=16 or a+w+8<=b or b+u+8<=a,'slats in reach')
    return dict(ceiling=p['ceiling'],boards=boards,surfaces=surfaces,jam=jam(F),hop=hops(r,F),timing=schedule(),anchors=anchors())
if __name__=='__main__':
    a=shape();print(a['hop'],a['timing']['samples'][:3])
~~~~~~

<a id="src-quay-py"></a>
## quay.py

[回到本节](README.md)

~~~~~~python
"""First billing surface of 9. No connection to the game or bridge."""
from pathlib import Path
import sys
T=Path(__file__).resolve().parent
sys.path.insert(0,str(T.parent/'runnel'))
from core import *
from config import atlas,box
def nine(folder):
    _,r,_,F=atlas()
    z=r['9'];x,y=3240,-2088
    need([z[p]for p in ('x','y','width','height','spawns')]==[x,y,320,180,[[3280,-1928],[3552,-2040]]],'layout')
    b=[[e['x']-x,e['y']-y,e['width'],5]for e in z['entities']if e['type']=='jumpThru']
    cars=[[e['x'],e['y'],e['width'],e['height'],e['nodes']]for e in z['entities']if e['type']=='zipMover']
    need(cars==[[3312,-2016,24,40,[[3448,-2016]]]],'lift')
    # Fixed foreground, add car separately.
    a=['1 3240 -2088 36 60 175 40 160 0 0',str(len(b))+' '+' '.join(str(k)for q in b for k in q),'0','0','0']
    for j in range(-3,30):a.append(''.join('1'if (x//8+i,y//8+j)in F else'0'for i in range(-3,43)))
    p=folder/'nine';p.write_bytes(('\n'.join(a)+'\n').encode())
    return p
def kernel():
    s=monitor();s=s[:s.index('    void probes(')]+'};\n'
    def sub(a,b):
        nonlocal s
        need(s.count(a)==1,('quay anchor',a))
        s=s.replace(a,b)
    # Side door. Terminate on ANY sweep after the first possible
    # center; the actual triggering body must reach world X >3556.
    sub('HI=316','HI=317')
    sub('if(f>195||','if(f>195||')
    return s
def build(p):
    inc=p/'gantry.inc';inc.write_bytes(kernel().encode());e=p/'gantry'
    g=nine(p);f=T/'gantry.cpp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',e,capture=False)
    return e,g,[sh(q)for q in (inc,g,f)]
def trial(a,s):
    now=time.monotonic()
    try:u=wsl(a[0],a[1],*s.split(','))
    except subprocess.CalledProcessError as e:
        print(e.stdout,e.stderr,flush=True);raise
    rows=[list(map(int,q.split()))for q in u.splitlines()]
    h=rows.pop(0)
    print(s,h,rows[-1][:16],round(time.monotonic()-now,1),flush=True)
    return dict(key=s,source=a[2],header=h,rows=rows)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        a=build(Path(tmp))
        for s in sys.argv[1:]:
            w=trial(a,s)
            for q in w['rows']:
                if q[0]%4==0:print(' '.join(map(str,q[:14])))
~~~~~~

<a id="src-relay-inc"></a>
## relay.inc

[回到本节](README.md)

~~~~~~cpp
    void relay(int x,int f,int q,A p){
        // Position after the last player tick, before the next player's
        // tests. A rider can move even while in Dash. The later ClimbHop
        // read is after the ground test and before restoring wall speed.
        bool in=(x>=64&&x<=104+dist&&f>=69&&f<=124);
        if(!in&&!p.tow){
            bridge.add(adr(x,f,q),p);
            return;
        }
        if(in)p.heat=12;
        int direct=in?dx:0;
        // At the top even offer the entire distance to the leading
        // edge, without needing IsRiding / pre-drop exclusivity.
        if(!(mode&8192)&&in&&f<=72)direct=max(direct,100+dist-x);
        int lo=(in&&f>=72&&f<=74)?72:f;
        int hi=f+((in&&f<=75)?14:0);
        // The MoveV(1) part requires overlap with the moved car
        // one pixel higher, including near its underside.
        if(in)hi=max(hi,f+4);
        p.rx=p.lx=1000;
        if(in)p.cred=1000;
        for(int y=lo;y<=hi;y++){
            if(at(x,y).inside&&direct==0)continue;
            A a=p;
            if((mode&256)&&in&&y>=70&&y<=82)a.tow=1;
            int limit=min(HI,x+direct);
            bool ground=false;
            if(a.tow){
                for(int k=x;k<=limit;k++)if(at(k,y).ground)ground=true;
                if(ground){
                    a.grace=6;
                    if((p.clk&15)>=6)a.clk=normal(q)?28:(a.clk|16);
                }
                limit=min(HI,at(limit,y).xr);
                limit=min(limit,x+direct+dx);
            }
            for(int i=x;i<=limit;i++){
                if(at(i,y).inside)continue;
                bridge.add(adr(i,y,q),a);
            }
        }
    }
~~~~~~

<a id="src-rigfilm-py"></a>
## rigfilm.py

[回到本节](README.md)

~~~~~~python
"""Direct single-input coverage tests on our private chapter film, not seeds."""
import haul
from quay import *
import recheck
from run_reed import wslpath
film=recheck.films
def point(p,t,prev):
    a=recheck.state(p,t,prev[:23] if prev else None)
    x,y,q=a[1:4]
    active=0
    if prev is not None:
        k=prev[3]
        if prev[25]:active=prev[25]+1
        elif 3308<=x<=3340 and -2016<=y<=-1966 and (y==-2016 or k<2 or 43<=k<=48):active=1
    heat=math.ceil(max(0,p['liftSpeedTimer'])*60)
    # Only an actually moving, attached solid may advance the player.
    u,v=p['climbHopSolidPosition']
    follow=int(3312<=u<=3448 and v==-2016 and p['forceMoveXTimer']>0 and t>25)
    return a+[follow,heat,active]
def pull(p):
    d=film.D;src=d/'9.state';snap=read(src)
    record=read(d/'result.json');movie=ROOT/record['source']
    rows=film.rows_from_receipt(movie);w=read(d/'9.plan')['inputs'];raw=film.sim.expand(w)
    need(w in rows,'trunk')
    proof,=film.runs([dict(inputs=film.join(rows),time=True,stop_on_room=False,track=['ZipMover'])])
    start=snap['frame'];off=start-read(film.START)['frame']
    need(proof['stop']=='cutscene' and proof['events'][-1][1:]==['cutscene','end_city'] and
         proof['time']==2887*170000 and proof['times'][off-1]==1837*170000 and
         [i for i,k,v in proof['events']if k=='entered' and v=='9']==[start],'film')
    ref=next(e for e in snap['entities']if e['type']=='Celeste.Player')
    machine,=[m['f']['state']for m in ref['c']if m['type']=='Monocle.StateMachine']
    p0={**ref['f'],'StateMachine.State':machine}
    need(machine==0 and p0['Position']==[3276,-1913]and p0['movementCounter']==[0,0],'start')
    req=[];words=[]
    for i,b in enumerate(raw):
        t=proof['times'][off+i]//170000-1837
        if t==proof['times'][off+i-1]//170000-1837:continue
        branches=['','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
                  'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U','R,G,U']
        for j,e in enumerate(dict.fromkeys([b]+branches)):
            req.append(dict(inputs=film.sim.compress(raw[:i]+[e]),rows='last',player=True,time=True,stop_on_room=False))
            words.append((i,t,j))
    rr=film.runs([dict(state=wslpath(src))]+[dict(batch=req[i:i+96])for i in range(0,len(req),96)])[1:]
    hist=[point(p0,0,None)];sets=[[],[]];unique=set();opened=[];follow=[];ride=[];warm=[]
    for (i,t,j),a in zip(words,(k for v in rr for k in v['results']),strict=True):
        need(a['ok']and not a.get('warnings'),('probe',i,j))
        if not j:need(a['frames'][-1]==proof['frames'][off+i] and a['time']==170000*t,('trunk',t))
        if a['transitioning']:
            if not j:opened.append(t)
            continue
        if a['stop']=='death':continue
        need(a['stop']=='done'and a['time']==170000*t,('timing',t))
        b=hist[t-1];u=point(a['player'],t,b)
        if not j:
            need(len(hist)==t,'time');hist.append(u)
            if u[23]:follow.append([t,a['player']['climbHopSolidPosition']])
            if u[24]:ride.append(t)
            if u[25]:warm.append(t)
        v=[0,*b[1:]]
        key=tuple(v+u);unique.add(key)
        sets[int(t>=26)].extend([v,u])
    need(opened==[len(hist)] and len(hist)==91,'socket')
    meta=[]
    for i,r in enumerate(sets):
        f=p/('film'+str(i))
        f.write_bytes((''.join(' '.join(map(str,q))+'\n'for q in r)).encode('ascii'))
        meta.append([len(r)//2,sh(f)])
    return dict(sources=[sh(film.START),sh(src),sh(movie),sh(film.EXE)],sets=meta,unique=len(unique),roomPaid=len(hist),
                follow=follow,heat=ride,contact=warm)
def test(a,p,c,mode=8535628,neg=False):
    for i,name in enumerate(['film0','film1']):
        try:r=wsl(a[0],a[1],'I','97',str(mode),['0','26'][i],p/name)
        except subprocess.CalledProcessError as e:
            if neg:return e.stderr.strip()
            print(e.stderr.strip(),flush=True);raise
        need(r.split()==['1','tested',str(c['sets'][i][0])],'partial film')
    need(not neg,'missed challenge')
def calibrate(a,p,c):
    test(a,p,c)
    sign=test(a,p,c,15948,True)
    need('t=21 prev 60 132 35 now 58 130 35 after 442' in sign,'unconfirmed raw wall')
    # What happens if the car never wakes? Disable the movement response
    # in the source labels only; do not alter the expected X, V or stock.
    f=p/'film1';b=f.read_bytes();rows=f.read_text().splitlines()
    try:
        for i,r in enumerate(rows):
            u=r.split()
            if i%2==0:u[23:26]=['0','0','0']
            else:u[24:26]=['0','0']
            rows[i]=' '.join(u)
        f.write_bytes(('\n'.join(rows)+'\n').encode('ascii'))
        drop=test(a,p,c,8535628,True)
    finally:f.write_bytes(b)
    need('t=50 prev 100 101 36 now 101 101 2 after 530'in drop,'carrier counterexample')
    return dict(sign=sign,drop=drop)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        p=Path(tmp);a=haul.build(p)
        c=pull(p);print(c['sets'],c['unique'],c['follow'][:3],c['heat'][:2],c['contact'][:2],flush=True)
        print(calibrate(a,p,c))
~~~~~~

<a id="src-sensor-py"></a>
## sensor.py

[回到本节](README.md)

~~~~~~python
from quay import *
def generate(k):
    s=(T/'gantry.cpp').read_text(encoding='utf-8')
    s=s.replace('if(x>=3308&&x<=3340&&h>=1966&&h<=2016){','''int q=key/N;
        if(h>=1963 && (q<2||h>=2016||((x==3308||x==3340)&&h>=1966&&normal(q)&&rate(q)<=3))){''')
    s=s.replace('if(x==3340&&!g.front)','if(x>=3306&&x<=3342&&!g.front)')
    if k:s=s.replace('if(!r){','if(!r){')
    return s
def build(p):
    inc=p/'gantry.inc';inc.write_bytes(kernel().encode());e=p/'sensor'
    g=nine(p);f=p/'sensor.cpp';f.write_bytes(generate(0).encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',e,capture=False)
    return e,g,[sh(q)for q in (inc,g,f)]
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        a=build(Path(tmp))
        for s in sys.argv[1:]:trial(a,s)
~~~~~~

<a id="src-stepbill-py"></a>
## stepbill.py

[回到本节](README.md)

~~~~~~python
"""Backward 9b thresholds, cross-checked with forward integer operators."""
from crown import *
def unlift(y):
    return min(y,2118000) if y<=2121000 else y
def unface(y,w,snap):
    j=[y]
    if not w or y<=2126000:
        for p in plates:
            if y<=p+1000:
                j.append(max(p-19000,y-1000))
                if snap:j.append(max(p-6000,y-7000))
    return unlift(min(j))
def unstep(y,w,i):
    a=unlift(y)
    if i==4:
        u=min([a-3000]+[max(x-4000,a-4001)for x in steps if x+1000>=a])
    else:u=a-[3000,0,4001,4001][i]
    return unface(u,w,i in (3,4))
def choices(k):
    if k==0:return ((1,3),(12,3))
    if k<=10:return ((k+1,2),)
    if k==11:return ((11,0),(0,1))
    return (((11 if k==21 else k+1),4),)
def dual(w,through=33):
    v=[[goal]*22];tests=0
    for n in range(through):
        u=v[-1];z=[]
        for k in range(22):
            vv=[]
            for j,a in choices(k):
                h=unstep(u[j],w,a)
                need(move(w,a,h-1)<u[j]<=move(w,a,h),'inverse endpoint')
                tests+=1;vv.append(h)
            z.append(min(vv))
        need(all(x<=y for x,y in zip(z,u)),'longer horizon')
        v.append(z)
    return v,tests
def bands(values):
    out=[]
    for i,w in enumerate(values,2012):
        if out and out[-1][2]==w:out[-1][1]=i
        else:out.append([i,i,w])
    return out
def labels(w):
    back,n=dual(w)
    values=[]
    for x in range(2012,2064):
        row=[]
        for k in range(22):
            d=next((i for i,q in enumerate(back)if q[k]<=1000*x),34)
            t,_=flow(1000*x,w,(k,),33)
            need(d==t,('disagreement',w,x,k,d,t))
            row.append(min(d,33))
        values.append(row)
    return dict(west=w,need=back,tests=n,count=52*22,intervals=bands(values),peak=values[-1])
def lookup(b,k,x):
    need(0<=k<22 and x<=2063,'height')
    return next(prices[k]for a,z,prices in b['intervals']if a<=max(2012,x)<=z)
def charge(b,u):
    allmin=min(b['peak']);end=[]
    for j,row in enumerate(u):
        t=row[0]
        options=[[k,x,lookup(b,k,x)] for k,x in enumerate(row[15:37]) if x]
        if not options:continue
        p=min(a[-1]for a in options)
        end.append([t,p,t+p,options])
        if row[-1]:
            # Pre-horizontal overshoot may precede a later actual cut.
            break
    d=end[-1][0]+1
    lower=min(d+allmin,*[v[2]for v in end])
    return dict(sideMin=allmin,hands=end,rest=[d,allmin,d+allmin],joint=lower,
           separate=end[0][0]+allmin)
if __name__=='__main__':
    for w in (False,True):
        b=labels(w)
        print(w,b['tests'],len(b['intervals']),b['peak'])
        if (T/'run-live.json').exists():
            c=charge(b,read(T/'run-live.json')['rows'])
            print([(v[0],v[1],len(v[3]))for v in c['hands']],c['rest'],c['joint'])
~~~~~~

<a id="src-tally-py"></a>
## tally.py

[回到本节](README.md)

~~~~~~python
"""Complete ordinary, tape and return paths under signed-movement protection."""
from quay import *
import account,ledger,physical,crown,stepbill as inverse
for q in ledger,physical,crown,inverse:need(Path(q.__file__).resolve().parent==T,('import',q.__file__))
from account import sealclock
tags='live pre preR spawn static sign ungated extra'.split()
def inventory(a,v):
    need(set(v)==set(tags),'missing run')
    out={k:ledger.base(k,a,v[k])for k in tags}
    for tag,base,lim in [('live','pre',25),('spawn','preR',20)]:
        need(v[tag]['rows'][:lim]==v[base]['rows'],'premotion replay')
        r=out[base]
        need(r[1]==lim-6 and 0<r[8]<2006 and not r[7],'motion date')
    need(out['spawn'][0]==34 and not out['spawn'][7],'spawn opening')
    q=v['live']['rows']
    need(q[46][7]==47 and all(r[-1]==0 for r in q[:47]),'premature handoff')
    need([r[15:37]for r in q[-2:]]==[[0,0,2055]+[0]*8+[2054,0,2055]+[0]*8,[2059]*22],'upper socket')
    need(out['live'][14]==33 and out['live'][-1]==880,'follow setup')
    need(out['static'][7]==0 and out['sign'][7]==47 and out['ungated'][7]==46 and
         out['extra'][7]==46,'comparisons')
    return out
def paths(g):
    a=cert('spindle')['paths']
    need(['9','9c']in a['forbidden']and['9z','8b']in a['forbidden'],'gate history')
    need(sealclock.steps(g,'1','10')>=15 and sealclock.steps(g,'1','10a')>=15,'free reset')
    def walks(x,s):
        if x in ('10a','10'):return [[x]]
        return []if s==0 else [[x]+p for y in g[x] if y!='1' and [x,y]not in a['forbidden'] for p in walks(y,s-1)]
    short=walks('9',4)
    need(sorted(short)==sorted([p+[q]for q in ['10a','10']for p in [
       ['9','9b'],['9','8b','9','9b'],['9','9b','9','9b'],['9','9b','9c','9b']]]),'new bypass')
    # Any direct re-entry allowance: also let the player keep a hot
    # rise forever and skip paying the car's startup. 14 reads fail.
    u=[2063000]
    for i in range(14):u.append(crown.grant(crown.face(u[-1],False,True)+5000))
    need(u[-1]<crown.goal,'revisit')
    return dict(short=short,high=u,other=[4*37+min(15-2,28),4*37+min(47,28),5*37])
def leg(b,u):
    need(b['count']==52*22 and b['tests']==33*24,'phase range')
    hand=inverse.charge(b,u)
    age=30 if b['west'] else 28
    m=79 if b['west']else 77
    need(hand['sideMin']==age and hand['rest']==[49,age,m] and hand['joint']==m and
         [[q[0],q[1]]for q in hand['hands']]==[[47,age+2],[48,age+1]],'join')
    return hand
def prices(q,back,u,g):
    branch=paths(g)
    need(q['spawn'][0]==34 and not q['spawn'][7],'rebuild')
    need(2162000+6*4001<2187000 and 28-2+7==33,'recharge')
    # Separate prices for a prior 9 reset and a reset in both rooms;
    # keep the older 21 for a cold first arrival in 9b in this case.
    alt=branch['other']+[28+35-2+21-2+80,2*(28-2)+35+7+80]
    need(min(alt)>=159,'cheap alternatives')
    transfers=[leg(z,u)for z in back]
    amounts=[min(h['joint']+80,*alt) for h in transfers]
    b=cert('thimble')['bill']
    need([b['first6'],b['first9'],b['lower'],b['west']]==[610,1213,1842,1967] and cert('flume')['bill']['mid']==603,'early prices')
    tail=[min(b['tail'][k])for k in ('E','W')]
    fork=[b['first9']+k for k in amounts]
    late=[k+w for k,w in zip(amounts,tail)]
    E,W=[k+w for k,w in zip(fork,tail)]
    need(amounts==[157,159] and tail==[487,608]and fork==[1370,1372]and [E,W]==[1857,1980],'sum')
    return dict(first6=610,first9=1213,branches=branch,bypass=alt,transfers=transfers,segment=amounts,
                after9=late,tail=tail,fork=fork,lower=E,west=W,ms=17*E,westMs=17*W,
                upper=2887,gap=2887-E,optimal=False)
def windows(b):
    z=cert('sieve')['windows']
    need(sealclock.limits()==z and b['west']<=z['uniform']==2192,'ordinary')
    f=cert('flume')['lateWindow']
    need(f['throughFirst11EastOnly']==2192 and f['head']==[0,557,1113] and f['tail']==[1025,504,0] and
         f['cameras']==[222,259,407],'late history')
    late=[sealclock.peak(s,2192+20-x-y-d)for s,x,y,d in zip(z['seeds'],f['head'],f['tail'],f['cameras'])]
    need(late==f['checks']and all(r[-1]>0 for r in late),'late window')
    early=[b['fork'][1]-1-15*37+20,b['lower']-1-15*37-484+20,b['west']-1-17*37-484+20,
           b['west']-1-17*37-148-345+20]
    need(cert('passage')['bill']['E'][2]==484,'old tape')
    pe=[sealclock.peak(900,x)for x in early]
    need(all(t[-1]>0 for t in pe),'early sign')
    # Intentionally inadequate coarser bound: retain the counterexample.
    bad=sealclock.peak(900,b['west']-1-26*37-30+20)
    need(bad[-1]<0,'revisit failure')
    result=ROOT/'fork1/race_resume/result.json';u=read(result)
    need(sh(result)==cert('thimble')['clocks']['official'] and [u[k]for k in
         ('map','side','slot','completed','recorded_from_start','valid','native_ticks_100ns','paid_game_ticks')]==
         ['Celeste/1-ForsakenCity','A',14,True,True,True,490790000,2887],'official run')
    return dict(ordinary=z['checks'],late=late,early=pe,weak=bad,official=sh(result))
def prior(b,groups,g):
    # Prefix-level implications subject to the same source assumptions
    # as the parent contracts. This calendar does not recognize a match.
    after=b['after9']
    path=sealclock.steps
    count=[path(g,'9',x)+path(g,x,'end')for x in ('10a','10')]
    need(count==[6,8],'cut doors')
    dates=[[2887-n,sealclock.peak(1201000,n-1+20-c*37)]for n,c in zip(after,count)]
    need(all(z[-1]>0 for x,z in dates),'local sign')
    s=cert('sieve')['relation'];f=cert('flume')['strict']
    need(s['strictFromW']==1979 and s['total']==f['offers']==1450 and s['strictAtPrevious']==1443 and
        cert('keystone')['prices']['WtoE']==121,'donor conditions')
    # Once the W date is implied the last E must cost at least 2100.
    # Protect the window to that E separately for earlier starts.
    margins=[]
    for n,v,d in [('first9',b['segment'][1],2),('first6',603+b['segment'][1],9),
             ('atDrop',f['strict'][1][2]+b['segment'][1],8)]:
        t=1979-v
        guard=sealclock.peak(1201000,2099-t-37*d+20)
        need(guard[-1]>0,'early replacement range')
        margins.append([n,t,v,guard])
    # The first6/drop deductions can keep the parents' numeric filters,
    # even in case the longer permission window itself is unsafe.
    p=groups[1];stamp=min(inverse.lookup(p,k,2044) for k in range(22))
    need(stamp==33 and 40+33<=2*37,'9b price')
    return dict(history='first ordinary cut with verified source magnitudes <= 1000000, see text',
         dates=dates,matchedOnly=margins,earliestFrom1968=1968+stamp+40+121,
         savingFrom1968=1968+stamp+40+121-2099,savingFrom1837=1837+b['segment'][1]+121-2099)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as d:
        a=ledger.build(Path(d));v={k:read(ledger.dest(k))for k in tags}
    bks=[inverse.labels(w) for w in (False,True)]
    g=cert('bubblegate')['cut']['adj']
    b=prices(inventory(a,v),bks,v['live']['rows'],g)
    print(b['segment'],b['fork'],windows(b))
    print(prior(b,bks,g))
~~~~~~
