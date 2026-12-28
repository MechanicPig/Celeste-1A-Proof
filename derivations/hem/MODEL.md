# hem · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Hem.lean](Hem.lean)

- [divided.py](#src-divided-py)
- [draw10.py](#src-draw10-py)
- [driver.cpp](#src-driver-cpp)
- [float10.py](#src-float10-py)
- [gem.py](#src-gem-py)
- [hemline.py](#src-hemline-py)
- [joins10.py](#src-joins10-py)
- [ladder.py](#src-ladder-py)
- [ledger10.py](#src-ledger10-py)
- [Logic.lean](#src-logic-lean)
- [samples10.py](#src-samples10-py)
- [shuttle.py](#src-shuttle-py)
- [spool.py](#src-spool-py)
- [turn.inc](#src-turn-inc)
- [verify_hem.py](#src-verify-hem-py)
- [warm.inc](#src-warm-inc)
- [weave.py](#src-weave-py)

<a id="src-divided-py"></a>
## divided.py

[回到本节](README.md)

~~~~~~python
"""Two 9b price tables. This split concerns the two sides of a *pillar*
inside 9b, not the two level exits. All tariffs here target the E exit."""
from ledger10 import *
import terms3
from junction import tally
from functools import lru_cache
cr=tally.crown
G9=P/'gantry'
H=2187000
board0=(2040000,2088000,2104000,2128000,2160000)
def boards(i):
    return [b for b in board0 if not(i==1 and b==2104000)]
def trigger(i,b):
    if i==0 and b==2128000:return 2118000
    return b-16000
def touch(i,snap,y):
    h=cr.grant(y);v=h
    for b in boards(i):
        if h>=trigger(i,b):v=max(v,min(b+1000,h+1000))
        if snap and h>=b-6000:v=max(v,min(b+1000,h+7000))
    return v
@lru_cache(None)
def step(i,act,h):
    b=touch(i,act in (3,4),h)
    return cr.grant(cr.terrace(b) if act==4 else b+[3000,0,4001,4001][act])
def back(i,a,h):
    x,y=0,h
    while x<y:
        m=(x+y)//2
        if step(i,a,m)>=h:y=m
        else:x=m+1
    need(x>0 and step(i,a,x-1)<h<=step(i,a,x),'dual threshold')
    return x
def dual(i,keys):
    r=[[H]*22];n=0
    for j in range(33):
        rows=[[back(i,a,r[-1][k])for k,a in ee]for ee in keys]
        n+=sum(len(y)for y in rows)
        r.append(list(map(min,rows)))
    return r,n
def forward(i,k,h):
    # Independent from the inversion, including the edge labels.
    old={k:h}
    for t in range(1,34):
        new={}
        for k,y in old.items():
            for j,_,a,_ in cr.edges(k,1,False):
                u=step(i,a,y)
                if u>=H:return t
                new[j]=max(new.get(j,0),u)
        old=new
    return 34
def survey(i):
    r,n=dual(i,[tally.inverse.choices(j)for j in range(22)])
    values=[]
    for h in range(2012,2064):
        v=[]
        for k in range(22):
            t=forward(i,k,h*1000);v.append(t)
            need(t==next((j for j,y in enumerate(r)if y[k]<=h*1000),34),'inverse')
        values.append(v)
    return dict(need=r,cells=52*22,tests=n,bands=tally.inverse.bands(values),peak=values[-1])

def moments(left,right):
    data=cert('lock12')['replacement']
    # The inherited envelope is checked against the repaired first two days.
    gap=read(P/'beam3/repair9-drive.json')['rows']
    full=[0,0,2055]+[0]*8+[2054,0,2055]+[0]*8
    need(data and gap[46][15:37]==[0]*11+[2053]+[0]*10 and not any(row[7]for row in gap[:46])
         and not any(row[37]for row in gap[:47])and gap[47][37]==92
         and gap[47][15:37]==[2058]*22,'repaired days')
    days=[full,[2059]*22,[2063]*22]
    need(all(u<=v for r,x in zip(gap[-2:],days[:2])for u,v in zip(r[15:37],x,strict=True)),'days')
    def dates(d):
        return [min(next((j for j,y in enumerate(d['need'])if y[k]<=h*1000),34)
                    for k,h in enumerate(a)if h) for a in days]
    price=[dates(v)for v in [left,right]]
    need(price==[[31,30,29],[32,30,29]],'direct')
    wide=survey(2)
    fullValue=dates(wide)
    need(fullValue==[30,29,28],'both slats')
    # Keep the wider allowance above for the direct proof. Show the actual
    # handoff from the ground-normalized run as a separate control.
    larger=days
    days=[r[15:37]for r in gap[-2:]]+[larger[-1]]
    return dict(heights=larger,lower=price,together=fullValue,actual=days,
                actualPrice=[dates(v)for v in (left,right,wide)])
def guard(F,rs):
    # USABLE feet are integers; height 6 is already sufficient for rejection.
    from config import box
    e=rs['9b']['entities']
    boards=sorted([v['x'],-v['y'],v['width']]for v in e if v['type']=='jumpThru')
    need(boards==[[3608,2040,24],[3648,2088,24],[3808,2160,24],[3832,2104,8],
                  [3848,2088,8],[3848,2128,16]],'slope')
    sealed=box(3840,-2128,8,40)
    need(not (sealed-F),'divider')
    barrier=0
    for h in (6,11):
        for x in range(3837,3852):
            for y in range(2083,2128):
                need(sealed&box(x-4,-y-h,8,h),'window')
                barrier+=1
    need(3848-3>3832+8+3 and 3852-3836>5 and
         2082+5+1<=2104-16 and 2128-8>=2118,'separation')
    need(2104+1<2128-16 and 2118<=2128-6,'later bonus')
    need(11+5==16 and 2+1<=3,'drift')
    # Check all exposed tops and the original independent push calculation.
    need(cr.plates==list(board0)and tally.physical.shape()==cert('gantry')['physical'],'parent room')
    return dict(boards=boards,cells=barrier,below=2088000,above=2118000)
def book():
    _,rs,_,F=loom.atlas()
    guard0=guard(F,rs)
    a=survey(0);b=survey(1)
    price=moments(a,b)
    return dict(geometry=guard0,left=a,right=b,pair=price)
if __name__=='__main__':
    y=book()
    print([len(y[k]['bands'])for k in ['left','right']],y['pair'])
~~~~~~

<a id="src-draw10-py"></a>
## draw10.py

[回到本节](README.md)

~~~~~~python
"""C# controls, using the historical prefix generator on this machine."""
from spool import *
import loomfilm as LF
from collections import Counter
normal=LF.point
def extended(p,t,prev):
    row=normal(p,t,prev)
    u,v=p['DashDir'];vx,vy=p['Speed']
    k=0
    if 25<=row[3]<=34:
        need(v>=0 and vy>=0,'lower or flat')
        if v>0:
            if u:
                k=1
                need(169<=vy<=170,'diagonal')
            else:
                k=2
                need(vx==0,'down')
        else:need(vy==0,'horizontal')
    return [*row,k]
def specimen(p):
    LF.point=extended
    try:f,c=LF.make(p)
    finally:LF.point=normal
    pairs=f.read_text().splitlines()
    raw=''.join(z.rsplit(' ',1)[0]+'\n'for z in pairs)
    import hashlib
    c['old']=hashlib.sha256(raw.encode()).hexdigest()
    u=[list(map(int,z.split()))for z in pairs]
    c['lanes']=dict(sorted(Counter(str(r[-1])+str(j[-1])for r,j in zip(u[::2],u[1::2])).items()))
    return f,c

def controls(a,f,c):
    b=f.read_text().splitlines()
    src=b[44].split();v=b[45].split()
    # Audit the broken offset before applying the correct condition.
    need((len(src),src[3],src[22],src[24],src[-1],v[3])==(26,'24','0','834','0','24'),'first witness')
    need(src[-1]!='834','new field would hide old projection failure')
    LF.probe(a,f,c)
    v[3]='52';v[22]=v[11];v[11]='0'
    b[45]=' '.join(v)
    bad=f.with_suffix('.slot')
    bad.write_bytes(('\n'.join(b)+'\n').encode('ascii'))
    err=LF.probe(a,bad,c,8)
    need(err and 't=2 prev 146 216 24 now 149 214 52 after 22'in err,'wrong-slot check')
    r=LF.probe(a,f,c,4)
    need(r and 't=50 prev 243 113 23 now 245 110 24 after 1066' in r,'pickup order')
    first=LF.probe(a,f,c,2)
    need(first and 't=117 prev 84 133 1 now 86 131 36 after 2547' in first,'raw sign check')
    lines=f.read_text().splitlines()
    for n,t,_,vx,stored,boost,direction,old,wait in c['dead']:
        need(vx*stored<0 and (boost<=0 or direction!=old or direction*stored<0),'refund')
        k=2*n+1;u=lines[k].split()
        need(int(u[0])==t and t>10,'date')
        for i in (6,7,13,14,15,16,17,18):u[i]='0'
        lines[k]=' '.join(u)
    g=f.with_suffix('.claimable')
    g.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    LF.probe(a,g,c,0)
    return dict(rawMiss=first.splitlines()[0],claimable=sh(g),pickup=r.splitlines()[0],wrongField=err.splitlines()[0])

def check(a,p):
    f,c=specimen(p)
    print(c['pairs'],c['lanes'],c['old'],flush=True)
    old=cert('thimble')['checks']
    need(all(c[k if k!='sha' else 'old']==v for k,v in old.items()),'preserve controls')
    b=controls(a,f,c)
    return dict(replay=c,negative=b)

if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=H10)as d:
        p=Path(d)
        a=build10(p,three())
        print(check(a,p)['negative'])
~~~~~~

<a id="src-driver-cpp"></a>
## driver.cpp

[回到本节](README.md)

~~~~~~cpp
#include "warp.inc"
struct Observer{
    int t=0,first=0,high=0,crown=0,xmin=9988,xmax=0,north=0,top=0,shaft=0,gate=0,limit=0;
    int stock=0,cast=0,maxVy=0,upper=0;
    long long keys=0;
} m0;
static bool hit(int stage,int key,A p){
    if(stage||!m0.t)return false;
    int x=key%W+3672,y=key/W%Y-2416,q=key/N;
    m0.xmax=max(x,m0.xmax);
    m0.north=max(-y,m0.north);
    if(y<=-2343&&!m0.high)m0.high=m0.t;
    if(y<=-2339&&x<=3828&&!m0.crown)m0.crown=m0.t;
    if(m0.crown&&y>-2296)m0.xmin=min(m0.xmin,x);
    if(x>3744&&m0.limit>0&&m0.t>m0.limit-46)return true;
    if(x<=3744){
        m0.shaft=max(-y,m0.shaft);
        if(y<=-2320&&!m0.gate)m0.gate=m0.t;
        if(m0.first&&m0.t>m0.first)return false;
        if(!m0.first)m0.first=m0.t;
        m0.top=max(m0.top,-y);
        m0.upper=max(m0.upper,-y*1000+int(p.cred)-500);
        if(stock(q)||p.clk>=16)m0.stock=max(m0.stock,-y);
        if(up(q)||q==2)m0.cast++;
        m0.keys++;
        return !m0.limit;
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5||argc==6,"grid lane mode through [file]");
    ifstream src(argv[1]);Map m;m.read(src);
    int through=atoi(argv[4]),mode=atoi(argv[3]);char k=argv[2][0];
    require(through>0&&through<=150&&m.bx==3672&&m.by==-2416&&mode>=0&&mode<=9,"grid");
    if(mode>=5)m0.limit=(mode==9||mode==6?-1:through);
    require(k=='I'||k=='R'||k=='A'||k=='U',"source");
    auto ptr=make_unique<Game>(m,through,32+(mode==1?16:0)+(k=='R'?0:256)+(mode==3?128:0)+(mode==4?512:0));
    Game& g=*ptr;
    if(mode==7||mode==8)g.mode|=131072|8388608;
    g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        g.mode|=(mode==1?2097152:0);
        if(mode==4)g.mode=(32|256|131072|8388608|4096);
        ifstream test(argv[5]);require(bool(test),"specimens");g.probes(test);
        require(test.eof(),"partial probes");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=(mode>=2&&mode!=6&&mode!=8);
    A a{};a.rx=a.lx=a.cred=a.down=500;a.clk=1;a.lease=12;
    if(k=='R'){
        a.clk=12;g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        if(k!='U')a.attack=18;
        if(k!='A'){a.saveR(INF);a.saveL(INF);}
        for(int x=m.left;x<=m.right;x++)g.start.add(adr(x,m.foot,36),a);
    }
    vector<array<int,15>> out;
    while(g.tick<through&&!g.won&&(!m0.first||m0.limit)){
        m0.t=g.tick+1;
        g.advance();require(!g.won||m0.limit,"reached directly");
        out.push_back({g.tick,m0.xmax,m0.north,m0.high,m0.crown,m0.xmin,m0.first,m0.top,m0.upper,m0.stock,m0.cast,int(g.start.list.size()),m0.shaft,m0.gate,int(g.won)});
    }
    cout<<int(k)<<" "<<mode<<" "<<through<<" "<<g.rows<<" "<<m0.keys<<endl;
    for(auto &v:out){for(int x:v)cout<<x<<' ';cout<<endl;}
}
~~~~~~

<a id="src-float10-py"></a>
## float10.py

[回到本节](README.md)

~~~~~~python
"""Ordinary coasting: preserve which side a refund may still push toward."""
from spool import *
def drive(args='xLhm',opt=''):
    s=three(args)
    def rep(a,b,n=1):
        nonlocal s
        need(s.count(a)==n,('float',a,s.count(a)))
        s=s.replace(a,b)
    rep('leg,pad[5]','leg,kickR,kickL,pad[3]')
    rep('start.add(old,pre);advance();', 'pre.kickR=pre.kickL=1;start.add(old,pre);advance();')
    rep('v.grace=last;', '''if(active)v.kickR=v.kickL=0;
        v.grace=last;''')
    rep('A c=v;c.fall=0;c.clk=1;', 'A c=v;c.kickR=c.kickL=0;c.fall=0;c.clk=1;')
    rep('if(!active&&charge&&ago==11){','''if(!active&&charge&&ago==11){''')
    rep('A z=c;\n            if(up(source)', '''A z=c;
            auto pace=[](int x,bool old){
                // Either a kick, or self movement through an actual
                // acceleration; a 1.201 factor may have been prepaid.
                return max(old?157:0, max(x-4,min(109,x+21)));
            };
            if(!active){
                z.r=pace(v.r,p.kickR);z.l=pace(v.l,p.kickL);
                if(kNear(source)&&a.near)z.kickR=z.kickL=1;
            }
            if(up(source)''')
    rep('if(kNear(source)', 'if(rate(source)<=3')
    rep('A h=z;h.r=h.l=160;', 'A h=z;h.kickR=h.kickL=1;h.r=h.l=160;')
    rep('z.hot=18;', 'z.kickR=z.kickL=0;z.hot=18;')
    # Also keep any earlier hop for a climb jump with no new impulse.
    rep('z.fall=0;z.hot=z.grace', '''z.fall=0;z.kickR|=canL||align;z.kickL|=canR||align;z.hot=z.grace''')
    rep('z.down=1000;\n            for(int i=1;', 'z.down=1000;z.kickR=z.kickL=1;\n            for(int i=1;')
    if 'a'in opt:
        rep('if(canL||canR||launch||align){','if((canL||canR||launch||align)&&!(up(source)||(stuck(source)&&source<69))){')
    if 'j'in opt:
        rep('int fixed=(active&&launch?260:205);','int fixed=(active&&launch?260:0);')
        for d,a,b in [('r','R','L'),('l','L','R')]:
            rep('z.'+d+'=cap(max(fixed,int(v.'+d+')-base+(((!active&&grace)||can'+a+'||align)?49:0)));',
            'z.'+d+'=cap(max({fixed, (can'+b+'||align||p.kick'+a+')?157:0, ((!active&&grace)||can'+a+'||align)?max(205,int(v.'+d+')-base+49):int(v.'+d+')-base}));')
    if 'b'in opt:
        # Strong carry never has a free reset after a pure-up wallbounce.
        rep('if(p.hot){', 'if(p.hot){')
        rep('if(!active){\n                z.r=pace', 'if(!active){\n                z.r=pace')
    return s
def driver():
    return (T/'loom.cpp').read_text(encoding='utf8').replace('a.lease=12;', 'a.lease=12;a.kickR=a.kickL=1;')
if __name__=='__main__':
    probe(sys.argv[2:],drive(opt=sys.argv[1]),driver())
~~~~~~

<a id="src-gem-py"></a>
## gem.py

[回到本节](README.md)

~~~~~~python
from spool import *
def once(opts='xLhm'):
    s=three(opts)
    def rep(a,b,n=1):
        nonlocal s
        need(s.count(a)==n,('gem',a,s.count(a)))
        s=s.replace(a,b)
    rep('leg,pad[5]','leg,gem,pad[4]')
    rep('if(!(mode&4096)&&abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302){', '''if(!(mode&4096)&&p.gem&&abs(x+m.bx-3928)<=11&&f+m.by>=-2325&&f+m.by<=-2302
           &&!(stock(q)||p.clk>=16)){
            A u=p;u.gem=0;
            submit(x,f,q,u);
            p.gem=0;''')
    rep('if((mode&2)||(abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302))charge=true;', 'if(mode&2)charge=true;')
    rep('start.add(old,pre);advance();', 'pre.gem=1;start.add(old,pre);advance();')
    return s
def base():
    s=(T/'loom.cpp').read_text(encoding='utf8')
    return s.replace('a.lease=12;', 'a.lease=12;a.gem=1;')
if __name__=='__main__':
    probe(sys.argv[2:],once(sys.argv[1]),base())
~~~~~~

<a id="src-hemline-py"></a>
## hemline.py

[回到本节](README.md)

~~~~~~python
"""First east entry. Re-use the Thimble projection including both Y credits."""
from pathlib import Path
import sys
H10=Path(__file__).resolve().parent
sys.path.insert(0,str(H10.parent/'beam3'))
from girder import *
sys.path.insert(0,str(P/'thimble'))
import loom
T=loom.T

def stitch(opts='gwfhdcb'):
    s=loom.kernel()
    def edit(x,y):
        nonlocal s
        need(s.count(x)==1,'ten kernel '+x[:43])
        s=s.replace(x,y)
    edit('bool barb=false,edge=false,','bool barb=false;bool edge=false,')
    edit('arc++;if(hit(stage,key,p))return;', 'if(hit(stage,key,p))return;\n        arc++;')
    edit('corrected.rx=corrected.lx=corrected.down=1000;', 'corrected.down=1000;\n            corrected.rx=corrected.lx=1000;')
    edit('if(diag(source)){b.fall=240;plan(x,f,source+1+12,b);}', 'b.fall=240;if(diag(source))plan(x,f,source+1+12,b);')
    edit('A z=v;z.r=z.l=205;z.rx=z.lx=z.down=1000;\n', 'A z=v;z.r=z.l=205;z.rx=z.lx=1000;\n            z.down=1000;\n')
    s=settle(adapt(s,opts))
    if 'd' in opts:edit('            b.fall=240;\n','')
    return s

def build10(p,s=None,main=None):
    inc=p/'warp.inc'
    inc.write_bytes((s or stitch()).encode())
    exe=p/'loom';g=loom.ten(p)
    f=p/'beam.cpp'
    f.write_bytes((main or (T/'loom.cpp').read_text(encoding='utf8')).encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',exe,capture=False)
    return exe,g,[sh(k) for k in [inc,g,f]]
def probe(keys,s=None,main=None,n=3):
    with tempfile.TemporaryDirectory(dir=H10)as d:
        a=build10(Path(d),s,main)
        def job(k):
            z=loom.trial(a,k)
            print(k,z['rows'][-3:],flush=True)
            return z
        with ThreadPoolExecutor(n)as pool:
            return list(pool.map(job,keys))
if __name__=='__main__':probe(sys.argv[1:])
~~~~~~

<a id="src-joins10-py"></a>
## joins10.py

[回到本节](README.md)

~~~~~~python
"""The route partition is priced jointly. Unknown last lift is never
discarded on a detour. All numbers are lower bounds, not candidates."""
from divided import *
import struct,subprocess,copy,hashlib
from config import atlas,box
def digest(x):
    return hashlib.sha256(x).hexdigest()
def provenance():
    a=cert('beam3')
    need(terms3.lineage()==a['parents'],'ancestry')
    for k,v in a['files'].items():need(sh(D3/k)==v,'beam '+k)
    need(terms3.safety(a['bill'])==a['safety'],'earlier timing')
    def ancestor(folder,expr):
        s=subprocess.check_output([sys.executable,'-c','import json;'+expr],cwd=P/folder,timeout=80)
        return json.loads(s)
    u=ancestor('thimble','import lintel; print(json.dumps(lintel.system()))')
    need(u==cert('thimble')['geometry'],'ten walls')
    a9=cert('lock12')['replacement']['price']
    need(a9['bound']==[157,159]and a9['upper']==[
        [0,0,2055]+[0]*8+[2054,0,2055]+[0]*8,[2059]*22],'transfer interface')
    for k in ['drive','return']:
        v=read(D3/('repair9-'+k+'.json'))
        u=read(terms3.reprice9.curve9.name9(k))
        need(v['header']==u['header']and v['rows']==u['rows'],'9 repair')
    return {**a['parents'],'beam3':sh(D3/'certificate.json')}

def mechanics():
    kb=terms3.aq.spill.portals.rails.KB
    for k,v in cert('switchback')['physics']['sources'].items():
        need(sh(kb/(k+'.cs'))==v,'source '+k)
    # Anchor order matters. The inspected files are identity checks on the
    # manual source argument, not a substitute for it.
    groups={
      'Actor':['public float LiftSpeedGraceTime = 0.16f;', 'lastLiftSpeed = value;',
               'liftSpeedTimer = LiftSpeedGraceTime;', 'public override void Update()',
               'LiftSpeed = Vector2.Zero;', 'liftSpeedTimer -= Engine.DeltaTime;',
               'if (liftSpeedTimer <= 0f)','lastLiftSpeed = Vector2.Zero;'],
      'Player':['public override void Update()', 'wallSpeedRetentionTimer > 0f','base.Update();',
                'MoveV(-40f * Engine.DeltaTime);','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
                'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);',
                'public void BeforeUpTransition()', 'private void WallJump(int dir)',
                'LiftSpeed = solid.LiftSpeed;', 'private void OnCollideH(CollisionData data)',
                'if (Speed.Y == 0f && Speed.X != 0f)','wallSpeedRetentionTimer = 0.06f;',
                'dashAttackTimer = 0f;', 'private void OnCollideV(CollisionData data)',
                'if (DashDir.X != 0f && DashDir.Y > 0f && Speed.Y > 0f)',
                'DashDir.Y = 0f;', 'Speed.X *= 1.2f;', 'private void NormalEnd()',
                'wallSpeedRetentionTimer = 0f;', 'private void ClimbBegin()', 'Speed.Y *= 0.2f;',
                'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;', 'private void DashBegin()',
                'Speed = Vector2.Zero;', 'private int DashUpdate()', 'if (Math.Abs(DashDir.Y) < 0.1f)',
                'Bottom - entity.Top <= 6f', 'Vector2 speed = value * 240f;', 'DashDir = value',
                'if (onGround && DashDir.X != 0f && DashDir.Y > 0f && Speed.Y > 0f',
                'DashDir.Y = 0f;', 'Speed.X *= 1.2f;', 'yield return 0.15f;',
                'if (DashDir.Y <= 0f)', 'Speed = DashDir * 160f;'],
      'Solid':['public override void MoveHExact(int move)','GetRiders();','X += move;',
               'entity.SquishCallback','entity.LiftSpeed = LiftSpeed;','else if (riders.Contains(entity))',
               'entity.LiftSpeed = LiftSpeed;'],
      'JumpThru':['new Hitbox(width, 5f)']
    }
    out={}
    for k,t in groups.items():
        f=kb/(k+'.cs')
        out[k]=[sh(f),terms3.pl.order(f.read_text(encoding='utf-8-sig'),t)]
    return out
def dry(car):
    _,r,_,F=atlas()
    e=r['9b']['entities']
    need([v['type']for v in e].count('zipMover')==1 and
         not set(('spring','fallingBlock','dreamBlock'))&{v['type']for v in e},'vertical mover')
    u=next(v for v in e if v['type']=='zipMover')
    need([u['x'],u['y'],u['width'],u['height'],u['nodes']]==[3576,-2120,24,32,[[3640,-2120]]],'stroke')
    need(car==2134000 and 2126000+7000+1<=car and 2129000+4001<=car,'last receipt')
    need([b for b in cr.plates if b+1000>car]==[2160000],'upper slat')
    cells=[car]
    for i in range(12):
        h=max(car,cells[-1])
        if h>=2141000:h=max(h,min(2161000,h+(7000 if h>=2154000 else 1000)))
        cells.append(h+4001)
    need(cells[-2]==2185006<H<=cells[-1],'freshness')
    f=lambda x:struct.unpack('f',struct.pack('f',x))[0]
    a=[f(0.16)];dt=f(float(cert('landmarks')['source']['unitDelta']))
    for i in range(10):a.append(f(a[-1]-dt))
    need(a[-1]<0<a[-2] and len(cells)-3==10,'timer')
    rs=cert('turngate')['oldLift']
    need(rs['bodyUntilUpAtLeast']==8 and rs['wholeDecrementsEvenGivingEdges']==10,'general arrival')
    return dict(upper=cells,grace=a,old=rs['optimisticFeet'])

def prices10(v):
    validated={}
    with tempfile.TemporaryDirectory(dir=H10)as t:
        grid=sh(loom.ten(Path(t)))
        need(grid==read(T/'log-I9127.json')['source'][1],'same 10a')
    for k in cases:
        a=[digest(source(k).encode()),grid,digest(runner().encode())]
        c=shape(k,v[k],(None,None,a))
        validated[k]=dict(cut=c,expanded=v[k]['header'][3],firstWrites=v[k]['header'][4],
                          before=v[k]['rows'][-2][12])
    need({k:x['cut'] for k,x in validated.items()}=={
        'attack':[50,69,90,106,139],'until138':[50,69,90,106,0],
        'wall':[49,69,89,105,138],'large':[46,65,85,101,134],
        'throughA':[50,69,90,106,139],'throughW':[49,69,89,105,138],
        'throughI':[46,65,85,101,134],
        'checkA':[50,69,89,105,138],'checkW':[49,69,89,105,138],
        'checkI':[46,65,85,101,134],'open':[47,67,87,103,136],
        'mixed':[47,65,84,100,133],'freePlate':[49,67,87,103,136],
        'unbucketed':[49,69,88,104,137]},'events')
    # Filter for 138 starts only at t=93. Keep the failing horizon as
    # a separate experiment, checked up to and including its last day.
    need(v['until138']['rows'][:92]==v['attack']['rows'][:92]and
         v['until138']['rows'][92]!=v['attack']['rows'][92],'shaft cut')
    for k,d in [('attack','throughA'),('wall','throughW'),('large','throughI')]:
        last=v[k]['header'][2]-46
        need(v[d]['rows'][:last]==v[k]['rows'][:last]and v[d]['header'][1]==9
            and v[d]['header'][3]>v[k]['header'][3],'all layers')
    return validated
def loops():
    g=cert('bubblegate')['cut']['adj']
    a=tally.paths(g)
    need(a==cert('gantry')['bill']['branches']and a['other']==[161,176,185],'cycles')
    # The first 9b stay from 9 need only pay 16-2. Charge also in
    # cases where 9 might no longer have its original entrance.
    hi=[2063000]
    for _ in range(15):
        h=cr.face(hi[-1],False,True)
        hi.append(cr.grant(h+5000))
    need(hi[:15]==a['high'] and hi[-1]==2166000<H,'long approach')
    side=min(37*4+16-2,*a['other'][1:])
    need(side==162,'alternate')
    # If 10a has already been entered, count ordinary exit and return
    # separately from the price of its final stay.
    need(g['10a']==['1','10','11:E','9b','9c']and '10a'in g['9b'],'east mask')
    old=cert('returngate')['bill']
    need(old['wide']==102 and old['from12ToEnd']==104,'last stay')
    alt=min(2*40,3*37)+old['wide']
    reload=cert('thimble')['bill']['legs']['reset']
    need(reload==28-2+76+45+40 and alt==182,'resets')
    return dict(routes=a['short'],caps=hi,nontrunk=side,retreat=alt,reload=reload)
def amount(z,r,u):
    parent=cert('beam3')['bill'];p=cert('lock12')['bill']
    need(parent['first9']==1281 and parent['segment']==[157,159]and
         parent['upper']==2887 and p['tape']==135 and p['E']==[506,537,521]
         and [p['main'],p['retreat']]==[292,293],'inherited fees')
    joint=min(i+47+j for b in z['pair']['lower']for i,j in enumerate(b))
    need(joint==78,'two rooms')
    direct=min(80+joint,160,174) # resets in 9 and/or 9b; 47+33+80=160
    need(cert('gantry')['bill']['bypass'][-2:]==[160,174],'spawn')
    other=u['nontrunk']
    def pay(k):return min(r[k]['cut'][-1]+40,u['retreat'],u['reload'])
    charge=[pay(k)for k in ('throughA','throughW','throughI')]
    need(charge==[179,178,174],'admissions')
    E=[direct+min(charge[:2]),other+charge[2]]
    need(E==[336,336],'pair')
    e=min(direct,other)
    east=[min(E)+min(p['main'],p['retreat'])+47,min(E)+370,e+521]
    west=[121+min(charge[2]+292+47,charge[2]+370,521),135+148+345]
    c=parent['first9']
    x=c+min(east);y=c+159+min(west)
    need([x,y]==[1956,2068],'total')
    return dict(first6=parent['first6'],mid=parent['mid'],first9=c,segment=[e,159],fork=[c+e,c+159],
                upper=parent['upper'],through11=E,prices=charge,east=east,westWays=west,
                after9=[min(east),159+min(west)],lower=x,west=y,ms=x*17,westMs=17*y,gap=2887-x,optimal=False)
def safety(b):
    x=tally.windows(b)
    need([u[0]for u in x['early']]==[904,936,974,965],'windows')
    return x
if __name__=='__main__':
    print(len(provenance()),len(mechanics()),dry(2134000)['upper'])
    b=amount(book(),prices10({k:read(path10(k))for k in cases}),loops()); print(b,safety(b)['early'])
~~~~~~

<a id="src-ladder-py"></a>
## ladder.py

[回到本节](README.md)

~~~~~~python
"""Two disjunctive exact-integer certificates, with independent Lean kernel checks."""
from divided import *
def module(z):
    s=(G9/'Kernel.lean').read_text(encoding='utf8').replace('namespace Gantry','namespace Hem')
    # true = early eastern board; false = no *early* eastern board.
    # The exception tests the board height, never the represented state.
    s=s.replace('def perks (h', '''def foot (e : Bool) (s : Nat) :=
  if !e && s == 2128000 then 2118000 else s-16000
def permit (e : Bool) :=
  if e then [2040000,2088000,2128000,2160000] else [2040000,2088000,2104000,2128000,2160000]
def perks (e : Bool) (h''')
    s=s.replace('(s-19000)','(foot e s)').replace('(p-19000)','(foot e p)')
    s=s.replace('perks h snap ss','perks e h snap ss')
    s=s.replace('bonuses {','bonuses (e : Bool) {').replace('perks x s l ≤ perks y s l','perks e x s l ≤ perks e y s l')
    s=s[:s.index('  let b := perks')]+'''  perks w y (i == 3 || i == 4) (permit w)
'''+s[s.index('def flight '):]
    s=s[:s.index('  have k := bonuses')]+'''  exact bonuses w g (i == 3 || i == 4) (permit w)
'''+s[s.index('theorem fly '):]
    t=[s,'set_option maxRecDepth 8192']
    ns='rise bonuses shelfMono portMono fly demand exclude'.split()
    for n,q in enumerate(z['pair']['heights']):
        t.append(f'def d{n+47} : List Nat := '+str([1000*x for x in q]))
    for n,w,name in [(0,'false','left'),(1,'true','right')]:
        def prop(tag,body):
            ns.append(name+tag);t.append('theorem '+name+tag+' '+body)
        table=',\n  '.join(json.dumps(a,separators=(',',':'))for a in z[name]['need'])
        t.append(f'def {name} : Rows := [\n  {table}]')
        prop('Edges', f': check {w} {name} 33 = true := by decide')
        for i in range(3):
            prop(f'Row{47+i}', f': paid {name} {30-i} d{47+i} = true := by decide')
        prop('Leg',f'''{{k h t d : Nat}} (p : Can {w} t k h) (j : k < 22) (first : 47 ≤ d)
    (a : d = 47 → h ≤ d47.getD k 0) (b : d = 48 → h ≤ d48.getD k 0)
    (c : 49 ≤ d → h ≤ d49.getD k 0) : 78 ≤ d+t := by
  by_cases x : d = 47
  · have z := exclude {name}Edges p j (a x) (n:=30) (by decide) {name}Row47
    omega
  by_cases y : d = 48
  · have z := exclude {name}Edges p j (b y) (n:=29) (by decide) {name}Row48
    omega
  have z := exclude {name}Edges p j (c (by omega)) (n:=28) (by decide) {name}Row49
  omega''')
    add=(H10/'Logic.lean').read_text(encoding='utf8')
    import re
    ns+=re.findall(r'^theorem (\w+)',add,re.M)
    t.extend([add]+['#print axioms '+k for k in ns]+['end Hem',''])
    return '\n'.join(t),ns

def run(z,write):
    s,names=module(z)
    p=H10/'Hem.lean'
    if write:p.write_bytes(s.encode())
    need(p.read_bytes()==s.encode(),'generated proof')
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    r=subprocess.run([exe,'-DwarningAsError=true',p],capture_output=True,text=True,encoding='utf8',timeout=120)
    if r.returncode or r.stderr:print(r.stdout[:1500],r.stderr[:180])
    a=r.stdout.splitlines()
    need(not r.returncode and not r.stderr and len(a)==len(names)
         and all(x.startswith("'Hem."+n+"'")for x,n in zip(a,names,strict=True))
         and 'sorryAx'not in r.stdout and 'ofReduceBool'not in r.stdout,'Lean')
    return a
if __name__=='__main__':print('theorems',len(run(book(),'--write'in sys.argv)))
~~~~~~

<a id="src-ledger10-py"></a>
## ledger10.py

[回到本节](README.md)

~~~~~~python
"""Authoritative day grids and independent untrimmed accumulated controls.
All files written only on --write, never to older directories."""
from weave import *
from concurrent.futures import ThreadPoolExecutor
import argparse
cases={
    'attack':('xLhm',40,'A5142'),
    'until138':('xLhm',40,'A5138'),
    'wall':('xLhm',40,'U5138'),
    'large':('xhm',40,'I5138'),
    'throughA':('xLhm',40,'A9142'),
    'throughW':('xLhm',40,'U9142'),
    'throughI':('xhm',40,'I9142'),
    'open':('xLhm',40,'I6138'),
    'checkA':('xLhm',40,'A6142'),
    'checkW':('xLhm',40,'U6142'),
    'checkI':('xhm',40,'I6142'),
    'mixed':('L',0,'I6138'),
    'freePlate':('xL',40,'U6138'),
    'unbucketed':('xLhm',0,'U6138')
}
def source(k):
    opts,m,_=cases[k]
    return fall(opts,m)if m else three(opts)
def runner():
    s=(T/'loom.cpp').read_text(encoding='utf8')
    need(s.count('mode==9?-1:through')==1,'untrimmed control')
    return s.replace('mode==9?-1:through','mode==9||mode==6?-1:through')
def path10(k):return H10/('grid-'+k+'.json')
def go(k,art):
    tag=cases[k][2]
    t=time.monotonic()
    rows=[list(map(int,u.split()))for u in wsl(art[0],art[1],*tag[:2],tag[2:],timeout=515).splitlines()]
    print(k,rows[0],rows[-1],round(time.monotonic()-t,3),flush=True)
    return dict(key=k,source=art[2],header=rows[0],rows=rows[1:])
def shape(k,v,art):
    u=v['rows'];tag=cases[k][2]
    h=v['header'];d=len(u)
    need(v['key']==k and v['source']==art[2] and h[:3]==[ord(tag[0]),int(tag[1]),int(tag[2:])]
        and len(h)==5 and min(h[3:])>0,'stamp')
    if k=='until138':
        need(d==138 and h[3:]==[149376848,1496]and
             u[-1]==[138,3980,2409,50,69,3708,90,2266,2266500,2266,0,529638,2409,106,0],'original witness')
    need(1<=d<=h[2]and all(len(z)==15 and z[0]==i and z[-1]==int(i==d and k!='until138') and z[11]>0
         for i,z in enumerate(u,1)),'dates')
    for j,ix in enumerate((3,4,6,13)):
        a=u[-1][ix]
        need(0<a<d and [z[ix] for z in u]==[0]*(a-1)+[a]*(d-a+1),'first event')
    need(u[-2][-3]<2411 and u[-1][3]<u[-1][4]<u[-1][6]<u[-1][13],'order')
    return [u[-1][ix]for ix in (3,4,6,13)]+[d if u[-1][-1] else 0]
def run(keys,threads,write):
    with tempfile.TemporaryDirectory(dir=H10)as f:
        builds={}
        for k in keys:
            s=source(k)
            if s not in builds:
                d=Path(f)/k;d.mkdir()
                builds[s]=build10(d,s,runner())
        def job(k):
            a=builds[source(k)]
            v=go(k,a)
            print('dates',k,shape(k,v,a),flush=True)
            data=(json.dumps(v,separators=(',',':'))+'\n').encode()
            path=path10(k)
            if write:path.write_bytes(data)
            need(data==path.read_bytes(),('ledger',k))
        with ThreadPoolExecutor(threads)as pool:list(pool.map(job,keys))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--threads',type=int,default=2)
    a.add_argument('--write',action='store_true')
    a.add_argument('keys',nargs='*')
    q=a.parse_args()
    run(q.keys or list(cases),q.threads,q.write)
~~~~~~

<a id="src-logic-lean"></a>
## Logic.lean

[回到本节](README.md)

~~~~~~lean
-- Local inequalities of the geometric split. The source-map argument
-- establishes which of these hypotheses applies, not equality of suffixes.
theorem pillar {x y : Int} (left : x ≤ 3836) (right : 3852 ≤ y) :
    5 < y-x := by omega
theorem low {h v : Int} (below : h ≤ 2082) (endStep : v ≤ h+5+1) :
    v ≤ 2104-16 := by omega
theorem high {h v : Int} (over : 2128 ≤ h) (rest : h ≤ v+8) :
    2118 ≤ v := by omega
theorem cross {h u v w : Nat}
    (first : 2088000 ≤ h) (monotone : h ≤ u) (below : v ≤ 2088000)
    (monotone2 : u ≤ w) : v ≤ w := by omega
theorem later {h : Nat} (early : 2128000-16000 ≤ h) :
    2104000+1000 ≤ h := by omega

-- H is physical height. L and R are nondecreasing *upper paths* over
-- the same list of edge labels. They need not be playable motions.
theorem eitherBoard (N : Nat) (H L R : Nat → Nat) (X Y : Nat → Prop)
    (a : H 0 ≤ L 0) (b : H 0 ≤ R 0)
    (lm : ∀ i j, i ≤ j → j ≤ N → L i ≤ L j)
    (rm : ∀ i j, i ≤ j → j ≤ N → R i ≤ R j)
    (leftStep : ∀ i, i < N → H i ≤ L i →
      H (i+1) ≤ L (i+1) ∨ (Y i ∧ L i < 2118000))
    (rightStep : ∀ i, i < N → H i ≤ R i →
      H (i+1) ≤ R (i+1) ∨ (X i ∧ 2088000 ≤ H i ∧ R i < 2105000))
    (footY : ∀ i, i < N → Y i → 2112000 ≤ H i)
    (cut : ∀ i j, i < j → j < N → X i → Y j →
        (∃ t, t ≤ j ∧ 2118000 ≤ H t) ∨ (∃ t, i < t ∧ t ≤ j ∧ H t ≤ 2088000)) :
    H N ≤ L N ∨ H N ≤ R N := by
  have loseL (n : Nat) (z : n ≤ N) (bad : ¬ ∀ t, t ≤ n → H t ≤ L t) :
      ∃ j, j < n ∧ Y j ∧ (∀ t, t ≤ j → H t < 2118000) := by
    induction n with
    | zero =>
      exfalso; apply bad; intro t u
      have : t = 0 := by omega
      subst t; exact a
    | succ i ih =>
      by_cases prev : ∀ t, t ≤ i → H t ≤ L t
      · rcases leftStep i z (prev i (by omega)) with ok | ⟨g,v⟩
        · exfalso; apply bad; intro t u
          by_cases o : t ≤ i
          · exact prev t o
          · have : t = i+1 := by omega
            subst t; exact ok
        · refine ⟨i,by omega,g,?_⟩
          intro t u
          exact Nat.lt_of_le_of_lt (Nat.le_trans (prev t u) (lm t i u (by omega))) v
      · obtain ⟨j,f,g,x⟩ := ih (by omega) prev
        exact ⟨j,by omega,g,x⟩
  have loseR (n : Nat) (z : n ≤ N) (bad : R n < H n) :
      ∃ i, i < n ∧ X i ∧ 2088000 ≤ R i ∧ (∀ t, i < t → t ≤ n → 2088000 < H t) := by
    induction n with
    | zero => omega
    | succ i ih =>
      by_cases lim : R i < H i
      · obtain ⟨j,f,g,v,p⟩ := ih (by omega) lim
        refine ⟨j,by omega,g,v,?_⟩
        intro t x y
        by_cases d : t ≤ i
        · exact p t x d
        · have := rm j (i+1) (by omega) z
          have : t = i+1 := by omega
          subst t; omega
      · rcases rightStep i z (by omega) with ok | ⟨g,v,_⟩
        · omega
        refine ⟨i,by omega,g,by omega,?_⟩
        intro t x y
        have := rm i (i+1) (by omega) z
        have : t = i+1 := by omega
        subst t; omega
  by_cases ok : H N ≤ L N
  · exact Or.inl ok
  obtain ⟨j,f,y,x⟩ := loseL N (by omega) (fun p => ok (p N (by omega)))
  have onR : H j ≤ R j := by
    by_cases h : R j < H j
    · obtain ⟨i,v,u,_,p⟩ := loseR j (by omega) h
      rcases cut i j v f u y with ⟨t,q,g⟩ | ⟨t,k,q,g⟩
      · have := x t q; omega
      · have := p t k q; omega
    · omega
  have run (n : Nat) (v : j ≤ n) (q : n ≤ N) : H n ≤ R n := by
    induction n with
    | zero => have : j = 0 := by omega
              subst j; exact onR
    | succ i ih =>
      by_cases h : j ≤ i
      · rcases rightStep i q (ih h (by omega)) with a0 | ⟨_,_,l⟩
        · exact a0
        · have := footY j f y
          have := rm j i h (by omega)
          omega
      · have : j = i+1 := by omega
        subst j; exact onR
  exact Or.inr (run N (by omega) (by omega))
theorem holding {h v : Nat} (hi : 2118000 ≤ h) (steady : h ≤ v) :
    2118000 ≤ v := by omega
theorem combined {k h t d : Nat} (p : Can false t k h ∨ Can true t k h)
    (j : k < 22) (first : 47 ≤ d)
    (a : d = 47 → h ≤ d47.getD k 0) (b : d = 48 → h ≤ d48.getD k 0)
    (c : 49 ≤ d → h ≤ d49.getD k 0) : 158 ≤ d+t+80 := by
  rcases p with p | p
  · have q := leftLeg p j first a b c; omega
  · have q := rightLeg p j first a b c; omega

-- After the last horizontal supply in 9b. A small-height floor is
-- included at each step, not just at the first.
theorem path (w : Bool) (N : Nat) (y k a : Nat → Nat)
    (pass : ∀ i, i < N → (k (i+1), a i) ∈ edges (k i))
    (limit : ∀ i, i < N → y (i+1) ≤ flight w (a i) (y i))
    (roof : 2187000 ≤ y N) : Can w N (k 0) (y 0) := by
  have finish (m i : Nat) (h : i+m=N) : Can w m (k i) (y i) := by
    induction m generalizing i with
    | zero =>
      have : i=N := by omega
      subst i
      exact Can.done roof
    | succ m ih =>
      exact Can.more (pass i (by omega)) (limit i (by omega)) (ih (i+1) (by omega))
  exact finish N 0 (by omega)

theorem room9b (N : Nat) (H L R k a : Nat → Nat) (X Y : Nat → Prop)
    (entry : H 0 = L 0 ∧ H 0 = R 0)
    (pass : ∀ i, i < N → (k (i+1), a i) ∈ edges (k i))
    (l : ∀ i, i < N → L (i+1) ≤ flight false (a i) (L i))
    (r : ∀ i, i < N → R (i+1) ≤ flight true (a i) (R i))
    (lm : ∀ i j, i ≤ j → j ≤ N → L i ≤ L j)
    (rm : ∀ i j, i ≤ j → j ≤ N → R i ≤ R j)
    (leftStep : ∀ i, i < N → H i ≤ L i →
      H (i+1) ≤ L (i+1) ∨ (Y i ∧ L i < 2118000))
    (rightStep : ∀ i, i < N → H i ≤ R i →
      H (i+1) ≤ R (i+1) ∨ (X i ∧ 2088000 ≤ H i ∧ R i < 2105000))
    (footY : ∀ i, i < N → Y i → 2112000 ≤ H i)
    (cut : ∀ i j, i < j → j < N → X i → Y j →
        (∃ t, t ≤ j ∧ 2118000 ≤ H t) ∨ (∃ t, i < t ∧ t ≤ j ∧ H t ≤ 2088000))
    (roof : 2187000 ≤ H N)
    {d : Nat} (key : k 0 < 22) (first : 47 ≤ d)
    (p : d = 47 → H 0 ≤ d47.getD (k 0) 0) (q : d = 48 → H 0 ≤ d48.getD (k 0) 0)
    (s : 49 ≤ d → H 0 ≤ d49.getD (k 0) 0) : 158 ≤ d+N+80 := by
  apply combined _ key first p q s
  rcases eitherBoard N H L R X Y (by omega) (by omega) lm rm leftStep rightStep footY cut with h | h
  · left
    rw [entry.1]
    exact path false N L k a pass l (Nat.le_trans roof h)
  · right
    rw [entry.2]
    exact path true N R k a pass r (Nat.le_trans roof h)

def stride (h : Nat) :=
  let j := max 2134000 h
  max j (max (gift j 2141000 (min 2161000 (j+1000)))
    (gift j 2154000 (min 2161000 (j+7000)))) + 4001
def best : Nat → Nat
  | 0 => 2134000
  | n+1 => stride (best n)
theorem advance {x y : Nat} (e : x ≤ y) : stride x ≤ stride y := by
  have u := both (Nat.le_refl 2134000) e
  unfold stride; dsimp only
  apply Nat.add_le_add_right
  exact both u (both (rise _ u (inc 2160000 1000 u)) (rise _ u (inc 2160000 7000 u)))
theorem larger (n : Nat) : best n ≤ best (n+1) := by
  change best n ≤ stride (best n)
  unfold stride; dsimp only; omega
theorem eleven : best 11 < 2187000 := by decide
theorem dry {h : Nat → Nat} {n : Nat} (s : h 0 ≤ 2134000)
    (next : ∀ i, i < n → h (i+1) ≤ stride (h i))
    (goal : 2187000 ≤ h n) : 10 ≤ n-2 := by
  have dom (i : Nat) (bound : i ≤ n) : h i ≤ best i := by
    induction i with
    | zero => exact s
    | succ i ih =>
      exact Nat.le_trans (next i bound) (advance (ih (by omega)))
  have inc2 (k : Nat) (a : n ≤ k) : best n ≤ best k := by
    induction k with
    | zero => have e : n = 0 := by omega
              rw [e]
              exact Nat.le_refl _
    | succ k ih =>
      by_cases t : n = k+1
      · rw [t]
        exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (larger k)
  by_cases u : n ≤ 11
  · exact False.elim (Nat.not_le_of_lt eleven
      (Nat.le_trans goal (Nat.le_trans (dom n (Nat.le_refl n)) (inc2 11 u))))
  · omega

-- The abstract state includes direction for a live dash, or a fall band,
-- never the two unrelated indices at the same address.
theorem dashSlot {q d : Nat} (a : 25 ≤ q) (b : q ≤ 34)
    (e : d=1 ∨ d=2) :
    let j := 145 + (d-1)*10+(q-25)
    145 ≤ j ∧ j < 165 ∧ 25 + (j-145)%10 = q ∧ 1+(j-145)/10=d := by
  dsimp only; omega
theorem fallSlot {q v z : Nat} (a : q < 2) (b : v > 0)
    (c : v ≤ 240) (e : z < 4) :
    let j := 165+8*((v-1)/40)+2*z+q
    165 ≤ j ∧ j < 213 ∧ (j-165)%2=q ∧ (j-165)/8=(v-1)/40 ∧
    ((j-165)%8)/2=z := by dsimp only; omega
theorem gate {d j n : Nat} (late : n < d+46) (crossing : d < j)
    (remainder : j+45 ≤ n) : False := by omega
theorem cover {A B : Type} (real : Nat → A) (paid : Nat → B → Prop) (has : A → B → Prop)
    (first : ∃ b, paid 0 b ∧ has (real 0) b)
    (next : ∀ t b, paid t b → has (real t) b →
      ∃ q, paid (t+1) q ∧ has (real (t+1)) q)
    (n : Nat) : ∃ b, paid n b ∧ has (real n) b := by
  induction n with
  | zero => exact first
  | succ t ih =>
    obtain ⟨b,e,r⟩ := ih
    exact next t b e r
theorem road {a b : Nat} (case0 :
    (158 ≤ a ∧ 178 ≤ b) ∨ (162 ≤ a ∧ 174 ≤ b)) :
    336 ≤ a+b := by omega
theorem reset {a : Nat} (alt :
    28-2+76+45+40 ≤ a ∨ 2*40+102 ≤ a ∨ 3*37+102 ≤ a) :
    179 ≤ a := by omega
theorem fullEast {n : Nat} (paths :
    1281+336+292+47 ≤ n ∨ 1281+336+370 ≤ n ∨ 1281+158+521 ≤ n) :
    1956 ≤ n := by omega
theorem fullWest {n : Nat} (paths : 1440+121+513 ≤ n ∨ 1440+135+148+345 ≤ n) :
    2068 ≤ n := by omega
theorem gap : 1956*17=33252 ∧ 2068*17=35156 ∧ 2887-1956=931 := by decide
~~~~~~

<a id="src-samples10-py"></a>
## samples10.py

[回到本节](README.md)

~~~~~~python
"""Paid trajectory controls of the exposed directions; no use as search seeds."""
from ledger10 import *
from draw10 import LF,extended,check,Counter
from collections import defaultdict

def experiments(p):
    film=LF.film
    raw=film.sim.expand(film.rows_from_receipt(ROOT/read(film.D/'result.json')['source'])[15])
    boot=LF.wslpath(film.D/'10a.state')
    baseline=film.runs([dict(state=boot),dict(inputs=film.sim.compress(raw),time=True,stop_on_room=False)])[1]
    # Request the entire prefixes, compare their clocks, then request
    # each different terminal tick on the branches (skipping freezes).
    R=18
    requests=[];actions=[]
    for a in [14,19,26,64,91,97]:
        for dr in ['D','R,D','L,D','L','R']:
            plan=raw[:a]+[dr+',X']+[dr]*R
            requests.append(dict(inputs=film.sim.compress(plan),stop_on_room=False,time=True))
            actions.append((a,dr,plan))
    movies=film.runs([dict(state=boot),dict(batch=requests)])[1]['results']
    want=[];labels=[];witness={}
    for (a,dr,plan),m in zip(actions,movies,strict=True):
        need(m['ok']and not m.get('warnings')and m['stop']in ('done','death'),'film')
        need(m['frames'][:a]==baseline['frames'][:a]and m['times'][:a]==baseline['times'][:a],'origin')
        for i in range(a-1,len(m['frames'])-int(m['stop']=='death')):
            if i>=a and m['times'][i]==m['times'][i-1]:continue
            want.append(dict(inputs=film.sim.compress(plan[:i+1]),stop_on_room=False,time=True,player=True,rows='last'))
            labels.append((a,dr,i,m['times'][i],m['frames'][i]))
    samples=film.runs([dict(state=boot)]+[dict(batch=want[i:i+96]) for i in range(0,len(want),96)])[1:]
    last={};at={};out=[];count=Counter();shots=defaultdict(list);fault={}
    for (a,dr,i,v,x),r in zip(labels,(s for group in samples for s in group['results']),strict=True):
        need(r['ok']and not r.get('warnings')and r['stop']=='done'and r['time']==v
             and r['frames'][-1]==x and not v%170000,'independent replay')
        key=(a,dr)
        k=v//170000
        p0=r['player'];b=last.get(key)
        z=extended(p0,k,b)
        # Samples start on the trunk; establish which phase a hot WB is from.
        need(b or z[3]not in (23,24,51,52),'ambiguous source')
        if b:
            need(k==b[0]+1,'unexpected cost')
            w=(str(b[-1])if 25<=b[3]<=34 else '-')+(str(z[-1])if 25<=z[3]<=34 else '-')
            count[w]+=1
            if w=='10'and 'flatten' not in witness:
                witness['flatten']=[a,dr,i,b,z]
            if a==64 and 25<=z[3]<=34 and z[3]<=27:
                shots[dr].append([k,*p0['Position'],*p0['Speed'],z[-1]])
            if b[3]==2 and z[3]==25 and a==64:
                fault[dr]=[len(out)//2,z]
            out.extend([[0,*b[1:]],z])
        last[key]=z
    u=p/'extra'
    def emit(path,words):
        path.write_bytes((''.join(' '.join(map(str,r))+'\n'for r in words)).encode('ascii'))
    emit(u,out)
    mixed=[z.copy()for z in out]
    if 'D'in fault and 'R,D'in fault:
        n,row=fault['R,D']
        need(row[-1]==1 and row[23]==170 and fault['D'][1][23]==240,'directions')
        mixed[n*2+1][23]=240
    else:raise ValueError(('tap',fault))
    bad=p/'mix'
    emit(bad,mixed)
    return u,bad,dict(pairs=len(out)//2,sha=sh(u),families=len(movies),phases=dict(sorted(count.items())),
                      controls=witness,triplet=dict(shots),mutation=[n,sh(bad)])

def verify(a,p):
    data=check(a,p)
    u,b,c=experiments(p)
    LF.probe(a,u,c)
    LF.probe(a,u,c,0)
    miss=LF.probe(a,b,c,8)
    need(miss and ('after '+str(c['mutation'][0])+'\n')in miss,'mixed drop')
    c['refused']=miss.splitlines()[0]
    print(c['pairs'],c['phases'],c['refused'],flush=True)
    data['angles']=c
    return data
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=H10) as t:
        p=Path(t)
        u=verify(build10(p,source('attack'),runner()),p)
        print(u['angles']['triplet'])
~~~~~~

<a id="src-shuttle-py"></a>
## shuttle.py

[回到本节](README.md)

~~~~~~python
"""A dash cannot carry a fictitious second-axis impulse while rising."""
from spool import *

def head(opt='',args='xLhm'):
    s=three(args)
    def rep(k,v,n=1):
        nonlocal s
        need(s.count(k)==n,('thread',k,s.count(k)))
        s=s.replace(k,v)
    if 'y' in opt:
        # A k>=4 ordinary negative velocity loses at least 15 when
        # var-jump is not kept alive (except 49/50, 120 to 105).
        rep('int hi=(k<=3&&a.near)?3:k;', '''int hi=(k<=3&&a.near)?3:k;
                    if(k>=4&&source<49&&(!p.lease||k<7))hi--;''')
        rep('if(p.lease&&k<=3)', 'if(p.lease&&k<=5)')
    if 'z' in opt:
        rep('if(a.snap)for(', 'if(a.snap&&(q<=2||(flat(q)&&!p.leg)))for(')
    if 'u' in opt:
        # Side stashed speed carrying forward while sweeping against a wall.
        rep('int fixed=(active&&launch?260:205);','int fixed=(active&&launch?260:157);')
        for d in 'rl':
            a=d.upper()
            rep('z.'+d+'=cap(max(fixed,int(v.'+d+')-base+(((!active&&grace)||can'+a+'||align)?49:0)));',
               'z.'+d+'=cap(max(fixed,((!active&&grace)||can'+a+'||align)?max(205,int(v.'+d+')-base+49):int(v.'+d+')-base));')
    if 'p' in opt:
        # Strict vertical rise bounds depend on the movement actually paid,
        # not on the old velocity projection. The flat family has no Y step.
        rep('if(flat(q)&&p.leg==1&&y<f+2&&!a.ground&&!a.slip)continue;', '''if(flat(q)&&p.leg==1&&y<f+2&&!a.ground&&!a.slip)continue;
            if(flat(q)&&!p.leg&&y!=f)continue;
            if(q==2&&y!=f)continue;''')
    if 't' in opt:
        rep('if(a.drift)p.cred=air?1000:min(1000,before+667);','if(a.drift)p.cred=air?1000:min(1000,before+667);')
        rep('int n=max(1,air?a.bar:0);','int n=max(1,air?a.bar:0);')
        rep('if(a.drift){','if(a.drift&&!(flat(q)&&p.leg==1&&!air)){')
    if 'r' in opt:
        rep('f+m.by>=-2327','f+m.by>=-2325',2)
        rep('if((mode&2)||(abs(x+m.bx-3928)<=11&&f+m.by>=-2325&&f+m.by<=-2302))charge=true;','if(mode&2)charge=true;')
    if 'a' in opt:
        rep('if(a.ground)p.cred=max(500,int(p.cred));','if(a.ground)p.cred=max(500,int(p.cred));')
        rep('if(!(mode&4096)&&abs', 'if(!(mode&4096)&&abs')
        rep('if(stock(q))start.add(adr(x,z,q-1),p);','')
    if 'e' in opt:
        # No post-warmup lift needed. Give a simple horizontal reset to
        # 131 on normal strong wall-bounce coasts, not the usual prepayment.
        rep('A d=cut(z,source>=51?240:170);','A d=cut(z,source>=51?240:170);')
    return s

if __name__=='__main__':probe(sys.argv[2:],head(sys.argv[1]))
~~~~~~

<a id="src-spool-py"></a>
## spool.py

[回到本节](README.md)

~~~~~~python
"""Keep three disjoint progress counters for non-upward dash motion."""
from hemline import *
def three(opts='xLhm'):
    s=stitch()
    def sub(k,v,n=1):
        nonlocal s
        need(s.count(k)==n,('needle',k,s.count(k)))
        s=s.replace(k,v)
    if 'L' in opts:
        sub('if((mode&256)&&tick<=5&&!up(q)){p.r=p.l=INF;p.rx=p.lx=1000;}','')
        sub('if(tick<=34)return h;','')
    if 'x' in opts:
        sub('Q=145','Q=165')
        sub('return j;int k=(j-79)%22;', 'return j;if(j>=145)return 25+(j-145)%10;int k=(j-79)%22;')
        sub('fall,down,pad[6]', 'fall,down,leg,pad[5]')
        sub('if(normal(k)){', '''if(flat(k)){
            require(p.leg<=2,"leg");
            if(p.leg)key=key%N+N*(145+(p.leg-1)*10+k-25);
        }else p.leg=0;
        if(normal(k)){''')
        sub('if(normal(q)&&y>5&&!a.le(v))','if((normal(q)||flat(q))&&y>5&&!a.le(v))')
        sub('if(ix%N==k%N&&unpack(ix/N)==q&&a.le(start.m[ix]))',
            'if(ix%N==k%N&&unpack(ix/N)==q&&start.m[ix].leg==a.leg&&a.le(start.m[ix]))')
        sub('if((y<=5?!tops[x]:!a.le(v)))','if((y<=5?!tops[x]:!a.le(v)||v.leg!=a.leg))')
        sub('>>a.fall>>a.down)', '>>a.fall>>a.down>>a.leg)')
        sub('b.r=max(240,scale(v.r));b.l=max(240,scale(v.l));\n            b.fall=240;plan(x,f,25,b);b.fall=0;', '''// F4: down-diagonal, straight down, horizontal including
            // a possible flattening of the diagonal at take-off.
            b.r=max(205,scale(v.r));b.l=max(205,scale(v.l));
            b.fall=170;b.leg=1;plan(x,f,25,b);
            b.l=b.r=0;b.fall=240;b.leg=2;plan(x,f,25,b);
            b.r=max(240,a.ground?scale(v.r):int(v.r));
            b.l=max(240,a.ground?scale(v.l):int(v.l));
            b.fall=0;b.leg=0;plan(x,f,25,b);''')
        sub('if(q>=2&&!flat(q))p.fall=0;', '''if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&at(x,z).ground&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }''')
        sub('if(flat(q)||stuck(q)){', 'if((flat(q)&&p.leg==0)||stuck(q)){')
        sub('bool under=flat(q)&&y>=f&&a.slip;', 'bool under=flat(q)&&p.leg&&y>=f&&a.slip;')
        sub('if(active&&age(source)<10){\n            A b=v;', '''if(active&&age(source)<10){
            A b=v;
            if(flat(source)){b.fall=p.fall;}
            ''')
        sub('if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;', '''if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(flat(source)&&!p.leg){z.r=z.l=160;z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}''')
        sub('source==2||flat(source)', 'source==2||(flat(source)&&!p.leg)')
        if 'h'in opts:
            sub('bool canR=', 'bool align=active&&(source==2||(flat(source)&&!p.leg))&&a.bar;\n        bool canR=')
            sub('launch||(active&&a.bar)', 'launch||align')
            sub('||canR||a.bar','||canR||align')
            sub('||canL||a.bar','||canL||align')
            sub('plan(x,f,35+charge,z,active);','plan(x,f,35+charge,z,align);')
            sub('plan(x,f,23+charge,z,active);','plan(x,f,23+charge,z,false);')
            sub('plan(x,f,source+1,b);', 'plan(x,f,source+1,b,flat(source)&&!p.leg);')
            sub('plan(x,f,49+charge,z,true);','plan(x,f,49+charge,z,false);')
            sub('plan(x,f,tier(6,charge),z,true);','plan(x,f,tier(6,charge),z,false);')
            sub('else plan(x,f,charge,z,true);','else plan(x,f,charge,z,!p.leg);')
        if 'm' in opts:
            sub('int riseMin=', '''// Requested downward diagonal motion is always 2 or 3
            // until impact. A slip replacing the blocked pixel is retained.
            if(flat(q)&&p.leg==1&&y<f+2&&!a.ground&&!a.slip)continue;
            int riseMin=''')
    return s
if __name__=='__main__':
    probe(sys.argv[2:],three(sys.argv[1]))
~~~~~~

<a id="src-turn-inc"></a>
## turn.inc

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
constexpr int W=320, Y=248, LO=4, HI=316, N=Y*W, Q=213, INF=32767;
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
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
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
        int k=key/N;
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
    array<string,37> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==46,"bad tiles");}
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
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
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
                for(int i=1;i<=5;i++){
                    a.left|=z.hits(x-i,y,11);
                    a.right|=z.hits(x+i,y,11);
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
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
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
        int z=max(0,f);
        if(m.room==4&&! (mode&128)&&(mode&256)&&tick>0&&tick<=11&&!(mode&524288)){
            // W path. Ordinary crossing of the low throat.
            int climbed=(500+1751*tick+667*min(3,tick))/1000;
            if(f<175-climbed||x>(tick<=3?60:108)||x<36)return;
            if(f==175-climbed)p.cred=min<int>(p.cred,500+1751*tick+667*min(3,tick)-1000*climbed);
        }
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&at(x,z).ground&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(z<=5){won=true;tops[x]=1;hand[x]=combine(hand[x],p);return;}
        // Clip to surviving continuations only. 2's west and 3's
        // west bottom holes always lead to the preceding room.
        if(f>224||(m.room>1&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
        if(!(mode&32)&&ceiling[z]>horizon-tick)return;
        if(!(mode&4096)&&abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(at(x,z-1).stand||at(x,z).optional)){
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
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2830:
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
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            // Requested downward diagonal motion is always 2 or 3
            // until impact. A slip replacing the blocked pixel is retained.
            if(flat(q)&&p.leg==1&&y<f+2&&!a.ground&&!a.slip)continue;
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
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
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
            if(at(x,f+i).inside)break;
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
        if((mode&2)||(abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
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
            if(flat(source)&&!p.leg){z.r=z.l=160;z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                int k=rate(source);
                if(hot(source)){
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
                    A h=cut(z,240);h.late=min(6,int(h.late));h.hot=h.lease=0;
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
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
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
            require(x>=LO&&x<=HI&&y>0&&y<225,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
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

<a id="src-verify-hem-py"></a>
## verify_hem.py

[回到本节](README.md)

~~~~~~python
"""Receipt verifier. See TESTS.md for the separate costly forward replay."""
from joins10 import *
import samples10,ladder
def exact(f):
    return f.read_text(encoding='utf-8')
def mutation(v,y,z,b,road):
    bad={}
    def reject(name,tag,act):
        try:act()
        except ValueError as e:
            need(tag in str(e),('unexpected guard',name,str(e)))
            bad[name]=str(e)[:85];return
        raise ValueError('unexpected pass '+name)
    def test(name,k,slot,where,value,tag='dates'):
        alt=copy.deepcopy(v);alt[k]['rows'][slot][where]=value
        reject(name,tag,lambda:prices10(alt))
    test('earlier exit','throughW',-2,-1,1)
    test('missed landing','throughA',-1,-1,0)
    test('early clock','throughI',70,6,73,'first event')
    test('trim before due','until138',40,11,2,'shaft cut')
    test('alternate schedule','throughW',50,11,1,'all layers')
    u=copy.deepcopy(v);u['attack']['rows'].pop(87)
    reject('gap','dates',lambda:prices10(u))
    u=copy.deepcopy(v);u['wall']['source']=v['large']['source']
    reject('inheritance','stamp',lambda:prices10(u))
    u=copy.deepcopy(v);u['until138']['header'][3]-=1
    reject('original horizon','original witness',lambda:prices10(u))
    reject('raise contact','last receipt',lambda:dry(2135000))
    _,r,_,F=atlas()
    reject('post removed','divider',lambda:guard(F-box(3840,-2104,8,8),r))
    rs=copy.deepcopy(r);p=next(e for e in rs['9b']['entities']if e['type']=='jumpThru'and e['y']==-2128)
    p['x']-=8
    reject('board shifted','slope',lambda:guard(F,rs))
    q=copy.deepcopy(y);q['pair']['lower'][0][0]-=1
    reject('independent bonuses','two rooms',lambda:amount(q,z,road))
    q=copy.deepcopy(z);q['throughA']['cut'][-1]-=1
    reject('count wrong entry','admissions',lambda:amount(y,q,road))
    reject('detour cap','pair',lambda:amount(y,z,dict(road,nontrunk=161)))
    reject('lost window','windows',lambda:safety(dict(b,lower=1955)))
    reject('sign scope','ordinary',lambda:safety(dict(b,west=2193)))
    return bad

def verify(write):
    parents=provenance()
    physical=mechanics()
    y=book()
    events=read(D3/'repair9-return.json')['rows']
    need(len(events)==34 and not any(row[7]for row in events),'reset 9')
    need(y['pair']['actualPrice']==[[33,30,29],[33,30,29],[32,29,28]]
        and [len(y[k]['bands'])for k in ['left','right']]==[21,21],'paired minimum')
    v={k:read(path10(k))for k in cases}
    z=prices10(v);road=loops();lift=dry(2134000)
    b=amount(y,z,road);num=safety(b)
    print('bills',b['through11'],b['east'],b['westWays'],flush=True)
    bad=mutation(v,y,z,b,road)
    law=ladder.run(y,write)
    need(len(law)==40 and len(bad)==16,'count')
    print('Lean',len(law),'guards',len(bad),flush=True)
    with tempfile.TemporaryDirectory(dir=H10)as d:
        p=Path(d)
        a=build10(p,source('attack'),runner())
        need(a[-1]==v['throughA']['source']==v['throughW']['source'],'active table identity')
        checks=samples10.verify(a,p)
        # Repeat the same actual records with the large lift permission.
        a2=build10(p,source('large'),runner())
        need(a2[-1]==v['throughI']['source'],'wide table identity')
        LF=samples10.LF
        LF.probe(a2,p/'specimens.claimable',checks['replay'],0)
        LF.probe(a2,p/'extra',checks['angles'],0)
    q=checks['angles'];sample=q['triplet']
    need(q['pairs']==382 and q['families']==30 and q['phases']['10']==3 and q['phases']['22']==35,
         'additional samples')
    need(sample['D'][0][3:]==[0,240,2]and sample['R,D'][0][3:]==[169.70563,169.70563,1]
         and sample['R'][0][3:]==[240,0,0],'three rates')
    need(checks['replay']['pairs']==4029 and q['refused'].endswith('after 233'),'control')
    items='hemline spool weave ledger10 draw10 samples10 divided ladder joins10 verify_hem'.split()
    for n in items[:-1]:
        need(Path(sys.modules[n].__file__).parent==H10,'local module '+n)
    keep=[s+'.py'for s in items]+['Logic.lean','Hem.lean']+[path10(k).name for k in cases]
    for fn,src in [('driver.cpp',runner()),('turn.inc',source('attack')),('warm.inc',source('large'))]:
        dest=H10/fn
        if write:dest.write_bytes(src.encode())
        need(dest.read_bytes()==src.encode(),'C++')
        keep.append(fn)
    return dict(files={k:sh(H10/k)for k in keep},parents=parents,physical=physical,split9b=y,
                dry=lift,scans=z,paths=road,bill=b,safety=num,failures=bad,logic=law,controls=checks,
                liveGameAdvanced=False)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    opt=parser.parse_args()
    r=verify(opt.write)
    wire=(json.dumps(r,indent=1,ensure_ascii=False)+'\n').encode()
    dest=H10/'certificate.json'
    if opt.write:dest.write_bytes(wire)
    need(dest.read_bytes()==wire,'certificate')
    print('verified',r['bill']['ms'],r['bill']['westMs'],len(r['logic']),len(r['failures'])+4,
          r['controls']['angles']['pairs']+r['controls']['replay']['pairs'])
~~~~~~

<a id="src-warm-inc"></a>
## warm.inc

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
constexpr int W=320, Y=248, LO=4, HI=316, N=Y*W, Q=213, INF=32767;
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
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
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
        int k=key/N;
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
    array<string,37> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==46,"bad tiles");}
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
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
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
                for(int i=1;i<=5;i++){
                    a.left|=z.hits(x-i,y,11);
                    a.right|=z.hits(x+i,y,11);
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
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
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
        int z=max(0,f);
        if(m.room==4&&! (mode&128)&&(mode&256)&&tick>0&&tick<=11&&!(mode&524288)){
            // W path. Ordinary crossing of the low throat.
            int climbed=(500+1751*tick+667*min(3,tick))/1000;
            if(f<175-climbed||x>(tick<=3?60:108)||x<36)return;
            if(f==175-climbed)p.cred=min<int>(p.cred,500+1751*tick+667*min(3,tick)-1000*climbed);
        }
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&at(x,z).ground&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(z<=5){won=true;tops[x]=1;hand[x]=combine(hand[x],p);return;}
        // Clip to surviving continuations only. 2's west and 3's
        // west bottom holes always lead to the preceding room.
        if(f>224||(m.room>1&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
        if(!(mode&32)&&ceiling[z]>horizon-tick)return;
        if(!(mode&4096)&&abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(at(x,z-1).stand||at(x,z).optional)){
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
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2830:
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
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
            // Requested downward diagonal motion is always 2 or 3
            // until impact. A slip replacing the blocked pixel is retained.
            if(flat(q)&&p.leg==1&&y<f+2&&!a.ground&&!a.slip)continue;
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
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>10&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }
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
        if((mode&256)&&tick<=5&&!up(q)){p.r=p.l=INF;p.rx=p.lx=1000;}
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
            if(at(x,f+i).inside)break;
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
        if((mode&2)||(abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302))charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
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
            if(flat(source)&&!p.leg){z.r=z.l=160;z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                    if(tick<=34)return h;
                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                int k=rate(source);
                if(hot(source)){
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
                    A h=cut(z,240);h.late=min(6,int(h.late));h.hot=h.lease=0;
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
        start.drain([&](int x,int f,int q,A a){begin(x,f,q,a);});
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
            require(x>=LO&&x<=HI&&y>0&&y<225,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                start.add(old,pre);advance();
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

<a id="src-weave-py"></a>
## weave.py

[回到本节](README.md)

~~~~~~python
"""Keep the fall budget with the direction that supplied it."""
from spool import *

def fall(opt='xLhm',stride=40):
    s=three(opt)
    def rep(a,b):
        nonlocal s
        need(s.count(a)==1,('loom',a,s.count(a)))
        s=s.replace(a,b)
    need(240%stride==0,'buckets')
    rep('Q=165','Q='+str(165+8*(240//stride)))
    rep('if(j>=145)return', 'if(j>=165)return (j-165)%2;if(j>=145)return')
    rep('if(z)key=key%N+N*(79+22*(z-1)+lane(k));','''if(k<2&&p.fall)key=key%N+N*(165+8*((p.fall-1)/'''+str(stride)+''')+2*z+k);
            else if(z)key=key%N+N*(79+22*(z-1)+lane(k));''')
    return s
if __name__=='__main__':probe(sys.argv[1:],fall())
~~~~~~
