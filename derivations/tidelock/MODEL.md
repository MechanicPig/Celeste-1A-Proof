# tidelock · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Tidelock.lean](Tidelock.lean)

- [accounts.py](#src-accounts-py)
- [bids.py](#src-bids-py)
- [chamber.cpp](#src-chamber-cpp)
- [claims6.py](#src-claims6-py)
- [deliver.cpp](#src-deliver-cpp)
- [docktest.py](#src-docktest-py)
- [duct.cpp](#src-duct-cpp)
- [from6a.cpp](#src-from6a-cpp)
- [from6a.inc](#src-from6a-inc)
- [harbor.py](#src-harbor-py)
- [merge6.py](#src-merge6-py)
- [pier6.py](#src-pier6-py)
- [port.cpp](#src-port-cpp)
- [port.inc](#src-port-inc)
- [Proof.lean](#src-proof-lean)
- [rescue.cpp](#src-rescue-cpp)
- [slot.py](#src-slot-py)
- [still.py](#src-still-py)
- [tide.py](#src-tide-py)
- [turnpike.py](#src-turnpike-py)
- [verify_tidelock.py](#src-verify-tidelock-py)
- [west.cpp](#src-west-cpp)
- [west.inc](#src-west-inc)

<a id="src-accounts-py"></a>
## accounts.py

[回到本节](README.md)

~~~~~~python
"""Check Tidelock's separation, collateral, route and signed-domain obligations."""
from harbor import *
import pier6,tariffs6 as parent
import struct,copy
sc=parent.sc
def ancestry():
    prev=cert('siphon')
    pin=sh(S6/'certificate.json')
    need(pin=='c98f59f8f905e9a6cfb3fb66e50ac8eeab9982f97fadee966a3acc2e9f76b36d','Siphon receipt')
    for k,v in prev['files'].items():need(sh(S6/k)==v,'source '+k)
    need(parent.inherited()==prev['parents']and parent.source6()==prev['physical'],'ancestor')
    _,r,_,F=atlas()
    need(parent.fixedMap(r,F)==prev['geometry'],'old geometry')
    maps=parent.layerPrices({k:read(parent.name6(k))for k in parent.cases6})
    first=parent.invoiceA(maps)
    leg=parent.ledger(first,maps,prev['joint'])
    b=parent.total(leg)
    need(maps==prev['layers'] and first==prev['first'] and leg==prev['routes']and
        b==prev['bill']and parent.scope6(b)==prev['safety'],'accounting')
    return {**prev['parents'],'siphon':pin}
def sources():
    kb=parent.hem.terms3.aq.spill.portals.rails.KB
    defs={
    'Level':['private IEnumerator TransitionRoutine','LoadLevel(Player.IntroTypes.Transition);',
      'Vector2 dirPad = direction * 4f;', 'Vector2 playerTo = player.Position;', 'playerTo.Y--;',
      '!IsInBounds(playerTo, dirPad)','playerTo += direction','while (!player.TransitionTo(playerTo, direction)',
      'Session.RespawnPoint = Session.LevelData.Spawns.ClosestTo(to);','player.OnTransition();',
      'public void EnforceBounds(Player player)','player.Left < (float)bounds.Left',
      'player.Center + Vector2.UnitX * -8f','player.Left = bounds.Left;', 'player.OnBoundsH();',
      'player.Right > (float)bounds.Right','player.Center + Vector2.UnitX * 8f',
      'player.Right = bounds.Right;', 'player.OnBoundsH();'],
    'Player':['public override bool IsRiding(Solid solid)', 'Position + Vector2.UnitX * (float)Facing',
       'return base.IsRiding(solid);'],
    'ZipMover':['if (!HasPlayerRider())','yield return null;', 'StartShaking(0.1f);','yield return 0.1f;',
       'while (at < 1f)','yield return null;','at = Calc.Approach(at, 1f, 2f * Engine.DeltaTime);',
       'Ease.SineIn(at)','MoveTo('],
    'Actor':['public virtual bool IsRiding(Solid solid)','return CollideCheck(solid, Position + Vector2.UnitY);'],
    'Solid':['public bool HasPlayerRider()', 'return GetPlayerRider() != null;']}
    out={}
    for k,s in defs.items():
        p=kb/(k+'.cs')
        out[k]=[sh(p),parent.hem.terms3.pl.order(p.read_text(encoding='utf-8-sig'),s)]
    p=(kb/'Player.cs').read_text(encoding='utf-8-sig')
    out['camera']=parent.hem.terms3.pl.order(p,['public void OnTransition()','jumpGraceTimer = 0f;',
       'forceMoveXTimer = 0f;', 'RefillDash();','RefillStamina();','public bool TransitionTo(',
       'ZeroRemainderX();','ZeroRemainderY();','Speed.X = (int)Math.Round(Speed.X);',
       'Speed.Y = (int)Math.Round(Speed.Y);','public void BeforeSideTransition()'])
    out['clamp']=parent.hem.terms3.pl.order(p,['public void OnBoundsH()','Speed.X = 0f;'])
    return out
def geography(r,F):
    def free(x,h,b=6):return not box(x-4,-h-b,8,b)&F
    def blocks(x,s,e):return all(not free(x,h) for h in range(s,e+1))
    # 6 WEST. The extra opening at g >= 1232 cannot be reached past
    # the upper cap. In particular check the clamped column itself.
    for x in range(1295,1304):
        for b in (6,11):
            need([h for h in range(1020,1232)if free(x,h,b)]==list(range(1120,1153-b)),'west notch')
    need(all(blocks(x,1028,1151)for x in range(1376,1409)),'first barrier')
    tri=r['6']['triggers'][0]
    need(tri['y']+tri['height']==-1120 and 1042*1000+16*4001<1109000,'high spawn')
    # Delivery, side-map checks and west caps.
    def inside(k,x,y2):
        z=r[k]
        return z['x']<=x<z['x']+z['width']and 2*z['y']<=y2<2*(z['y']+z['height'])
    for x in range(2005,2022):
        need(all(inside('6b',x+8,-2*h-b) for b in (6,11) for h in range(1128,1211)), 'east target')
        need(all(free(x,h,11)for h in range(1128,1239)),'open seam')
    need(all(inside('6a',x-8,-2*h-b) for x in (1966,2011) for b in (6,11)
             for h in range(1081,1211)),'low west target')
    need(all(inside('s0',x-8,-2*h-b)for x in (1873,2011)for b in (6,11)
             for h in range(1296,1374)),'upper west target')
    need(all(free(2012,h,11)for h in range(1211,1254))and
        all(free(x,h) for x in range(2012,2018)for h in range(1211,1259)),'release')
    need(box(2008,-1312,16,48)-F=={(252,-160),(252,-159)} and
         all(blocks(x,1259,1311)for x in range(2005,2020))and free(2020,1274),'wall')
    need(all(blocks(x,1306,1351)for x in range(1877,1884)),'far lid')
    need(all(blocks(x,1371,1408)for x in range(2003,2018)),'west roof')
    # The last protected lower sweep is at <=1258; a west clamp can
    # be in solid rock. No portal on the high side of this solid.
    need(all(not free(2012,h,11)for h in range(1254,1312)),'standing')
    need(all(blocks(x,1371,1391)and blocks(x,1080,1303)for x in range(2314,2330)),'east rim')
    need(all(free(x,h,11)for x in range(2320,2330)for h in range(1304,1366)),'no lip')
    need(all(blocks(x,1298,1374)for x in range(2613,2620)),'east wall')
    cars=sorted([v['x'],v['y'],v['width'],v['height'],v['nodes']]for v in r['6b']['entities']if v['type']=='zipMover')
    need(cars==[[2096,-1152,32,16,[[2160,-1152]]],[2216,-1160,40,16,[[2216,-1208]]]],'motors')
    return dict(west=[1120,1146],spawn=[1109,17],slab=[2005,2019,1259,1311],
        releases=6*48,low=[1211,1253],east=[1304,1370],cars=cars)
def readSamples():
    names=['door','harbor','quay-41','still-flat-109','still-chron-109','still-chron-144','esc-42','hall-chron']
    return {k:read(HERE/(k+'.json'))for k in names}
def dockets(actual):
    v=actual['door'];q=HERE/'gate.dat'
    need(v['src']==list(map(sha,[source(),landscape(),driver()]))and
       v['head']==[104,20090,20090]and v['days']==104 and len(v['rows'])==104,'delivery program')
    need(v['trace']==sh(q) and v['bytes']==q.stat().st_size,'receipt hash')
    # Parse the actual transferred contribution bins in a second language.
    a=q.read_bytes();o=0;total=0;count=[0]*3;peaks=[];opposite=0
    for d,line in enumerate(v['rows'],1):
        day,n,c,raw,col,x,h,b,speed,length,exp,adds=line
        need(day==d and (n>0)==(d>=77)and (c>0)==(d>=87)and col==(0 if d<18 else 18)
             and n<=raw and min(length,exp,adds)>0,'dates')
        m,=struct.unpack_from('<i',a,o);o+=4
        need(n==m,'row length')
        xx=hh=bb=ss=0;prev=-1
        for _ in range(n):
            u=struct.unpack_from('<i4H4BHBx16H',a,o);o+=52
            code0=u[0]
            i=2012+code0//76800;h0=1000+code0//256%300;q0,leg=divmod(code0%256,3)
            need(code0>prev and (q0 in [1,24]or 2<=q0<=22 or 25<=q0<=34 or
                 36<=q0<=52 and q0%2==0 or 59<=q0<=78),'phase')
            need((not leg or 25<=q0<=34)and 1128<=h0<=1210 and i<=2021,'phase bounds')
            need(1<=u[5]<=28,'age')
            count[leg]+=1;prev=code0
            xx=max(xx,i);hh=max(hh,h0);bb=max(bb,2000-h0);ss=max(ss,*u[1:5])
            opposite+=int(max(u[2:5])>0)
        need([xx,hh,bb,ss]==[x,h,b,speed],'handoff extrema')
        if n:peaks.append([d,n,x,h,ss])
        total+=n
    need(total==269003 and o==len(a) and max(r[-1]for r in peaks)==1005,'all arrivals')
    return dict(bytes=o,total=total,peaks=peaks,opposite=opposite,axes=count)
def books():
    return json.loads(subprocess.check_output([sys.executable,str(HERE/'bids.py'),'--json'],timeout=85))
if __name__=='__main__':
    print(sources());_,r,_,F=atlas();print(geography(r,F));q=dockets(readSamples());print(q['total'],q['opposite'])
~~~~~~

<a id="src-bids-py"></a>
## bids.py

[回到本节](README.md)

~~~~~~python
"""Reprice height-only branches in an isolated process (Flume imports)."""
from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'siphon'))
from loans6 import *
def all_costs():
    src=cert('siphon')
    c=stages()
    # Siphon recalculated with the same scripts (including the witness-column fix).
    need(c==src['joint'],'ancestor dates')
    grid=[]
    for start in (1153,1158,1211):
        tab=lists(0,start)
        weak=min(r[0]for r in summary(tab))
        # The high spring requires one more step than the original
        # Flume estimate; for the actual price use the Siphon proof.
        both=[]
        for j,p,q,d,t,r,*_ in tab:
            v=min(40,d,t+1,r)
            both.append([j,p,q,v,p+v,q+v])
        wins=[min([x[side+4],x[0],x[side+1],x[3]]for x in both)for side in [0,1]]
        u=min(k[0]for k in wins)
        back=reserve(u-1,start)
        grid.append(dict(start=start,old=weak,body=u,legs=wins,rows=both,reverse=back))
    jmap=[]
    for j in range(1277,1379):
        d,h,l,_=city(j,0)
        jmap.append([j,d,h+1,l,min(40,d,h+1,l)])
    need([j[-1]for j in jmap]==sorted((j[-1] for j in jmap),reverse=True),'support costs')
    need(jmap[-1][-1]==19 and c['prices']==[69,69,59],'gates')
    tall=cert('flume')['tower']
    lo,hi=tall['rails']['samples']
    delay=[[i,1166+hi[i],hi[28]-lo[max(0,i-2)]]for i in range(17)]
    b=max(v+d for _,v,d in delay)
    need(b==1213 and b+55<1269 and all(1130+d<=v+d for i,v,d in delay),'loan 24')
    d24=summary(lists(2,b,fee=23))
    late=summary(lists(2,1226,fee=24))
    earlier=[(k,min(y[0]for y in d['prices']))for k,d in tall['towers'].items()if k!='24-2']
    v=[min(x[1]for x in earlier),min(x[0]for x in d24),min(x[0]for x in late)]
    need(v==[70,72,70]and len(earlier)==38,'recover one')
    inv=[inverted(b,2,23,v[1]-1),inverted(1226,2,24,v[2]-1)]
    return dict(cold=grid,tail=jmap,old=c['prices'],d24=delay,prices=v,first=earlier,
                replaced=[d24,late],inverse=inv)
if __name__=='__main__':
    q=all_costs()
    if '--json'in sys.argv:print(json.dumps(q,separators=(',',':')))
    else:print([(t['start'],t['old'],t['body'],t['legs'])for t in q['cold']])
~~~~~~

<a id="src-chamber-cpp"></a>
## chamber.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter{
    bool sample=false,wide=false,instant=false;
    int day=0,first=0,rail=0,east=0,ex=0,peak=0,low=0,west=0,hidden=0,closest=0,outer=0,roof=0;
    int left=2012,under=0;
    int westLeft=0,snap=0;
    long long entrants=0,boxes=0;
    void bill(int& v){if(!v)v=day;}
    bool seen(int x,int h,int stage){
        if(sample)return false;
        left=min(x,left);
        if(x<=1966)bill(outer);
        if(h>=1379)bill(roof);
        if(x>=2088&&x<=2136&&h>=1120&&h<=1160){
            bill(first);
            return true;
        }
        if(x>=2208&&x<=2264&&h>=1128&&h<=1168){
            bill(rail);
            return true;
        }
        if(x>=2325){
            bill(east);
            ex=max(ex,x);
            peak=max(peak,h+5*int(stage!=0));
            low=max(low,2000-h+5*int(stage!=0));
            return true;
        }
        if(x>=2197)bill(closest);
        return false;
    }
} w;
static void bump(int){w.bill(w.roof);}
static bool margin(int x,int f){return w.seen(x+1960,1424-f,0);}
static void eastern(int,int,int,int){}
static bool hit(int stage,int key,A){
    return w.seen(key%W+1960,1424-key/W%Y,stage);
}
static bool west(int x,int y){
    if(w.sample)return false;
    int h=1424-y;
    w.bill(w.west);
    if(x+1960<=1966)w.bill(w.outer);
    if(h<=1210||h>=1296)return true;
    if(h>=1254)w.bill(w.westLeft);
    if(h>=1259)w.bill(w.hidden);
    return false;
}
static void send(Game& g,int x,int h,int q,A p){
    x-=1960;int f=1424-h;
    require(x>=LO&&x<=HI&&f>=g.m.foot&&f<=g.m.sy,"gate location");
    if(g.at(x,f).inside)return;
    // q is already charged if normal. In a dash the age stays,
    // the inventory bit can be raised. Round velocity upwards.
    if(!normal(q))p.clk=17+age(q);
    p.rx=p.lx=p.cred=p.down=500;
    p.grace=0;
    p.r=cap(p.r+1);p.l=cap(p.l+1);
    if(q<2)p.fall=min(int(p.fall)+1,240);
    w.entrants++;
    g.start.add(adr(x,f,q),p);
    if(flat(q)&&p.leg==1&&g.at(x,f).ground){
        A v=p;v.fall=0;v.leg=0;
        g.start.add(adr(x,f,q),v);
    }
    if((up(q)||diag(q))&&g.at(x,f-1).stand)g.start.add(adr(x,f,q+56),p);
    if(locked(q)&&g.at(x,f-1).stand){
        g.start.add(adr(x,f,1),p);
        g.start.add(adr(x,f,0),p);
    }
}
static void add(Game&g,int day,istream& in){
    if(day>104)return;
    int k;in.read((char*)&k,4);require(k>=0&&k<500000,"size");
    for(int i=0;i<k;i++){
        int v=0;A p{};
        in.read((char*)&v,4);in.read((char*)&p,sizeof(A));
        require(bool(in),"bad door");
        int x=v/(300*256)+2012,h=(v/256)%300+1000,q=(v%256)/3;
        require(h>=1123&&h<=1210&&x<=2035&&q<=78,"bad gate coordinate");
        if(flat(q))require(int(p.leg)==v%256%3,"leg");
        if(w.wide){p.r=p.l=INF;p.saveR(INF);p.saveL(INF);}
        send(g,x,h,q,p);
    }
}
int main(int argc,char**argv){
    require(argc==5||argc==6,"map tape mode horizon [pairs]");
    ifstream map(argv[1]); Map m;m.read(map);
    ifstream door(argv[2],ios::binary);require(bool(door),"tape");
    string kind(argv[3]);int n=atoi(argv[4]);
    require(n>=77&&n<=195,"horizon");
    w.wide=kind=="large";w.instant=kind=="flat";
    require(w.wide||w.instant||kind=="chron"||kind=="keep","scheme");
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        w.sample=true;
        ifstream probe(argv[5]);require(bool(probe),"sample");
        g.probes(probe);require(probe.eof(),"partial");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=kind!="keep";
    for(int i=1;i<=77;i++){w.day=i;add(g,i,door);}
    if(w.instant)for(int i=78;i<=104;i++)add(g,i,door);
    for(int i=78;i<=n;i++){
        w.day=i;
        g.tick=i-1;
        g.advance();
        if(!w.instant)add(g,i,door);
        cout<<i<<' '<<w.first<<' '<<w.rail<<' '<<w.east<<' '<<w.closest<<' '<<w.westLeft<<' '<<w.hidden<<' '<<w.west<<' '
            <<w.outer<<' '<<w.roof<<' '<<w.peak<<' '<<w.low<<' '<<w.ex<<' '<<w.left<<' '
            <<w.entrants<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-claims6-py"></a>
## claims6.py

[回到本节](README.md)

~~~~~~python
"""Generate in one file: cold reverse prices for 77/75/60, the rescue
schedule, ordinal inequalities and rejection prices. Lean checks the claims."""
from merge6 import *
import reverse6
def module(z):
    k=(S6/'Kernel.lean').read_text(encoding='utf8').replace('namespace Siphon','namespace Tidelock')
    a=[change(k,'74','76',5)]
    cuts=[(v['body']-1,1000*v['start']) for v in z['book']['cold']]
    w=[(s,j)for s,j,v,c in z['price']['spread']]
    a+=['def cuts : List (Nat × Nat) := '+str(cuts),'def west : List (Nat × Nat) := '+str(w),
        'def offers : List (Nat × Nat × Nat) := '+str(list(map(tuple,z['book']['d24'])))]
    result={}
    for name,hi in [('below',False),('above',True)]:
        r=reverse6.threshold(hi,[])
        for b in [75,76]:
            def minimum(j,amount):
                lo,up=0,r[b-1][j]
                while lo+1<up:
                    c=(lo+up)//2
                    if reverse6.motion(hi,c)+amount<r[b-1][j]:lo=c
                    else:up=c
                return up
            v=reverse6.target(hi,b)
            r.append([min([v]+[minimum(j,bonus)for j,bonus in reverse6.edges(i)])for i in range(12)])
        result[name]=[[b,h,min(r[b])]for b,h in cuts]
        need(all(t>h for b,h,t in result[name]),'new inverse')
        a.append('def '+name+' : Rows := [\n  '+',\n  '.join(json.dumps(l,separators=(',',':'))for l in r)+']')
        a.append('theorem '+name+'Edges : check '+str(hi).lower()+' '+name+' 76 = true := by decide')
        a.append('theorem '+name+'Cuts : protects '+name+' cuts = true := by decide')
    a+=[words('Proof.lean')]
    names=re.findall(r'^theorem (\w+)','\n'.join(a),re.M)
    a.extend(['#print axioms '+x for x in names]+['end Tidelock',''])
    return '\n'.join(a),names,result
def formal(z,write):
    module0,names,r=module(z)
    p=HERE/'Tidelock.lean'
    if write:p.write_bytes(module0.encode())
    need(p.read_bytes()==module0.encode(),'lean source')
    t=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-DwarningAsError=true',p],
         text=True,capture_output=True,encoding='utf-8',timeout=160)
    lines=t.stdout.splitlines()
    if t.returncode or t.stderr:print(t.stdout[:1550],t.stderr[:620])
    need(not t.returncode and not t.stderr and len(lines)==len(names) and 'sorryAx'not in t.stdout
        and 'ofReduceBool'not in t.stdout and all(l.startswith("'Tidelock."+k+"'")for k,l in zip(names,lines,strict=True)),'Lean')
    for k in ('aboveEdges','aboveCuts','belowEdges','belowCuts','clock24','westChart'):
        need('does not depend on any axioms'in lines[names.index(k)],'kernel arithmetic')
    r['log']=lines
    return r
if __name__=='__main__':
    u=formal(account(),'--write'in sys.argv)
    print(len(u['log']),u['above'],u['below'])
~~~~~~

<a id="src-deliver-cpp"></a>
## deliver.cpp

[回到本节](README.md)

~~~~~~cpp
int main(int argc,char**argv){
    require(argc==4,"map horizon payload");
    ifstream in(argv[1]); Map m;m.read(in);
    int n=atoi(argv[2]);require(1<=n&&n<=115,"days");
    ofstream out(argv[3],ios::binary);
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    fill(g,'f');
    cout<<n<<' '<<o.seeds<<' '<<g.start.list.size()<<endl;
    while(g.tick<n){
        o.start(g.tick+1);g.advance();
        require(!o.east&&!o.pre&&!o.late,"incomplete cap");
        int k=o.writes.size();
        out.write((char*)&k,4);
        for(auto &[key,p]:o.writes){
            out.write((const char*)&key,4);out.write((char*)&p,sizeof(A));
        }
        require(bool(out),"tape");
        cout<<o.read<<' '<<k<<' '<<o.cut<<' '<<o.raw<<' '<<o.first<<' '<<o.mx<<' '
            <<o.top<<' '<<o.low<<' '<<o.dull<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-docktest-py"></a>
## docktest.py

[回到本节](README.md)

~~~~~~python
"""C# controls of both sides of the room transition. These never restrict the delivered set."""
from harbor import *
import slots6 as sl
from slots6 import LF,extended,Counter,splits,pulses,emit
film=sl.film
def readback(u,k,T,y):
    j,off,cuts=splits[k];src=film.D/(k+'.state');s=read(src)
    before=s['frame']-read(film.START)['frame']
    need(y['times'][before-1]==off*170000 and [s['frame'],'entered',k]in y['events'],'origin')
    e=next(t for t in s['entities']if t['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in e['c']if b['type']=='Monocle.StateMachine']
    p0={**e['f'],'StateMachine.State':idle}
    raw=film.sim.expand(T[j]);words={};films=[]
    for cut,tag in [(-1,0)]+[(a,b)for a in cuts for b in range(len(pulses))]:
        plan=raw if cut<0 else raw[:cut]+film.sim.expand(pulses[tag])
        ids=[words.setdefault(tuple(film.sim.compress(plan[:ix+1])),len(words))for ix in range(len(plan))]
        films.append((cut,tag,ids))
    queries=[dict(inputs=list(w),rows='last',player=True,time=True,stop_on_room=False)for w in words]
    parts=film.runs([dict(state=LF.wslpath(src))]+[dict(batch=queries[i:i+96])for i in range(0,len(queries),96)])[1:]
    data=[z for b in parts for z in b['results']]
    need(len(data)==len(queries)and all(z['ok']and not z.get('warnings')for z in data),'records')
    checks=[];claims=[];seen=set();wrong=[];obs=set();pairs=set();angles=Counter();witness={}
    for cut,tag,ids in films:
        chain=[(p0,0)]
        for i,o in enumerate(ids):
            r=data[o]
            if cut==-1:
                need(r['frames'][-1]==y['frames'][before+i] and r['time']+off*170000==y['times'][before+i],'desync')
            if r['stop']!='done' or r['transitioning']:break
            if r['time']==(len(chain)-1)*170000:continue
            need(r['time']==len(chain)*170000,'phase')
            chain.append((r['player'],i+1))
        if cut==-1:
            need(len(chain)==98 and r['events'][-1]==[2273,'room','6c'] and r['time']==98*170000
                 and y['times'][2313-read(film.START)['frame']-1]==1297*170000,'6b length')
        old=None;base=0
        for t,(p,rawend)in enumerate(chain):
            a=extended(p,t,old)
            if not t:
                old=a
                continue
            b=old;old=a
            q=[t,*a[1:]];prior=[0,*b[1:]]
            pair=tuple(prior+q)
            if pair in seen:continue
            seen.add(pair);pairs.add(tuple(prior[1:]+q[1:]))
            if 25<=a[3]<=34:angles[a[-1]]+=1
            z=q.copy()
            if q[0]>10 and ((a[4] and a[7]>205)or(a[5]and a[6]>205)):
                vx=p['Speed'][0];w=p['wallSpeedRetained']
                tick,boost,move,hop=[p[f]for f in ('wallBoostTimer','wallBoostDir','moveX','hopWaitX')]
                need(vx*w<0 and (tick<=0 or boost!=move or boost*w<0),'future refund')
                wrong.append([len(checks)//2,t,cut,tag,vx,w,tick,boost,move,hop])
                for i in [6,7,13,14,15,16,17,18]:z[i]=0
            checks.extend((prior,q));claims.extend((prior,z))
    f=u/(k+'.trace');g=u/(k+'.usable')
    emit(f,checks);emit(g,claims)
    return dict(size=len(checks)//2,mask=len(pairs),cases=len(films),states=len(data),loss=wrong,
                origins=sorted(map(list,obs)),angles=sorted([list(x)for x in angles.items()]),events=witness,
                stamps=[sh(src),sh(f),sh(g)])
def batches(room,plans):
    req=[dict(inputs=m,rows='last',player=True,time=True,stop_on_room=False)for m in plans]
    full=film.runs([dict(state=sl.LF.wslpath(film.D/(room+'.state')))]+[dict(batch=req[c:c+64])for c in range(0,len(req),64)])
    a=[v for b in full[1:]for v in b['results']]
    need(len(a)==len(req)and all(r['ok']and not r.get('warnings')for r in a),'C#')
    return a
def shots(T):
    v=film.sim.expand(T[7]);shots={tuple(T[7]):1}
    arms=['R','R,J','R,K','R,G','R,U','L','','L,K','D','R,D','R,D,X','R,U,X','R,Z','R,X','R,D,Z']
    for cut in [122,130,137,141,144,147,150,153,157,160,162,163]:
        for a in arms:
            shots.setdefault(tuple(film.sim.compress(v[:cut]+[a]*60)),0)
    a=batches('6a',shots);receipt=[];miss=[]
    for plan,r in zip(shots,a,strict=True):
        ok=[x[0]-1959 for x in r['events']if x[1:]==['room','6b']]
        if ok:receipt.append((list(plan),ok[0]))
        elif r['stop']=='done':
            x,y=r['player']['Position']
            if x==2004:miss.append([list(plan),x,y])
    plans=[]
    for w,t in receipt:
        raw=film.sim.compress(film.sim.expand(w)[:t])
        plans.extend([raw,raw+['40']])
    obs=batches('6a',plans);out=[]
    for (w,t),r,h in zip(receipt,obs[::2],obs[1::2],strict=True):
        p=r['player'];q=h['player']
        x,y=p['Position']
        need(h['events'][-1]==[1959+t+40,'entered','6b'] and h['time']==r['time']+40*170000,'charge')
        need(p['Position']==list(map(int,p['Position'])) and x>=2005 and q['Position']==[max(x,2012),y]and
             q['movementCounter']==[0,0]and q['jumpGraceTimer']==0 and q['Dashes']==1,'seam')
        need(q['Speed']==list(map(round,p['Speed'])) and
             all(q[k]==p[k] for k in ['StateMachine.State','wallSpeedRetentionTimer','dashCooldownTimer','dashAttackTimer',
                 'dashRefillCooldownTimer','varJumpTimer','DashDir','wallSpeedRetained','varJumpSpeed']),'motion after seam')
        view=[t,r['time']//170000,x,y,p['movementCounter'],p['Speed'],q['Speed'],q['StateMachine.State'],p['Dashes'],p['dashCooldownTimer']]
        out.append(view)
    print('seams',len(out),'unique',len(set(str(x)for x in out)),len(miss),flush=True)
    return dict(testCount=len(shots),events=out,notCrossed=miss)
def check(p):
    T,y,stamps=sl.root()
    seam=shots(T)
    sl.splits['6b']=(8,1159,[0,1,6,10,16,20,25,32,38,43,51,60,65,71,75,86,90])
    v=readback(p,'6b',T,y)
    print('readback',v['size'],len(v['loss']),v['angles'],flush=True)
    raw=p/'6b.trace'
    h=[list(map(int,l.split()))for l in raw.read_text().splitlines()]
    need(all(not(2092<=a[1]<=2132 and 1126<=-a[2]<=1152 or
              2212<=a[1]<=2260 and 1134<=-a[2]<=1160)for a in h),'rider')
    a,r,_=compileH(p)
    lines=p/'6b.usable'
    try:o=wsl(a,r,HERE/'gate.dat','chron','141',lines,timeout=75)
    except subprocess.CalledProcessError as ex:
        print(ex.stderr[:400]);raise
    need(o.split()==['8','tested',str(v['size'])],'probe')
    try:wsl(a,r,HERE/'gate.dat','chron','141',raw,timeout=75)
    except subprocess.CalledProcessError as err:
        need(err.returncode==5,'negative')
        bad=err.stderr.splitlines()[0]
        need(bad.startswith('sample 8 ')and int(bad.split()[-1])in {i[0]for i in v['loss']},'unusable')
    else:raise ValueError('unclaimed wall speed unexpectedly retained')
    large=change(portDriver(),'make_unique<Game>(m,n,32)','make_unique<Game>(m,n,32|131072|8388608)')
    c=Path(p)/'full';c.mkdir()
    b,m,_=build(c,portSource(),fixed(),large)
    ref=wsl(b,m,HERE/'gate.dat','chron','141',raw,timeout=75)
    need(ref==o,'raw probe')
    return dict(trunk=stamps,seam=seam,positive=v,checked=o.strip(),firstReject=bad)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=HERE)as p:
        v=check(Path(p));print(v['seam']['events'][:3]);print(v['checked'])
~~~~~~

<a id="src-duct-cpp"></a>
## duct.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
#include <map>
struct Log {
    int read=0,bx=1616,by=-1248,total=0,cut=0,raw=0,mx=0,top=0,dull=0,pre=0,east=0;
    int low=0,late=0,first=0;
    size_t seeds=0; bool six=false;
    map<int,A> writes;
    void start(int t){read=t;writes.clear();cut=mx=top=dull=raw=pre=east=low=late=0;}
}o;
static bool margin(int x,int f){return x+o.bx<1699&&f+o.by<=-1124;}
static void bump(int){}
static void eastern(int x,int,int distance,int r){
    if(r==HI)o.east=max(o.east,x+distance);
}
static bool hit(int stage,int key,A){
    if(!o.read)return false;
    int x=key%W+o.bx,y=key/W%Y+o.by;
    if(!stage&&x>=1699&&!o.first)o.first=o.read;
    if(stage==1&&x>=2005)o.pre++;
    if(y<=-1243)o.late++;
    return false;
}
static bool send(int x,int f,int q,A p){
    if(x+o.bx<2005)return false;
    o.raw++;
    require(x+o.bx<=2035,"width on delivery");
    int h=-o.by-f;
    if(h>=1206)o.cut++;
    if(h<=1210){
        // Keep even vertically impossible proposals for the geometric guard.
        int a=max(2012,x+o.bx);
        o.mx=max(o.mx,a);o.top=max(o.top,h);o.low=max(o.low,2000-h);
        o.dull=max(o.dull,(int)max({p.r,p.l,p.sr,p.sl}));
        // The player receives full stock on crossing. Zero remainder,
        // round vx/vy on the receiving side. Delay the stock conversion
        // and direction-ambiguous ground/cap variants until then.
        if(normal(q)&&!stock(q))q++;
        int slot=(q*3+(flat(q)?p.leg:0));
        int key=(a-2012)*300*256+(h-1000)*256+slot;
        require(h>=1000&&h<1300&&slot>=0&&slot<256,"coordinate range");
        o.writes[key].grow(p);
    }
    return true;
}
~~~~~~

<a id="src-from6a-cpp"></a>
## from6a.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
#include <map>
struct Log {
    int read=0,bx=1616,by=-1248,total=0,cut=0,raw=0,mx=0,top=0,dull=0,pre=0,east=0;
    int low=0,late=0,first=0;
    size_t seeds=0; bool six=false;
    map<int,A> writes;
    void start(int t){read=t;writes.clear();cut=mx=top=dull=raw=pre=east=low=late=0;}
}o;
static bool margin(int x,int f){return x+o.bx<1699&&f+o.by<=-1124;}
static void bump(int){}
static void eastern(int x,int,int distance,int r){
    if(r==HI)o.east=max(o.east,x+distance);
}
static bool hit(int stage,int key,A){
    if(!o.read)return false;
    int x=key%W+o.bx,y=key/W%Y+o.by;
    if(!stage&&x>=1699&&!o.first)o.first=o.read;
    if(stage==1&&x>=2005)o.pre++;
    if(y<=-1243)o.late++;
    return false;
}
static bool send(int x,int f,int q,A p){
    if(x+o.bx<2005)return false;
    o.raw++;
    require(x+o.bx<=2035,"width on delivery");
    int h=-o.by-f;
    if(h>=1206)o.cut++;
    if(h<=1210){
        // Keep even vertically impossible proposals for the geometric guard.
        int a=max(2012,x+o.bx);
        o.mx=max(o.mx,a);o.top=max(o.top,h);o.low=max(o.low,2000-h);
        o.dull=max(o.dull,(int)max({p.r,p.l,p.sr,p.sl}));
        // The player receives full stock on crossing. Zero remainder,
        // round vx/vy on the receiving side. Delay the stock conversion
        // and direction-ambiguous ground/cap variants until then.
        if(normal(q)&&!stock(q))q++;
        int slot=(q*3+(flat(q)?p.leg:0));
        int key=(a-2012)*300*256+(h-1000)*256+slot;
        require(h>=1000&&h<1300&&slot>=0&&slot<256,"coordinate range");
        o.writes[key].grow(p);
    }
    return true;
}

static void fill(Game& g,char k){
    Map& m=g.m;
    auto send=[&](int x,int y,int q,A a){
        int i=x-m.bx,f=y-m.by;
        require(i>=LO&&i<=HI&&f>=m.foot&&f<=m.sy,"source bounds");
        if(g.at(i,f).inside)return;
        g.start.add(adr(i,f,q),a);o.seeds++;
    };
    A p{};p.down=p.cred=p.rx=p.lx=500;
    if(o.six){
        if(k=='R'||k=='H'||k=='L'){
            p.clk=12;
            if(k!='H')send(1312,-1040,1,p);
            if(k!='L')send(1304,-1120,1,p);
        }else{
            require(k=='A'||k=='W'||k=='I',"normal entry");
            p.clk=1;p.lease=12;
            if(k!='W')p.attack=18;
            if(k!='A'){p.saveR(INF);p.saveL(INF);}
            for(int x=1308;x<=1324;x++)for(int y=-1036;y<=-1033;y++)send(x,y,36,p);
        }
    }else{
        if(k=='r'){p.clk=12;send(1624,-1128,1,p);return;}
        require(k=='d'||k=='f'||k=='g',"drop");
        p.down=p.cred=p.rx=p.lx=1000;
        p.r=p.l=INF;p.saveR(INF);p.saveL(INF);
        p.attack=p.hot=p.late=18;p.lease=12;p.grace=5;
        for(int x=1620;x<=1698;x++)for(int y=-1123;y<=(k=='d'?-1116:-1119);y++){
            p.clk=12;
            for(int q=0;q<79;q++){
                if(q>=53&&q<59)continue;
                A a=p;
                if(k=='g'&&y>-1123&&q!=1&&!flat(q))continue;
                if(normal(q)){
                    if(!stock(q))continue;
                    if(q==1)a.fall=240;
                    send(x,y,q,a);
                }else{
                    a.clk=17+age(q);
                    if(q==2||up(q)||(stuck(q)&&q<69))a.clearWall();
                    if(up(q)||(stuck(q)&&q<69))a.r=a.l=0;
                    send(x,y,q,a);
                    if(flat(q)){
                        a.leg=1;a.fall=170;send(x,y,q,a);
                        a.leg=2;a.fall=240;a.r=a.l=0;a.clearWall();send(x,y,q,a);
                    }
                }
            }
        }
    }
}

int main(int argc,char**argv){
    require(argc==4,"map horizon payload");
    ifstream in(argv[1]); Map m;m.read(in);
    int n=atoi(argv[2]);require(1<=n&&n<=115,"days");
    ofstream out(argv[3],ios::binary);
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=true;
    fill(g,'f');
    cout<<n<<' '<<o.seeds<<' '<<g.start.list.size()<<endl;
    while(g.tick<n){
        o.start(g.tick+1);g.advance();
        require(!o.east&&!o.pre&&!o.late,"incomplete cap");
        int k=o.writes.size();
        out.write((char*)&k,4);
        for(auto &[key,p]:o.writes){
            out.write((const char*)&key,4);out.write((char*)&p,sizeof(A));
        }
        require(bool(out),"tape");
        cout<<o.read<<' '<<k<<' '<<o.cut<<' '<<o.raw<<' '<<o.first<<' '<<o.mx<<' '
            <<o.top<<' '<<o.low<<' '<<o.dull<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-from6a-inc"></a>
## from6a.inc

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
constexpr int W=424, Y=248, LO=4, HI=420, N=Y*W, Q=213, INF=32767;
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
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static bool send(int x,int f,int q,A p);
static void bump(int f);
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
        int k=key/N;require(k<53||k>=59,"reserved tier");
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
        for(auto &s:tiles){in>>s;require(s.size()==60,"bad tiles");}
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
        if(send(x,f,q,p)){
            if(f+m.by>=-1205)return;
            x=2004-m.bx;
            p.rx=p.lx=1000;
        }
        if(margin(x,f))return;
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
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
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?(m.room==7?2835:2830):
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
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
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
        eastern(x,f,east/1000,r);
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
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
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
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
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
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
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
                if(m.room==7&&tick<=10)plan(x,f,49+charge,z,false);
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
            require(x>=LO&&x<=HI&&y>0&&y<240,"sample outside lattice");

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

<a id="src-harbor-py"></a>
## harbor.py

[回到本节](README.md)

~~~~~~python
"""Conservative transfer across 6a/b, including a second normal bin
around zero; divert all ambiguous west clamps to a separate proof."""
from still import *
def portSource():
    s=nextSource()
    # OnBoundsH can overwrite an opposite sign; never rely on a
    # deferred sign cancellation on a step that can be clamped.
    return change(s,'if(e<0&&!a.mayL){','if(e<0&&!a.mayL&&i+m.bx>2017){')
def portDriver():
    s=staticDriver()
    s=change(s,'    if(h>=1254)w.bill(w.westLeft);','''    if(h>=1254){
        w.bill(w.westLeft);return true;
    }''')
    s=change(s,'    if(h>=1259)w.bill(w.hidden);','')
    s=change(s,'    if(h<=1210||h>=1296)return true;', '''    if(h>1373)w.bill(w.hidden);
    if(h<=1210||h>=1296)return true;''')
    s=change(s,'    if(locked(q)&&g.at(x,f-1).stand){','''    if(locked(q)){
        // In particular include the possibility of vy rounded to zero.
        p.fall=max(1,int(p.fall));''')
    return s
def compileH(p):return build(p,portSource(),fixed(),portDriver())
def harbor(write):
    with tempfile.TemporaryDirectory(dir=HERE)as t:
        p=Path(t);a,r,s=compileH(p)
        q=HERE/'gate.dat';begin=time.monotonic()
        z=wsl(a,r,q,'chron','141',timeout=546)
        v=[list(map(int,l.split()))for l in z.splitlines()]
        print('elapsed',round(time.monotonic()-begin),'days',len(v),'end',v[-1],flush=True)
        h=dict(src=s,door=sh(q),scheme='harbor',rows=v)
        record(HERE/'harbor.json',h,write)
        return h
if __name__=='__main__':
    x=harbor('--write'in sys.argv)
    for u in x['rows']:
        if u[0]in u[1:8]or u[0]%10==0:print(*u)
~~~~~~

<a id="src-merge6-py"></a>
## merge6.py

[回到本节](README.md)

~~~~~~python
from accounts import *
def shape(grid):
    out={}
    for name,s,g,w,lo,hi,terms in [
       ('harbor',portSource(),fixed(),portDriver(),78,141,[85,93,0,91,102,0,78,141,0]),
       ('quay-41',nextSource(),fixed(),pier6.src(),1,41,[14,12,29,1,0,0,0,1,0]),
       ('still-chron-109',nextSource(),fixed(),staticDriver(),78,109,[85,93,0,92,102,105,78,0,0]),
       ('still-flat-109',nextSource(),fixed(),staticDriver(),78,109,[82,87,0,87,90,92,78,0,0]),
       ('still-chron-144',nextSource(),fixed(),staticDriver(),78,144,[85,93,0,92,102,105,78,141,0]),
       ('hall-chron',nextSource(),landscapeB(),words('chamber.cpp'),78,146,[85,95,145,94,102,105,78,0,0]),
       ('esc-42',nextSource(),fixed(),pier6.resp().replace('n>=77','n>=1'),1,42,[23,21,32,1,1,1,1,1,0])]:
        d=grid[name];rows=d['rows']
        need(d['src']==[sha(x)for x in [s,g,w]],'source '+name)
        need([r[0]for r in rows]==list(range(lo,hi+1))and all(len(a)==18 for a in rows),'time axis')
        if lo!=1:
            need(d['door']==grid['door']['trace'] and rows[-1][14]==269003,'state transfer')
        for i,v in enumerate(terms,1):
            need([r[i]for r in rows]==[(v if t>=v else 0)for t in range(lo,hi+1)],'event '+name)
        for j in (10,11,12,14,16,17):
            col=[r[j]for r in rows];need(sorted(col)==col,'cumulative')
        need(all(min(r[14:])>0 and bool(r[3])==bool(r[10])==bool(r[11])==bool(r[12])for r in rows),'ledger size')
        out[name]=rows[-1]
    need(grid['still-chron-144']['rows'][:32]==grid['still-chron-109']['rows'],'repeat chronology')
    h=grid['harbor']['rows']
    need([s[14]for s in h]==[sum(r[1]for r in grid['door']['rows'][:s[0]])for s in h],'injection day')
    need(min(v[13]for v in h[:-1])>=1967 and h[-1][3]==0,'no sudden escape')
    q=grid['quay-41']['rows']
    need(max(v[10] for v in q)<=1373 and max(v[11]for v in q)<=701 and q[0][14]==26784,'recovery terminal')
    return out
def receipt(grid):
    d=dockets(grid)
    v=shape(grid)
    return dict(door=d,dates=v)

def prices(z,summary,b):
    dry,warmer,late=b['cold']
    need([d['start']for d in b['cold']]==[1153,1158,1211] and
         [d['body']for d in b['cold']]==[77,75,60]and b['old']==[69,69,59],'cold costs')
    need([d['old']for d in b['cold']]==[76,75,60],'spring effect')
    for d in b['cold']:
        n=d['body']
        need([j[0]for j in d['rows']]==list(range(1277,1379))and
             all(w==g+f and y==h+f and min(w,y)>=n for j,g,h,f,w,y in d['rows']),'paired j')
        need([a[0]for a in d['reverse']]==list(range(n))and
             all(l+r==n-1 and a>x for l,r,a,x in d['reverse']),'inverse j')
    need(b['prices']==[70,72,70]and len(b['first'])==38 and len(b['d24'])==17 and
         max(d+h for _,h,d in b['d24'])==1213,'late activation')
    need(len(b['tail'])==102 and min(r[-1]for r in b['tail'])==19,'height only')
    gates=summary['dates'];h=gates['harbor']
    # Activation dates are stage-0 lower bounds, not the date of the first movement.
    hot=h[1];lift=min(h[2],hot+8)
    car=[hot+dry['body'],hot+8-1+warmer['body'],lift-1+min(b['prices'])]
    # If n=19 a cold finish must use at least one slow read
    # between the ten incoming fast moves and any new dash.
    cold19=max(4001*f+3170*(19-f-p)for p in range(20)for f in range(20-p)
                if f<=10+10*p and (p==0 or f<=10*p or 19-f-p>=1))
    need(cold19==71187 and 1379000+cold19<1451000,'nineteen')
    # If the first crop is on day 141 the player cannot also finish the
    # room in that same step, even on a path immediately taken out of the grid.
    none=h[0]+1+20
    need((h[3],h[6],h[8],h[9])==(0,0,141,0),'cropped')
    # First possible high west contact; restart from the last failure.
    alt=[]
    for r in z['quay-41']['rows']:
        if r[3]:
            j=r[10];tail=b['tail'][j-1277]
            need(tail[0]==j and tail[4]==min(40,*tail[1:4]),'lookup')
            alt.append([r[0],j,tail[4],r[0]+tail[4]])
    need(len(alt)==13 and min(a[3]for a in alt)==63,'rescued')
    coast=[h[5]+late['body'],h[5]+min(a[3]for a in alt),h[5]+42+20]
    reset=77+26+min(min(b['prices']),warmer['body'])
    long=105+b['old'][2]
    minPrice=min(*car,none,*coast,reset,long)
    need([car,none,coast,reset,long,minPrice]==[[162,167,162],162,[162,165,164],173,164,162],'exchange')
    return dict(h=hot,v=lift,car=car,unmoved=none,coldMax=cold19,clamp=h[5],spread=alt,
        west=coast,rebuild=reset,late=long,total=minPrice)
def routes(m):
    z=cert('siphon')
    west=min(z['layers']['A']['touch'],z['layers']['W']['touch'],
             26+z['layers']['low']['touch'],17+26,z['first']['toFirst6a'])
    need(west==38 and z['first']['paid']==83 and z['first']['toFirst6a']==74,'first travel')
    paths=z['joint']['alternatives']
    need(len(paths)==42 and all(q[-3:]==['6','6a','6b']for q in paths[1:]),'last two')
    for q in paths:
        if len(q) in [4,6]:
            need(q[0]in ('6a','6z','6zb')or q[0]=='5'and any(q[i:i+2]==['5','6']for i in range(len(q)-1)),'expensive first')
    v=cert('aqueduct');t=v['bill']['from7']
    need(t==280 and v['walks']['minimum']==360 and v['bill']['spine']==412,'from seven')
    # First 6c even off the main road. 15 here is independent of
    # old-lift eligibility, unlike the 20 on untriggered direct arrivals.
    need(1379+14*5<1451 and v['walks']['moves'][:4]==[
        ['6c'],['6a','6b','6c'],['7zb','6b','6c'],['s0','6b','6c']],'6c ingress')
    old=v['bill']['other6b']
    need(old==[443,480,444],'later')
    extra=[3*37+15+40+t,old[1],old[2]+1]
    originals=[83+40,74+40+26,west+3*37-2,4*37-2]
    prices=[n+f+120+t for n,f in zip(originals,[m['total'],146,146,146])]
    short=[n+77+40+min(extra)for n in originals]
    # D can be in the ninth downward read: charge 8 before it,
    # and keep the entire old 19 including D.
    need(1123-8*8>1058,'D')
    deep=[k+8+19+40+412 for k in [west+5*37-2,6*37-2]]
    need(prices==[685,686,693,692] and short==[685,702,709,708]and
         deep==[700,699]and extra==[446,480,445],'uncovered route')
    return dict(early=west,before=originals,main=prices,loop6b=extra,short=short,deep=deep,
                mid=min(prices+short+deep))
def total7(r):
    b=cert('siphon')['bill'].copy()
    need(b['first6']==653 and b['mid']==669 and b['segment']==[158,159]and b['after9']==[675,787]
         and b['upper']==2887,'outer')
    m=r['mid'];p=653+m
    y=p+675;w=p+787
    b.update(mid=m,first9=p,fork=[p+158,p+159],lower=y,west=w,ms=17*y,westMs=17*w,gap=2887-y)
    need([p,y,w,b['ms'],b['westMs'],b['gap']]==[1338,2013,2125,34221,36125,874],'chapter')
    return b
def security(b,res=225):
    old=cert('siphon')['safety'];g=cert('bubblegate')['cut']['adj']
    dates=[sc.steps(g,u,v)for u,v in [('1','6'),('6','9'),('9','11z'),('11z','11:E')]]
    need(dates==[6,7,4,4] and cert('ridge')['bill']['throughEnd']==225,'tape')
    need(b['west']<=2192 and b['lower']<=2192,'scope')
    line=4*37+res
    tail=[513+4*37+line,4*37+line-8,line]
    test=lambda g,t:[sc.peak(s,g+20-h-x-c)for s,h,x,c in zip((900,7000,7000),old['heads'],t,old['cameras'])]
    weak=test(b['west']-1,old['tail'])
    need(weak[0][-1]<0,'old ceiling')
    checks=test(2192,tail)
    need(min(r[2]for r in checks)>0 and [a[0]for a in checks]==[956,883,578]and res==225,'range')
    return dict(ordinary=old['ordinary'],late=old['late'],obsolete=weak,tail=tail,
                checks=checks,throughFirstTape=2192,official=old['official'])
def account():
    z=readSamples();s=receipt(z);b=books()
    prices1=prices(z,s,b);r=routes(prices1)
    bill=total7(r);scope=security(bill)
    return dict(inspection=s,book=b,price=prices1,routes=r,bill=bill,scope=scope)
if __name__=='__main__':
    z=account()
    for k in ['price','routes','bill','scope']:print(k,z[k])
~~~~~~

<a id="src-pier6-py"></a>
## pier6.py

[回到本节](README.md)

~~~~~~python
"""West clamp of 6b on a history with no triggered mover. Start just
after the last such clamp, or at the first unembedded horizontal plan."""
from slot import *
def src():
    s=resp()
    s=change(s,'n>=77','n>=1')
    s=change(s,'h=1245','h=1211')
    # This call keeps only histories after the last failed west check.
    # A sweep which corrects back east is still in vertical().
    i=s.index('static bool west(');j=s.index('static void restore',i)
    return s[:i]+'''static bool west(int x,int h){
    (void)x;(void)h;
    return true;
}
'''+s[j:]
def buildQ(p):return build(p,nextSource(),fixed(),src())
def water(n,write):
    with tempfile.TemporaryDirectory(dir=HERE)as t:
        a,r,s=buildQ(Path(t))
        z=wsl(a,r,HERE/'gate.dat','chron',str(n),timeout=519)
        v=[list(map(int,l.split()))for l in z.splitlines()]
        print('quay',n,v[-1],flush=True)
        h=dict(src=s,rows=v)
        record(HERE/f'quay-{n}.json',h,write)
        return h
if __name__=='__main__':
    x=water(int(sys.argv[1]),'--write'in sys.argv)
    print([row[:14]for row in x['rows']if row[3]or row[0]in row[1:3]])
~~~~~~

<a id="src-port-cpp"></a>
## port.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter{
    bool sample=false,wide=false,instant=false;
    int day=0,first=0,rail=0,east=0,ex=0,peak=0,low=0,west=0,hidden=0,closest=0,outer=0,roof=0;
    int left=2012,under=0;
    int westLeft=0,snap=0;
    long long entrants=0,boxes=0;
    void bill(int& v){if(!v)v=day;}
    bool seen(int x,int h,int stage){
        if(sample)return false;
        left=min(x,left);
        if(x<=1966)bill(outer);
        if(h>=1379)bill(roof);
        if(stage==0){
            if(x>=2092&&x<=2132&&h>=1126&&h<=1152)bill(first);
            if(x>=2212&&x<=2260&&h>=1134&&h<=1160)bill(rail);
        }
        if(x>=2325){
            bill(east);
            ex=max(ex,x);
            peak=max(peak,h+5*int(stage!=0));
            low=max(low,2000-h+5*int(stage!=0));
            return true;
        }
        if(x>=2197)bill(closest);
        return false;
    }
} w;
static void bump(int){w.bill(w.roof);}
static bool margin(int x,int f){return w.seen(x+1960,1424-f,0);}
static void eastern(int,int,int,int){}
static bool hit(int stage,int key,A){
    return w.seen(key%W+1960,1424-key/W%Y,stage);
}
static bool west(int x,int y){
    if(w.sample)return false;
    int h=1424-y;
    w.bill(w.west);
    if(x+1960<=1966)w.bill(w.outer);
    if(h>1373)w.bill(w.hidden);
    if(h<=1210||h>=1296)return true;
    if(h>=1254){
        w.bill(w.westLeft);return true;
    }

    return false;
}
static void send(Game& g,int x,int h,int q,A p){
    x-=1960;int f=1424-h;
    require(x>=LO&&x<=HI&&f>=g.m.foot&&f<=g.m.sy,"gate location");
    if(g.at(x,f).inside)return;
    // q is already charged if normal. In a dash the age stays,
    // the inventory bit can be raised. Round velocity upwards.
    if(!normal(q))p.clk=17+age(q);
    p.rx=p.lx=p.cred=p.down=500;
    p.grace=0;
    p.r=cap(p.r+1);p.l=cap(p.l+1);
    if(q<2)p.fall=min(int(p.fall)+1,240);
    w.entrants++;
    g.start.add(adr(x,f,q),p);
    if(flat(q)&&p.leg==1&&g.at(x,f).ground){
        A v=p;v.fall=0;v.leg=0;
        g.start.add(adr(x,f,q),v);
    }
    if((up(q)||diag(q))&&g.at(x,f-1).stand)g.start.add(adr(x,f,q+56),p);
    if(locked(q)){
        // In particular include the possibility of vy rounded to zero.
        p.fall=max(1,int(p.fall));
        g.start.add(adr(x,f,1),p);
        g.start.add(adr(x,f,0),p);
    }
}
static void add(Game&g,int day,istream& in){
    if(day>104)return;
    int k;in.read((char*)&k,4);require(k>=0&&k<500000,"size");
    for(int i=0;i<k;i++){
        int v=0;A p{};
        in.read((char*)&v,4);in.read((char*)&p,sizeof(A));
        require(bool(in),"bad door");
        int x=v/(300*256)+2012,h=(v/256)%300+1000,q=(v%256)/3;
        require(h>=1123&&h<=1210&&x<=2035&&q<=78,"bad gate coordinate");
        if(flat(q))require(int(p.leg)==v%256%3,"leg");
        if(w.wide){p.r=p.l=INF;p.saveR(INF);p.saveL(INF);}
        send(g,x,h,q,p);
    }
}
int main(int argc,char**argv){
    require(argc==5||argc==6,"map tape mode horizon [pairs]");
    ifstream map(argv[1]); Map m;m.read(map);
    ifstream door(argv[2],ios::binary);require(bool(door),"tape");
    string kind(argv[3]);int n=atoi(argv[4]);
    require(n>=77&&n<=195,"horizon");
    w.wide=kind=="large";w.instant=kind=="flat";
    require(w.wide||w.instant||kind=="chron"||kind=="keep","scheme");
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        w.sample=true;
        ifstream probe(argv[5]);require(bool(probe),"sample");
        g.probes(probe);require(probe.eof(),"partial");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=kind!="keep";
    for(int i=1;i<=77;i++){w.day=i;add(g,i,door);}
    if(w.instant)for(int i=78;i<=104;i++)add(g,i,door);
    for(int i=78;i<=n;i++){
        w.day=i;
        g.tick=i-1;
        g.advance();
        if(!w.instant)add(g,i,door);
        cout<<i<<' '<<w.first<<' '<<w.rail<<' '<<w.east<<' '<<w.closest<<' '<<w.westLeft<<' '<<w.hidden<<' '<<w.west<<' '
            <<w.outer<<' '<<w.roof<<' '<<w.peak<<' '<<w.low<<' '<<w.ex<<' '<<w.left<<' '
            <<w.entrants<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-port-inc"></a>
## port.inc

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
constexpr int W=384, Y=360, LO=4, HI=380, N=Y*W, Q=213, INF=32767;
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
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static bool west(int,int);
static void bump(int f);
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
        int k=key/N;require(k<53||k>=59,"reserved tier");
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
    array<string,52> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==56,"bad tiles");}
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
        if(margin(x,f))return;
        if(x+m.bx<2012){
            if(west(x,f))return;
            x=2012-m.bx;p.rx=p.lx=1000;
        }
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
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
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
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
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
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
        eastern(x,f,east/1000,r);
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
                if(e<0&&!a.mayL&&i+m.bx>2017){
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
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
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
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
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
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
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
                if(m.room==7&&tick<=10)plan(x,f,49+charge,z,false);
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
            require(x>=LO&&x<=HI&&y>0&&y<343,"sample outside lattice");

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

<a id="src-proof-lean"></a>
## Proof.lean

[回到本节](README.md)

~~~~~~lean
-- The room preceding the seam and the following room share a time
-- parameter. A union of all ingress states with the first date loses it.
theorem calendarJoin {S : Type} (G : Nat → S → Prop)
    (C : Nat → S → Nat → Prop) (A : Nat → S → Prop)
    (B : Nat → S → Nat → Prop) (price : Nat)
    (gateway : ∀ t s, G t s → A t s)
    (pay : ∀ t s u, A t s → C t s u → B t s u)
    (proof : ∀ t s u, B t s u → price ≤ t+u)
    (t : Nat) (s : S) (u : Nat) (g : G t s) (c : C t s u) :
    price ≤ t+u := proof t s u (pay t s u (gateway t s g) c)

theorem cold {w : Bool} {k h t b x : Nat}
    (p : Can w t k h) (j : k < 12) (u : h ≤ x) (mem : (b,x) ∈ cuts) : b < t := by
  cases w
  · exact exclude belowEdges p j u mem belowCuts
  · exact exclude aboveEdges p j u mem aboveCuts

theorem horizontal {w : Bool} {k h t d : Nat} (p : Can w t k h) (j : k < 12)
    (path : 85 ≤ d ∧ h ≤ 1153000 ∨ 92 ≤ d ∧ h ≤ 1158000) :
    162 ≤ d+t := by
  rcases path with ⟨_,u⟩ | ⟨_,u⟩
  · have := cold p j u (b:=76) (by decide)
    omega
  · have := cold p j u (b:=74) (by decide)
    omega

theorem earlyPlate {w : Bool} {k h t d : Nat} (p : Can w t k h) (j : k < 12)
    (b : 102 ≤ d) (u : h ≤ 1211000) : 162 ≤ d+t := by
  have := cold p j u (b:=59) (by decide)
  omega

-- The two-variable check has no dependence on reported row prices.
theorem westChart : (west.all fun a =>
    decide (a.1 ≤ 62 ∧ a.2 < needJ (62-a.1))) = true := by decide
theorem westOnly {i j u h : Nat} (p : Finish j u) (lo : 1277 ≤ j)
    (maxJ : j ≤ h) (band : (i,h) ∈ west) : 63 ≤ i+u := by
  have hi : i ≤ 62 ∧ h < needJ (62-i) :=
    of_decide_eq_true (List.all_eq_true.mp westChart (i,h) band)
  by_cases early : i+u ≤ 62
  · have f := lowerJ p (b:=62-i) (by omega) lo
    omega
  · omega
theorem lastClamp {x h : Nat} (a : 2005 ≤ x) (b : x ≤ 2019)
    (c : h ≤ 1266) (valid : x < 2005 ∨ 2019 < x ∨ h ≤ 1258 ∨ 1312 ≤ h) :
    h ≤ 1258 := by omega
theorem eject {x : Int} (b : 2012-5 ≤ x) (c : x ≤ 2012+5) :
    2005 ≤ x ∧ x ≤ 2019 := by omega

-- If we actually use any inherited fast steps as well as a new
-- request, a slow or non-moving read separates the old and new pulses.
theorem noNineteen {p f s : Nat} (time : p+f+s ≤ 19) (fast : f ≤ 10+10*p)
    (rest : p=0 ∨ f ≤ 10*p ∨ 1 ≤ s) : 4001*f+3170*s ≤ 71187 := by
  by_cases zero : p = 0
  · omega
  by_cases one : p = 1 <;> omega
theorem coldLast {p f s n h : Nat} (top : h ≤ 1379000)
    (time : p+f+s ≤ n) (fast : f ≤ 10+10*p)
    (rest : p=0 ∨ f ≤ 10*p ∨ 1 ≤ s)
    (price : 1451000 ≤ h+4001*f+3170*s ∨ 34 ≤ n) : 20 ≤ n := by
  by_cases e : n ≤ 19
  · have := noNineteen (Nat.le_trans time e) fast rest
    omega
  · omega

-- Last live vertical contact. Last-day table has already *included*
-- the trigger read. Give the earliest admissible activation for free.
theorem carDate (h d : Nat) (a : 85 ≤ h)
    (z : 93 ≤ d ∨ h+8 ≤ d) : 93 ≤ d := by omega
theorem charge (d k z : Nat) (act : 93 ≤ d)
    (case1 : k < 24 → 70 ≤ z) (case2 : k = 24 → 72 ≤ z)
    (case3 : 25 ≤ k → 70 ≤ z) : 162 ≤ d-1+z := by omega
theorem loan (h : Nat) (a : h ≤ 1213) : h+11*5 < 1269 := by omega
theorem clock24 :
    (offers.all fun q => decide (q.1 ≤ 16 ∧ q.2.1 + q.2.2 ≤ 1213)) = true := by decide

theorem direct (r : Nat) (pay :
    (85+77 ≤ r ∨ 92+75 ≤ r ∨ 92+70 ≤ r) ∨
    (142+20 ≤ r ∨ 102+60 ≤ r ∨ 102+63 ≤ r ∨ 102+42+20 ≤ r) ∨
    (77+26+70 ≤ r ∨ 105+59 ≤ r)) : 162 ≤ r := by omega

theorem alternate (a : Nat)
    (d : 3*37+15+40+280 ≤ a ∨ 480 ≤ a ∨ 5*37+1+259 ≤ a) :
    445 ≤ a := by omega
theorem descent (n : Nat) (g : 1123 ≤ 1058+8*n) : 9 ≤ n := by omega
theorem six (m : Nat) (d :
      123+162+120+280 ≤ m ∨ 140+146+120+280 ≤ m ∨
      38+3*37-2+146+120+280 ≤ m ∨ 4*37-2+146+120+280 ≤ m ∨
      123+77+40+445 ≤ m ∨ 38+5*37-2+8+19+40+412 ≤ m ∨
      6*37-2+8+19+40+412 ≤ m) : 685 ≤ m := by omega
theorem whole (g m q : Nat) (p : 685 ≤ m) (x : 653+m+q ≤ g)
    (path : 675 ≤ q ∨ 787 ≤ q) : 2013 ≤ g := by omega
theorem westFirst (g m q : Nat) (p : 685 ≤ m) (x : 653+m+q ≤ g)
    (path : 159+628 ≤ q) : 2125 ≤ g := by omega
theorem earlySign (g a b c : Nat) (t : g ≤ 2192)
    (s : a+222+513+4*37+4*37+225 ≤ g+20)
    (f : b+557+259+4*37+4*37+225 ≤ g+20+8)
    (l : c+1113+4*37+4*37+225 ≤ g+20) :
    a ≤ 956 ∧ b ≤ 883 ∧ c ≤ 578 := by omega
~~~~~~

<a id="src-rescue-cpp"></a>
## rescue.cpp

[回到本节](README.md)

~~~~~~cpp
static void restore(Game& g){
    int num=0;
    for(int x=2012;x<=2017;x++)for(int h=1245;h<=1258;h++){
        int i=x-1960,f=1424-h;
        require(!g.at(i,f).inside,"inside restart");
        for(int q=0;q<=78;q++){
            if(53<=q&&q<=58)continue;
            A v{};
            v.rx=v.lx=v.cred=v.down=1000;
            v.r=v.l=INF;v.grace=5;v.attack=v.hot=v.late=18;v.lease=12;
            v.saveR(INF);v.saveL(INF);
            v.clk=normal(q)?12:17+age(q);
            if(q<2)v.fall=240;
            if(q==2||up(q)||(stuck(q)&&q<69))v.clearWall();
            if(up(q)||(stuck(q)&&q<69))v.r=v.l=0;
            auto put=[&](){
                int j=adr(i,f,q);
                g.start.add(j,v);g.prepared.add(j,v);
                num++;
            };
            put();
            if(flat(q)){
                v.leg=1;v.fall=170;put();
                v.leg=2;v.r=v.l=0;v.fall=240;v.clearWall();put();
            }
        }
    }
    w.entrants=num;
}
~~~~~~

<a id="src-slot-py"></a>
## slot.py

[回到本节](README.md)

~~~~~~python
from still import *
def resp():
    s=staticDriver()
    i=s.index('static void send(');j=s.index('int main(',i)
    s=s[:i]+words('rescue.cpp')+'\n'+s[j:]
    i=s.index('    for(int i=1;i<=77')
    j=s.index('        cout<<i',i)
    return s[:i]+'''    w.day=0;restore(g);
    for(int i=1;i<=n;i++){
        w.day=i;g.advance();
'''+s[j:].replace('w.left','w.left',1)
def buildR(p):
    s=resp().replace('n>=77','n>=1')
    return build(p,nextSource(),fixed(),s)
def escape(n,write):
    with tempfile.TemporaryDirectory(dir=HERE)as t:
        a,r,s=buildR(Path(t))
        k=HERE/'gate.dat'
        z=wsl(a,r,k,'chron',str(n),timeout=458)
        v=[list(map(int,l.split()))for l in z.splitlines()]
        print('shelf',n,v[-1],flush=True)
        h=dict(src=s,rows=v)
        if write or (HERE/f'esc-{n}.json').exists():record(HERE/f'esc-{n}.json',h,write)
        return h
if __name__=='__main__':
    x=escape(int(sys.argv[1]),'--write'in sys.argv)
    print([row[:14]for row in x['rows']if row[3]or row[0]in row[1:3]])
~~~~~~

<a id="src-still-py"></a>
## still.py

[回到本节](README.md)

~~~~~~python
"""A stopped vehicle is present, not passable. Earliest stationary
rider bounds are also valid through the first possible movement read."""
from turnpike import *
def fixed():
    h=landscapeB().splitlines()
    _,r,_,F=atlas()
    c=F.copy()
    for v in r['6b']['entities']:
        if v['type']!='zipMover':continue
        a=box(v['x'],v['y'],v['width'],v['height'])
        need(len(a)*64==v['width']*v['height']and not c&a,'grid car')
        c=c|a
    for j in range(-3,49):
        h[8+j]=''.join('1'if (245+i,-178+j)in c else'0'for i in range(-3,53))
    return '\n'.join(h)+'\n'
def staticDriver():
    s=words('chamber.cpp')
    i=s.index('        if(x>=2088')
    j=s.index('        if(x>=2325',i)
    # A horizontal or vertical transition during the same read may
    # have already ended the stay; record even these as early riders.
    s=s[:i]+'''        if(stage==0){
            if(x>=2092&&x<=2132&&h>=1126&&h<=1152)bill(first);
            if(x>=2212&&x<=2260&&h>=1134&&h<=1160)bill(rail);
        }
'''+s[j:]
    return s
def compileS(p):return build(p,nextSource(),fixed(),staticDriver())
def full(k,n,write):
    with tempfile.TemporaryDirectory(dir=HERE)as t:
        p=Path(t)
        a,r,s=compileS(p)
        q=HERE/'gate.dat';begin=time.monotonic()
        z=wsl(a,r,q,k,str(n),timeout=546)
        v=[list(map(int,l.split()))for l in z.splitlines()]
        print('elapsed',round(time.monotonic()-begin),k,'days',len(v),'end',v[-1],flush=True)
        h=dict(src=s,door=sh(q),scheme=k,rows=v)
        f=HERE/('still-'+k+'-'+str(n)+'.json')
        record(f,h,write)
        return h
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--write',action='store_true')
    arg.add_argument('--days',type=int,default=140)
    arg.add_argument('keys',nargs='*')
    opt=arg.parse_args()
    for k in opt.keys or ['chron']:
        x=full(k,opt.days,opt.write)
        for u in x['rows']:
            if u[0]in u[1:8]or u[0]%10==0:print(*u)
~~~~~~

<a id="src-tide-py"></a>
## tide.py

[回到本节](README.md)

~~~~~~python
"""6a right-hand delivery. No live state is used; layers of raw upper bounds only."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'siphon'))
from siphon import *
import re
CUTOFF=104
def words(tag):
    return (HERE/tag).read_text(encoding='utf-8')
def change(s,x,y,n=1):
    need(s.count(x)==n,('needle',x,s.count(x)))
    return s.replace(x,y)
def source():
    s=code()
    # Extend through the full horizontal sweep, so that a body which can
    # hit the side cap is delivered with its actual column and state bin.
    s=change(s,'W=400','W=424')
    s=change(s,'HI=396','HI=420')
    s=change(s,'s.size()==56','s.size()==60')
    s=change(s,'static bool margin(int x,int f);','''static bool margin(int x,int f);
static bool send(int x,int f,int q,A p);''')
    return change(s,'        if(margin(x,f))return;', '''        if(send(x,f,q,p)){
            if(f+m.by>=-1205)return;
            x=2004-m.bx;
            p.rx=p.lx=1000;
        }
        if(margin(x,f))return;''')
def landscape():
    h=board('6a').splitlines()
    _,_,_,F=atlas()
    for j in range(-3,34):h[8+j]+=''.join('1'if (202+i,-156+j)in F else'0'for i in range(53,57))
    return '\n'.join(h)+'\n'
def driver():
    old=(S6/'tap.cpp').read_text(encoding='utf8')
    return words('duct.cpp')+'\n'+old[old.index('static void fill'):old.index('int main(')]+'\n'+words('deliver.cpp')
def build(d,s,g,w):
    tags=['t.inc','board','go.cpp']
    for name,t in zip(tags,[s,g,w]):(d/name).write_bytes(t.encode())
    out=d/'phase'
    wsl('g++','-O3','-msse4.1','-std=c++20','-Werror','-Wall','-Wextra',d/'go.cpp','-o',out,capture=False,timeout=60)
    return out,d/'board',[sh(d/n)for n in tags]
def record(q,v,write):
    a=(json.dumps(v,separators=(',',':'))+'\n').encode()
    if write:q.write_bytes(a)
    need(q.read_bytes()==a,'reproduced '+q.name)
def compileT(p):return build(p,source(),landscape(),driver())
def deliver(write,days=CUTOFF):
    with tempfile.TemporaryDirectory(dir=HERE)as a:
        d=Path(a)
        b,r,s=compileT(d)
        t=time.monotonic()
        q=d/'gate.dat'
        z=wsl(b,r,str(days),q,timeout=538)
        rows=[list(map(int,x.split()))for x in z.splitlines()]
        print('elapsed',round(time.monotonic()-t),q.stat().st_size,'header',rows[0],'end',rows[-1],flush=True)
        v=dict(src=s,trace=sh(q),bytes=q.stat().st_size,days=days,head=rows[0],rows=rows[1:])
        if days==CUTOFF:
            old=HERE/'gate.dat'
            if write:old.write_bytes(q.read_bytes())
            need(sh(q)==sh(old),'payload')
            record(HERE/'door.json',v,write)
        return v
if __name__=='__main__':
    opt=argparse.ArgumentParser()
    opt.add_argument('--write',action='store_true')
    opt.add_argument('--days',type=int,default=CUTOFF)
    args=opt.parse_args()
    a=deliver(args.write,args.days)
    for r in a['rows']:
        if r[1]or r[2]:print(*r)
~~~~~~

<a id="src-turnpike-py"></a>
## turnpike.py

[回到本节](README.md)

~~~~~~python
"""Static 6b while no rider nor hypothetical contact can have occurred.
Branch on first influence of EITHER vehicle, not on a guessed car time."""
from tide import *
END=146
def nextSource():
    s=code()
    for a,b in [('W=400','W=384'),('Y=248','Y=360'),('HI=396','HI=380'),
                ('array<string,37>','array<string,52>'),('y<240','y<343'),
                ('(m.room==7?2835:2830)','2835')]:
        s=change(s,a,b)
    s=change(s,'static bool margin(int x,int f);','''static bool margin(int x,int f);
static bool west(int,int);''')
    s=change(s,'        if(margin(x,f))return;', '''        if(margin(x,f))return;
        if(x+m.bx<2012){
            if(west(x,f))return;
            x=2012-m.bx;p.rx=p.lx=1000;
        }''')
    return s
def landscapeB():
    _,r,_,F=atlas()
    z=r['6b'];x=1960;y=-1424
    def box(k):return [p for p in z['entities']if p['type']==k]
    def pack(l):return ' '.join(map(str,[len(l)]+[v for row in l for v in row]))
    h=[8,x,y,2012-x,2325-x,22,0,-1081-y,-1000,-1000]
    rows=[' '.join(map(str,h)),pack([[p['x']-x,p['y']-y,p['width'],5]for p in box('jumpThru')]),
          pack([[p['x']-x,p['y']-y-3,p['width'],3]for p in box('spikesUp')]),'0','0']
    for j in range(-3,49):
        rows.append(''.join('1'if (x//8+i,y//8+j)in F else'0'for i in range(-3,53)))
    return '\n'.join(rows)+'\n'
def compileB(p):return build(p,nextSource(),landscapeB(),words('chamber.cpp'))
def chamber(k,write,n=END):
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        d=Path(t)
        a,r,s=compileB(d)
        q=HERE/'gate.dat'
        begin=time.monotonic()
        z=wsl(a,r,q,k,str(n),timeout=532)
        v=[list(map(int,l.split()))for l in z.splitlines()]
        print('elapsed',round(time.monotonic()-begin),k,'body',len(v),'end',v[-1],flush=True)
        h=dict(src=s,door=sh(q),scheme=k,rows=v)
        if n==END:record(HERE/('hall-'+k+'.json'),h,write)
        return h
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--write',action='store_true')
    arg.add_argument('--days',type=int,default=END)
    arg.add_argument('keys',nargs='*')
    opt=arg.parse_args()
    for k in opt.keys or ['chron']:
        x=chamber(k,opt.write,opt.days)
        print('dates')
        for u in x['rows']:
            if u[0]in u[1:8]or u[0]%10==0:print(*u)
~~~~~~

<a id="src-verify-tidelock-py"></a>
## verify_tidelock.py

[回到本节](README.md)

~~~~~~python
"""Verify normalized receipts and their effects; see TESTS.md for full C++ replays."""
from merge6 import *
import claims6,docktest

def mutate(a,z,pin):
    red={}
    def fails(label,reason,act):
        try:act()
        except ValueError as e:
            need(reason in str(e),('other guard',str(e),label))
            red[label]=str(e);return
        raise ValueError('unnoticed '+label)
    def changeRow(label,tag,i,j,item,reason):
        v=copy.deepcopy(a);v[tag]['rows'][i][j]=item
        fails(label,reason,lambda:dockets(v) if tag=='door' else shape(v))
    changeRow('one more event','door',76,1,33,'row length')
    changeRow('unobserved X','door',76,5,2015,'handoff extrema')
    changeRow('move the first cap','door',86,2,0,'dates')
    changeRow('age-free permit','door',90,8,0,'handoff extrema')
    changeRow('early H','harbor',6,1,84,'event')
    changeRow('early V','harbor',14,2,92,'event')
    changeRow('reject hidden west','harbor',102-78,5,0,'event')
    changeRow('lose packet','harbor',14,14,0,'cumulative')
    changeRow('nearer crop','harbor',62,13,1964,'no sudden escape')
    changeRow('top aperture','quay-41',40,10,1374,'recovery terminal')
    changeRow('borrow from tomorrow','still-chron-109',9,15,1,'repeat chronology')
    v=copy.deepcopy(a);v['harbor']['rows'].pop(24)
    fails('missing date','time axis',lambda:receipt(v))
    v=copy.deepcopy(a);v['harbor']['src']=v['still-flat-109']['src']
    fails('stale program','source',lambda:receipt(v))
    _,r,_,F=atlas()
    cut=box(2008,-1272,8,8)
    need(not F&box(2008,-1264,8,8) and cut<=F and len(cut)==1,'the supporting tile')
    fails('break x2012','wall',lambda:geography(r,F-cut))
    fails('plug x2020','wall',lambda:geography(r,F|box(2016,-1280,8,16)))
    fails('wrong clearance','no lip',lambda:geography(r,F|box(2320,-1344,8,8)))
    m=copy.deepcopy(z['book']);m['d24'][0][2]+=50
    fails('early height','late activation',lambda:prices(a,pin,m))
    n=copy.deepcopy(z['book']);n['cold'][2]['rows'][33][-2]=0
    fails('mix heights','paired j',lambda:prices(a,pin,n))
    c=copy.deepcopy(z['book']);c['cold'][0]['reverse'][3][-1]=1401
    fails('inverse collision','inverse j',lambda:prices(a,pin,c))
    d=copy.deepcopy(z['book']);d['tail'][1317-1277][4]-=1
    fails('wrong price at crown','lookup',lambda:prices(a,pin,d))
    fails('one more on every arm','uncovered route',lambda:routes(dict(z['price'],total=163)))
    fails('insufficient clock','range',lambda:security(z['bill'],111))
    fails('extend past range','scope',lambda:security(dict(z['bill'],west=2193)))
    return red
def verify(write):
    prev=ancestry()
    _,r,_,F=atlas()
    geom=geography(r,F);cs=sources()
    a=readSamples()
    z=account()
    red=mutate(a,z,z['inspection'])
    print('prices',z['routes']['main'],z['routes']['short'],z['price']['car'],len(red),flush=True)
    law=claims6.formal(z,write)
    need(len(law['log'])==35 and len(red)==23,'suite count')
    print('Lean',len(law['log']),flush=True)
    with tempfile.TemporaryDirectory(dir=HERE)as tmp:
        ctrl=docktest.check(Path(tmp))
    v=ctrl['seam'];q=ctrl['positive']
    need(v['testCount']==181 and len(v['events'])==150 and len(set(map(str,v['events'])))==26 and
         v['events'][0][:4]==[164,146,2005,-1205]and v['events'][0][6]==[91,-25],'door control')
    need(q['size']==2439 and len(q['loss'])==5 and q['angles']==[[0,190],[1,61],[2,90]],'admitted probes')
    modules=['tide','turnpike','still','harbor','slot','pier6','accounts','merge6','docktest','claims6']
    for k in modules:need(Path(sys.modules[k].__file__).parent==HERE,'module '+k)
    need(Path(sys.modules['quay'].__file__).parent==P/'gantry','parent quay')
    keep=[k+'.py'for k in modules]+[k+'.json'for k in a]+[
        'bids.py','verify_tidelock.py','gate.dat','duct.cpp','deliver.cpp','chamber.cpp',
        'rescue.cpp','Proof.lean','Tidelock.lean']
    expose={'from6a.inc':source(),'from6a.cpp':driver(),'from6a.txt':landscape(),
            'port.inc':portSource(),'port.cpp':portDriver(),'stationary.txt':fixed(),
            'west.inc':nextSource(),'west.cpp':pier6.src()}
    for k,t in expose.items():
        p=HERE/k
        if write:p.write_bytes(t.encode())
        need(p.read_bytes()==t.encode(),'delivered '+k)
        keep.append(k)
    return dict(files={k:sh(HERE/k)for k in keep},parents=prev,physical=cs,geometry=geom,
         **z,logic=law,controls=ctrl,negative=red,liveGameAdvanced=False)
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--write',action='store_true')
    w=arg.parse_args().write
    z=verify(w)
    ref=HERE/'certificate.json';body=(json.dumps(z,ensure_ascii=False,indent=1)+'\n').encode()
    if w:ref.write_bytes(body)
    need(ref.read_bytes()==body,'certificate')
    print('verified',z['bill']['ms'],z['bill']['westMs'],len(z['logic']['log']),len(z['negative']),
          z['inspection']['door']['total'],z['controls']['positive']['size'],sh(ref))
~~~~~~

<a id="src-west-cpp"></a>
## west.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Meter{
    bool sample=false,wide=false,instant=false;
    int day=0,first=0,rail=0,east=0,ex=0,peak=0,low=0,west=0,hidden=0,closest=0,outer=0,roof=0;
    int left=2012,under=0;
    int westLeft=0,snap=0;
    long long entrants=0,boxes=0;
    void bill(int& v){if(!v)v=day;}
    bool seen(int x,int h,int stage){
        if(sample)return false;
        left=min(x,left);
        if(x<=1966)bill(outer);
        if(h>=1379)bill(roof);
        if(stage==0){
            if(x>=2092&&x<=2132&&h>=1126&&h<=1152)bill(first);
            if(x>=2212&&x<=2260&&h>=1134&&h<=1160)bill(rail);
        }
        if(x>=2325){
            bill(east);
            ex=max(ex,x);
            peak=max(peak,h+5*int(stage!=0));
            low=max(low,2000-h+5*int(stage!=0));
            return true;
        }
        if(x>=2197)bill(closest);
        return false;
    }
} w;
static void bump(int){w.bill(w.roof);}
static bool margin(int x,int f){return w.seen(x+1960,1424-f,0);}
static void eastern(int,int,int,int){}
static bool hit(int stage,int key,A){
    return w.seen(key%W+1960,1424-key/W%Y,stage);
}
static bool west(int x,int h){
    (void)x;(void)h;
    return true;
}
static void restore(Game& g){
    int num=0;
    for(int x=2012;x<=2017;x++)for(int h=1211;h<=1258;h++){
        int i=x-1960,f=1424-h;
        require(!g.at(i,f).inside,"inside restart");
        for(int q=0;q<=78;q++){
            if(53<=q&&q<=58)continue;
            A v{};
            v.rx=v.lx=v.cred=v.down=1000;
            v.r=v.l=INF;v.grace=5;v.attack=v.hot=v.late=18;v.lease=12;
            v.saveR(INF);v.saveL(INF);
            v.clk=normal(q)?12:17+age(q);
            if(q<2)v.fall=240;
            if(q==2||up(q)||(stuck(q)&&q<69))v.clearWall();
            if(up(q)||(stuck(q)&&q<69))v.r=v.l=0;
            auto put=[&](){
                int j=adr(i,f,q);
                g.start.add(j,v);g.prepared.add(j,v);
                num++;
            };
            put();
            if(flat(q)){
                v.leg=1;v.fall=170;put();
                v.leg=2;v.r=v.l=0;v.fall=240;v.clearWall();put();
            }
        }
    }
    w.entrants=num;
}

int main(int argc,char**argv){
    require(argc==5||argc==6,"map tape mode horizon [pairs]");
    ifstream map(argv[1]); Map m;m.read(map);
    ifstream door(argv[2],ios::binary);require(bool(door),"tape");
    string kind(argv[3]);int n=atoi(argv[4]);
    require(n>=1&&n<=195,"horizon");
    w.wide=kind=="large";w.instant=kind=="flat";
    require(w.wide||w.instant||kind=="chron"||kind=="keep","scheme");
    auto ptr=make_unique<Game>(m,n,32);
    Game&g=*ptr;g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        w.sample=true;
        ifstream probe(argv[5]);require(bool(probe),"sample");
        g.probes(probe);require(probe.eof(),"partial");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=kind!="keep";
    w.day=0;restore(g);
    for(int i=1;i<=n;i++){
        w.day=i;g.advance();
        cout<<i<<' '<<w.first<<' '<<w.rail<<' '<<w.east<<' '<<w.closest<<' '<<w.westLeft<<' '<<w.hidden<<' '<<w.west<<' '
            <<w.outer<<' '<<w.roof<<' '<<w.peak<<' '<<w.low<<' '<<w.ex<<' '<<w.left<<' '
            <<w.entrants<<' '<<g.start.list.size()<<' '<<g.rows<<' '<<g.start.arc<<endl;
    }
}
~~~~~~

<a id="src-west-inc"></a>
## west.inc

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
constexpr int W=384, Y=360, LO=4, HI=380, N=Y*W, Q=213, INF=32767;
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
static void eastern(int x,int f,int distance,int right);
static bool margin(int x,int f);
static bool west(int,int);
static void bump(int f);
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
        int k=key/N;require(k<53||k>=59,"reserved tier");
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
    array<string,52> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==56,"bad tiles");}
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
        if(margin(x,f))return;
        if(x+m.bx<2012){
            if(west(x,f))return;
            x=2012-m.bx;p.rx=p.lx=1000;
        }
        if(f>m.sy)return;
        if(f<m.foot+5){
            bump(f);
            A b=p;b.down=b.cred=1000;
            submit(x,m.foot+5,q,b);
            if(f<m.foot)f=m.foot;
            p.down=p.cred=1000;
        }
        int z=f;
        if(at(x,z).inside)return;
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;
        if(flat(q)&&(at(x,z).ground||f<=m.foot+5)&&p.leg==1){
            A j=p;j.leg=0;j.fall=0;
            submit(x,f,q,j);
        }
        if(!(mode&4096)&&abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(f<=m.foot+5||at(x,z-1).stand||at(x,z).optional)){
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
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2835:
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
            if(y>f&&m.onPlate(x,y-1)&&!(mode&16384)){
                if(flat(q)&&p.leg&&at(x,y-1).slip){
                    v.rx=v.lx=v.down=1000;v.cred=max(500,int(v.cred));
                    for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
                }
                break;
            }
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&p.leg&&y>=f&&a.slip;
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
        eastern(x,f,east/1000,r);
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
            if(at(x,f+i).inside||(!(mode&16384)&&m.onPlate(x,f+i-1)))break;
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
        if((mode&2)||(abs(x-m.gx)<=11&&f>=m.gy-7&&f<=m.gy+18))charge=true;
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
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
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
                if(m.room==7&&tick<=10)plan(x,f,49+charge,z,false);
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
            require(x>=LO&&x<=HI&&y>0&&y<343,"sample outside lattice");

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
