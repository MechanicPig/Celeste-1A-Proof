# baton · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Baton.lean](Baton.lean)

- [audit.py](#src-audit-py)
- [baton.cpp](#src-baton-cpp)
- [batonfilms.py](#src-batonfilms-py)
- [lattice.py](#src-lattice-py)

<a id="src-audit-py"></a>
## audit.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. Run lattice.py for the seven static scans.
Aggregate and check their input fingerprints; independently exercise
C# coverage, counterexamples, the tube, moving rooms and arithmetic.
"""
from lattice import *
from config import box
import batonfilms as films,config,rails,proof,math,struct
from fractions import Fraction as Q

def signals(F):
    k=read(P/'landmarks/certificate.json')
    a=k['conditionedRoof']['1']
    need(a['survivingFootAtLeast']==3 and a['minUpFoot']==-3 and a['rise']==6,'1 upward')
    for y in range(-3,12):
        for h in (6,11):
            xs=[x for x in range(4,317) if not box(x-4,y-h,8,h)&F]
            need(xs==list(range(252,285)),('shaft',y,h,xs[:2],xs[-2:]))
    need(not box(248,-40,40,51)&F and box(240,-24,8,32)<=F and box(288,-24,8,32)<=F,'wall tube')
    need(world()[1]['2']['plates']==[[8,160,40,5]] and not world()[1]['1']['plates'],'slat')
    guard=rails.KB/'Player.cs';body=guard.read_text(encoding='utf-8-sig')
    def seg(left,right):return body.split(left,1)[1].split(right,1)[0]
    wall=seg('private void OnCollideH','private void OnCollideV')
    init=seg('private void DashBegin()', 'private void DashEnd()')
    normal=seg('private void NormalEnd()', 'public void ClimbTrigger')
    grip=seg('private void ClimbEnd()', 'private int ClimbUpdate()')
    clear='wallSpeedRetentionTimer = 0f;'
    need(body.count('wallSpeedRetentionTimer = 0.06f;')==1 and
        wall.index('wallSpeedRetentionTimer = 0.06f;')<wall.rindex('dashAttackTimer = 0f;') and
        clear in normal and clear in grip and 'varJumpTimer' not in normal+init and
        'dashAttackTimer = 0.3f;' in init and 'varJumpTimer -= Engine.DeltaTime;' in body
        and 'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);' in body,'timers')
    keys=['if (wallBoostTimer > 0f)','if (forceMoveXTimer > 0f)','if (wallSpeedRetentionTimer > 0f)',
          'if (hopWaitX != 0)','MoveH(Speed.X * Engine.DeltaTime, onCollideH);']
    indices=[body.index(i) for i in keys]
    need(indices==sorted(indices),'tick order')
    fp=lambda x:struct.unpack('<f',struct.pack('<f',x))[0]
    dt=fp(.0166667);rounding=Q(1,2**18)
    calendar={}
    for t,n in [(.06,4),(.1,6),(.2,12),(.25,15),(.3,18)]:
        z=fp(t);dates=[z]
        while z>0 and len(dates)<40:z=fp(z-dt);dates.append(z)
        need(len(dates)==n+1,'timer duration');calendar[str(t)]=dates
    need(14.999<900*dt<15.001 and 6*15.001<105 and 3*15.001<52.5
        and .5+5*(1.751+.667)+.667<15 and .5+6*(1.751+.667)<16,'locks')
    need(240*dt-rounding>4 and 325*dt+.5+rounding<6.5 and 170*dt+.5+rounding<3.5 and
         Q(105,2)*dt+rounding<.876 and 40*dt+rounding<.667 and
         all(v*dt+Q(1,2**16)<(math.ceil(1000*v/60)+2)/1000 for v in range(2401)),'outward')
    need(160*dt+rounding<2.667 and 185*dt+rounding<3.084,'dormant')
    return dict(timer=calendar,shaft=[252,284],lastReadF=[3,11],seed=[6,-24,-9,289,337])
def examples(folder,exe,grid):
    tests=films.collect(folder,True);case=films.hook(folder)
    badexe=folder/'legacy';config.compile_to(badexe)
    def run(binary,i,mode,name):
        return subprocess.run(['wsl.exe','--exec',wslpath(binary),wslpath(grid),str(i),'120',str(mode),
            '0',wslpath(folder/(name+'.rows'))],capture_output=True,text=True,timeout=60)
    rejected={}
    for name,i,flag,who,want in [
         ('past',2,0,badexe,'61 150 0 now 64 147 0'),
         ('oldmapper',2,0,badexe,'59 150 34 now 61 150 23'),
         ('hook',2,65536,exe,'19 150 24 now 19 150 2 after 11'),
         ('1',1,64,exe,'252 52 40 now 252 52 2 after 1195')]:
        p=run(who,i,flag,name)
        need(p.returncode==5 and want in p.stderr,('mutant',name,p.returncode,p.stdout,p.stderr[:450]))
        rejected[name]=p.stderr.strip().splitlines()
    for i,n in [(1,'1'),(2,'2'),(3,'3'),(4,'3b'),(2,'hook')]:
        num=26 if n=='hook' else tests['splits'][n]['samples']
        p=run(exe,i,0,n)
        need(p.returncode==0 and p.stdout.strip()==f'{i} tested {num}',('control',n,p.stdout,p.stderr[:450]))
    head=films.sim.compress(films.sim.expand(read(films.D/'1.plan')['inputs'])[:75])
    incoming=head+['21,R,K','45','2,J','15,U,X','3,L,G,J','40']
    suffix=[[],['6,R'],['1,R,J','1,L,G,K','4,R']]
    rows=[]
    for j,a in enumerate(films.runs([dict(inputs=incoming+v,stop_on_room=False,time=True,player=True,
                                   rows='last') for v in suffix])):
        p=a['player']
        need(a['stop']=='done' and a['room']=='2' and not a['transitioning'] and
             a['time']==(189 if not j else 195)*170000,'retention phase')
        row=films.state(p,6 if j else 0)
        if not j:
            need(row[1:4]==[252,-9,1] and p['wallSpeedRetentionTimer']==.0433333 and
                 p['wallSpeedRetained']==-61.66671 and p['dashAttackTimer']==0,'cold example')
        else:
            need(252<=row[1]<=284 and -24<=row[2]<=-9 and max(row[4:6])<=289 and
                 max(row[6:8])<=337 and row[8:10]==[7,0] and row[11:13]==[0,0],'tube witness')
        rows.append(row)
    more=next(e['f']for e in read(films.D/'3.state')['entities']if e['type']=='Celeste.Player')
    keys=['Position','wallSpeedRetained','wallSpeedRetentionTimer','dashAttackTimer']
    need([more[k]for k in keys]==[[538,-193],210.99991,.009999901,0],'banked 3')
    return dict(actual=tests,counterexample=case,disallowed=rejected,
            armed=dict(inputs=incoming,suffix=suffix,seen=rows,door3=[more[k]for k in keys]))
def scan():
    out={};records={};pars=parent()
    for name,(i,mask,h) in lanes.items():
        path=HERE/f'lane-{name}.json'
        a=read(path);s=a['dense'];t=a['changedOnly'];u=a['admit']
        need(a['parent']==pars and a['key']==name and s['mode']==mask|16 and
             t['mode']==u['mode']==mask and all(v['room']==i and not v['reload'] for v in (s,t,u))
             and not t['door'] and not s['door'] and u['door'] and
             t['date']==s['date']==s['deadline']==t['deadline']==h-1 and u['date']==u['deadline']==h
             and s['checksum']==t['checksum'] and s['nonempty']==t['nonempty'] and
             s['verticalCells']>t['verticalCells'],('rebuild lane',name))
        records[name]=sh(path)
        out[i]=min(out.get(i,999),s['date']+1)
    return records,dict(zip(('1','2','3','3b'),[out[i]for i in range(1,5)]))
def bill(d):
    f=read(P/'passgraph/certificate.json')['prefix']['components']
    sp=read(P/'spindle/certificate.json')
    need([r['room']for r in f]==['1','2','3','4','3b','5'] and
        sp['bill']['first9']==490 and sp['bill']['coil']==135 and sp['bill']['remaining']==382
        and min(sp['westFirst']['viaNoTapeOrTape'])==493 and sp['bill']['upper']==2887,'parent prices')
    fees=[]
    for n,r in enumerate(f):
        room=r['room'];x=d[room];s=x+38
        reload=s if not n else (s+28 if room=='5' else r['offers'][1]['paid'])
        detour=min(3*40,4*37) if room=='5' else 3*37
        total=min(s,reload,detour)
        need(total==s and (room!='5' or s+28<=detour),'unpaid detour')
        fees.append([room,x,s,reload,detour,total])
    start=sum(v[-1]for v in fees);fork=start+490+135
    need(start==547 and fork==1172,'new price')
    return dict(firstSix=fees,startTo6=start,firstFork=fork,lower=fork+382,
                lowerMs=(fork+382)*17,ifWestFirst=fork+493,upper=2887)
def kernel():
    path=HERE/'Baton.lean'
    res=subprocess.run([str(ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'),
        '-DwarningAsError=true',str(path)],text=True,encoding='utf8',capture_output=True,timeout=90)
    s=res.stdout+res.stderr
    need(not res.returncode and not any(q in s for q in ['Lean.ofReduceBool','sorryAx']) and
         all('Baton.'+q in s for q in ['tail','disjoint','firstExit','secondExit','seed','confined',
              'corridor','bill','chapter']),s[:1200])
    return s.strip().splitlines()
def main(write):
    records,dates=scan()
    rail=rails.audit()
    # Validate the original (independent) moving-room rows only.
    le=proof.lean(rail,False);own=kernel()
    dates.update({'4':rail['limit4'],'5':rail['limit5']})
    costs=bill(dates)
    s=signals(films.F)
    try:signals(films.F-{(36,-3)})
    except ValueError as e:need(str(e)=='wall tube',str(e))
    else:raise ValueError('admitted opened wall')
    print('lanes, calendar, geometry, Lean OK',flush=True)
    with tempfile.TemporaryDirectory(dir=HERE)as directory:
        f=Path(directory);control=examples(f,*build(f))
    rec=dict(parents={n:sh(P/n/'certificate.json')for n in ('landmarks','passgraph','spindle','stride')},
        code={n:sh(HERE/n)for n in ('audit.py','Baton.lean','batonfilms.py','lattice.py','baton.cpp')},
        reused={n:sh(P/'stride'/n)for n in ('config.py','rails.py','stridefilms.py','stride.cpp','proof.py')},
        lanes=records,geometry=s,railProof=le,kernel=own,rails=rail,controls=control,bill=costs,liveAdvanced=False)
    dest=HERE/'certificate.json'
    if write:dest.write_bytes((json.dumps(rec,indent=1)+'\n').encode('utf8'))
    need(read(dest)==rec,'drift')
    print('passed',costs,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    main(ap.parse_args().write)
~~~~~~

<a id="src-baton-cpp"></a>
## baton.cpp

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
constexpr int W=320, Y=216, LO=4, HI=316, N=Y*W, Q=59, INF=32767;
// q=0,1 normal incl Climb without/with stock; q=2 F0; q=3..12 U; q=13..22 diagonally up.
// 23/24 hot WB or spring; 25..34 other dashes. 35..48: launch/recent
// jump up to age 6; 49..56: launch/recent hyper up to age 3.
bool up(int q){return q>=3&&q<=12;}
bool diag(int q){return q>=13&&q<=22;}
bool flat(int q){return q>=25&&q<=34;}
bool hot(int q){return q==23||q==24;}
bool normal(int q){return q<2||hot(q)||q>=35;}
bool locked(int q){return q>=35;}
bool stock(int q){return q==1||q==24||(q>=35&&q%2==0);}
bool hold(int q){return locked(q)&&((q<47)||(q>=49&&q<55));}
int age(int q){return q==2?0:q>=25?q-24:(q-3)%10+1;}
int adr(int x,int f,int q=0){return (q*Y+f)*W+x;}
int cap(int u){return u>2400?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>2400?W*1000+2000:(1000*v+59)/60+2;}
int keep(int v,int k){return min(v,73*(k+1));}
struct alignas(16) A{
    uint16_t r,l,sr,sl,clk,grace,cred;
    uint8_t hot,attack;
    uint16_t sr2,sl2,sr3,sl3,sr4,sl4,rx,lx;
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;
        sl=left?sl2:0;sl2=left?sl3:0;sl3=left?sl4:0;sl4=0;
    }
    // clk=1+min(11,age), plus 16 if a phase still in Dash has charge.
    bool grow(A t){
        struct Pair{__m128i x,y;};
        const auto a=bit_cast<Pair>(*this),b=bit_cast<Pair>(t);
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),128);
        auto e=_mm_max_epu16(a.y,b.y);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==32 && offsetof(A,hot)==14);
A combine(A a,A b){a.grow(b);return a;}
struct Table{
    vector<A> m;vector<int> list;vector<char> queued;
    bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        arc++;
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
            int x=i%W,f=(i/W)%Y,q=i/N;
            op(x,f,q,m[i]);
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
    array<string,33> tiles;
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
    bool edge=false,inside=false,stand=false,ground=false,charge=false,
         wall=false,right=false,left=false,blockedR=false,blockedL=false,mayR=false,mayL=false,
         slip=false,optional=false,spring=false,snap=false,drift=false;
    int bar=0;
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
            a.blockedR=m.rock(x+1,y,6);
            a.blockedL=m.rock(x-1,y,6);
            a.mayR=(!a.stand&&m.rock(x+1,y,11))||a.blockedR;
            a.mayL=(!a.stand&&m.rock(x-1,y,11))||a.blockedL;
            a.xl=a.blockedL||x==LO?x:at(x-1,y).xl;
            a.slip=m.bot(x,y)||m.rock(x,y,11)||m.onPlate(x,y-1);
            // Corrections that finish here vertically can originate
            // in contact with a ceiling at this very height.
            for(int i=1;i<=5;i++){
                a.left|=m.rock(x-i,y,a.stand?6:11);
                a.right|=m.rock(x+i,y,a.stand?6:11);
            }
            a.wall=a.left||a.right;
            for(int h:{6,11})if(m.rock(x,y,h)&&!m.rock(x,y+1,h)){
                for(int d:{-1,1})for(int j=1;j<=5;j++)if(!m.rock(x+d*j,y,h)){
                    a.corner|=1u<<(d*j+5);break;
                }
            }
            for(int i=0;i<4;i++)a.snap|=m.bot(x,y+i);
            a.drift=m.plate(x,y,11);
            for(auto &z:m.plates)if(z.hits(x,y,11)&&y<=z.y+6)a.bar=max(a.bar,y-z.y);
            for(auto &z:m.springs)if(z.hits(x,y,11))a.spring=true;
            for(auto &z:m.crumble)if(x>=z.x-12&&x<=z.x+z.w+12&&y>=z.y-8&&y<=z.y+28){
                a.optional=a.wall=a.left=a.right=a.mayL=a.mayR=a.snap=a.slip=true;
                a.corner=2047;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
            }
        }
        for(int y=0;y<Y;y++)for(int x=HI;x>=LO;x--){
            auto &a=at(x,y);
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
        if(at(x,z).inside)return;
        if(z<=5){won=true;tops[x]=1;hand[x]=combine(hand[x],p);return;}
        // Clip to surviving continuations only. 2's west and 3's
        // west bottom holes always lead to the preceding room.
        if(f>195||(m.room>1&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
        if(!(mode&32)&&ceiling[z]>horizon-tick)return;
        if(locked(q)&&(at(x,z-1).stand||at(x,z-1).optional))q=int(stock(q));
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
        bool fastH=q>=57;
        if(fastH)q-=57;
        int gain=(q==2||flat(q)?0:up(q)?4001:diag(q)?2830:
                  hot(q)?(m.room==2?3084:2667):q>=49?876:(fastH||q>=35)?1751:2001);
        int u=gain+p.cred;
        int y0=f-u/1000,y1=f+((q<2||flat(q)||hot(q))?5:0);
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&y>=f&&a.slip;
            if(over){
                A c=v;c.cred=max(500,int(c.cred));
                for(auto b=a.corner;b;b&=b-1)rise(clamp(x+countr_zero(b)-5,LO,HI),y,q,c);
            }
            if(under){v.cred=max(500,int(v.cred));v.rx=v.lx=1000;}
            if(under)for(int j=max(LO,x-4);j<=min(HI,x+4);j++)rise(j,y,q,v);
            else if(!a.inside)rise(x,y,q,v);
        }
        if(flat(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
            corrected.rx=corrected.lx=1000;
            if(b.optional)for(int i=x-1;i<=x+1;i++)for(int j=f-4;j<=f+4;j++)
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
                        rise(z,k,q,corrected);
                    }
        }
    }
    void sweep(int x,int f,int q,A p){
        auto &o=at(x,f);
        if(q==2||up(q)){swept.add(adr(x,f,q),p);return;}
        int l=o.xl,r=o.xr;
        int east=p.rx+reach(p.r),west=p.lx+reach(p.l);
        if(!(mode&1)){l=max(l,x-west/1000);r=min(r,x+east/1000);}
        for(int i=l;i<=r;i++){
            auto &a=at(i,f);A v=p;
            int e=i-x;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(e>=0&&a.mayR){
                v.saveR(p.r);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if(flat(q)||(diag(q)&&!a.blockedR))v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if(flat(q)||(diag(q)&&!a.blockedL))v.l=p.l;
            }
            swept.add(adr(i,f,(q<2&&abs(e)>2)?q+57:q),v);
        }
    }
    void plan(int x,int f,int q,A p,bool air=true){
        auto &a=at(x,f);
        auto put=[&](int y,A u){prepared.add(adr(x,y,q),u);};
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
        if(a.drift)p.cred=1000;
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
                A v=p;v.cred=air?1000:p.cred;
                put(f-i,v);
            }
        }
    }
    void begin(int x,int f,int source,A p){
        int ago=(p.clk&15)-1,t=min(11,ago+1);
        auto &a=at(x,f);
        bool active=!normal(source);
        bool floor=a.ground&&!locked(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if(mode&2)charge=true;
        bool grace=floor||p.grace;
        int last=grace?(floor?5:p.grace-1):0;
        A v=p;
        if(!a.blockedR)v.r=max(p.r,p.sr);
        if(!a.blockedL)v.l=max(p.l,p.sl);
        v.pass(a.mayR,a.mayL);
        if(v.hot)v.hot--;
        if(v.attack)v.attack--;
        v.grace=last;v.clk=t+1;
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.clk=1;c.clearWall();c.attack=0;
            if(mode&65536)c.hot=0; // old F0 bug
            // Refund and delayed ClimbHop precede beforeDashSpeed.
            if(!(mode&64)){c.l=max(130,int(c.l));c.r=max(130,int(c.r));}
            plan(x,f,2,c,false);
        }
        if(source==2){
            auto b=v;b.clk=2+16*int(charge);
            b.r=max(170,int(v.r));b.l=max(170,int(v.l));
            plan(x,f,13,b);
            b.r=max(240,scale(v.r));b.l=max(240,scale(v.l));
            plan(x,f,25,b);
            b.r=b.l=0;b.clearWall();b.attack=17;
            plan(x,f,3,b);
        }else if(active&&age(source)<10){
            A b=v;b.clk+=16*int(charge);
            plan(x,f,source+1,b);
            if(diag(source))plan(x,f,source+1+12,b);
        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source))z.r=z.l=0;
            if(diag(source))z.r=z.l=114;
            if(hold(source))plan(x,f,source+2,z,false);
            else plan(x,f,charge,z,active);
        }
        // Hidden height survives an intervening dash, even if the
        // current Y speed is zero. The WB trigger is a separate clock.
        if(!active&&p.hot)plan(x,f,23+charge,c,false);
        if((p.attack&&a.wall)||(mode&8)){
            A z=c;z.hot=18;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            plan(x,f,23+charge,z,active);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        if(a.wall||grace||(active&&a.bar)){
            int fixed=(active&&grace?260:205);
            A z=c;z.hot=z.grace=z.attack=0;
            z.r=cap(max(fixed,int(v.r)-base+((grace||a.right||a.bar)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+((grace||a.left||a.bar)?49:0)));
            plan(x,f,35+charge,z,active);
            if(active&&grace){
                z.r=z.l=325;
                plan(x,f,49+charge,z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=205;z.rx=z.lx=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,(p.hot?23:0)+charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=1000;
                plan(i,f,charge,z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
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
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,16>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>a.clk>>a.grace>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx){
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<196,"sample outside lattice");
            if(locked(q)&&(at(x,y-1).stand||at(x,y-1).optional))q=int(stock(q));
            int k=adr(x,y,q);
            if(t){
                require(t==last+1,"gap in sample");
                won=false;tick=0;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if((y<=5?!tops[x]:!a.le(v))){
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
    void run(bool fresh){
        bool cold=m.room>1&&!fresh;
        A startval{};startval.clk=cold?1:12;startval.rx=startval.lx=startval.cred=(mode&2048)?500:1000;
        if(cold){
            if(!(mode&128)){startval.saveR(INF);startval.saveL(INF);}
            startval.attack=(mode&256)?0:18;
        }
        int lo=fresh?m.sx:m.left,hi=fresh?m.sx:m.right,f=fresh?m.sy:m.foot;
        if(mode&32768){require(m.room==2&&cold,"tube");tick=6;startval.clk=7;startval.attack=0;}
        for(int x=lo;x<=hi;++x){
            A b=startval;
            if(mode&32768){
                b.clearWall();b.saveL(337);b.saveR(337);
                b.rx=b.lx=b.cred=1000;
                b.l=b.r=289;
                for(int j=f-15;j<=f;j++)start.add(adr(x,j,1),b);
            }else start.add(adr(x,f,1),b);
        }
        for(int i=tick+1;i<=horizon&&!won;i++){
            advance();
            if(mode&4){
                int least=Y,west=LO,v=0;
                for(int k:start.list){
                    least=min(least,k/W%Y);west=max(west,k%W);v=max(v,int(start.m[k].r));
                }
                if(i%5==0||won)cerr<<m.room<<" "<<i<<" high "<<least<<" right "<<west<<" r "<<v<<" dirty "<<start.list.size()<<endl;
            }
        }
        uint64_t hash=0xcbf29ce484222325ULL,occupied=0;
        for(Table* t:{&start,&prepared,&swept}){
            for(int i=0;i<int(t->m.size());i++)if(t->m[i].clk){
                occupied++;
                hash=(hash^i)*0x100000001b3ULL;
                for(auto v:bit_cast<array<uint64_t,4>>(t->m[i]))hash=(hash^v)*0x100000001b3ULL;
            }
        }
        cout<<m.room<<" "<<fresh<<" "<<mode<<" "<<horizon<<" "<<tick<<" "<<won<<" "
            <<rows<<" "<<start.arc<<" "<<prepared.arc<<" "<<swept.arc<<" "<<occupied<<" "<<hash;
        for(int i=0;i<W;i++)if(tops[i]){
            int j=i;while(i+1<W&&tops[i+1])i++;
            cout<<" "<<j+m.bx<<"-"<<i+m.bx;
        }
        cout<<endl;
        if(mode&1024)for(int i=0;i<W;i++)if(tops[i])
            cout<<i+m.bx<<" "<<hand[i].sr<<" "<<hand[i].sl<<" "<<int(hand[i].hot)<<endl;
    }
};
int main(int argc,char**argv){
    require(argc>=5,"args grid room horizon mode [reload]");
    ifstream input(argv[1]);array<Map,4> maps;
    for(auto &a:maps)a.read(input);
    auto selected=maps.at(atoi(argv[2])-1);
    auto game=make_unique<Game>(selected,atoi(argv[3]),atoi(argv[4]));
    if(argc>6){
        ifstream in(argv[6]);game->probes(in);return 0;
    }
    game->run(argc>5&&atoi(argv[5]));
}
~~~~~~

<a id="src-batonfilms-py"></a>
## batonfilms.py

[回到本节](README.md)

~~~~~~python
"""One-step checks on unedited C# films starting at the native chapter root.
These are positive controls, not the domain of the theorem.
"""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'stride'))
from config import ROOT,P,need,sh,wslpath,read,atlas,box,world
from films import sim,runs,join,rows_from_receipt,START,EXE
import math
D=ROOT/'fork1/race_resume'

F=atlas()[-1]
crumb=world()[1]['3b']['optional']
def relaxed(x,y):
    return bool(box(x-4,y-12,8,11)&F) or any(
        l+872-12<=x<=l+872+w+12 and z-736-8<=y-1<=z-736+28 for l,z,w,h in crumb)
def state(p,t,prev=None):
    x,y=p['Position'];vx,vy=p['Speed'];u,v=p['DashDir']
    dash=p['StateMachine.State']==2
    a=min(11,12-round(60*max(p['dashCooldownTimer'],0)))
    clk=a+1;d=p['Dashes'];hot=0
    grace=max(0,round(60*p['jumpGraceTimer'])-1)
    if p['wallSpeedRetentionTimer']>0:w=p['wallSpeedRetained']
    else:w=0
    attack=max(0,round(60*p['dashAttackTimer'])) if u==0 and v==-1 else 0
    if p['varJumpSpeed'] in (-160,-185) and p['varJumpTimer']>0:
        hot=max(0,round(p['varJumpTimer']*60)-1)+(3 if p['varJumpSpeed']==-160 else 5)
    if not dash and vy<-105 and vy!=-120:
        hot=max(hot,max(0,math.ceil((-vy-105)/15)-1))
    if dash:
        if not a:q=2;vx=p['beforeDashSpeed'][0]
        elif u==0 and v==-1:q=2+a
        elif v<0:q=12+a
        else:q=24+a
        clk+=d*16
    elif vy<-105 and vy!=-120:
        q=23+d
    elif t and p['varJumpTimer']==.2 and vy in (-105,-52.5) and not p['AutoJump']:
        q=(49 if vy==-52.5 else 35)+d
    elif prev and (35<=prev[3]<47 or 49<=prev[3]<55):
        q=prev[3]+(prev[3]%2)+1+d
    else:q=d
    if q>=35 and relaxed(x,y):q=d
    def speed(z):
        return math.ceil(max(0,z)*(1.201 if u and v>0 else 1))
    wx,wy=p['movementCounter']
    k=math.ceil(max(p['wallSpeedRetentionTimer'],0)*60)
    return [t,x,y,q,speed(vx),speed(-vx),speed(w),speed(-w),clk,grace,
            math.ceil(1000*(.5-wy)),hot,attack,
            *(speed(s) if j<=k else 0 for j in [2,3,4]for s in (w,-w)),
            math.ceil(1000*(.5+wx)),math.ceil(1000*(.5-wx))]

def collect(folder,stress=False):
    result=read(D/'result.json');movie=ROOT/result['source']
    need([result[k] for k in ['map','side','slot','valid','completed','recorded_from_start',
          'native_ticks_100ns']]==['Celeste/1-ForsakenCity','A',14,True,True,True,490790000],'upper')
    words=rows_from_receipt(movie)
    z,=runs([dict(inputs=join(words),stop_on_room=False,time=True,track=['ZipMover'])])
    need(z['stop']=='cutscene' and z['events'][-1][1:]==['cutscene','end_city'] and
         z['time']==2887*170000,'uninterrupted control')
    base=read(START)['frame'];c={a:(f,z['times'][f-base-1]//170000)for f,k,a in z['events']if k=='entered'}
    c['1']=(base,0)
    names=['1','2','3','4','3b','5','6']
    need([c[n][1]for n in names]==[0,120,269,407,529,657,818],'other film')
    out={};queue=[];meta=[]
    for j,n in enumerate(names[:-1]):
        src=D/(n+'.state');snap=read(src);start,prior=c[n]
        actor=next(e for e in snap['entities']if e['type']=='Celeste.Player')
        machine,=[m['f']['state']for m in actor['c'] if m['type']=='Monocle.StateMachine']
        need(machine==0,'non-normal intro')
        p={**actor['f'],'StateMachine.State':machine}
        need(start==snap['frame'] and p['movementCounter']==[0,0] and
             not any(p[k][1]for k in ('currentLiftSpeed','lastLiftSpeed')),('dirty entry',n))
        if j:need(z['frames'][start-base-1][1:3]==p['Position'],'bad join')
        q=sim.expand(words[j]);group=[];record=[]
        prefix=[]
        for i in range(len(q)):
            f=start+i-base
            t=z['times'][f]//170000-prior
            if t==len(prefix):continue
            need(t==len(prefix)+1,('step',n,f))
            prefix.append(i+1)
            group.append(dict(inputs=sim.compress(q[:i+1]),player=True,rows='last',time=True,stop_on_room=False))
            record.append((t,f,i))
        need(t+40+prior==c[names[j+1]][1] and len(q)==prefix[-1],('bad fee',n))
        out[n]=dict(paid=t,source=sh(src),first=p['Position'])
        queue.extend([dict(state=wslpath(src)),dict(batch=group)]);meta.extend([None,(n,p,record)])
    files={}
    for item,response in zip(meta,runs(queue),strict=True):
        if not item:continue
        n,p,rows=item;lst=[state(p,0)]
        for (t,f,i),rr in zip(rows,response['results'],strict=True):
            need(rr['ok'] and not rr.get('warnings') and rr['frames'][-1]==z['frames'][f] and
                 rr['time']==t*170000,(n,t,'movie'))
            p=rr['player']
            if t==len(rows):
                need(rr['transitioning'],'missing aperture')
                # BeforeUpTransition has executed; use just the socket.
                lst.append([t,*p['Position'],0,*([0]*17)])
            else:lst.append(state(p,t,lst[-1]))
        out[n]['last']=p['Position']
        if n in ['4','5']:continue
        files[n]=lst
    if stress:
        for n,ls in trials(words,files).items():files[n]+=ls
    for n,ls in files.items():
        path=folder/(n+'.rows')
        path.write_bytes((''.join(' '.join(map(str,row))+'\n'for row in ls)).encode('ascii'))
        out[n]['samples']=sum(bool(a[0])for a in ls);out[n]['points']=sh(path)
    movers={}
    for name,track in z['tracked'].items():
        n=name.split('@')[1].split('#')[0]
        if n in ['4','5']:
            start=c[n][0];born=next((a for a in track if a[1:]!=track[0][1:]),None)
            need(not born or born[0]>start,'early clock')
            movers[n]=[track[0],born]
    return dict(splits=out,movers=movers,exe=sh(EXE),start=sh(START),upper=sh(D/'result.json'),movie=sh(movie))

def trials(words,files):
    extras={}
    for n,j in zip(('1','2','3','3b'),(0,1,2,4)):
        path=D/(n+'.state');raw=sim.expand(words[j])
        _,timestamps=runs([dict(state=wslpath(path)),dict(inputs=words[j],stop_on_room=False,time=True)])
        dates=[0]+[a//170000 for a in timestamps['times']]
        original=files[n]
        need(len(original)==dates[-1]+1 and len(dates)==len(raw)+1,'test calendar')
        ps=[];asked=[]
        for i in range(len(raw)):
            if dates[i]==dates[i+1]:continue
            for branch in ('','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K',
                    'R,G,J,K','L,G,J,K','D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J'):
                if raw[i]==branch:continue
                ps.append(dict(inputs=sim.compress(raw[:i]+[branch]),rows='last',
                    time=True,player=True,stop_on_room=False))
                asked.append((dates[i],branch))
        answers=runs([dict(state=wslpath(path))]+[dict(batch=ps[k:k+128])for k in range(0,len(ps),128)])[1:]
        add=extras[n]=[]
        for (t,cmd),a in zip(asked,(v for response in answers for v in response['results']),strict=True):
            need(a['ok'] and not a.get('warnings'),('probe failure',n,t,cmd))
            if a['stop']=='death' or a['transitioning']:continue
            need(a['stop']=='done' and a['time']==170000*(t+1),('probe cost',n,t,cmd,a['stop']))
            add.extend(([0,*original[t][1:]],state(a['player'],1,original[t])))
    return extras

def hook(folder):
    head=sim.compress(sim.expand(read(D/'1.plan')['inputs'])[:75])
    enter=head+['21,R,K','45','16,J','11,U,X','40']
    word=enter+['9','2,R,J','5,R,X','13,R']
    raw=sim.expand(word)
    out=runs([dict(inputs=sim.compress(raw[:j]),stop_on_room=False,player=True,time=True,rows='last')
               for j in range(len(sim.expand(enter)),len(raw)+1)])
    fields='Position Speed movementCounter Dashes DashDir dashAttackTimer wallSpeedRetentionTimer wallSpeedRetained varJumpSpeed varJumpTimer AutoJump StateMachine.State'.split()
    ls=[];log=[];old=[]
    for a in out:
        need(a['room']=='2' and a['stop']=='done' and not a['transitioning'],'case lost')
        g=a['time']//170000
        if g<196+len(ls):continue
        need(g==196+len(ls),'case tick')
        p=a['player'];ls.append(state(p,g-196,ls[-1] if ls else None))
        log.append([g,a['frames'][-1][0],*[p[k] for k in fields]])
        if g in [219,220]:
            # Even if one *forces* the old mapper to put vy=0 in
            # Normal rather than demanding it create a strong-launch tag,
            # the next displacement alone is outside its envelope.
            old.append([g-219,*ls[-1][1:3],0,*ls[-1][4:11],0])
    need(len(ls)==27 and log[23][1:4]==[1148,[301,-34],[160,0]] and
        log[24][1:4]==[1149,[304,-37],[155.66666,-160]] and ls[23][10:13]==[584,4,0]
        and ls[24][3]==23 and ls[23][3]==0 and log[23][-4]==-160 and log[23][-2],'missing latent lift')
    import stridefilms
    ns=[a for a in out if a['time']//170000 in (218,219)]
    oldmapper=[stridefilms.state(z['player'],t)for t,z in enumerate(ns)]
    need([z[3] for z in oldmapper]==[34,23],'old routine drift')
    for name,data in [('past',old),('hook',ls),('oldmapper',oldmapper)]:
        (folder/(name+'.rows')).write_bytes((''.join(' '.join(map(str,row))+'\n'for row in data)).encode('ascii'))
    return dict(inputs=word,fields=['paid','frame',*fields],ticks=log,oldRows=old,oldMapper=oldmapper)
if __name__=='__main__':
    import sys
    if '--case' in sys.argv:
        print(hook(HERE)['oldRows']);sys.exit(0)
    print({n:v.get('samples') for n,v in collect(HERE,'--stress' in sys.argv)['splits'].items()})
~~~~~~

<a id="src-lattice-py"></a>
## lattice.py

[回到本节](README.md)

~~~~~~python
"""Each lane is an independent finite check. No sample data enters the DP."""
from batonfilms import HERE,ROOT,P,need,read,sh,wslpath
from config import wsl,world
import argparse,json,tempfile,hashlib,subprocess
from pathlib import Path
# base 2048 = zero initial residue. 128 = no bank. 256 = no U loan.
# 32768: after the initial six protected reads in room 2.
lanes={'1':(1,2048,57),'2A':(2,2176,64),'2W':(2,32768,65),
       '3A':(3,2176,62),'3W':(3,2304,58),'3bA':(4,2176,60),'3bW':(4,2304,54)}
def build(f):
    seed=world()[0].encode('ascii')
    grid=f/'world';grid.write_bytes(seed)
    exe=f/'baton'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',HERE/'baton.cpp','-o',exe,capture=False)
    return exe,grid
def coverage(line):
    k=line.split()
    a={z:int(v)for z,v in zip(('room','reload','mode','deadline','date','door','verticalCells',
        'attempts','prepared','swept','nonempty','checksum'),k[:12],strict=True)}
    a['columns']=k[12:]
    need(bool(a['door'])==bool(a['columns']),'terminal drift')
    return a
def proof(exe,grid,key,challenge):
    i,bound,h=lanes[key]
    def run(limit,mode):
        v=coverage(wsl(exe,grid,str(i),str(limit),str(mode)))
        need(v['room']==i and v['mode']==mode and v['deadline']==limit and not v['reload'],
                ('dispatch',v))
        return v
    # Full scans don't rely on the delta propagation or on the hashes.
    dense=run(h-1,bound|16)
    need(not dense['door'] and dense['date']==h-1,'breached '+str(dense))
    fast=run(h-1,bound)
    over=run(h,bound)
    need(not fast['door'] and fast['date']==h-1 and over['door'] and over['date']==h
        and (dense['nonempty'],dense['checksum'])==(fast['nonempty'],fast['checksum'])
        and dense['verticalCells']>fast['verticalCells'],('changed image',key,dense,fast,over))
    if challenge:
        larger=run(h-1,bound|32)
        need(not larger['door'] and larger['date']==h-1 and larger['attempts']>=fast['attempts'],'deadline filter')
        print('uncut',key,larger['date'],larger['nonempty'],flush=True)
    print(key,'rejected through',h-1,'next',over['columns'],flush=True)
    return dict(dense=dense,changedOnly=fast,admit=over)
def parent():
    return dict(program=sh(HERE/'baton.cpp'),driver=sh(HERE/'lattice.py'),
        mapSHA=hashlib.sha256(world()[0].encode('ascii')).hexdigest(),config=sh(P/'stride/config.py'))
def main(selection,write,challenge):
    with tempfile.TemporaryDirectory(dir=HERE)as directory:
        exe,grid=build(Path(directory))
        for key in selection or lanes:
            dest=HERE/('lane-'+key+'.json')
            report=dict(parent=parent(),key=key,**proof(exe,grid,key,challenge))
            if write:dest.write_bytes((json.dumps(report,indent=1)+'\n').encode('utf8'))
            need(read(dest)==report,'lane drift')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for option in ['write','challenge']:ap.add_argument('--'+option,action='store_true')
    ap.add_argument('selection',nargs='*')
    args=ap.parse_args();main(args.selection,args.write,args.challenge)
~~~~~~
