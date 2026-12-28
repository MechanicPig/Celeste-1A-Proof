# beam3 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Beam.lean](Beam.lean)

- [assertions3.py](#src-assertions3-py)
- [axle.py](#src-axle-py)
- [buffer4.py](#src-buffer4-py)
- [controller3.cpp](#src-controller3-cpp)
- [controller4.cpp](#src-controller4-cpp)
- [dual4.py](#src-dual4-py)
- [girder.py](#src-girder-py)
- [lag.cpp](#src-lag-cpp)
- [ledger3.py](#src-ledger3-py)
- [ledger4.py](#src-ledger4-py)
- [motion4.py](#src-motion4-py)
- [replay3.py](#src-replay3-py)
- [reprice8.py](#src-reprice8-py)
- [reprice9.py](#src-reprice9-py)
- [reset12.py](#src-reset12-py)
- [settlement.py](#src-settlement-py)
- [springless.py](#src-springless-py)
- [static3.py](#src-static3-py)
- [stone.py](#src-stone-py)
- [terms3.py](#src-terms3-py)
- [verify_beam.py](#src-verify-beam-py)

<a id="src-assertions3-py"></a>
## assertions3.py

[回到本节](README.md)

~~~~~~python
"""Lock down the maps, waiting clocks and guards in the manual simulation relation."""
from terms3 import *
from fractions import Fraction as Q
def mechanics():
    kb=aq.spill.portals.rails.KB
    parts={
     'Actor':['public virtual bool IsRiding(Solid solid)','return CollideCheck(solid, Position + Vector2.UnitY);',
         'movementCounter.Y += moveV;','return MoveVExact(num, onCollide, pusher);',
         'public bool MoveVExact(int moveV','movementCounter.Y = 0f;'],
     'Player':['if (Speed.Y >= 0f)','if (onGround)','if (dashRefillCooldownTimer > 0f)',
         'if (forceMoveXTimer > 0f)','if (climbHopSolid != null && !climbHopSolid.Collidable)',
         'MoveV(-40f * Engine.DeltaTime);','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
         'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);','public override bool IsRiding(Solid solid)',
         'return base.IsRiding(solid);','private int NormalUpdate()', 'if (Speed.Y >= 0f && Math.Sign(Speed.X)',
         'private void ClimbBegin()', 'Speed.Y *= 0.2f;','lastClimbMove = 0;', 'private int ClimbUpdate()',
         'num = -45f;', 'private void ClimbHop()', 'Speed.Y = Math.Min(Speed.Y, -120f);',
         'forceMoveXTimer = 0.2f;', 'private void DashBegin()', 'Speed = Vector2.Zero;',
         'private int DashUpdate()', 'if (Math.Abs(DashDir.Y) < 0.1f)', 'Bottom - entity.Top <= 6f'],
     'Solid':['public bool HasPlayerRider()', 'public Player GetPlayerOnTop()',
         'return CollideFirst<Player>(Position - Vector2.UnitY);','public Player GetPlayerClimbing()',
         'entity.StateMachine.State == 1','Position + Vector2.UnitX','Position - Vector2.UnitX',
         'public override void MoveHExact(int move)','player.MoveV(1f);','public override void MoveVExact(int move)'],
     'CrumblePlatform':['private IEnumerator Sequence()', 'GetPlayerOnTop() != null',
          'GetPlayerClimbing() == null','i < (onTop ? 1 : 3)','yield return 0.2f;',
          'float timer = 0.4f;', 'timer -= Engine.DeltaTime;', 'timer -= Engine.DeltaTime;',
          'Collidable = false;','yield return 2f;','Collidable = true;'],
     'ZipMover':['private IEnumerator Sequence()', 'if (!HasPlayerRider())', 'yield return 0.1f;',
          'yield return null;', 'percent = Ease.SineIn(at);', 'MoveTo(vector);', 'yield return 0.5f;'],
     '../Monocle/Coroutine':['if (waitTimer > 0f)', 'waitTimer -=', 'waitTimer = (float)enumerator.Current;']
    }
    lines={};hashes={}
    for k,fields in parts.items():
        f=kb/(k+'.cs')
        hashes[k]=sh(f);s=f.read_text(encoding='utf-8-sig')
        lines[k]=pl.order(s,fields)
    g=cert('baton')['geometry']['timer']
    dt=Q(str(cert('landmarks')['source']['unitDelta']))
    need(len(g['0.1'])==7 and len(g['0.2'])==13 and Q('0.4')>23*dt and
         Q('0.4')<24*dt and dt*45<Q(4,5),'timer')
    need(Q(cert('abutment')['physical']['upper'])<26 and
         walkway.d4==cert('baton')['rails']['phases']['8'][0]==cert('baton')['rails']['phases']['8'][1],'phases')
    need(Q(1,60)<dt<=Q('.0166667') and 900*dt<Q(16),'physics')
    return dict(inputs=hashes,source=lines,ticks=[6,12,24],car=walkway.d4)

def environment(F,rs):
    # A support enters on a tile's top; a rising head can only stop at a solid underside.
    def find(X,Y,H):return bool(box(X-4,Y-H,8,H)&F)
    ceilings=set();supports=set();barb=[]
    for x in range(740,1053):
        for f in range(-545,-356):
            for h in (6,11):
                if find(x,f,h):continue
                if find(x,f-1,h):ceilings.add(-f)
                if find(x,f+1,h):
                    supports.add(-f)
                    if -f==440:barb.append(x)
    need(set(barb)==set(range(820,836))and all(x+4>816 and x-4<832 for x in barb),'barbs')
    need(supports=={392,408,440,480},('static supports',supports))
    need(all(v<=460 or v==477 or v>=482 for v in ceilings),('bond',ceilings))
    need(not (box(840,-496,112,56)&F),'car road')
    need(848-4>835 and 472+8-16-6<=460,'clear')
    endpoints=[]
    for n in ['3','4','3b']:
        z=rs[n]
        need(not z['triggers'] and [z[k]for k in ('width','height')]==[320,180],'room size')
        endpoints.append(z['spawns'])
    need(endpoints==[[[528,-200]],[[776,-392]],[[928,-568]]],'spawns')
    return dict(roof=sorted(ceilings),cover=sorted(supports),sharp=sorted(set(barb)),points=endpoints)
def beam():
    _,rs,a,F=atlas()
    f=environment(F,rs)
    for k in ('3','4','3b'):need(a[k]['windPattern']=='None'and not a[k].get('space',False),'wind')
    info=world()[1]
    slabs=info['3b']['optional']
    need(slabs==[[232,152,24,8],[272,128,24,8],[224,104,24,8],[240,64,24,8]],'slabs')
    for x,y,w,h in slabs:
        need(all(i%8==0 for i in (x,y,w,h)) and not box(x+872,y-736,w,h)&F,'grid')
        need(x-4>108,'cold')
    need(not info['3']['optional']and not info['3b']['deny'],'terrain')
    need(sum(1 for w in rs['4']['entities']if w['type']=='zipMover')==1,'motor')
    return dict(early=f,slabs=slabs,physics=mechanics())
if __name__=='__main__':print(beam()['early'])
~~~~~~

<a id="src-axle-py"></a>
## axle.py

[回到本节](README.md)

~~~~~~python
from girder import *
import core,throat
import stage4
def map4(block=True):
    _,rs,a,F=atlas()
    f=rs['4'];r=[e for e in f['entities'] if e['type']=='zipMover']
    need(len(r)==1 and [r[0][k]for k in ('x','y','width','height','nodes')]==[848,-472,24,16,[[920,-480]]],'zip')
    if block:F=F|box(848,-472,24,16)
    x,y,w,e,j,k,l,g=throat.openings[4]
    need(f['x']==736 and f['y']==-552 and [x,y,w,e,j,k,l,g]==[736,-552,764,788,-377,776,-392,836],'origin')
    boards=[[z['x']-x,z['y']-y,z['width'],5]for z in f['entities']if z['type']=='jumpThru']
    spikes=[[z['x']-x,z['y']-y-3,z['width'],3]for z in f['entities']if z['type']=='spikesUp']
    need(boards==[[24,160,32,5],[80,72,16,5]]and spikes==[[80,109,16,3]],'rungs')
    lines=['1 736 -552 28 52 175 40 160 100 100','2 24 160 32 5 80 72 16 5','1 80 109 16 3','0','0']
    for j in range(-3,30):
        lines.append(''.join('1' if (x//8+i,y//8+j)in F else '0'for i in range(-3,43)))
    return '\n'.join(lines)+'\n'
def src4(opt=STD):
    s=static(gen(),opt)
    s=s[:s.index('int main(')]
    need(s.count('arc++;')==s.count('struct Table{')==1,'sensor')
    s=s.replace('struct Table{','static bool hit(int,int,A);\nstruct Table{\n    int stage=0;')
    s=s.replace('arc++;','arc++;if(hit(stage,key,p))return;')
    prior=(P/'runnel'/'approach.cpp').read_text()
    init=prior[prior.index('    A a{};'):prior.index('    meter.armed=true;')].replace('a.attack=18;', "a.attack=lane=='N'?0:18;")
    return s,init
def make(p,s,g):
    cpp=p/'room4.cpp';exe=p/'room4';grid=p/'grid4';cpp.write_bytes(s.encode());grid.write_bytes(g.encode('ascii'))
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',exe,capture=False)
    return exe,grid,[sh(cpp),sh(grid)]
def scan4(a,lane,limit=71,chron=0):
    c=wsl(a[0],a[1],lane,str(limit),str(chron),timeout=480)
    return [list(map(int,z.split())) for z in c.splitlines()]
~~~~~~

<a id="src-buffer4-py"></a>
## buffer4.py

[回到本节](README.md)

~~~~~~python
from axle import *
def lag(opt=STD):
    s,init=src4(opt)
    return '#include <map>\n'+s+(D3/'lag.cpp').read_text().replace('/*entrance*/',init)
def view(rows):
    head,*rest=rows
    grid={t:z for k,t,*z in rest if k==-2}
    states={t:dict(zip(z[::2],z[1::2],strict=True)) for t,a,n,*z in rest if t>0}
    return head,grid,states
~~~~~~

<a id="src-controller3-cpp"></a>
## controller3.cpp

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
constexpr int W=320, Y=216, LO=4, HI=316, N=Y*W, Q=145, INF=32767;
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
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==32 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        arc++;
        int k=key/N;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(z)key=key%N+N*(79+22*(z-1)+lane(k));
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
    bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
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
    int deliver[2][320]{},freq[2]{};
    int moist[2]{},axis[2]{},remaining[2]{};
    void pass(int x,int q,A p) {
        int i=int(p.attack>0);
        ++deliver[i][x];freq[i]++;
        remaining[i]=max(remaining[i],int(p.attack));
        moist[i]=max(moist[i],int(max(p.sr,p.sl)));
        axis[i]=max(axis[i],q);
    }
    array<int,W> tops{};array<A,W> hand{};
    int ceiling[Y]{};
    uint64_t rows=0;

    vector<Box> slabs;
    array<int,4> first{},delay{},side{};
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        slabs=m.crumble;
        if(!slabs.empty())require(slabs.size()==4&&m.room==4,"plate count");
        renew();
    }
    void swapGrid(int k){
        if(mode&67108864)return;
        bool changed=false;
        for(int j=0;j<int(slabs.size());++j) {
            auto b=slabs[j];
            int wait=(mode&33554432)?6:12;
            int opening=min(first[j]?first[j]+wait:1000,side[j]?side[j]+59:1000);
            if(delay[j]&&k<opening) continue;
            if(!delay[j]&&k!=0)continue;
            if(delay[j]||k==0){
                delay[j]=(k==0?1:0);
                for(int x=b.x;x<b.x+b.w;x+=8){
                    char& c=m.tiles[(b.y+24)/8][(x+24)/8];
                    require(c==(k==0?'0':'1'),"not a clean cell");
                    c=(k==0?'1':'0');
                }
                changed=true;
            }
        }
        if(changed){
            m.crumble.clear();
            for(int j=0;j<int(slabs.size());j++)if(!delay[j])m.crumble.push_back(slabs[j]);
            cells.assign(N,Cell{});
            renew();
            if(k&&!start.exact){
                start.all();prepared.all();swept.all();
            }
        }
    }
    void renew(){
        for(int y=0;y<Y;y++)for(int x=LO;x<=HI;x++){
            auto &a=at(x,y);
            a.edge=x==LO||x==HI;
            a.inside=m.rock(x,y,6);
            a.stand=m.rock(x,y,11);
            a.ground=m.bot(x,y)||a.inside;
            a.charge=a.ground&&!m.spike(x,y);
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
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=z.hits(x-3,y,11);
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
        for(int j=0;j<int(slabs.size());++j){
            auto b=slabs[j];
            if(!first[j]&&z==b.y&&x+4>b.x&&x-4<b.x+b.w)first[j]=tick;
            if(!side[j]&&z>b.y&&z<b.y+b.h+11&&(x+4==b.x||x-4==b.x+b.w))side[j]=tick;
        }
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));
        if(z<=5){pass(x,q,p);won=true;tops[x]=1;hand[x]=combine(hand[x],p);return;}
        // Clip to surviving continuations only. 2's west and 3's
        // west bottom holes always lead to the preceding room.
        if(f>195||(m.room>1&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
        if(!(mode&32)&&ceiling[z]>horizon-tick)return;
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
        if(a.spring&&(!locked(q)&&!up(q)&&!diag(q))){
            A b=p;
            b.r=b.l=0;b.late=b.lease=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=m.springs[0].y+1;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2830:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int y0=f-u/1000,y1=f+((q<2||flat(q))?5:0);
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&y>=f&&a.slip;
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
        if(flat(q)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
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
            if(!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>4&&!(mode&131072)){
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
        bool floor=a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if(mode&2)charge=true;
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
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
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

        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,true);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,true);
                else plan(x,f,charge,z,true);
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
            A z=c;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,active);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||flat(source));
        if(canL||canR||launch||(active&&a.bar)){
            int fixed=(active&&launch?260:205);
            A z=c;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||a.bar)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||a.bar)?49:0)));
            plan(x,f,35+charge,z,active);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=1000;z.lease=12;
                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);
                if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);
            }
        }
    }
    void advance(){
        tick++;swapGrid(tick);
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
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<196,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(t==last+1,"gap in sample");
                won=false;tick=(mode&16777216)?20:0;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if(normal(q)&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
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
        if(m.room==4&&(mode&256)&&!(mode&128)&&!(mode&8192)){
        int bound=400;
        require(m.room==4&&!fresh&&(mode&256)&&!(mode&128)&&bound<=1000,"W only");
        tick=8;
        for(int x=36;x<=108;x++)
            for(int y=159;y<=168;y++) {
                A a{};
                a.clk=9;a.lease=12;a.rx=a.lx=1000;a.cred=y==159?509:1000;
                a.r=a.l=bound*2;
                a.saveR(205);a.saveL(205);
                for(int j=0;j<=7;j++)start.add(adr(x,y,tier(j,true)),a);
            }
        }else{
        bool cold=m.room>1&&!fresh;
        A startval{};startval.lease=12;startval.clk=cold?1:12;startval.rx=startval.lx=startval.cred=(mode&2048)?500:1000;
        if(cold){
            if(!(mode&128)){startval.saveR(INF);startval.saveL(INF);}
            startval.attack=(mode&256)?0:18;
        }
        int lo=fresh?m.sx:m.left,hi=fresh?m.sx:m.right,f=fresh?m.sy:m.foot;
        if(mode&32768){require(m.room==2&&cold,"tube");tick=6;startval.clk=7;startval.attack=0;}
        for(int x=lo;x<=hi;++x){
            A b=startval;
            if(cold&&!(mode&128)){
                if(mode&4096){b.clearWall();b.saveL(240);b.saveR(240);}
                if(mode&1048576){
                    if(m.room==3){b.clearWall();b.saveL(512);b.saveR(512);}
                }
                if(mode&8192){b.clearWall();b.saveL(512);b.saveR(512);}
            }
            if(mode&32768){
                b.clearWall();b.saveL(337);b.saveR(337);
                b.rx=b.lx=b.cred=1000;
                b.l=b.r=289;
                for(int j=f-15;j<=f;j++)for(int r=0;r<=7;r++)start.add(adr(x,j,tier(r,true)),b);
            }else start.add(adr(x,f,cold?tier(7,true):1),b);
        }
        }
        swapGrid(0);
        require((mode&67108864)||(m.crumble.empty()&&count(delay.begin(),delay.end(),1)==int(slabs.size())),"initial solids");
        start.exact=prepared.exact=swept.exact=mode&262144;
        for(int i=tick+1;i<=horizon&&!won;i++){
            advance();
            cout<<tick<<" "<<start.list.size()<<" "<<rows<<" "<<start.arc<<" "<<prepared.arc<<" "<<swept.arc
                <<" "<<won<<" "<<count(tops.begin(),tops.end(),1)<<'\n';
            if(mode&4){
                int least=Y,west=LO,v=0;
                for(int k:start.list){
                    least=min(least,k/W%Y);west=max(west,k%W);v=max(v,int(start.m[k].r));
                }
                if(i%5==0||won)cerr<<m.room<<" "<<i<<" high "<<least<<" right "<<west<<" r "<<v<<" dirty "<<start.list.size()<<endl;
            }
        }
        cout<<-3;
        for(auto &r:{first,side,delay})for(int k:r)cout<<" "<<k;
        cout<<'\n';
        for(int j=0;j<2;j++) {
            cout<<(j-2)<<" "<<freq[j]<<" "<<remaining[j]<<" "<<moist[j]<<" "<<axis[j];
            for(int x=0;x<W;x++)if(deliver[j][x])cout<<" "<<x+m.bx<<" "<<deliver[j][x];
            cout<<'\n';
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
    require((selected.room==3||selected.room==4)&&argc>5&&!atoi(argv[5]),"not a cold inlet");
    auto game=make_unique<Game>(selected,atoi(argv[3]),atoi(argv[4]));
    if(argc>6){
        ifstream in(argv[6]);game->probes(in);return 0;
    }
    game->run(argc>5&&atoi(argv[5]));
}
~~~~~~

<a id="src-controller4-cpp"></a>
## controller4.cpp

[回到本节](README.md)

~~~~~~cpp
#include <map>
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
constexpr int W=320, Y=216, LO=4, HI=316, N=Y*W, Q=145, INF=32767;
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
        auto d=_mm_blend_epi16(_mm_max_epu16(a.x,b.x),_mm_max_epu8(a.x,b.x),176);
        auto e=_mm_max_epu16(a.y,b.y);
        auto change=_mm_or_si128(_mm_xor_si128(a.x,d),_mm_xor_si128(a.y,e));
        if(_mm_testz_si128(change,change))return false;
        *this=bit_cast<A>(Pair{d,e});
        return true;
    }
    bool le(A t)const{return !t.grow(*this);}
};
static_assert(sizeof(A)==32 && offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11);
A combine(A a,A b){a.grow(b);return a;}
int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
static bool hit(int,int,A);
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        arc++;if(hit(stage,key,p))return;
        int k=key/N;
        if(normal(k)){
            int z=(p.grace>0)+2*int(p.hot>0||p.late>0);
            if(z)key=key%N+N*(79+22*(z-1)+lane(k));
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
    bool threeR=false,threeL=false,edge=false,inside=false,stand=false,ground=false,charge=false,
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
            a.charge=a.ground&&!m.spike(x,y);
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
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=z.hits(x-3,y,11);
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
        if(z<=5){won=true;tops[x]=1;hand[x]=combine(hand[x],p);return;}
        // Clip to surviving continuations only. 2's west and 3's
        // west bottom holes always lead to the preceding room.
        if(f>195||(m.room>1&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
        if(!(mode&32)&&ceiling[z]>horizon-tick)return;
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
        if(a.spring&&(!locked(q)&&!up(q)&&!diag(q))){
            A b=p;
            b.r=b.l=0;b.late=b.lease=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=m.springs[0].y+1;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2830:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
        int u=gain+p.cred;
        int y0=f-u/1000,y1=f+((q<2||flat(q))?5:0);
        // An axis read that hits a ceiling, or a down-dash edge slip,
        // can end to either side of its main column.
        for(int y=y0;y<=y1;y++){
            A v=p;v.cred=min(1000,u+(y-f)*1000);
            auto &a=at(x,max(0,y));
            bool over=q!=2&&y<f&&a.corner;
            bool under=flat(q)&&y>=f&&a.slip;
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
        if(flat(q)||stuck(q)){
            auto &b=at(x,f);
            A corrected=p;corrected.cred=max(500,int(p.cred));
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
            if(!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            if(tick>4&&!(mode&131072)){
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
        bool floor=a.ground&&!locked(source)&&!up(source)&&!diag(source);
        bool charge=stock(source)||p.clk>=16||(floor&&a.charge&&ago>=5);
        if(mode&2)charge=true;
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
        // Launch read. NormalEnd and ClimbEnd clear wall retention.
        if(!active&&charge&&ago==11){
            A c=v;c.clk=1;c.clearWall();c.attack=0;
            c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0; // old F0 bug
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

        }
        // Ordinary nonjump update, or natural dash end.
        int base=active?0:4;
        if(source==2)v.r=v.l=0;
        A c=v;c.r=cap(max(160,int(v.r)-base));c.l=cap(max(160,int(v.l)-base));
        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,true);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,true);
                else plan(x,f,charge,z,true);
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
            A z=c;z.hot=18;z.lease=z.late=0;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,active);
        }
        // Every jump consuming the grace resource. In an active dash
        // include a possible buffered super/hyper. Allow cancellation
        // even when a slat may have moved the pre-jump wall probe.
        bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||flat(source));
        if(canL||canR||launch||(active&&a.bar)){
            int fixed=(active&&launch?260:205);
            A z=c;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||a.bar)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+(((!active&&grace)||canL||a.bar)?49:0)));
            plan(x,f,35+charge,z,active);
            if(active&&launch){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;
            for(int i=1;i<=2;i++){
                z.cred=i==1?1000:max(500,int(p.cred));
                for(int u=max(LO,x-2);u<=min(HI,x+2);u++)
                    if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);
            }
        }
        if(!active&&(a.stand||a.optional)&&floor)for(int d:{-1,1}){
            int i=x+d;
            if(i>=LO&&i<=HI&&!at(i,f).inside){
                A z=v;z.r=z.l=205;z.rx=z.lx=1000;z.lease=12;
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
        auto print=[](A b){for(auto v:bit_cast<array<uint16_t,16>>(b))cerr<<v<<' ';cerr<<'\n';};
        int checks=0,h,b,cl,gr,ls,la;
        while(in>>t>>x>>y>>q>>a.r>>a.l>>a.sr>>a.sl>>cl>>gr>>a.cred>>h>>b
             >>a.sr2>>a.sl2>>a.sr3>>a.sl3>>a.sr4>>a.sl4>>a.rx>>a.lx>>ls>>la){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;
            a.hot=h;a.attack=b;
            x-=m.bx;y-=m.by;
            require(x>=LO&&x<=HI&&y>0&&y<196,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(t==last+1,"gap in sample");
                won=false;tick=(mode&16777216)?20:0;
                start.add(old,pre);advance();
                auto v=start.m[k];
                if(normal(q)&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }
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
        A startval{};startval.lease=12;startval.clk=cold?1:12;startval.rx=startval.lx=startval.cred=(mode&2048)?500:1000;
        if(cold){
            if(!(mode&128)){startval.saveR(INF);startval.saveL(INF);}
            startval.attack=(mode&256)?0:18;
        }
        int lo=fresh?m.sx:m.left,hi=fresh?m.sx:m.right,f=fresh?m.sy:m.foot;
        if(mode&32768){require(m.room==2&&cold,"tube");tick=6;startval.clk=7;startval.attack=0;}
        for(int x=lo;x<=hi;++x){
            A b=startval;
            if(cold&&!(mode&128)){
                if(mode&4096){b.clearWall();b.saveL(240);b.saveR(240);}
                if(mode&1048576){
                    if(m.room==3){b.clearWall();b.saveL(512);b.saveR(512);}
                }
                if(mode&8192){b.clearWall();b.saveL(512);b.saveR(512);}
            }
            if(mode&32768){
                b.clearWall();b.saveL(337);b.saveR(337);
                b.rx=b.lx=b.cred=1000;
                b.l=b.r=289;
                for(int j=f-15;j<=f;j++)for(int r=0;r<=7;r++)start.add(adr(x,j,tier(r,true)),b);
            }else start.add(adr(x,f,cold?tier(7,true):1),b);
        }
        start.exact=prepared.exact=swept.exact=mode&262144;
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
// Model time from the first rider check. Every contact remains in
// the untriggered domain too, i.e. the mover may start late or never.
using Pose=pair<int,A>;
int reading=0;
bool save=true;
vector<Pose> starts[90];
array<int,4> info[90]{};
static bool hit(int stage,int key,A p){
    if(stage||!save||!reading)return false;
    int x=key%W+736,f=key/W%Y-552;
    int h=-f*1000+max(0,2*int(p.cred)-1000);
    bool side=(x==844||x==876)&&f>=-471&&f<=-446;
    bool top=f==-472&&x>=845&&x<=875;
    if(side||top)starts[reading].emplace_back(key,p);
    int c=x>=903?1:0;
    info[reading][c]=max(info[reading][c],h);
    if(top||side)info[reading][2+side]=max(info[reading][2+side],h);
    return false;
}
int main(int argc,char**argv){
    require(argc>=5,"grid lane day chrono");
    ifstream source(argv[1]);Map m;m.read(source);
    int n=atoi(argv[3]),mode=atoi(argv[4]);char lane=*argv[2];
    require(lane=='A'||lane=='N'||lane=='W'||lane=='R',"entry");
    require(n<=75,"days");
    auto ptr=make_unique<Game>(m,n,32);
    auto &g=*ptr;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=(mode==2);
        A a{};a.rx=a.lx=a.cred=500;a.clk=1;a.lease=12;
    if(lane=='W'){
        g.tick=5;a.clk=6;a.rx=a.lx=a.cred=1000;
        a.r=a.l=289;a.saveR(337);a.saveL(337);
        for(int x=m.left;x<=m.right;x++)for(int y=m.foot-12;y<=m.foot;y++)
            if(!g.at(x,y).inside)for(int j=1;j<=7;j++)
                g.start.add(adr(x,y,tier(j,true)),a);
    }else if(lane=='R'){
        a.clk=12;g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        a.attack=lane=='N'?0:18;
        int hi=lane=='C'?783-m.bx:m.right;
        for(int x=m.left;x<=hi;x++)g.start.add(adr(x,m.foot,36),a);
    }

    int begin=g.tick+1;
    while(g.tick<n&&!g.won){
        reading=g.tick+1;g.advance();
    }
    cout<<-1<<' '<<g.tick<<' '<<g.won<<' '<<g.rows<<' '<<g.start.arc<<' '<<g.prepared.arc<<' '<<g.swept.arc<<'\n';
    if(g.won)return 0;
    for(int t=begin;t<=n;t++){
        cout<<-2<<' '<<t<<' '<<starts[t].size();
        for(int v:info[t])cout<<' '<<v;
        cout<<'\n';
    }
    if(argc>5&&atoi(argv[5])==1)return 0;
    save=false;
    ptr.reset();
    auto alt=make_unique<Game>(m,n,32);
    Game &h=*alt;
    h.start.testing=h.prepared.testing=h.swept.testing=true;
    h.start.exact=h.prepared.exact=h.swept.exact=true;
    for(int t=begin;t+7<=n;t++){
        if(starts[t].empty())continue;
        h.tick=t;
        for(auto &[k,p]:starts[t])h.start.add(k,p);
        for(int j=0;j<6;j++)h.advance();
        require(!h.won,"earlier body");
        // 0:normal; 1:wind-up; 2-11:U; 12-21:RU/LU; 22-31:flat or stuck.
        // +32 charge; +64 old strong or U; +128 support possible;
        // +256 west (board not excluded); +512 time since cast cap 11.
        map<int,int> fees;
        for(int k:h.start.list){
            int x=k%W+736,y=k/W%Y-552,q=unpack(k/N);A z=h.start.m.at(k);
            int val=-1000*y+max(0,2*int(z.cred)-1000);
            int a=normal(q)?0:q==2?1:1+age(q)+(up(q)?0:diag(q)?10:20);
            if(normal(q)?stock(q):z.clk>=16)a+=32;
            if(z.attack||z.hot||z.late)a+=64;
            if(!locked(q)&&!diag(q)&&!up(q))a+=128;
            if(x<=835)a+=256;
            a+=512*((int(z.clk)&15)-1);
            fees[a]=max(fees[a],val);
        }
        cout<<t<<' '<<h.start.list.size()<<' '<<h.rows;
        for(auto [k,v]:fees)cout<<' '<<k<<' '<<v;
        cout<<'\n';
        h.start.clear_test();h.prepared.clear_test();h.swept.clear_test();
    }
}
~~~~~~

<a id="src-dual4-py"></a>
## dual4.py

[回到本节](README.md)

~~~~~~python
"""Verify exit thresholds by inverse sweeps on the reachable key sets.
No direction selection or best-height predecessor in the reverse pass."""
from ledger4 import *
def threshold(e,y):
    _,delta,push,lag,cond,cap,level,add,end=e
    b=max(level,y-add)-lag
    if end<y or b>cap:return None
    needed=max(b,cond)
    return max(1,needed-delta if needed<=push else needed)
def forward(z):
    origin=min(z)+6
    layers={};fleet={}
    for t in range(origin,58):
        for q,h in starts(z.get(t-6,{})):fleet[q]=max(fleet.get(q,0),h)
        layers[t]=fleet
        if max(fleet.values())>=547000:break
        u={}
        for q,h in fleet.items():
            for e in arcs5(q,t+1-origin):
                h1=lift(h,e)
                if h1>u.get(e[0],0):u[e[0]]=h1
        fleet=u
    need(max(layers[max(layers)].values())>=547000,'later than expected')
    return layers
def reverse(z,layers,day):
    first=min(layers);requirements={};entries=[];count=0;cross=0
    for t in range(day,first-1,-1):
        here={}
        for q,h in layers[t].items():
            bound=547000
            if t<day:
                for edge in arcs5(q,t+1-first):
                    count+=1
                    k=edge[0]
                    if k not in requirements:
                        # No real successor in this covered domain follows this arc.
                        need(lift(h,edge)==0,'missing key')
                        continue
                    target=requirements[k]
                    p=threshold(edge,target)
                    if p is None:
                        need(lift(M,edge)<target,'reverse cap')
                        continue
                    need(lift(p,edge)>=target and (p==1 or lift(p-1,edge)<target),'bad inverse')
                    bound=min(bound,p);cross+=1
            here[q]=bound
        for src,h in starts(z.get(t-6,{})):
            b=here[src];entries.append([b-h,t,*src,h,b])
        requirements=here
    return dict(minimum=min(entries),incoming=len(entries),transitions=count,tests=cross)
def cost(z):
    v=forward(z);last=max(v)
    seq=[[t,max(u.values()),len(u)]for t,u in v.items()]
    pair=[reverse(z,v,day)for day in (last-1,last)]
    need(pair[0]['minimum'][0]>0>=pair[1]['minimum'][0],'crossing')
    return dict(clock=seq,day=last,inverse=pair)
if __name__=='__main__':
    for lane in 'AWN':
        x=cost(view(read(file4(lane))['rows'])[-1])
        print(lane,x['clock'][-2:],[q['minimum']for q in x['inverse']],flush=True)
~~~~~~

<a id="src-girder-py"></a>
## girder.py

[回到本节](README.md)

~~~~~~python
"""Offline state-price calculations. 3b has index 4 in Stride's tables."""
from pathlib import Path
import sys
D3=Path(__file__).resolve().parent
sys.path.insert(0,str(D3.parent/'piston'))
from valve import adapt
from boot import *
import hashlib,well8
from concurrent.futures import ThreadPoolExecutor
STD='gswfhdbc'
def settle(s):
    guard='        if(at(x,z).inside)return;'
    need(s.count(guard)==1,'ground normalization')
    return s.replace(guard,guard+'''
        // Even when the main V move was clipped on its very first
        // pixel after the H sweep, the Y remainder might be zero now.
        if(!(mode&268435456)&&at(x,z).ground)p.cred=max(500,int(p.cred));''')
def static(src,opt=STD):
    # For 3b also grant the three-pixel probe at a possible crumble touch.
    s=settle(adapt(src,opt))
    if 'w' in opt:
        old='for(auto &z:m.crumble){'
        need(s.count(old)==1,'optional supports')
        s=s.replace(old,old+'''
                a.threeR|=z.hits(x+3,y,11);
                a.threeL|=z.hits(x-3,y,11);''')
    return s

def initial(opt=STD):
    s=static(gen(),opt)
    t=well8.src()
    i=t.index('        int bound=mode>>21;')
    j=t.index('        start.exact=prepared.',i)
    v=t[i:j].replace('int bound=mode>>21; mode&=(1<<21)-1;', 'int bound=400;')
    a='        bool cold=m.room>1';b='        start.exact=prepared.'
    need(s.count(a)==s.count(b)==1,'start')
    return s[:s.index(a)]+'        if(m.room==4&&(mode&256)&&!(mode&128)&&!(mode&8192)){\n'+v+'        }else{\n'+s[s.index(a):s.index(b)]+'        }\n'+s[s.index(b):]

def build(p,s):
    cpp=p/'col.cpp';exe=p/'col';g=p/'world'
    cpp.write_bytes(s.encode())
    g.write_bytes(world()[0].encode('ascii'))
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',exe,capture=False)
    return exe,g,[sh(cpp),sh(g)]

modes={'A':(3,2176),'W':(3,1048576+2304),'O':(3,2304),'bA':(4,2176),'bW':(4,526592),'N':(3,2432),'bN':(4,2432)}
def trial(s,names,limit=86,mask=0,n=4):
    with tempfile.TemporaryDirectory(dir=D3)as t:
        art=build(Path(t),s)
        def run(j):
            rm,v=modes[j]
            return case(art,rm,limit,v|mask,0)
        with ThreadPoolExecutor(n)as pool:return list(pool.map(run,names))
if __name__=='__main__':
    trial(initial(),['A','W','bA','bW'])
~~~~~~

<a id="src-lag-cpp"></a>
## lag.cpp

[回到本节](README.md)

~~~~~~cpp
// Model time from the first rider check. Every contact remains in
// the untriggered domain too, i.e. the mover may start late or never.
using Pose=pair<int,A>;
int reading=0;
bool save=true;
vector<Pose> starts[90];
array<int,4> info[90]{};
static bool hit(int stage,int key,A p){
    if(stage||!save||!reading)return false;
    int x=key%W+736,f=key/W%Y-552;
    int h=-f*1000+max(0,2*int(p.cred)-1000);
    bool side=(x==844||x==876)&&f>=-471&&f<=-446;
    bool top=f==-472&&x>=845&&x<=875;
    if(side||top)starts[reading].emplace_back(key,p);
    int c=x>=903?1:0;
    info[reading][c]=max(info[reading][c],h);
    if(top||side)info[reading][2+side]=max(info[reading][2+side],h);
    return false;
}
int main(int argc,char**argv){
    require(argc>=5,"grid lane day chrono");
    ifstream source(argv[1]);Map m;m.read(source);
    int n=atoi(argv[3]),mode=atoi(argv[4]);char lane=*argv[2];
    require(lane=='A'||lane=='N'||lane=='W'||lane=='R',"entry");
    require(n<=75,"days");
    auto ptr=make_unique<Game>(m,n,32);
    auto &g=*ptr;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.exact=g.prepared.exact=g.swept.exact=(mode==2);
    /*entrance*/
    int begin=g.tick+1;
    while(g.tick<n&&!g.won){
        reading=g.tick+1;g.advance();
    }
    cout<<-1<<' '<<g.tick<<' '<<g.won<<' '<<g.rows<<' '<<g.start.arc<<' '<<g.prepared.arc<<' '<<g.swept.arc<<'\n';
    if(g.won)return 0;
    for(int t=begin;t<=n;t++){
        cout<<-2<<' '<<t<<' '<<starts[t].size();
        for(int v:info[t])cout<<' '<<v;
        cout<<'\n';
    }
    if(argc>5&&atoi(argv[5])==1)return 0;
    save=false;
    ptr.reset();
    auto alt=make_unique<Game>(m,n,32);
    Game &h=*alt;
    h.start.testing=h.prepared.testing=h.swept.testing=true;
    h.start.exact=h.prepared.exact=h.swept.exact=true;
    for(int t=begin;t+7<=n;t++){
        if(starts[t].empty())continue;
        h.tick=t;
        for(auto &[k,p]:starts[t])h.start.add(k,p);
        for(int j=0;j<6;j++)h.advance();
        require(!h.won,"earlier body");
        // 0:normal; 1:wind-up; 2-11:U; 12-21:RU/LU; 22-31:flat or stuck.
        // +32 charge; +64 old strong or U; +128 support possible;
        // +256 west (board not excluded); +512 time since cast cap 11.
        map<int,int> fees;
        for(int k:h.start.list){
            int x=k%W+736,y=k/W%Y-552,q=unpack(k/N);A z=h.start.m.at(k);
            int val=-1000*y+max(0,2*int(z.cred)-1000);
            int a=normal(q)?0:q==2?1:1+age(q)+(up(q)?0:diag(q)?10:20);
            if(normal(q)?stock(q):z.clk>=16)a+=32;
            if(z.attack||z.hot||z.late)a+=64;
            if(!locked(q)&&!diag(q)&&!up(q))a+=128;
            if(x<=835)a+=256;
            a+=512*((int(z.clk)&15)-1);
            fees[a]=max(fees[a],val);
        }
        cout<<t<<' '<<h.start.list.size()<<' '<<h.rows;
        for(auto [k,v]:fees)cout<<' '<<k<<' '<<v;
        cout<<'\n';
        h.start.clear_test();h.prepared.clear_test();h.swept.clear_test();
    }
}
~~~~~~

<a id="src-ledger3-py"></a>
## ledger3.py

[回到本节](README.md)

~~~~~~python
from stone import *
import argparse
CHRON=262144+32
cases={'A':71,'W':72,'bA':65,'bW':66}
progs={k:(k,CHRON,n)for k,n in cases.items()}
progs.update({'check'+k:(k,0,n) for k,n in cases.items()})
progs.update({'phantom':('bW',67108864,66),'short':('bW',33554432,66),
              'cold':('bN',0,73),'old':('O',0,72)})
def file3(k):return D3/('proof3-'+k+'.json')
def replay3(names,threads,write=False):
    with tempfile.TemporaryDirectory(dir=D3)as t:
        art=build(Path(t),core3())
        def verify(k):
            key,mode,n=progs[k]
            print('checking',k,flush=True)
            result=run(art,key,mode,n)
            b=(json.dumps(result,separators=(',',':'))+'\n').encode('ascii')
            if write:file3(k).write_bytes(b)
            need(file3(k).read_bytes()==b,'rows for '+k)
        with ThreadPoolExecutor(threads)as pool:list(pool.map(verify,names))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('names',nargs='*')
    p.add_argument('--write',action='store_true')
    p.add_argument('--threads',type=int,default=2,choices=[1,2,3,4])
    a=p.parse_args();names=a.names or list(progs)
    replay3(names,a.threads,a.write);print('checked',len(names))
~~~~~~

<a id="src-ledger4-py"></a>
## ledger4.py

[回到本节](README.md)

~~~~~~python
from springless import *
import argparse
def file4(n):return D3/('proof4-'+n+'.json')
work={k:(k,2,57 if k!='R' else 30)for k in 'AWNR'}
work.update({'check'+k:(k,0,57 if k!='R' else 30)for k in 'AWNR'})
def replay4(names,threads,write=False):
    with tempfile.TemporaryDirectory(dir=D3)as t:
        art=make(Path(t),lag(),map4())
        def operate(n):
            lane,mode,limit=work[n];st=time.monotonic()
            print('stationary through',n,limit,flush=True)
            raw=scan4(art,lane,limit,mode)
            h,g,z=view(raw)
            print(n,h[:4],min(t for t,v in g.items()if v[0]),len(z),round(time.monotonic()-st,2),flush=True)
            need(h[:3]==[-1,limit,0],'static rejection')
            b=(json.dumps(dict(source=art[2],key=n,rows=raw),separators=(',',':'))+'\n').encode('ascii')
            if write:file4(n).write_bytes(b)
            need(file4(n).read_bytes()==b,('different grid',n))
        with ThreadPoolExecutor(threads)as pool:list(pool.map(operate,names))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('names',nargs='*')
    p.add_argument('--write',action='store_true')
    p.add_argument('--threads',type=int,default=2,choices=[1,2,3,4])
    a=p.parse_args();names=a.names or list(work)
    replay4(names,a.threads,a.write);print('checked',len(names))
~~~~~~

<a id="src-motion4-py"></a>
## motion4.py

[回到本节](README.md)

~~~~~~python
from buffer4 import *
M=10**8
D=walkway.d4
def lift(h,e):
    _,dz,pmax,lag,cond,cap,h0,v,ceiling=e
    g=max(h,min(h+dz,pmax))
    if g<cond:return 0
    u=min(g,cap)+lag
    if u<h0:return 0
    return min(u+v,ceiling)
~~~~~~

<a id="src-replay3-py"></a>
## replay3.py

[回到本节](README.md)

~~~~~~python
"""Fixed-world physical and intentionally broken controls, from real player input."""
from ledger3 import *
from ledger4 import *
from junction import tally
from calibrate8 import f,recheck,rightful,wslpath
from couple import state,evidence,writepoints

def capture(p):
    evidence.clear()
    need(f.state==recheck.ref,'wrong projection')
    f.state=state
    try:r=f.collect(p,True)
    finally:f.state=recheck.ref
    d,z,tape,src=rightful.chapter()
    raw=[f.sim.expand(word) for word in tape]
    base=read(f.START)['frame']
    n3=read(d/'3b.state')['frame']-base
    n4=read(d/'4.state')['frame']-base
    full=f.sim.expand(f.join(tape))
    head=raw[4][:22]+['R']*21+['R,J']*6+['R']*10
    ride=raw[3][:48]+['L']*20+['']*25
    early=head+['']*10+['J']+['D,X']*15
    late=head+['']*11+['J']+['D,X']*15
    need([z['times'][k-1]//170000 for k in (n4,n3)]==[407,529],'origin')
    tests=[
        ('fixed',n4,raw[3],range(1,len(raw[3])+1)),
        ('ride',n4,ride,[1,*range(58,len(ride)+1)]),
        ('solid',n3,early,range(57,len(early)+1)),
        ('void',n3,late,range(57,len(late)+1))]
    control=dict(stamps=r['splits'],source=src)
    answers=f.runs([dict(inputs=f.sim.compress(full[:n]+v),stop_on_room=False,track=['ZipMover'],time=True)
                    for k,n,v,j in tests])
    for (k,n,v,js),m in zip(tests,answers,strict=True):
        need(m['frames'][:n]==z['frames'][:n]and m['times'][:n]==z['times'][:n]and m['stop']=='done','prefix')
        zipped=next(r0 for name,r0 in m['tracked'].items()if '@4#2' in name)
        if k=='fixed':need(m['frames']==z['frames'][:n+len(v)] and
                           all(x[1:]==[848,-472]for x in zipped),'moved')
        if k=='ride':
            heights=[[m['times'][u[0]-base-1]//170000-407,*u[1:]]for u in zipped]
            need([a for a in heights if a[1:]!=[848,-472]][0]==[65,849,-472]and
                 [a for a in heights if a[2]!=-472][0]==[69,853,-473],'motor')
        _,a=f.runs([dict(state=wslpath(d/('4.state'if n==n4 else'3b.state'))),
            dict(batch=[dict(inputs=f.sim.compress(v[:j]),player=True,rows='last',
                             time=True,stop_on_room=False)for j in js])])
        rows=[];outline=[];last=None
        if k=='fixed':
            snap=read(d/'4.state')
            actor=next(u for u in snap['entities']if u['type']=='Celeste.Player')
            sm,=[q['f']['state']for q in actor['c']if q['type']=='Monocle.StateMachine']
            rows=[state({**actor['f'],'StateMachine.State':sm},0)]
        paid=407 if n==n4 else 529
        for j,o in zip(js,a['results'],strict=True):
            need(o['ok']and not o.get('warnings')and o['frames'][-1]==m['frames'][n+j-1]and
                o['time']==m['times'][n+j-1]-paid*170000,'role')
            t=o['time']//170000;u=o['player']
            if last==t:continue
            last=t
            outline.append([t,*u['Position'],*u['Speed'],u['Dashes'],*u['movementCounter']])
            if k=='ride':continue
            if k=='fixed'and j==len(v):
                need(o['transitioning'],'not a gate')
                rows.append([len(rows),*u['Position'],*([0]*20)])
            else:rows.append(state(u,len(rows),rows[-1] if rows else None))
        idx={r[0]:r for r in outline}
        item=dict(offset=n,action=f.sim.compress(v),range=[js[0],js[-1]])
        if k=='ride':
            item['lift']=heights;item['witness']=outline
            need(idx[55][1:3]==[855,-472]and idx[61][1:3]==[866,-472]
              and idx[87][1:3]==[921,-478],'rider')
        if k in ('solid','void'):
            item['witness']=outline
            need(idx[56][1:3]==[1105,-584]and idx[69][1]==1113,'crumble')
            if k=='solid':need(idx[69][2]==-584 and idx[70][4]==0,'early')
            else:need(idx[69][2]==-586 and idx[70][2]==-582 and idx[70][4]==240,'late')
        if rows:
            need(all(len(u)==23 and u[0]==i for i,u in enumerate(rows)),'columns')
            writepoints(p/k,rows)
            item['steps']=len(rows)-1
        control[k]=item
    return control

def program(p):
    s=core3()
    def edit(a,b):
        nonlocal s
        need(s.count(a)==1,('sample program',a));s=s.replace(a,b)
    edit('        start.testing=prepared.testing=swept.testing=true;', '''        if(mode&134217728){swapGrid(0);slabs.clear();}
        start.testing=prepared.testing=swept.testing=true;''')
    edit('    auto selected=maps.at(atoi(argv[2])-1);','    auto selected=maps.at(atoi(argv[2])-1);')
    edit('(selected.room==3||selected.room==4)&&argc>5&&!atoi(argv[5])','argc==7')
    w=world()[0].splitlines()
    a=map4().splitlines()
    need(len(w)==4*len(a),'maps')
    w[:len(a)]=a
    return make(p,s,'\n'.join(w)+'\n')
def checks(p):
    data=capture(p)
    v=program(p);out={};bad={}
    def sample(title,i,opts,testfile,n,fail=False):
        try:y=wsl(*v[:2],str(i),'160',str(opts|32),'0',testfile)
        except subprocess.CalledProcessError as e:
            if fail and e.returncode==5:
                bad[title]=e.stderr.splitlines()[0];return
            print(title,e.stderr[:380]);raise
        need(not fail and y.split()==[str(i),'tested',str(n)],('gate',title,n,y))
        out[title]=[n,sh(testfile)]
    solid=134217728
    for i,name in [(3,'3'),(4,'3b')]:
        m=data['stamps'][name]
        k=p/(name+'.rows');u=[list(map(int,l.split()))for l in k.read_text().splitlines()]
        for v0 in u:
            if len(v0)==21:v0.extend([0,0])
            need(len(v0)==23,'stamp')
        writepoints(k,u)
        sample(name,i,solid,k,m['samples'])
        n=m['paid']
        days={tuple(r[1:]):t for t,r in enumerate(u[:n])}
        seq=list(zip(u[:n],u[1:n+1],strict=True))+list(zip(u[n+1::2],u[n+2::2],strict=True))
        need(len(days)==n and len(seq)==m['samples'],'dates')
        seq=[(r,s) for r,s in seq if days[tuple(r[1:])]>=4]
        def eff(v0):
            r=v0.copy()
            if (r[4] and r[7]>205)or (r[5] and r[6]>205):
                facts=evidence[tuple(r[1:])]
                need(facts and all(x*w<0 and time>0 and (clock<=0 or d!=old or d*w<0)
                    for x,w,time,clock,d,old,hop in facts),'live retention')
                for j in (6,7,13,14,15,16,17,18):r[j]=0
            return r
        chk=p/(name+'.file')
        writepoints(chk,([j]+eff(r)[1:]for q in seq for j,r in enumerate(q)))
        sample(name+'-date',i,solid|16777216,chk,len(seq))
    for k,i,use in [('fixed',1,0),('solid',4,solid),('void',4,0)]:
        sample(k,i,use,p/k,data[k]['steps'])
    sample('raw-floor',4,solid|268435456,p/'solid',data['solid']['steps'],True)
    need('prev 228 152 1 now 231 152 1 after 0'in bad['raw-floor'],'raw low residue')
    sample('permanent',4,solid,p/'void',data['void']['steps'],True)
    return dict(source=v[2],tests=out,bad=bad,controls=data)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D3)as t:
        d=checks(Path(t));print({k:a[0]for k,a in d['tests'].items()},d['bad'])
~~~~~~

<a id="src-reprice8-py"></a>
## reprice8.py

[回到本节](README.md)

~~~~~~python
"""Room 8 includes a low overhang and a floor. Reissue all positive prices."""
from girder import *
from junction import tally
import channels,library8
tasks8={k:v for k,v in library8.tasks.items() if k not in ('noClock','all')}
def build8(p):
    inc=p/'kernel.inc';inc.write_bytes(settle(channels.code()).encode())
    exe=p/'fixed8';a=channels.grid(p,0);b=channels.grid(p,1);f=channels.Q8/'eight.cpp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',exe,capture=False)
    return exe,a,b,[sh(z)for z in (inc,a,b,f)]
def name8(k):return D3/('repair8-'+k+'.json')
def run8(write=False):
    with tempfile.TemporaryDirectory(dir=D3)as t:
        a=build8(Path(t))
        def one(k):
            z=channels.run(a,tasks8[k])
            u=read(library8.dest(k))
            print('doors',k,'changed rows',sum(s!=p for s,p in zip(z['rows'],u['rows'],strict=True)),flush=True)
            data=(json.dumps(z,separators=(',',':'))+'\n').encode()
            if write:name8(k).write_bytes(data)
            need(name8(k).read_bytes()==data,'new chart')
        with ThreadPoolExecutor(3)as pool:list(pool.map(one,tasks8))
def verify8(art,v):
    out={}
    for k,m in tasks8.items():
        z=v[k];u=read(library8.dest(k))
        need(z['key']==m and z['source']==art[-1]and z['source'][1:]==u['source'][1:],'ice source')
        need(z['rows']==u['rows'] and z['head']==u['head'],'ice interface')
        out[k]=[z['head'],z['rows'][-1]]
    return out
if __name__=='__main__':run8('--write'in sys.argv)
~~~~~~

<a id="src-reprice9-py"></a>
## reprice9.py

[回到本节](README.md)

~~~~~~python
"""The moving relay can translate a pre-normalized floor reading before the
next local step. Recheck both of the replacement clocks, not the old filter."""
from girder import *
from junction import tally
import curve9,recert9
def build9(p):
    src=curve9.G/'haul.cpp';e=p/'correct';m=curve9.haul.nine(p);h=p/'haul.inc'
    s=curve9.kernel9()
    need('f==75' not in s and 'mode&4096' not in s,'no notch restriction')
    h.write_bytes(settle(s).encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,src,'-o',e,capture=False)
    return e,m,[sh(k) for k in (h,m,src)]
def name9(k):return D3/('repair9-'+k+'.json')
def replay9(write=False):
    with tempfile.TemporaryDirectory(dir=D3)as t:
        art=build9(Path(t))
        for k,v in curve9.small.items():
            z=curve9.haul.trial(art,v)
            u=read(curve9.name9(k))
            print('moving',k,z['header'],'changed rows',sum(s!=p for s,p in zip(z['rows'],u['rows'],strict=True)),
                  z['rows'][-1][15:37],flush=True)
            data=(json.dumps(z,separators=(',',':'))+'\n').encode()
            if write:name9(k).write_bytes(data)
            need(name9(k).read_bytes()==data,'moving ledger')
def verify9(art,v):
    out={}
    for k,m in curve9.small.items():
        z=v[k];old=read(curve9.name9(k))
        need(z['key']==m and z['source']==art[2] and z['source'][1:]==old['source'][1:],'relay source')
        need(z['rows']==old['rows'] and z['header']==old['header'],'relay interface')
        out[k]=[z['header'],z['rows'][-1][15:37]]
    return out
if __name__=='__main__':replay9('--write'in sys.argv)
~~~~~~

<a id="src-reset12-py"></a>
## reset12.py

[回到本节](README.md)

~~~~~~python
"""Re-evaluate the original entrance prices with the Y credit repaired."""
from girder import *
import argparse,pulsegrid as pg
def file12(k):return D3/('renew-'+k+'.json')
def scan12(names,threads=2,write=False):
    with tempfile.TemporaryDirectory(dir=D3)as t:
        a=build(Path(t),settle(pg.source()))
        def task(k):
            b,o,flags=pg.jobs[k]
            i,m,r=pg.entries[b]
            print('roll',k,flush=True)
            z=wsl(*a[:2],str(i),str(pg.DAYS[b]),str(m|flags),str(r),timeout=480).splitlines()
            last=z.pop().split()
            data=dict(name=k,code=a[2],rows=[list(map(int,row.split()))for row in z],
                  end=list(map(int,last[:12])),X=last[12:])
            paid=pg.audit(k,data,{o:a[2]})
            p=file12(k);text=(json.dumps(data,separators=(',',':'))+'\n').encode()
            if write:p.write_bytes(text)
            need(p.read_bytes()==text,'new body')
            print(k,paid,flush=True)
        with ThreadPoolExecutor(threads)as u:list(u.map(task,names))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--threads',type=int,choices=[1,2,3,4],default=2);p.add_argument('--write',action='store_true')
    a=p.parse_args();scan12(pg.entries,a.threads,a.write);print('verified 1,2')
~~~~~~

<a id="src-settlement-py"></a>
## settlement.py

[回到本节](README.md)

~~~~~~python
"""When is it safe to use the older tables despite the missing subpixel?
We pay the corrected value on every new transfer. The equivalent read in
the untouched static suffix is checked at the individual support columns."""
from ledger4 import *
from junction import tally
import pillar,harp,caproot,quay,gorge,well11
import argparse
def unpack(s):
    k,*q=map(int,s.split())
    need(len(q)==4*k,'sizes')
    return [q[i:i+4]for i in range(0,len(q),4)]
def coverage(s,end):
    raw=s.splitlines();tiles=raw[5:]
    widths={len(t)for t in tiles}
    need(len(widths)==1,'terrain')
    width=widths.pop()*8-48
    plates=unpack(raw[1]);stones=unpack(raw[4])
    need(all(v%8==0 for b in stones for v in b)and all(y%8==0 for _,y,_,_ in plates),'aligned')
    def rock(x,y,h):
        return any(tiles[j+3][i+3]=='1'for j in range((y-h)//8,(y-1)//8+1)
                for i in range((x-4)//8,(x+3)//8+1))
    def hits(b,x,y,h):
        a,c,w,l=b
        return a<x+4 and x-4<a+w and c<y and y-h<c+l
    counts=[0,0,0]
    for y in range(8,end+1,8):
        for x in range(4,width-2):
            if rock(x,y,6):continue
            flags=[rock(x,y+1,6),*(any(b[1]==y and hits(b,x,y+1,6)for b in group)
                for group in (plates,stones))]
            if not any(flags):continue
            counts[flags.index(True)]+=1
            need(not rock(x,y,11) and not any(hits(b,x,y-1,11)for b in stones) and
                not any(hits(b,x,y,11)for b in plates),('surface',raw[0],x,y))
    return dict(rows=counts,high=end,map=hashlib.sha256(s.encode('ascii')).hexdigest())
def late():
    t=P/'thimble'
    need('loom'not in sys.modules or Path(sys.modules['loom'].__file__).parent.resolve()==t,'shadowing')
    sys.path.insert(0,str(t))
    try:import loom
    finally:sys.path.pop(0)
    need(Path(loom.__file__).parent.resolve()==t,'wrong grid')
    out={}
    with tempfile.TemporaryDirectory(dir=D3)as d:
        p=Path(d)
        for k,build,end in [('5',throat.grids,195),('7',caproot.grid7,231),('9still',quay.nine,195),
                   ('10a',loom.ten,224),('11pre',harp.plain,195),('11',well11.ground,287),
                   ('12pre',pillar.rockgrid,195),('12',gorge.field,247)]:
            g=build(p).read_text()
            if k=='5':g='\n'.join(g.splitlines()[38:])+'\n'
            out[k]=coverage(g,end)
    normal='if(a.ground)p.cred=max(500,int(p.cred));'
    near='z.cred=i==1?1000:max(500,int(p.cred));'
    for src in [gen(),(P/'baton/baton.cpp').read_text(),loom.kernel(),gorge.body(),
                well11.kernel(),caproot.code7(),quay.kernel()]:
        need(normal in src and near in src,'lazy restore')
    # The exact-height receiver in 10a, unlike H, reads p.cred directly.
    # Check the envelope even with all first touches lifted to at least
    # their integer floor height. (No use of the lower raw credit.)
    v={}
    for label in ['I9127','I5127','I6127','U5130','U6130']:
        rows=read(t/('log-'+label+'.json'))['rows']
        need(all(u[8]>=1000*u[7]for u in rows) and rows[-1][7:9]==[2268,2268251],'exact receiver')
        v[label]=rows[-1][7:9]
    return dict(maps=out,unrounded=v)
if __name__=='__main__':print({k:v['rows']for k,v in late()['maps'].items()})
~~~~~~

<a id="src-springless-py"></a>
## springless.py

[回到本节](README.md)

~~~~~~python
"""Kinematic envelope once the small lift can move. H measured in 1/1000 px."""
from motion4 import *
def starts(z,loose=False):
    for c,h in z.items():
        q=c%32
        a=11 if q==0 else 0 if q==1 else 1+(q-2)%10
        if 2<=q<=21 and not loose:a+=12
        yield (0,12,a,int(bool(c&32)),2 if loose or c&128 else 1),h
def arcs5(k,maxi,mode=0):
    i,w,a,b,c=k
    fixed=a>12
    if fixed:a-=12
    for j in range(i,min(i+2,maxi)+1):
        delta=1000*(D[j]-D[i])
        push=474000+D[j]*1000
        lag=delta if w else 0
        r=max(0,w-1)
        power=3201 if j else 3000
        speed=4001 if a!=10 and a!=11 else power
        n=1 if a==12 else (a+13 if fixed and a<10 else min(11,a+1))
        options=[(b,0,M)]
        if not b and 5<=a<=11 and (c==2 or mode&1):
            options.extend([(1,0,409000),(1,472000,473000+1000*D[j]),(1,480000,481000)])
        for tank,cond,cap in options:
            def send(q,h,s,d):return (q,delta,push,lag,cond,cap,h,s,d)
            if a==11 and tank:
                # If this very read reloads on high support there is no
                # drift on F0. No west movement to a higher plate at F4.
                u=(j,r,12 if cond and not (mode&2) else 0,0,2)
                yield send(u,0,0,M)
                if u[2]!=12:yield send(u,465000,1000,481000)
            dst=(j,r,n,tank,0)
            warm=(j,r,n,tank,1)
            hot=(j,r,n,tank,2)
            fast=a!=11 and not (fixed and a==10)
            if fast:
                yield send(hot,0,speed,M)
                yield send(hot,465000,speed+1000,481000+speed)
                if not fixed and (a!=12 or mode&2):yield send(hot,474000,speed+6000,481000+speed)
            else:
                yield send(dst,0,speed,M)
                yield send(dst,465000,speed+1000,481000+speed)
                # Non-rising after a normal read. Permit the free climb
                # alignment only from a nonnegative source. A rising
                # actor in Climb does not enter Climb a second time.
                yield send(warm,0,1000,M)
                yield send(warm,465000,2000,482000)
                if c:
                    u=2001 if c==2 else 0
                    yield send(hot,0,u,M)
                    yield send(hot,465000,1000,481000)
                # Bonk: low ceilings paid in full up to g=460; all
                # higher static undersides at -488 or higher (g>=477).
                yield send(hot,0,speed,460000)
                for need0,top in [(477000,477000),(482000,M)]:
                    yield send(hot,need0-speed,speed,top)
                    yield send(hot,max(465000,need0-speed-1000),speed+1000,min(top,481000+speed))
            yield send((j,12,n,tank,0),0,2001,473000+1000*D[j]+2001)
def compute(seeds,mode=0,limit=61,trace=False):
    first=min(seeds)+6;rows=[];v={};prev={}
    for t in range(first,limit+1):
        if t-6 in seeds:
            for k,h in starts(seeds[t-6],mode&1):v[k]=max(h,v.get(k,0))
        peak=max(v,key=v.get)
        rows.append([t,v[peak],len(v)])
        if v[peak]>=547000 or t==limit:
            if trace:
                x=peak
                while (t,x)in prev:
                    src,c,h=prev[t,x];print(t,x,h,c[-5:]);t-=1;x=src
                print(t,x)
            break
        u={}
        for k,h in v.items():
            for e in arcs5(k,min(30,t+1-first),mode):
                g=lift(h,e)
                if g>u.get(e[0],0):
                    u[e[0]]=g
                    if trace:prev[t+1,e[0]]=k,e,g
        v=u
    return rows
~~~~~~

<a id="src-static3-py"></a>
## static3.py

[回到本节](README.md)

~~~~~~python
from girder import *
import argparse
def shell(opt=STD):
    s=initial(opt)
    s=s.replace('    bool won=false;', '''    bool won=false;
    int deliver[2][320]{},freq[2]{};
    int moist[2]{},axis[2]{},remaining[2]{};
    void pass(int x,int q,A p) {
        int i=int(p.attack>0);
        ++deliver[i][x];freq[i]++;
        remaining[i]=max(remaining[i],int(p.attack));
        moist[i]=max(moist[i],int(max(p.sr,p.sl)));
        axis[i]=max(axis[i],q);
    }''')
    s=s.replace('if(z<=5){won=true;', 'if(z<=5){pass(x,q,p);won=true;')
    s=s.replace('            advance();','''            advance();
            cout<<tick<<" "<<start.list.size()<<" "<<rows<<" "<<start.arc<<" "<<prepared.arc<<" "<<swept.arc
                <<" "<<won<<" "<<count(tops.begin(),tops.end(),1)<<'\\n';''')
    s=s.replace('        uint64_t hash=', '''        for(int j=0;j<2;j++) {
            cout<<(j-2)<<" "<<freq[j]<<" "<<remaining[j]<<" "<<moist[j]<<" "<<axis[j];
            for(int x=0;x<W;x++)if(deliver[j][x])cout<<" "<<x+m.bx<<" "<<deliver[j][x];
            cout<<'\\n';
        }
        uint64_t hash=''')
    return s
def readback(s):
    z=s.splitlines()
    last=z.pop().split()
    v=[list(map(int,w.split()))for w in z]
    return dict(days=v[:-3],time=v[-3],arms=v[-2:],end=list(map(int,last[:12])),door=last[12:])
def run(art,key,mask,n):
    i,m=modes[key]
    t=time.monotonic()
    q=wsl(*art[:2],str(i),str(n),str(m|mask),'0',timeout=490)
    z=readback(q);print(key,z['end'][4:7],z['door'],[w[1:5]for w in z['arms']],round(time.monotonic()-t,2),flush=True)
    return dict(source=art[2],**z)
def trial3(names=('A','W','bA','bW'),n=76,mask=0):
    with tempfile.TemporaryDirectory(dir=D3)as d:
        from stone import core3
        a=build(Path(d),core3())
        with ThreadPoolExecutor(4)as pool:list(pool.map(lambda k:run(a,k,mask,n),names))
if __name__=='__main__':trial3()
~~~~~~

<a id="src-stone-py"></a>
## stone.py

[回到本节](README.md)

~~~~~~python
"""Time-dependent solids for 3b. No scripts touch live play."""
from static3 import *
def core3(opt=STD):
    s=shell(opt)
    def patch(a,b):
        nonlocal s
        need(s.count(a)==1,('code anchor',a))
        s=s.replace(a,b)
    patch('explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){', '''
    vector<Box> slabs;
    array<int,4> first{},delay{},side{};
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){
        slabs=m.crumble;
        if(!slabs.empty())require(slabs.size()==4&&m.room==4,"plate count");
        renew();
    }
    void swapGrid(int k){
        if(mode&67108864)return;
        bool changed=false;
        for(int j=0;j<int(slabs.size());++j) {
            auto b=slabs[j];
            int wait=(mode&33554432)?6:12;
            int opening=min(first[j]?first[j]+wait:1000,side[j]?side[j]+59:1000);
            if(delay[j]&&k<opening) continue;
            if(!delay[j]&&k!=0)continue;
            if(delay[j]||k==0){
                delay[j]=(k==0?1:0);
                for(int x=b.x;x<b.x+b.w;x+=8){
                    char& c=m.tiles[(b.y+24)/8][(x+24)/8];
                    require(c==(k==0?'0':'1'),"not a clean cell");
                    c=(k==0?'1':'0');
                }
                changed=true;
            }
        }
        if(changed){
            m.crumble.clear();
            for(int j=0;j<int(slabs.size());j++)if(!delay[j])m.crumble.push_back(slabs[j]);
            cells.assign(N,Cell{});
            renew();
            if(k&&!start.exact){
                start.all();prepared.all();swept.all();
            }
        }
    }
    void renew(){''')
    patch('        if(at(x,z).inside)return;', '''        if(at(x,z).inside)return;
        for(int j=0;j<int(slabs.size());++j){
            auto b=slabs[j];
            if(!first[j]&&z==b.y&&x+4>b.x&&x-4<b.x+b.w)first[j]=tick;
            if(!side[j]&&z>b.y&&z<b.y+b.h+11&&(x+4==b.x||x-4==b.x+b.w))side[j]=tick;
        }''')
    patch('    void advance(){\n        tick++;','    void advance(){\n        tick++;swapGrid(tick);')
    patch('        start.exact=prepared.exact=swept.exact=mode&262144;','''        swapGrid(0);
        require((mode&67108864)||(m.crumble.empty()&&count(delay.begin(),delay.end(),1)==int(slabs.size())),"initial solids");
        start.exact=prepared.exact=swept.exact=mode&262144;''')
    patch('        for(int j=0;j<2;j++) {','''        cout<<-3;
        for(auto &r:{first,side,delay})for(int k:r)cout<<" "<<k;
        cout<<'\\n';
        for(int j=0;j<2;j++) {''')
    return s
def study3(opt=STD, keys=('bA','bW'),days=76,mask=0):
    with tempfile.TemporaryDirectory(dir=D3) as t:
        a=build(Path(t),core3(opt))
        def task(k):
            z=run(a,k,mask,days);print(k,z['time'],flush=True)
        with ThreadPoolExecutor(4)as pool:list(pool.map(task,keys))
if __name__=='__main__':study3()
~~~~~~

<a id="src-terms3-py"></a>
## terms3.py

[回到本节](README.md)

~~~~~~python
"""Assemble exact chronological bills. No active run or new timer."""
from dual4 import *
from ledger3 import *
import pistonlaw as pl
import reprice8,reprice9,settlement,reset12,copy
import os
from junction import tally
from clock11 import aq
def lineage():
    c=cert('piston')
    need(pl.parent()==c['parents'],'parent list')
    for n in ('piston','runnel','gantry','capstan','thimble','aqueduct','spout','lock12','winch','abutment'):
        for k,v in cert(n)['files'].items():need(sh(P/n/k)==v,('pin',n,k))
    return {**c['parents'],'piston':sh(P/'piston/certificate.json')}

def verify12():
    old=cert('piston')
    c=reset12.pg
    payload=settle(c.source()).encode()
    g=pl.digest(world()[0].encode('ascii'));stamp=pl.digest(payload)
    account={}
    for tag in c.entries:
        v=read(reset12.file12(tag))
        a=c.audit(tag,v,{c.FULL:[stamp,g]})
        u=read(c.path(tag))
        need(a==old['scans'][tag] and v['rows']==u['rows']and v['end']==u['end'],'old prices')
        account[tag]=a
    return account

def fronts():
    # Isolate identically named modules in the antecedent build trees.
    def query(src,k):
        return json.loads(subprocess.check_output([sys.executable,'-c','import json;'+src],cwd=P/k,timeout=60))
    z=query('import shaft,chamber;print(json.dumps([shaft.validate(),chamber.total()]))','reed')
    a=cert('reed');need(z==[a['contract'],a['well']],'3/3b shafts')
    e,s=query('import sockets;m,r,a,F=sockets.atlas();print(json.dumps([sockets.shell(r,a,F),sockets.speeds()]))','abutment')
    need(e==cert('abutment')['seals'] and s==cert('abutment')['physical'],'start 4')
    need(pl.primary()==cert('piston')['primary'],'opening')
    return dict(old=z[0]['price'],tube=z[1]['bound'],arms=e)
def static3(v):
    stamp=[pl.digest(core3().encode()),pl.digest(world()[0].encode('ascii'))]
    out={}
    for k,(entry,mode,n) in progs.items():
        z=v[k];x=z['end'];m,opt=modes[entry]
        need(z['source']==stamp and x[:4]==[m,0,mode|opt,n]and x[5]==1,'scan')
        u=z['days']
        need([g[0]for g in u]==list(range(9 if entry=='bW'else 1,x[4]+1)) and
             all(len(g)==8 and min(g[:6])>0 and g[6]==int(g[0]==x[4])==int(g[7]>0) for g in u),'daily')
        need(u[-1][2:6]==x[6:10]and (mode!=CHRON or u[-1][1]==x[10]),'layer')
        for i,r in enumerate(z['arms']):
            need(r[0]==i-2 and r[1]==sum(r[6::2]) and len(r)%2 and int(r[2]>0)==i*int(r[1]>0),
                 'column count')
        xs=sorted(set(u for b in z['arms']for u in b[5::2]))
        need(xs==list(range(xs[0],xs[-1]+1)) and z['door']==[str(xs[0])+'-'+str(xs[-1])],'socket')
        z0=z['time']
        need(z0[0]==-3 and len(z0)==13,'slab data')
        if k in cases or k.startswith('check'):
            need(x[4]==cases[entry],'date')
        if k in ('bA','bW'):
            need(z0[1:5]==([29,34,41,54] if k=='bA' else [21,26,32,46]) and
                 z0[5:9]==([29,33,35,46]if k=='bA'else[20,23,26,38]),'first possible touch')
            for a,b,s in zip(z0[1:5],z0[5:9],z0[9:],strict=True):
                need(s==int(min(a+12,b+59)>n),'release clock')
        out[k]=dict(n=x[4],phase=z0[1:],hits=[g[1]for g in z['arms']],X=z['door'],work=x[6])
    need(out['A']['hits']==[244,0] and out['W']['hits']==[166,23],'transfer')
    need([out[j]['n'] for j in ('phantom','short','cold','old')]==[63,66,70,66],'alternate')
    return out

def audit4(row,key):
    art=[pl.digest(lag().encode()),pl.digest(map4().encode('ascii'))]
    h,g,z=view(row['rows']);n,m,end=work[key];low=6 if n=='W'else 1
    need(art==row['source'] and row['key']==key and h[:3]==[-1,end,0] and
        min(h[3:])>0 and len(h)==7,'frozen4')
    need(list(g)==list(range(low,end+1))and all(len(b)==5 for b in g.values()),'sensor')
    need(list(z)==[t for t,f in g.items()if f[0]>0 and t+6<end],'families')
    need(len(row['rows'])==1+len(g)+len(z),'length')
    day=min(t for t,b in g.items()if b[0]>0)
    need(day==dict(A=25,W=26,N=27,R=24)[n],'first rider')
    for t,_,_,*rec in row['rows'][1+len(g):]:
        need(len(rec)==len(z[t])*2 and rec,'fee')
        for addr,value in z[t].items():
            q=addr%32
            need(0<=addr<12*512 and 0<value<547000 and
                 (not q or addr//512==(0 if q==1 else 1+(q-2)%10)),'phase')
    if n=='R':need(not z and day+7>end,'rebuild')
    return dict(volume=h[3],first=day,sets=len(z),injected=sum(map(len,z.values())),
        highest=max(max(r[1:3])for r in g.values()))
def prices4(v):
    audit={k:audit4(v[k],k)for k in work}
    moving={}
    for n,want in [('A',55),('W',56),('N',57)]:
        z=view(v[n]['rows'])[-1]
        b=cost(z);control=compute(view(v['check'+n]['rows'])[-1])
        need(b['day']==want and control[-1][0]==want and
             [p[1]for p in b['clock'][-2:]]==[546417,549618],'active')
        moving[n]=dict(**b,cumulative=control[-2:])
    contrast=[compute(view(v['A']['rows'])[-1],j)[-1]for j in (1,2)]
    return dict(frozen=audit,paid=moving,loose=contrast)
def price(a,b):
    parent=cert('piston')['bill']
    need(parent['first6']==640 and parent['mid']==628 and cert('piston')['early']['second']==119,'earlier')
    g=cert('bubblegate')['cut']['adj']
    need(g['3']==['1','2','4'] and g['2']==['1','3']and g['4']==['1','3','3b'],'three gates')
    old=cert('baton')['bill']['firstSix']
    need(old[2][3]==112 and old[4][3:5]==[111,111],'old masks')
    need(not a['A']['hits'][1] and a['A']['n']==71 and a['W']['n']>=72,'no first attack')
    v=b['paid'];A=v['A']['day'];fallback=min(28-2+31+40,111)
    no=min(v['W']['day']+40,v['N']['day']+40,fallback)
    any0=min(A+40,no)
    fees=[71+40+no,72+40+any0,min(112,3*40)+any0]
    middle=min(fees)
    last=min(a['bA']['n']+40,a['bW']['n']+40,111)
    five=min(cert('winch')['bill']['terms'])
    six=104+119+middle+last+five
    need([middle,last,five,six]==[207,105,118,653],'sum')
    p=parent;f9=six+p['mid'];fork=[f9+i for i in p['segment']]
    E,W=[a0+b0 for a0,b0 in zip(fork,p['tail'],strict=True)]
    need([E,W]==[1944,2067],'bill')
    return dict(first6=six,mid=p['mid'],first9=f9,fork=fork,segment=p['segment'],upper=p['upper'],
        tail=p['tail'],after9=p['after9'],bridge=fees,body3b=last,lower=min(E,W),west=W,
        ms=17*E,westMs=17*W,gap=p['upper']-min(E,W),optimal=False)
def safety(b):
    x=tally.windows(b)
    need([f[0]for f in x['early']]==[904,924,973,964],'window')
    return {**cert('piston')['safety'],'windows':x}
~~~~~~

<a id="src-verify-beam-py"></a>
## verify_beam.py

[回到本节](README.md)

~~~~~~python
"""Rebuild the height and phase proof, cross-check static ledgers and physical controls."""
from assertions3 import *
import replay3,argparse
names='clipped lazy potential atGate still dwell delay through post noSlat slow pairCeiling depush paired reverse cover link suffix trunk finish western arithmetic'.split()
def proof():
    p=D3/'Beam.lean'
    a=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe',
        '-DwarningAsError=true',p],text=True,encoding='utf-8',capture_output=True,timeout=60)
    if a.returncode or a.stderr:print(a.stdout[:600],a.stderr[:160])
    res=a.stdout.splitlines()
    need(not a.returncode and not a.stderr and len(res)==len(names)
         and all(x.startswith("'Beam."+n+"'")for x,n in zip(res,names,strict=True))
         and 'sorryAx' not in a.stdout and 'ofReduceBool' not in a.stdout,'Lean')
    return res
def noisy(v,stat,u,car,bill):
    bad={}
    def test(n,tag,act):
        try:act()
        except ValueError as e:
            need(tag in str(e),('wrong error',str(e)));bad[n]=str(e)[:92];return
        raise ValueError('unexpected pass: '+n)
    c=copy.deepcopy(v);c['A']['source'][1]='other'
    test('terrain','scan',lambda:static3(c))
    c=copy.deepcopy(v);c['A']['days'][-2][6]=1
    test('early','daily',lambda:static3(c))
    c=copy.deepcopy(v);c['W']['days'].pop(8)
    test('lost layer','daily',lambda:static3(c))
    c=copy.deepcopy(v);c['bW']['time'][3]-=1
    test('platform','first possible touch',lambda:static3(c))
    c=copy.deepcopy(v);c['bA']['time'][-1]=0
    test('release','release clock',lambda:static3(c))
    c=copy.deepcopy(u['A']);c['rows'][0][2]=1
    test('never moved','frozen4',lambda:audit4(c,'A'))
    c=copy.deepcopy(u['N']);c['rows'].pop()
    test('late contact','families',lambda:audit4(c,'N'))
    c=copy.deepcopy(u['W']);c['rows'][-1][-1]=547000
    test('hot gate','phase',lambda:audit4(c,'W'))
    c=copy.deepcopy(stat);c['A']['hits'][1]=1
    test('old attack','no first attack',lambda:price(c,car))
    c=copy.deepcopy(car);c['paid']['W']['day']-=1
    test('handoff','sum',lambda:price(stat,c))
    test('arithmetic','ordinary',lambda:safety(dict(bill,west=2193)))
    _,r,a,F=atlas()
    test('new platform','static supports',lambda:environment(F|box(856,-488,8,8),r))
    test('new ceiling','bond',lambda:environment(F|box(896,-496,8,16),r))
    return bad

def issued():
    with tempfile.TemporaryDirectory(dir=D3)as tmp:
        p=Path(tmp)
        v8=reprice8.verify8(reprice8.build8(p),{k:read(reprice8.name8(k))for k in reprice8.tasks8})
        v9=reprice9.verify9(reprice9.build9(p),{k:read(reprice9.name9(k))for k in reprice9.curve9.small})
    return dict(first=verify12(),ice=v8,car=v9,rest=settlement.late())

def verify(write=False):
    a=lineage();facts=fronts();terms=beam()
    v={k:read(file3(k))for k in progs}
    u={k:read(file4(k))for k in work}
    stat=static3(v);print('body',{k:stat[k]['n']for k in cases},flush=True)
    cost0=prices4(u)
    print('motor',[(k,x['day']) for k,x in cost0['paid'].items()],flush=True)
    invoice=price(stat,cost0);m=safety(invoice)
    checks=noisy(v,stat,u,cost0,invoice)
    print('renewal',invoice['lower'],invoice['west'],len(checks),flush=True)
    z=issued()
    law=proof()
    print('carry',len(z['rest']['maps']),len(law),flush=True)
    with tempfile.TemporaryDirectory(dir=D3)as tmp:obs=replay3.checks(Path(tmp))
    need([a[0]for a in obs['tests'].values()]==[1726,1654,1550,1478,82,25,26] and
         obs['bad']['permanent'].endswith('after 15'),'physical control')
    items='girder static3 stone ledger3 axle buffer4 ledger4 motion4 springless dual4 reset12 reprice8 reprice9 settlement replay3 terms3 assertions3 verify_beam'.split()
    for lib in items[:-1]:
        need(Path(sys.modules[lib].__file__).resolve().parent==D3,('source',lib))
    files=[n+'.py'for n in items]+['Beam.lean','lag.cpp']
    for key,s in [('controller3.cpp',core3()),('controller4.cpp',lag()),('four.grid',map4())]:
        p=D3/key
        if write:p.write_bytes(s.encode())
        need(p.read_bytes()==s.encode(),'standalone')
        files.append(key)
    for mapping,file in [(progs,file3),(work,file4),(reset12.pg.entries,reset12.file12),
           (reprice8.tasks8,reprice8.name8),(reprice9.curve9.small,reprice9.name9)]:
        files.extend(file(k).name for k in mapping)
    return dict(parents=a,files={k:sh(D3/k)for k in files},gates=facts,geometry=terms,
        static=stat,moving=cost0,renewal=z,bill=invoice,safety=m,logic=law,controls=obs,failures=checks,
        liveAdvanced=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    w=p.parse_args().write
    x=verify(w)
    b=(json.dumps(x,ensure_ascii=False,indent=1)+'\n').encode()
    dst=D3/'certificate.json'
    if w:dst.write_bytes(b)
    need(dst.read_bytes()==b,'certificate mismatch')
    print('verified',x['bill']['ms'],x['bill']['westMs'],len(x['logic']),
          len(x['failures'])+len(x['controls']['bad']))
~~~~~~
