# piston · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Piston.lean](Piston.lean)

- [body.cpp](#src-body-cpp)
- [boot.py](#src-boot-py)
- [couple.py](#src-couple-py)
- [fare.py](#src-fare-py)
- [pistonlaw.py](#src-pistonlaw-py)
- [pulsegrid.py](#src-pulsegrid-py)
- [valve.py](#src-valve-py)
- [verify_piston.py](#src-verify-piston-py)

<a id="src-body-cpp"></a>
## body.cpp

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
            b.r=b.l=0;b.late=22;b.lease=b.hot=0;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=m.springs[0].y+1;y++)submit(x,y,52,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2830:
            hot(q)?(m.room==2&&q>=51?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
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
            if(tick>4&&!(mode&131072)&&(m.room!=2||i<104||i>136)){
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
                auto cut=[&](A h,int v){if(m.room==2&&v>170)v=INF;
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
                    A h=cut(z,240);h.late=min(m.room==2?22:6,int(h.late));h.hot=h.lease=0;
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
            cout<<i<<" "<<start.list.size()<<" "<<rows<<" "<<start.arc<<" "<<prepared.arc<<" "<<swept.arc
                <<" "<<won<<" "<<count(tops.begin(),tops.end(),1)<<'\n';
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
    require((selected.room==1||selected.room==2)&&argc>5,"not a cold inlet");
    auto game=make_unique<Game>(selected,atoi(argv[3]),atoi(argv[4]));
    if(argc>6){
        ifstream in(argv[6]);game->probes(in);return 0;
    }
    game->run(argc>5&&atoi(argv[5]));
}
~~~~~~

<a id="src-boot-py"></a>
## boot.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys
D0=Path(__file__).resolve().parent
sys.path.insert(0,str(D0.parent/'lock12'))
from gorge import *
from run_reed import gen,world,case
def early():
    s=gen().replace('(selected.room==3||selected.room==4)&&argc>5&&!atoi(argv[5])','(selected.room==1||selected.room==2)&&argc>5')
    s=s.replace('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){if(m.room==2)v=INF;').replace('h.late=min(6,int(h.late));','h.late=min(m.room==2?22:6,int(h.late));')
    return s
~~~~~~

<a id="src-couple-py"></a>
## couple.py

[回到本节](README.md)

~~~~~~python
"""Falsification via offline chapter replay, real contacts and one-step actions."""
from pulsegrid import *
from junction import tally
from calibrate8 import f,recheck,rightful,wslpath
evidence={}
def state(p,t,prev=None):
    a=recheck.state(p,t,prev)
    if p['varJumpSpeed']==-185:
        if a[3]in (23,24):a[3]+=28
        a[-1]=max(a[-1],a[11]);a[11]=0
    if (a[4] and a[7]>205) or (a[5] and a[6]>205):
        evidence.setdefault(tuple(a[1:]),set()).add(tuple([p['Speed'][0]]+[p[k]for k in
            'wallSpeedRetained wallSpeedRetentionTimer wallBoostTimer wallBoostDir moveX hopWaitX'.split()]))
    return a

def pairs(folder):
    need(f.state==recheck.ref,'applying projections twice')
    h=f.hook(folder)
    f.state=state
    try:base=f.collect(folder,True)
    finally:f.state=recheck.ref
    for n in ['1','2']:
        k=folder/(n+'.rows')
        lines=[u+(' 0 0' if len(u.split())==21 else '')for u in k.read_text().splitlines()]
        need(all(len(u.split())==23 for u in lines),'mapping width')
        k.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    rows=[]
    # Recover the complete player, including cooldown and movement residues.
    v=f.sim.expand(h['inputs'])
    answers=f.runs([dict(inputs=f.sim.compress(v[:i]),player=True,time=True,rows='last',stop_on_room=False)
        for i in range(len(v)-29,len(v)+1)])
    need(answers[-1]['time']==222*170000,'end date')
    for a in answers:
        t=a['time']//170000-196
        if t<len(rows):continue
        need(t==len(rows)and h['ticks'][t][2:]==[a['player'][k]for k in h['fields'][2:]],'absolute date')
        rows.append(state(a['player'],t,rows[-1] if t else None))
    more=contact()
    return base,h,rows,more
def contact():
    d,z,tape,sig=rightful.chapter()
    v=f.sim.expand(tape[1])
    need(v==f.sim.expand(read(f.D/'2.plan')['inputs']),'wrong reference')
    src=f.D/'2.state';o=read(src);i=o['frame']-read(f.START)['frame']
    need(z['frames'][i-1][1:3]==[254,-9]and z['times'][i-1]==120*170000,'origin')
    vs=f.sim.expand(f.join(tape))[:i]
    tasks=[(j,k) for j in (27,29)for k in range(33,39)]
    paths=[vs+v[:j]+['R,X']*(k-j)for j,k in tasks]
    a=f.runs([dict(inputs=f.sim.compress(p),time=True,player=True,rows='last',stop_on_room=False)for p in paths])
    need(len(a)==len(paths),'sample')
    views=[];points=[]
    names='Position Speed movementCounter wallSpeedRetentionTimer wallSpeedRetained StateMachine.State'.split()
    for (j,k),r in zip(tasks,a,strict=True):
        p=r['player'];day=r['time']//170000
        need(r['room']=='2' and not r.get('warnings')and day==120+k-6,'date')
        views.append([j,day,*[p[s]for s in names]])
        points.append(state(p,k-33,points[-1] if k!=33 else None))
    need(views[1][2:4]==[[346,-33],[300.33322,0]] and views[2][2:4]==[[348,-33],[0,0]]
         and views[2][5:]==[.06,300.33322,2] and all(r[5]>0 for r in views[2:6]),'contact')
    need(views[7][2:4]==[[346,-37],[291.66653,0]] and views[8][2:4]==[[349,-46],[0,-185]]
         and views[8][5]==0 and all(r[5]==0 for r in views[8:]),'spring')
    return dict(fields=['keep','date']+names,runs=views,points=points,source=sig,offset=i)


def writepoints(p,rows):
    p.write_bytes((''.join(' '.join(map(str,r))+'\n' for r in rows)).encode('ascii'))

def drive(p,err=False):
    evidence.clear()
    r,h,old,w=pairs(p)
    art=build(p)
    cases={};reject={};opposite={}
    def test(f,rm,mode,n,fail=None):
        try:v=wsl(*art[:2],str(rm),'120',str(32|mode),'0',f).split()
        except subprocess.CalledProcessError as e:
            if fail is None:
                print(e.stderr,flush=True)
                raise
            need(e.returncode==5 and fail in e.stderr,('unexpected negative',e.stderr))
            reject[f.name]=e.stderr.splitlines()[0];return
        need(not fail and v==[str(rm),'tested',str(n)],('probes',f,n,v))
        cases[f.name]=[n,sh(f)]
    for rm in (1,2):
        k=str(rm);f=p/(k+'.rows')
        b=r['splits'][k];n=b['paid']
        data=[[int(x)for x in row.split()]for row in f.read_text().splitlines()]
        need([q[0]for q in data[:n+1]]==list(range(n+1)),'date range')
        dates={tuple(q[1:]):j for j,q in enumerate(data[:n])}
        need(len(dates)==n,'unique dates')
        seq=list(zip(data[:n],data[1:n+1]))
        seq+=list(zip(data[n+1::2],data[n+2::2],strict=True))
        need(len(seq)==b['samples'],'sample count')
        late=[q for q in seq if dates[tuple(q[0][1:])]>=4]
        test(f,rm,0,len(seq))
        raw=p/(k+'.late');writepoints(raw,([j]+v[1:]for q in late for j,v in enumerate(q)))
        if rm==1:test(raw,rm,16777216,len(late),'prev 140 86 35 now 138 84 35 after 603')
        def effective(v):
            u=list(v)
            if not ((u[4] and u[7]>205) or (u[5] and u[6]>205)):return u
            proof=sorted(evidence[tuple(u[1:])])
            need(proof,'no evidence')
            for vx,stored,remaining,refund,direction,oldX,hop in proof:
                need(vx*stored<0 and remaining>0 and
                    (refund<=0 or direction!=oldX or direction*stored<0),'live record')
            opposite[str(u[1:])]=[list(s)for s in proof]
            for i in (6,7,13,14,15,16,17,18):u[i]=0
            return u
        e=p/(k+'.use');writepoints(e,([j]+effective(v)[1:]for q in late for j,v in enumerate(q)))
        test(e,rm,16777216,len(late))
    c=p/'rebound';writepoints(c,w['points'])
    test(c,2,16777216,10)
    k=p/'old';writepoints(k,old)
    need(len(old)==27 and old[24][3]==51 and old[23][-1]>0,'old recovery')
    test(k,2,16777216,26)
    if err:
        test(k,2,65536,26,'after 11')
        # Reproduce the same initial rejection before testing a projection
        # that removes only those records canceled at the next check.
        z=(p/'1.late').read_text().splitlines()
        raw=[list(map(int,q.split()))for q in z[1206:1208]]
        need([v[1:4]for v in raw]==[[140,86,35],[138,84,35]] and raw[1][5:7]==[130,251],
              'original cancellation')
        w['raw']=raw
        x=source()
        for key in ('v.saveR(p.r);','A t=corrected;t.clearWall();rise(z,k,q,t);'):
            need(x.count(key)==1,'mutation')
        x=x.replace('v.saveR(p.r);','if(!(mode&33554432))v.saveR(p.r);')
        x=x.replace('rise(z,k,q,t);','if(!(mode&67108864))rise(z,k,q,t);')
        code=p/'broken.cpp';exe=p/'broken';code.write_bytes(x.encode())
        wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',code,'-o',exe,capture=False)
        art=(exe,art[1])
        test(c,2,16777216,10)
        for name,i,mode in [('bank',0,33554432),('align',6,67108864)]:
            u=p/name;writepoints(u,w['points'][i:i+6])
            test(u,2,16777216|mode,5,'after 1')
    return dict(cases=cases,fields=w,upper=r,latent=old,negative=reject,cancelled=opposite)

if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D0)as t:
        x=drive(Path(t),True);print({a:d[0]for a,d in x['cases'].items()},x['negative'])
~~~~~~

<a id="src-fare-py"></a>
## fare.py

[回到本节](README.md)

~~~~~~python
"""Composition with the repaired room 9 proof, not the obsolete old cut."""
from pistonlaw import *
def summaries(allrows):
    g=world()[0].encode('ascii')
    src={q:[digest(source(q).encode()),digest(g)] for _,q,_ in jobs.values()}
    c={k:audit(k,allrows[k],src)for k in jobs}
    need([c[x][0]for x in ('credit','pooled','flip','split1')]==[72,65,75,59],'counterfactuals')
    return c
def spans(c,facts):
    one,a,w,r=[c[k][0] for k in ('one','A','W','R')]
    need((one,a,w,r)==(65,79,79,78),'day')
    # A lost chapter or golden restart can be cut before taking these prices.
    g=cert('bubblegate')['cut']['adj']
    need(g['1']==['1','2'] and g['2']==['1','3'],'routing')
    first=one+40-facts['first']['allowance']
    direct=min(a,w)+40
    reload=28-2+r+40
    # After an ordinary 2->1->2, even an unrestricted last ascent of 2
    # is too expensive. At most 15 free pixels per read are allowed.
    need(9+10*15<179 and 24+10*15<179,'vertical fallback')
    loop=2*37+37+11-2
    second=min(direct,reload,loop)
    old=cert('runnel')['bill'];v=cert('winch')['bill']
    need(old['prices']==[95,104,105,91,102,112] and old['interface']['combined']==197
         and v['terms']==[118,118,120] and v['first6']==95+104+197+102+118,'trunk')
    first6=first+second+197+102+min(v['terms'])
    need([first,second,first6]==[104,119,640],'charged start')
    return dict(first=first,choices=[direct,reload,loop],second=second,spine=[197,102,118],first6=first6)

def bill(d,parent):
    v=cert('aqueduct')['bill']
    need(v['core']==v['mid']==parent['mid']==628 and min(v['other'])==631,'middle')
    need(parent['segment']==[157,159] and parent['tail']==[506,627] and parent['upper']==2887,'fork')
    first6=d['first6'];first9=first6+v['mid']
    forks=[first9+k for k in parent['segment']]
    end=[a+b for a,b in zip(forks,parent['tail'],strict=True)]
    need(forks==[1425,1427] and end==[1931,2054],'totals')
    e,w=end
    return dict(first6=first6,mid=v['mid'],first9=first9,fork=forks,segment=parent['segment'],
        tail=parent['tail'],after9=parent['after9'],lower=min(e,w),west=w,ms=e*17,westMs=w*17,
        upper=parent['upper'],gap=parent['upper']-min(end),optimal=False)

def safety(b):
    a=cert('lock12')['safety']
    dates=tally.windows(b)
    need([u[0]for u in dates['early']]==[891,911,960,951],'early dates')
    need([b['mid']+b['segment'][1],cert('aqueduct')['bill']['after6a']+b['segment'][1],b['segment'][1]]==[787,683,159]
         and [q[1:3]for q in a['matched']]==[[1192,787],[1296,683],[1820,159]],'old conditional cover')
    return {**a,'windows':dates}
if __name__=='__main__':
    c=summaries({k:read(path(k))for k in jobs})
    t=spans(c,primary());u=bill(t,cert('lock12')['bill']);print(t,u,safety(u)['windows']['early'])
~~~~~~

<a id="src-pistonlaw-py"></a>
## pistonlaw.py

[回到本节](README.md)

~~~~~~python
"""Geometry and premise checks. Source fingerprints do NOT prove refinement."""
from pulsegrid import *
from junction import tally
from calibrate8 import f
import meter,rails,config,verify_lock
import copy,hashlib
def digest(b):return hashlib.sha256(b).hexdigest()

def parent():
    lock=cert('lock12')
    need(verify_lock.family()==lock['parents'],'ancestors')
    for child,key in [('lock12','files'),('reed','files'),('baton','code'),('stride','checkedSource')]:
        for k,hash_ in cert(child)[key].items():
            need(sh(P/child/k)==hash_,('source',child,k))
    need(lock['replacement']['price']['bound']==[157,159]and
         lock['replacement']['price']['proof']==24,'patched 9')
    return {**lock['parents'],'lock12':sh(P/'lock12'/'certificate.json')}

def order(lines,parts):
    out=[];i=0
    for part in parts:
        j=lines.find(part,i);need(j>=0,part)
        out.append(lines.count('\n',0,j)+1);i=j+len(part)
    return out

def primary():
    m,r,a,F=atlas();k=cert('landmarks');b=cert('baton')
    need(rails.exact_sources(k,r,F,a,m)==b['rails']['files'] and
         rails.static_checks(r,F,k)==b['rails']['static'],'physical rooms')
    need(meter.framework()==cert('isthmus')['clock'],'clock')
    need(not any(r[j]['triggers'] or a[j]['windPattern']!='None' or a[j].get('space',False)
         for j in ('1','2')),'unpriced event')
    need([k['firstFrontiers'][j][0]['source'] for j in ('2','3')]==['1','2'],'gate')
    g,rooms=world()
    need(digest(g.encode('ascii'))==cert('stride')['grid'],'geometry')
    ab=rooms['1'];cd=rooms['2']
    need(not ab['spring']and not ab['plates']and ab['spawns']==[[19,144]]
        and cd['spawns']==[[264,-24]] and cd['spring']==[[112,138,16,6]]
        and cd['plates']==[[8,160,40,5]]and cd['deny'][0]==[160,109,40,3],'source')
    need(b['geometry']['seed']==[6,-24,-9,289,337]and b['geometry']['shaft']==[252,284],'W')
    probe="import audit,json;from config import atlas;print(json.dumps(audit.signals(atlas()[-1])))"
    sig=subprocess.check_output([sys.executable,'-c',probe],cwd=P/'baton',timeout=45)
    need(json.loads(sig)==b['geometry'],'tube')
    kb=rails.KB
    read1=lambda name:(kb/name).read_text(encoding='utf-8-sig')
    p=read1('Player.cs');l=read1('Level.cs')
    clauses={
        'launch':order(p,['private void NormalEnd()', 'wallBoostTimer = 0f;',
            'wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;', 'private void ClimbBegin()',
            'Speed.X = 0f;', 'wallBoostTimer = 0f;', 'private void ClimbEnd()',
            'wallSpeedRetentionTimer = 0f;', 'private void DashBegin()', 'beforeDashSpeed = Speed;',
            'Speed = Vector2.Zero;','DashDir = Vector2.Zero;']),
        'control':order(p,['private bool WallJumpCheck(int dir)','int num = 3;',
             'DashDir.X == 0f && DashDir.Y == -1f','num = 5;', 'private int DashUpdate()',
             'if (Math.Abs(DashDir.Y) < 0.1f)', 'SuperJump();','if (SuperWallJumpAngleCheck)',
             'SuperWallJump(-1);','ClimbJump();']),
        'correction':order(p,['if (JustRespawned && Speed != Vector2.Zero)','if (wallBoostTimer > 0f)',
             'if (moveX == wallBoostDir)','Speed.X = 130f * (float)moveX;', 'moveX = Input.MoveX.Value;',
             'if (wallSpeedRetentionTimer > 0f)', 'Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)',
             'Speed.X = wallSpeedRetained;', 'if (hopWaitX != 0)',
             'MoveH(Speed.X * Engine.DeltaTime, onCollideH);','MoveV(Speed.Y * Engine.DeltaTime, onCollideV);',
             'if (Speed.Y == 0f && Speed.X != 0f)', 'MoveVExact(i * num);','MoveHExact(Math.Sign(Speed.X));',
             'return;', 'if (wallSpeedRetentionTimer <= 0f)', 'wallSpeedRetained = Speed.X;',
             'wallSpeedRetentionTimer = 0.06f;','Speed.X = 0f;','dashAttackTimer = 0f;']),
        'noRefill':order(p,['else if (!Inventory.NoRefills)','!CollideCheck<Spikes>(Position)','RefillDash();']),
        'spring':order(read1('Spring.cs'),['Collider = new Hitbox(16f, 6f, -8f, -6f);',
                    'private void OnCollide(Player player)','if (player.Speed.Y >= 0f)','player.SuperBounce(Top);']),
        'return':order(p,['public void SuperBounce','Collider = normalHitbox;', 'MoveV(fromY - Bottom);',
            'RefillDash();', 'jumpGraceTimer = 0f;', 'dashAttackTimer = 0f;', 'Speed.X = 0f;',
            'varJumpSpeed = (Speed.Y = -185f);']),
        'ground':order(read1('Spikes.cs'),['case Directions.Up:', 'Collider = new Hitbox(size, 3f, 0f, -3f);']),
        'active':order(p,['public bool TimePaused','if (Dead)','state != 10 && (uint)(state - 12) > 3u && state != 25',
            'return false;', 'StateMachine.SetCallbacks(13, null, IntroJumpCoroutine);',
            'private IEnumerator IntroJumpCoroutine()', 'Position = start;', 'StateMachine.State = 0;']),
        'level':order(l,['public void UpdateTime()', 'if (!TimerStarted && !InCutscene)',
            'if (entity != null && !entity.TimePaused)', 'TimerStarted = true;', 'if (!Completed && TimerStarted)',
            'Session.Time += ticks;','public override void Update()', 'if (Overlay != null)',
            'UpdateTime();','else if (!Transitioning)','base.Update();']),
        'single':order(read1('../Monocle/StateMachine.cs'),['public override void Update()', 'State = updates[state]();',
            'currentCoroutine.Update();'])
    }
    files={s:sh(kb/s) for s in ('Spring.cs','Spikes.cs','Player.cs','Level.cs','../Monocle/StateMachine.cs')}
    return dict(rooms={k:rooms[k] for k in ('1','2')},tube=b['geometry'],files=files,lines=clauses,
        clear=spring(F),first=timer())

def spring(F):
    # The body stands at the top of the same platform in every column.
    count=0
    for x in range(349,372):
        need(bool(box(x-4,-40,8,1)&F),'missing floor')
        for y in range(-47,-39):
            need(not box(x-4,y-12,8,12)&F,'ceiling or rebound')
            count+=1
    # Include any possible final lateral correction after the main sweep.
    area=[x for x in range(244,557)if x<344 or x>376]
    need(all(not 349<=x+u<=371 for x in area for u in range(-5,6)),'spring mask')
    return dict(clear=count,columns=[349,371],preserve=[344,376],excluded=len(area))
def timer():
    a=read(f.D/'1.state')
    need(not a['level']['inCutscene'] and not a['level']['skippingCutscene'],'starting event')
    p=next(n for n in a['entities'] if n['type']=='Celeste.Player')
    m,=[n['f']['state'] for n in p['c']if n['type']=='Monocle.StateMachine']
    need(m==0 and p['f']['Position']==[19,144]and p['f']['Speed']==[0,0],'loaded player')
    return dict(allowance=1,state=m,pause=[10,12,13,14,15,25],activation=[0,1,2])
~~~~~~

<a id="src-pulsegrid-py"></a>
## pulsegrid.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default; chronological layer exhaustion and two kinds of checks."""
from valve import *
import argparse
from concurrent.futures import ThreadPoolExecutor
entries={'one':(1,2048,0),'A':(2,2176,0),'W':(2,32768,0),'R':(2,2048,1)}
chron=262144+32
DAYS={'one':65,'A':79,'W':79,'R':78}
jobs={n:(n,FULL,chron) for n in entries}
jobs.update({'delta'+n:(n,FULL,0)for n in entries})
jobs.update(dict(credit=('A',FULL.replace('c',''),0),pooled=('A',FULL.replace('g','').replace('h',''),0),
                 flip=('A',FULL,131072),split1=('one',FULL.replace('g','').replace('h',''),0)))

def source(opts=FULL):
    s=adapt(opts=opts)
    k='            advance();'
    need(s.count(k)==1,'step')
    return s.replace(k, k+'''
            cout<<i<<" "<<start.list.size()<<" "<<rows<<" "<<start.arc<<" "<<prepared.arc<<" "<<swept.arc
                <<" "<<won<<" "<<count(tops.begin(),tops.end(),1)<<'\\n';''')

def build(p,opts=FULL):
    cpp=p/(opts+'.cpp');exe=p/opts;g=p/(opts+'.grid')
    cpp.write_bytes(source(opts).encode())
    g.write_bytes(world()[0].encode('ascii'))
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',exe,capture=False)
    return exe,g,[sh(cpp),sh(g)]

def path(n):return D0/('grid-'+n+'.json')
def audit(n,z,src):
    key,opts,b=jobs[n];rm,v,fresh=entries[key]
    need(z['code']==src[opts] and z['name']==n,'source identity')
    h=z['end'];first=7 if key=='W' else 1
    need(h[:4]==[rm,fresh,b|v,DAYS[key]] and h[5]==1 and h[4]<=h[3],'not accepted')
    need([x[0]for x in z['rows']]==list(range(first,h[4]+1)),'calendar')
    last=[0]*8
    for a in z['rows']:
        need(len(a)==8 and a[1]>0 and all(a[j]>last[j]for j in range(2,6)),'movement')
        need(a[-2]==int(a[0]==h[4])==int(a[-1]>0),'early socket')
        last=a
    need(last[2:6]==h[6:10] and (b!=chron or last[1]==h[10]),'uncleared')
    if n in entries:need(h[4]==DAYS[n],'price')
    if n.startswith('delta'):need(h[4]==DAYS[key],'crosscheck')
    return [h[4],z['X'],last[2]]

def replay(names,threads=2,write=False):
    opt=sorted({jobs[n][1]for n in names})
    with tempfile.TemporaryDirectory(dir=D0)as t:
        p=Path(t);bins={o:build(p,o)for o in opt}
        src={o:u[2]for o,u in bins.items()}
        def work(n):
            key,o,b=jobs[n];rm,v,fresh=entries[key];exe,g,stamp=bins[o]
            print('checking',n,v|b,flush=True);st=time.monotonic()
            r=wsl(exe,g,str(rm),str(DAYS[key]),str(v|b),str(fresh),timeout=480).splitlines()
            last=r.pop().split()
            z=dict(name=n,code=stamp,end=list(map(int,last[:12])),X=last[12:],
                rows=[list(map(int,row.split())) for row in r])
            price=audit(n,z,src);f=path(n)
            d=(json.dumps(z,separators=(',',':'))+'\n').encode('ascii')
            if write:f.write_bytes(d)
            need(f.read_bytes()==d,('changed grid',n))
            print(n,price,round(time.monotonic()-st,2),flush=True)
        with ThreadPoolExecutor(threads)as pool:list(pool.map(work,names))
    return len(names)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('names',nargs='*')
    p.add_argument('--threads',type=int,choices=[1,2,3,4],default=2)
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    print('grids',replay(a.names or list(jobs),a.threads,a.write))
~~~~~~

<a id="src-valve-py"></a>
## valve.py

[回到本节](README.md)

~~~~~~python
from boot import *
FULL='gswfhdcbur'
def adapt(s=None,opts=FULL):
    if not s:s=early()
    def sub(a,b):
        nonlocal s
        need(s.count(a)==1,('match',a))
        s=s.replace(a,b)
    if 's' in opts:
        sub('a.charge=a.ground;','a.charge=a.ground&&!m.spike(x,y);')
        sub('if(a.spring){','if(a.spring&&(!locked(q)&&!up(q)&&!diag(q))){')
        sub('for(int y=m.springs[0].y-1;y<=f;y++)','for(int y=m.springs[0].y-1;y<=m.springs[0].y+1;y++)')
        sub('b.r=b.l=0;b.hot=22;', 'b.r=b.l=0;b.late=b.lease=0;b.hot=22;')
    if 'w' in opts:
        sub('bool edge=false,','bool threeR=false,threeL=false,edge=false,')
        sub('a.wall=a.left||a.right;\n            for(int h', '''a.wall=a.left||a.right;
            a.threeR=m.rock(x+3,y,a.stand?6:11);
            a.threeL=m.rock(x-3,y,a.stand?6:11);
            for(int h''')
        sub('if(a.wall||grace||(active&&a.bar)){', '''bool canR=a.threeR||(p.attack&&a.right);
        bool canL=a.threeL||(p.attack&&a.left);
        bool launch=grace&&(!active||source==2||flat(source));
        if(canL||canR||launch||(active&&a.bar)){''')
        sub('int fixed=(active&&grace?260:205);','int fixed=(active&&launch?260:205);')
        sub('if(active&&grace){','if(active&&launch){')
        for d in ('right','left'):
            sub('grace||a.'+d+'||a.bar','(!active&&grace)||can'+d[0].upper()+'||a.bar')
    if 'f' in opts:
        sub('if(flat(q)||stuck(q)||(diag(q)&&!a.blockedR))v.r=p.r;', 'if((flat(q)||stuck(q)||diag(q))&&!a.blockedR)v.r=p.r;')
        sub('if(flat(q)||stuck(q)||(diag(q)&&!a.blockedL))v.l=p.l;', 'if((flat(q)||stuck(q)||diag(q))&&!a.blockedL)v.l=p.l;')
        sub('corrected.rx=corrected.lx=1000;', '''corrected.rx=corrected.lx=1000;
            if(b.mayR)corrected.r=max(p.r,p.sr);
            if(b.mayL)corrected.l=max(p.l,p.sl);''')
    if 'g' in opts:
        # Lifted normal lanes: 0,1 + 23,24 + 35..52
        cond='(p.grace>0)' if 'h' not in opts else '(p.grace>0)+2*int(p.hot>0||p.late>0)'
        sub('Q=79','Q='+str(79+22*(3 if 'h'in opts else 1)))
        sub('struct Table{', '''int lane(int q){return q<2?q:q<25?q-21:q-31;}
int unpack(int j){if(j<79)return j;int k=(j-79)%22;return k<2?k:k<4?k+21:k+31;}
struct Table{''')
        sub('arc++;\n        auto &u=', '''arc++;
        int k=key/N;
        if(!testing&&normal(k)){
            int z='''+cond+''';
            if(z)key=key%N+N*(79+22*(z-1)+lane(k));
        }
        auto &u=''')
        sub('q=i/N;\n            op','q=unpack(i/N);\n            op')
    if 'd' in opts:
        sub('if(diag(source))plan(x,f,source+1+12,b);','')
    if 'c' in opts:
        sub('rise(z,k,q,corrected);','A t=corrected;t.clearWall();rise(z,k,q,t);')
    if 'b' in opts:
        sub('A z=v;z.r=z.l=205;z.rx=z.lx=1000;\n', 'A z=v;z.r=z.l=0;z.clearWall();z.rx=z.lx=1000;\n')
    if 'u' in opts:
        # Spring uses the second strong class. No need to assume
        # that its old retained speed has expired.
        sub('b.late=b.lease=0;b.hot=22;', 'b.late=22;b.lease=b.hot=0;')
        sub('m.springs[0].y+1;y++)submit(x,y,24,b);','m.springs[0].y+1;y++)submit(x,y,52,b);')
        sub('m.room==2?3084:2667','m.room==2&&q>=51?3084:2667')
        sub('if(m.room==2)v=INF;', 'if(m.room==2&&v>170)v=INF;')
    if 'r' in opts:
        sub('if(tick>4&&!(mode&131072)){','if(tick>4&&!(mode&131072)&&(m.room!=2||i<104||i>136)){')
    if 'g' in opts:
        sub('if(!testing&&normal(k)){','if(normal(k)){')
        sub('auto v=start.m[k];','''auto v=start.m[k];
                if(normal(q)&&y>5&&!a.le(v)){
                    for(int ix:start.touched)if(ix%N==k%N&&unpack(ix/N)==q&&a.le(start.m[ix])){
                        v=start.m[ix];break;
                    }
                }''')
    return s
~~~~~~

<a id="src-verify-piston-py"></a>
## verify_piston.py

[回到本节](README.md)

~~~~~~python
"""Run pulsegrid.py as well for a fresh exhaustion of every movement table."""
from fare import *
import couple,boot,valve,pulsegrid,pistonlaw,fare
THEOREMS='frontier reject address merge blocked sign reserve pre reenter start next six composition west times'.split()
def lean():
    p=D0/'Piston.lean'
    a=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe',
        '-DwarningAsError=true',p],text=True,encoding='utf8',capture_output=True,timeout=40)
    if a.returncode or a.stderr:print(a.stdout[:550],a.stderr[:160])
    rows=a.stdout.splitlines()
    need(not a.returncode and not a.stderr and len(rows)==len(THEOREMS)
         and all(x.startswith("'Piston."+n+"'")for x,n in zip(rows,THEOREMS,strict=True))
         and not any(w in a.stdout for w in ('sorryAx','ofReduceBool')),'logic')
    return rows

def mutants(rows,c,facts,d,x,parent0):
    bad={}
    def miss(name,why,act):
        try:act()
        except ValueError as e:
            need(why in str(e),('not the expected error',str(e)));bad[name]=str(e)[:90];return
        raise ValueError('false accept '+name)
    r=copy.deepcopy(rows)
    r['one']['code'][0]='x';miss('hash','identity',lambda:summaries(r))
    r=copy.deepcopy(rows)
    r['A']['rows'][-2][-2:]=[1,1];miss('early','early socket',lambda:summaries(r))
    r=copy.deepcopy(rows)
    r['R']['rows'].pop(6);miss('hole','calendar',lambda:summaries(r))
    r=copy.deepcopy(rows)
    r['W']['end'][10]+=1;miss('alias','uncleared',lambda:summaries(r))
    b=copy.deepcopy(c);b['W'][0]=78
    miss('tube','day',lambda:spans(b,facts))
    b=copy.deepcopy(facts);b['first']['allowance']=0
    miss('free read','charged start',lambda:spans(c,b))
    F=atlas()[-1]
    miss('lower ceiling','ceiling or rebound',lambda:spring(F|box(352,-56,8,8)))
    miss('lost support','missing floor',lambda:spring(F-box(352,-40,16,8)))
    miss('date','ordinary',lambda:safety(dict(x,west=2193)))
    miss('toll','fork',lambda:bill(d,dict(parent0,segment=[158,159])))
    miss('opening','totals',lambda:bill(dict(d,first6=641),parent0))
    return bad

def verify(write=False):
    for u in boot,valve,pulsegrid,pistonlaw,fare,couple:
        need(Path(u.__file__).resolve().parent==D0,'local source')
    ancestry=parent();facts=primary()
    rows={k:read(path(k))for k in jobs}
    c=summaries(rows);d=spans(c,facts)
    prev=cert('lock12')['bill'];x=bill(d,prev);s=safety(x)
    print('bound',x['lower'],x['west'],x['gap'],flush=True)
    tests=mutants(rows,c,facts,d,x,prev);logic=lean()
    print('mutations',len(tests),'Lean',len(logic),flush=True)
    with tempfile.TemporaryDirectory(dir=D0)as tmp:trials=couple.drive(Path(tmp),True)
    sizes={k:v[0]for k,v in trials['cases'].items()}
    need(sizes=={'1.rows':1416,'2.rows':1929,'1.use':1344,'2.use':1859,'old':26,'rebound':10}
         and len(trials['negative'])==4,'contact counts')
    print('moves',sizes,'old records',len(trials['cancelled']),flush=True)
    for name,data in [('body.cpp',source().encode()),('world.grid',world()[0].encode('ascii'))]:
        p=D0/name
        if write:p.write_bytes(data)
        need(p.read_bytes()==data,'compiled source or terrain')
    items=['body.cpp','world.grid','Piston.lean','boot.py','valve.py','pulsegrid.py',
        'couple.py','pistonlaw.py','fare.py','verify_piston.py']+[path(k).name for k in jobs]
    return dict(parents=ancestry,files={n:sh(D0/n)for n in items},primary=facts,
        scans=c,early=d,bill=x,safety=s,negative=tests,logic=logic,replay=trials,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    x=verify(a.write)
    dst=D0/'certificate.json';z=(json.dumps(x,ensure_ascii=False,indent=1)+'\n').encode()
    if a.write:dst.write_bytes(z)
    need(dst.read_bytes()==z,'changed certificate')
    print('verified',x['bill']['ms'],x['bill']['westMs'],len(x['logic']),
        len(x['negative'])+len(x['replay']['negative']))
~~~~~~
