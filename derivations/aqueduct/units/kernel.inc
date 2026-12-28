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
constexpr int W=320, Y=216, LO=4, HI=317, N=Y*W, Q=79, INF=32767;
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
static bool hit(int,int,A);
struct Table{
    int stage=0;
    vector<A> m;vector<int> list;vector<char> queued;
    bool exact=false;bool testing=false;vector<int> touched;
    uint64_t arc=0,revised=0;
    Table():m(N*Q),queued(N*Q){}
    void add(int key,A p){
        arc++;if(hit(stage,key,p))return;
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
    bool edge=false,inside=false,stand=false,ground=false,charge=false,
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
        if(f>195||(m.room>2&&x+m.bx<(m.room==2?320:m.room==3?560:1056)&&f>180))return;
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
        if(a.spring&&m.room==3){
            A b=p;
            b.r=b.l=0;b.hot=22;b.attack=0;b.cred=1000;b.clk=12;b.grace=0;
            for(int y=m.springs[0].y-1;y<=f;y++)submit(x,y,24,b);
        }
    }
    void vertical(int x,int f,int q,A p){
        rows++;
        int gain=(q==2||flat(q)||stuck(q)?0:up(q)?4001:diag(q)?2830:
            hot(q)?(m.room==3?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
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
                        rise(z,k,q,corrected);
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
                if(flat(q)||stuck(q)||(diag(q)&&!a.blockedR))v.r=p.r;
            }
            if(e<=0&&a.mayL){
                v.saveL(p.l);
                v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if(flat(q)||stuck(q)||(diag(q)&&!a.blockedL))v.l=p.l;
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
            if(diag(source))plan(x,f,source+1+12,b);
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
        if(a.wall||grace||(active&&a.bar)){
            int fixed=(active&&grace?260:205);
            A z=c;z.hot=z.grace=z.attack=z.late=0;z.lease=12;
            z.r=cap(max(fixed,int(v.r)-base+((grace||a.right||a.bar)?49:0)));
            z.l=cap(max(fixed,int(v.l)-base+((grace||a.left||a.bar)?49:0)));
            plan(x,f,35+charge,z,active);
            if(active&&grace){
                z.r=z.l=325;
                plan(x,f,tier(4,charge),z,true);
            }
        }
        // Climb begins at nonnegative speed. An unduck nudge before
        // the main sweep also requires zero incoming horizontal speed.
        if(!active&&!locked(source)&&(a.wall||at(x,f-1).wall||at(x,f-2).wall)){
            A z=v;z.r=z.l=205;z.rx=z.lx=1000;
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
