#include <omp.h>
#ifndef LANES
#define LANES 9
#endif
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=244, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    // m[k-1] >= k*max(6*Speed.X,0) + 360*(.5-remX)
    // 65535 is unbounded, not an endpoint. F uses BeforeDashSpeed.X.
    static constexpr int I=65535;
    uint16_t m[8];
    static int sat(int x){return x>=I?I:x;}
    int credit()const{return (int(bx)+9)/10;}
    void resetX(){for(auto &v:m)v=I;}
    void unitX(int v){
        int t=credit();
        for(int i=1;i<=8;i++)m[i-1]=v>=HI?I:sat(max(0,v)*i+t);
    }
    void optionX(int v){
        int t=credit();
        for(int i=1;i<=8;i++)m[i-1]=v>=HI?I:sat(max(int(m[i-1]),max(0,v)*i+t));
    }
    void boundX(){
        if(r<=0){unitX(0);return;}
        int t=credit(),v=r;
        for(int i=1;i<=8;i++){
            int z=m[i-1];
            if(z<I)v=min(v,(z+i-1)/i);
        }
        // Don't alter the opposite endpoint on an inconsistent shadow.
        r=max(v,-int(l));
        if(r<HI)for(int i=1;i<=8;i++)m[i-1]=min(int(m[i-1]),i*r+t);
    }
    void shiftX(int v){
        for(int i=1;i<=8;i++)m[i-1]=sat(int(m[i-1])+i*v);
    }
    void amplifyX(){
        for(int i=1;i<=8;i++)m[i-1]=sat((1201*int(m[i-1])+999)/1000+i);
    }
    void brakeX(){
        int t=credit();
        for(int i=1;i<=8;i++)if(m[i-1]<I)
            m[i-1]=max(int(m[i-1])-25*i,91*XS*i+t);
    }
    void advanceX(const Sky &a,int d){
        if(d<0){unitX(0);return;}
        for(int i=1;i<=8;i++){
            int z=i==1?a.credit():a.m[i-2];
            m[i-1]=sat(max(360,z+360*d+1));
        }
        boundX();
    }
    void vx(int n){r=n;l=-n;unitX(n);}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;unitX(n);}
    void reverse(int n){optionX(n);r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;resetX();}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;resetX();}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        using I16=array<int16_t,32>;using U8=array<uint8_t,64>;
        auto a=bit_cast<I16>(*this),b=bit_cast<I16>(p);
        for(unsigned j=0;j!=16;++j)a[j]=max(a[j],b[j]);
        auto x=bit_cast<U8>(a),y=bit_cast<U8>(p);
        for(unsigned j=32;j!=48;++j)x[j]=max(x[j],y[j]);
        *this=bit_cast<Sky>(x);
        for(int j=0;j<8;j++)m[j]=max(m[j],p.m[j]);
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,8>>(v)==bit_cast<array<uint64_t,8>>(*this);
    }
};
static_assert(sizeof(Sky)==64&&offsetof(Sky,m)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
struct alignas(64) Subtotals{
    uint64_t cleared=0,red=0,inf=0,terminalCount=0;
    int g[10]={};long long moves[5]={};
};
Subtotals laneStat[LANES];
thread_local Subtotals *mine=laneStat;
#define probed mine->cleared
#define trans mine->moves
#define redEdges mine->red
#define infected mine->inf
#define exits mine->terminalCount
#define gauge mine->g
int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
thread_local int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    int flags=mode;int channel=max(int(a.r),int(a.wr[0]));

    if(day<=16){
        flags|=1+2+8+128+256+16+1024+4;
        if(channel>=730)flags|=32;
        if(day<=9)flags|=2048;
    }else if(x<180){
        if(channel>1350)flags|=32;
        flags|=1+2+128;
    }else{
        flags|=1+2+8+128;
        if(channel>1230)flags|=32;
    }

    if((flags&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(flags&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(flags&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(flags&8)key|=K(bool(a.jump||a.half))<<37;
    if(flags&16)key|=K(min(11,int(a.clk)))<<38;
    if(flags&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(flags&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(flags&256)key|=K(bool(a.attack))<<48;
    if(flags&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(flags&1024)key|=K(bool(a.refund))<<52;
    if(flags&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(flags&4096)key|=K(a.i1+2*a.leg)<<55;
    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;
    if(q==C)key|=K(a.kick&7)<<53;
    if(x>=210&&x<=323&&y<=116){
        const int flight=max(int(a.u),-int(a.d));
        int a3=int(a.u)*3-1720;
        if(a.jump)a3=max(a3,6300*min(3,int(a.jump)));
        if(a.high)a3=max(a3,9600*min(3,int(a.high)));
        if(a.half)a3=max(a3,3150*min(3,int(a.half)));
        int f=max(0,(a.ay+a3)/3600);
        int b7=max(f,(int(a.ay)+flight*4-3700)/3600);
        K sig=K((f*19+b7)*4+(a.d>0)+2*(a.u<=0));
        sig=139*sig+int(a.jump)+13*int(a.high)+61*int(a.half);
        sig=82*sig+clamp(channel/100,0,80);
        sig=23*sig+int(a.clk);
        sig=7*sig+int(a.leg)+2*a.i1;
        sig=13*sig+!!a.wr[0]+2*!!a.hop+4*!!a.refund;
        if(true){
            sig=29*sig+clamp(int(a.r)/60,0,28);
            sig=11*sig+a.ay/481;
        }
        sig^=sig>>21;sig*=0xa0761d6478bd642fULL;sig^=sig>>26;
        key=(key&(((K(1)<<30)-1)|(K(7)<<61)))|(((sig>>33)&((K(1)<<16)-1))<<30);
    }
    key&=~(K(15)<<57);
    key|=K(a.grace)<<57;
    key|=K(a.refund==12)<<60;
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=340&&y>=6&&y<=239,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
vector<unsigned> liveMask;
bool permitted(int x,int y,int q,Sky a){
    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
ifstream net;
vector<uint8_t> support;
uint64_t claimed=0;
void masks(){
    selectDay();
    if(support.empty()||day<=1)return;
    uint32_t n=0;
    net.read((char*)&n,4);
    req(n<8000000&&net.good(),"missing table");
    vector<uint32_t> v(n);net.read((char*)v.data(),4*n);req(net.good(),"truncated cut");
    for(auto j:v){
        req(j<support.size()&&support[j]!=day,"stamp repeated");
        support[j]=day;
    }
    claimed+=n;
}
void tally(unsigned red){
    req(red<=1,"indicator");
    probed++;
    redEdges+=red;
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==80);
struct Strip{
    vector<Spot> z;

    vector<uint32_t> head;
    int mask=0;
    Strip(){init(128);}
    static uint64_t mix(K x){
        x^=x>>33;x*=0xff51afd7ed558ccdULL;
        x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;
        }
    }
    void wipe(){fill(head.begin(),head.end(),0);z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                b.prev|=prev;b.a.join(a);tally(prev);return;
            }
        }
        tally(prev);
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();
    }
};

// Per macro-cell inboxes. A scatter phase processes each source cell
// exactly once. Local writes stay with their unique owner. All other
// writes go to the sender's box; barrier before the separate gather.
constexpr int TW=16,TH=16,BX=32,BY=16,BN=BX*BY;
int tileOf(K id){return X(id)/TW+BX*(Y(id)/TH);}
thread_local int sending=-1,who=0;
struct alignas(64) Box{vector<Spot> mail;};
struct alignas(64) Segment{
    Strip strip;
    array<Box,LANES> box;
    omp_lock_t commit;
    Segment(){omp_init_lock(&commit);}
    ~Segment(){omp_destroy_lock(&commit);}
    Segment(const Segment&)=delete;
    Segment& operator=(const Segment&)=delete;
    void flush(int w){
        auto &v=box[w].mail;
        for(auto &p:v){strip.put(p.id,p.a,p.prev);}
        v.clear();
    }
    void fold(){
        for(int w=0;w<LANES;w++)flush(w);
    }
    void batch(Spot p){
        auto &v=box[who].mail;
        v.push_back(p);
        if(v.size()==128){
            omp_set_lock(&commit);
            flush(who);
            omp_unset_lock(&commit);
        }
    }
};
struct Tank{
    vector<Segment> g;
    Tank():g(BN){}
    long long retired=-1;
    void drain(){
        retired=size();
        for(auto &s:g)if(s.strip.z.capacity()>1024) s.strip=Strip();
        else s.strip.wipe();
    }
    void wipe(){retired=-1;for(auto &s:g)s.strip.wipe();}
    void put(K key,const Sky &a,unsigned prev){
        int i=tileOf(key);
        auto &to=g[i];
        if(sending<0)to.strip.put(key,a,prev);
        else to.batch({key,prev,0,a});
    }
    size_t size(){if(retired>=0)return retired;size_t u=0;for(auto &p:g)u+=p.strip.z.size();return u;}
    template<class F>void each(F call){
        for(auto &s:g)for(auto &v:s.strip.z)call(v);
    }
};
template<class F>void act(Tank &from,Tank &to,F call){
    req(&from!=&to,"buffer alias");
    #pragma omp parallel num_threads(LANES)
    {
        who=omp_get_thread_num();mine=laneStat+who;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<BN;i++){
            sending=i;
            auto &v=from.g[i].strip.z;
            for(size_t k=v.size();k-->0;)call(v[k]);
        }
        sending=-1;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<BN;i++)to.g[i].fold();
    }
    from.drain();
}
void daystart(){
    for(auto &r:laneStat)fill(begin(r.g),end(r.g),0);
}
void report(Tank&src,Tank&first,Tank&last,Tank&dst){
    cout<<day<<' '<<src.size()<<' '<<first.size()<<' '<<last.size()<<' '<<dst.size()<<' ';
    for(int i=0;i<10;i++){int x=0;for(auto &r:laneStat)x=max(x,r.g[i]);cout<<x<<' ';}
    for(int i=0;i<5;i++){long long x=0;for(auto &r:laneStat)x+=r.moves[i];cout<<x<<' ';}
    cout<<endl;
}
void closeBooks(){
    for(int i=1;i<LANES;i++){
        auto &r=laneStat[i];
        probed+=r.cleared;redEdges+=r.red;infected+=r.inf;exits+=r.terminalCount;
    }
}

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int y){
    if(x>=37&&x<=67)return 184;
    if(x>=229&&x<=243&&y<=140)return 96;
    if(x>=221&&x<=251)return 184;
    if(x>=261&&x<=291&&y<=186)return 168;
    if(x>=277&&x<=299)return 208;
    return 310;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int edge[2][2]; int8_t snap,side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
constexpr int westEnd=69;
constexpr int fallen[70]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,3,4,5,6,8,9,11,13,15,17,19,21,24,26,29,32,35,38,42,45,49};
thread_local int zrock=0;
inline int span8(){return day<=westEnd?fallen[day]:0;}
Meta rooms[100][H+4][W];
thread_local bool blank;
inline void use(Sky){ }
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[2*zrock+int(blank)][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;
    if(x>=133&&x<=155&&y>88+zrock&&y<144+zrock+h0)return true;
    // 2712, -1768 and 2904, -1736. Independent local choices.
    if(!blank&&((x>=37&&x<=51&&y>120&&y<128+h0)
             ||(x>=229&&x<=259&&y>152&&y<160+h0)))return true;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(zrock=0;zrock<=49;zrock++)for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1))a.drop[k]=i;
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
thread_local unsigned parent;thread_local int victory=-1;thread_local K finalKey;thread_local Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;

void terminal(){
    tally(parent);exits++;
    if(support.empty()||parent){
        cerr<<"failed clearance "<<day<<' '<<parent<<' '<<exits<<'\n';
        exit(5);
    }
}
struct Ticket{int32_t t,x,y,q; int16_t a[16]; uint8_t b[16];};
static_assert(sizeof(Ticket)==64);
vector<Ticket> depot[LANES];ofstream wb;
void early(int x,int y,int q,Sky a){
    req(x<=363&&y>=54&&y<=80,"portal");
    auto &ticket=depot[mine-laneStat].emplace_back();
    ticket.t=day;ticket.x=x;ticket.y=y;ticket.q=q;
    static_assert(offsetof(Sky,m)==48);
    __builtin_memcpy(reinterpret_cast<char*>(&ticket)+16,&a,48);

    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=341){early(x,y,q,a);return;}
    if(y>227||x<28)return;
    if(day>=westEnd&&x<220)return;
    req(y>=6,"vertical margin");
    if(y<19){
        auto stopped=[&](int f,int h){
            Sky w=a;w.choose(h);w.vy(0);
            settle(x,f,q==U?T:q==B?L:q,w);
        };
        if(a.leg)stopped(19,1);
        if(!a.i1)return;
        a.shortOnly();
        if(y<14){stopped(14,0);return;}
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    int h=1888-y;
    {
        int n=stopAt-day;
        static constexpr int threshold[]={1807,1803,1799,1795,1785,1780,1775,1771,1767,1763,1759,1755,1751,1747,1743,1739,1735,1731,1727,1723,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661,1661};
        if(!n||h<threshold[n-1])return;
        if(n<=18){
            int w=max(325*XS,int(a.r));
            for(auto z:a.wr)w=max(w,int(z));
            int k=n<=12?148:179;
            if(w<HI&&(341-x-6*n)*72000LL>1LL*k*n*(2*w+246*(n+1)))return;
        }
    }
    if(!permitted(x,y,q,a))return;
    const int g=1888-y;
    census(0,g);census(1,x);
    if(x>=132&&x<=156){
        census(2,g);
        if(g>=1734&&(q==C||a.kick>=128||g>=1800))census(3,g);
        if(g>=1734&&q==C)census(4,g);
        if(g>=1734&&q==C&&g>=1794)census(5,g);
    }
    if(x>=220)census(6,g);
    if(x>=261&&x<=283&&g>=1670&&g<=1683)census(7,g);
    if(x>=220&&g>=1808)census(8,x);
    if(x>=215)census(9,a.r);
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
void emit(int x,int y,int q,Sky a){
    if(bouncing(x,y)&&a.d>=0){
        // Optional when testing by the larger collision body.  On a real
        // spring, Speed.X is 0, but unspent dash markers and retention
        // can survive.  Do not propagate a dash label after SuperBounce.
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.kick=11;
        b.grace=b.attack=b.extra=b.i2=b.refund=0;b.charged=1;b.freeY();b.either();
        for(int t=137;t<=139;t++)settle(x,t,N,b);
    }
    settle(x,y,q,a);
}

int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){

            if(s.u<=0|| (abs(d)==5&&(s.r<-1||s.l<-1)))continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.amplifyX();s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void fromVertical(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        w.u=cl(w.u,Q*n+a.by+1);w.d=cl(w.d,-Q*n+a.ay+1);
        if(n<0)w.u=cl(w.u,0);
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    req(x<365,"pre-sweep");
    if(x<22)return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=0;
    swept(x,y,q,a);
}
void fromHorizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;

    for(int j=max(x+lo,p.edge[h0][0]);j<=min({364,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&day>4&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        b.advanceX(a,d);swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<21)continue;
            req(b<365,"guard");
            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
thread_local bool graceNow;
void pose(int x,int f,int q,Sky a){
    a.boundX();
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground){
        a.leg=1;
        if(a.u<0&&!graceNow)a.tall();
    }
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    req(x<341,"pre-bank");
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

void prepare(int x,int f,int q,Sky a){
    if(a.ground||a.u<0||!overlay(x,f,1)){
        settleSnap(x,f,q,a);return;
    }
    // If climbing up is not certain, explicitly allow a frame without drift.
    if(q==C)settleSnap(x,f,q,a);
    for(int h=0;h<=1;h++)if(a.allows(h)){
        Sky m=a;m.choose(h);
        if(x>=221&&f>=168&&f<=200&&overlay(x,f,h))settleSnap(x,f,q,m);
        if(!overlay(x,f,h)){
            settleSnap(x,f,q,m);continue;
        }
        if(a.d>0){
            Sky r=m;r.u=min(int(a.u),0);settleSnap(x,f,q,r);
        }
        m.d=min(0,int(a.d));
        for(int rise:{0,1}){
            int up=m.ay+2401-Q*rise,dn=m.by-2399+Q*rise;
            if(up<0||dn<0)continue;
            Sky s=m;s.ay=cl(up,Q);s.by=cl(dn,Q);
            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);
        }
    }
}

// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.grace=0;p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        auto &t=at(x,y);
        const int drift=(t.can1[0]||t.can1[1])?20:160;
        b.u=max(min(-drift*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min({240*YS,int(p.d)+901,
            max((160+5*int(p.i2))*YS+1,int(p.d)-899)});
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,120*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.kick=v.kick;
    s.u=v.kick<6?0:45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    if(v.kick<6)return;
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=2;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
        return;
    }
    a.i2=(a.d>=160*YS)?min(16,int(a.i2)+1):max(0,int(a.i2)-1);
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);b.brakeX();
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);z.shiftX(241);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!grace)for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.hop=max<int>(z.hop,1-k);z.grace=z.attack=z.extra=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.shiftX(241);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            if(grace&&(q==F||q==R))break;
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.hop=max<int>(z.hop,1-k);z.grace=z.attack=z.extra=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.shiftX(241);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            int lowSK=max(0,-int(sign>0?a.l:a.r));
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){
                    if(lower==1221){h.optionX(1019);h.amplifyX();}
                    else h.optionX(lower==1440?1440:1019);
                    h.r=upper;h.l=-max(lower,lower==1221?-mul(-lowSK):lowSK);}
                else {h.l=upper;h.r=-max(lower,lower==1221?-mul(-lowSK):lowSK);}
            };
            Sky v=a;v.extra=v.attack=0;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.unitX(679);a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void fromBank(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    if(b.refund&&(day==1||b.refund!=12)){
        if(day<=18){
            Sky z=b;z.refund=0;if(b.hop)z.fresh(130*XS);else z.vx(-130*XS);
            fromBank(x,y,q,z);
        }else {
            if(b.hop){b.optionX(130*XS);}b.r=max<int>(b.r,b.hop?130*XS:-130*XS);
            b.l=max<int>(b.l,130*XS);
        }
    }
    b.refund=dec(b.refund);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            if(s==1){b.optionX(w[0]);}val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop==2){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(!t.poison&&b.clk>=7)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;graceNow=grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6){
                if(x>=221&&py>=168)inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

// Equivalent terrain masks: if the chosen phase cannot change any
// solid queried in this stage, the zero-phase call covers the result.
// The block is present at oversteps 89..149 (short) and 89..154 (stand).
// When zrock advances by one, only rows at 88,149 or 154 can change.
inline bool distinct8(int y,int pad){
    int f=y-zrock;
    return !zrock||abs(f-88)<=pad||abs(f-149)<=pad||abs(f-154)<=pad;
}
void bank(int x,int y,int q,Sky b){
    b.kick=q==C?min(6,int(b.kick)+1):0;
    const int last=(x>=120&&x<=168)?span8():0;
    const int motion=(132<=x&&x<=156)?min(3,last):0;
    if(motion&&y>160)b.freeY();
    if(x>132&&x<156&&last>=30){
        int foot=x<140||x>148?184:208;
        if(y<=foot&&y>=foot-2){
            blank=false;
            for(int h:{6,11}){
                if((h==6&&!b.i1)||(h==11&&!b.leg))continue;
                for(zrock=foot+1-144-h;zrock<=last&&zrock<=y+3-144-h;zrock++){
                    auto tryAt=[&](int k,int f){
                        if(rock(k,f))return;
                        Sky c=b;c.either();c.zeroY();
                        fromBank(k,f,q,c);
                    };
                    tryAt(x,foot);
                    if(foot==184){
                        if(x<=135)tryAt(132,foot);
                        if(x>=153)tryAt(156,foot);
                        if(x>=137&&x<=139)for(int y=185;y<=187;y++)tryAt(140,y);
                        if(x>=149&&x<=151)for(int y=185;y<=187;y++)tryAt(148,y);
                    }
                }
            }
        }
    }
    for(int f=y;f<=y+motion;++f){
        for(zrock=0;zrock<=last;zrock++){
            if(!distinct8(f,5))continue;
            blank=false;if(!rock(x,f))fromBank(x,f,q,b);
            if((x>=22&&x<=66&&f>=98&&f<=162)||(x>=214&&x<=274&&f>=130&&f<=194)){
                blank=true;fromBank(x,f,q,b);
            }
        }
    }
}
void horizontal(int x,int y,int q,Sky b){
    int last=span8();
    const bool vertex=dash(q)&&q!=F&&b.u>=0&&b.d>=0;
    const int pad=vertex?4:0;
    int left=x-down(b.bx+delta(b.l))-2,right=x+down(b.ax+delta(b.r))+2;
    // Containment probes may fire also at the source itself.
    left=min(left,x-2);right=max(right,x+2);
    bool crumble=(y+pad>120&&y-pad<139&&left<=51&&right>=37)||
                 (y+pad>152&&y-pad<171&&left<=259&&right>=229);
    if(right<133||left>155)last=0;
    if(last&&((x<120&&x+down(b.ax+delta(b.r))<126)||
              (x>168&&x-down(b.bx+delta(b.l))>162)))last=0;
    for(zrock=0;zrock<=last;zrock++){
        if(!distinct8(y,pad))continue;
        blank=false;if(!rock(x,y))fromHorizontal(x,y,q,b);
        if(crumble){
            blank=true;if(!rock(x,y))fromHorizontal(x,y,q,b);
        }
    }
}
void vertical(int x,int y,int q,Sky b){
    const int last=x>=120&&x<=168?span8():0;
    for(zrock=0;zrock<=last;zrock++){
        if(!distinct8(y,6))continue;
        blank=false;if(!rock(x,y))fromVertical(x,y,q,b);
        if((x>=22&&x<=66&&y>=98&&y<=162)||(x>=214&&x<=274&&y>=130&&y<=194)){
            blank=true;fromVertical(x,y,q,b);
        }
    }
}
void drive(){
    daystart();
    firstTab.wipe();lastTab.wipe();dst->wipe();
    masks();
    act(*src,firstTab,[](Spot&z){
        K k=z.id;
        parent=z.prev;
        if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;
        infected+=parent;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    });
    act(firstTab,lastTab,[](Spot&z){
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    });
    act(lastTab,*dst,[](Spot&z){
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    });

}
constexpr char entryType='K';

void launch(){
    zrock=0;blank=false;
    for(int x=44;x<=60;x++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        a.vx(0);a.vy(105*YS);a.jump=12;

        a.extra=18;a.i2=16;a.hop=2;a.refund=12;
        req(!rock(x,207),"start");
        for(int t:{0,1}){
            a.mark=t;
            for(inlet=0;inlet<=1;inlet++){
                for(int i=0;i<4;i++){
                    a.wr[i]=inlet?HI:0;a.wl[i]=inlet?0:HI;
                }
                src->put(address(x,207,N,a,0),a,0);
            }
        }
    }
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        net.open(argv[5],ios::binary);req(net.good(),"support file");support.resize(floorSize);
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    wb.open(argv[7],ios::binary);req(wb.good(),"paper");
    for(day=1;day<=stopAt;day++){
        req(!history,"no history");
        drive();
        report(*src,firstTab,lastTab,*dst);
        {
           uint64_t events=0;for(auto&r:laneStat)events+=r.terminalCount;
           cout<<"All "<<day<<" "<<events<<endl;
        }
        for(auto &a:depot){
            if(!a.empty())wb.write((char*)a.data(),sizeof(Ticket)*a.size());
            req(wb.good(),"depot");a.clear();
        }
        swap(src,dst);
    }
    if(!support.empty()){
        uint32_t tail=0;net.read((char*)&tail,4);req(net.good()&&tail==0&&net.peek()==EOF,"support end");
    }
    closeBooks();
    cout<<"Cleared "<<probed<<" red "<<redEdges<<" tainted "<<infected<<" support "<<claimed<<" terminal "<<exits<<endl;
}
#endif
