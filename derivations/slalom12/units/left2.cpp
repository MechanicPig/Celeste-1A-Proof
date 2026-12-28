#include <omp.h>
#ifndef LANES
#define LANES 9
#endif
#include <unordered_map>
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
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=256, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;}
    void reverse(int n){r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        using I=array<int16_t,48/2>;using U=array<uint8_t,48>;
        auto a=bit_cast<I>(*this),b=bit_cast<I>(p);
        for(unsigned j=0;j!=16;++j)a[j]=max(a[j],b[j]);
        auto x=bit_cast<U>(a),y=bit_cast<U>(p);
        for(unsigned j=32;j!=x.size();++j)x[j]=max(x[j],y[j]);
        *this=bit_cast<Sky>(x);
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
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
    if(ph==1&&x>=139&&x<=241&&y>=132&&y<=210)key|=K(a.i1)<<54;
    if((mode&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(mode&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(mode&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(mode&8)key|=K(bool(a.jump||a.half))<<37;
    if(mode&16)key|=K(min(11,int(a.clk)))<<38;
    if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(mode&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(mode&256)key|=K(bool(a.attack))<<48;
    if(mode&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(mode&1024)key|=K(bool(a.refund))<<52;
    if(mode&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(mode&4096)key|=K(a.i1+2*a.leg)<<55;
    if(day<=6)key|=K(inlet)<<63;
    key|=K(bool(a.kick))<<62;
    if(y<=169){
        if(day<=25 && x>=90 && y>=91 && !dash(q)){
            key|=K(a.d>=0)<<60;
            if(a.d>=0&&a.d<8100)key|=K(1)<<47;
        }
        key&=~((K(1)<<21)|(K(1)<<62));
        if(q<=C)key&=~(K(63)<<22);
    }
    if(day<=25 && y<=169 && y>=82){
        key|=K(bool(a.kick))<<62;
    }
    if(day<=23 && y<=169) key|=K(a.charged)<<21;
    if(y>=152&&x>=135){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1140)/292,0,11))<<56;
        key|=K(a.d>=0)<<60;
        if(x<231)key|=K(a.wr[0]>0)<<61;
    }
    if(day<=23 && x>=90 && y>95 && (x<135||y<152)){
        key|=K(clamp((int(max(a.r,a.wr[0]))-1150)/350,0,6))<<56;
        key|=K(a.wr[0]>0)<<61;
    }
    if(x>=134&&x<=241&&y>=98&&y<=169){
        key|=K(a.charged)<<21;
        int v=max(a.r,a.wr[0]);
        if(v>960){
            key|=K(clamp((v-960)/259,1,12))<<56;
            key|=K(a.wr[0]>0)<<61;
        }
    }
    if(day<=30&&y>=88&&x>=112&&x<=240){
        key|=K(a.d>=0)<<45;
        key|=K(a.charged)<<21;
        key|=K(bool(a.kick))<<62;
        if(a.r>860||a.wr[0]){
            key|=K(clamp((int(max(a.r,a.wr[0]))-720)/216,1,29))<<49;
            key|=K(bool(a.wr[0]))<<54;
        }
    }
    if(x<=295&&y<=222&&max(a.r,a.wr[0])>=1580){
        key|=K(a.charged)<<21;
        key|=K(!!a.kick)<<62;
        key&=~(K(63)<<56);
        key|=K(min(31,(int(max(a.r,a.wr[0]))-1580)/253))<<56;
        key|=K(!!a.wr[0])<<61;
        key|=K(bool(a.grace))<<44;
        key|=K(a.r>1499)<<42;
        key|=K(a.d>0)<<47;
        key|=K(a.clk>=10)<<40;
        key|=K(a.clk>=6)<<41;
    }
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=421&&y>=6&&y<=248,"stamp fields");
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
static_assert(sizeof(Spot)==64);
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
inline int boardAt(int x,int){
    if(x>=29&&x<=59)return 224;
    if(x>=109&&x<=123)return 112;
    if(x>=325&&x<=347)return 208;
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
constexpr int until=80,debt[]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,3,4,5,6,8,9,11,13,15,17,19,21,24,26,29,32,34,37,40,42,45,48,50,53,56,58,61,64,66,69,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72};
inline int offset(){return 72;}
inline int far(){
    constexpr int ages[]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,3,4,5,6,8,9,11,13,15,17,19,21,24,26,29,32,34,37,40,42,45,48,50,53,56,58,61,64,66,69,72,74,77,80,82,85,88,90,93,96,98,101,104,106};
    return ages[max(0,min(61,day-1))];
}
inline int farAt(int i){return i==1?far():i?min(far(),93):72;}
Meta (*rooms)[H+4][W]=new Meta[276][H+4][W]();
thread_local bool blank;
thread_local int chart;
inline void use(Sky){}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
// For a local collision question, use one individual optional
// moving solid and fixed tiles, or the two upper solids as a pair in
// the initial static window. Dependent axes are checked separately.
struct Stone { int left,right,top,height; };
constexpr Stone geom[]={{92,116,136,24},{116,148,32,40},{188,220,72,32}};
int code(int i,int s){return i==0?1+s:i==1?74+s:181+s;}
inline bool block(int i,int d,int x,int y,int h){
    auto p=geom[i];
    return x>p.left&&x<p.right&&y>p.top+d&&y-h<p.top+d+p.height;
}
void makeEntry(Meta &a,int x,int y);
thread_local std::unordered_map<uint64_t,Meta> cached;
inline Meta &at(int x,int y){
    if(chart<=275)return rooms[chart][y][x];
    req(x>=102&&x<=130&&y>=111&&y<=242,"joint query");
    uint64_t k=uint64_t(chart)*H*W+y*W+x;
    auto [p,newEntry]=cached.try_emplace(k);
    if(newEntry)makeEntry(p->second,x,y);
    return p->second;
}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    if(chart){
       if(chart>275){
           if(block(0,(chart-276)/107,x,y,h0)||block(1,(chart-276)%107,x,y,h0))return true;
       }else if(chart==275){
           if(block(1,0,x,y,h0)||block(2,0,x,y,h0))return true;
       }else{
           int i=chart<74?0:chart<181?1:2;
           if(block(i,chart-code(i,0),x,y,h0))return true;
       }
    }
    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void makeEntry(Meta &a,int x,int y){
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
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
}
void precompute();
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(chart=0;chart<=275;chart++)for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        if(chart&&chart!=275){
            int k=chart<74?0:chart<181?1:2;auto p=geom[k];
            p.top+=chart-code(k,0);
            if(x<p.left-10||x>p.right+10||y+10<p.top||y>p.top+p.height+20){
                Meta &t=at(x,y);t=rooms[0][y][x];
                for(int h=0;h<2;h++){
                    if(y<=p.top||y-(h?11:6)>=p.top+p.height)continue;
                    if(x<p.left)t.edge[h][1]=min(t.edge[h][1],p.left);
                    if(x>p.right)t.edge[h][0]=max(t.edge[h][0],p.right);
                }
                continue;
            }
        }
        Meta &a=at(x,y);
        makeEntry(a,x,y);
    }
    precompute();
}
// If the occupied vertical interval differs only outside the
// queried band, the two environments have identical local replies.
struct Choices{int n;uint16_t code[48];};
Choices selectT[3][5][107][251];
void precompute(){
    for(int i=0;i<3;i++)for(int ph=0;ph<5;ph++)for(int d=0;d<=(i==1?106:i?93:72);d++)for(int y=0;y<=250;y++){
        auto &p=selectT[i][ph][d][y];
        int lo[]={-7,-4,-5,0,-2};
        int hi[]={3,4,5,0,2};
        auto t=geom[i];
        if(y+hi[ph]<=t.top||y+lo[ph]-11>=t.top+d+t.height)continue;
        unsigned long long prev=0;
        for(int s=0;s<=d;s++){
            unsigned long long h=0;
            for(int height:{6,11})for(int j=lo[ph];j<=hi[ph];j++)
                h=h*2+(y+j>t.top+s && y+j-height<t.top+s+t.height);
            if(h&&h!=prev){
                req(p.n<48,"support list");
                p.code[p.n++]=code(i,s);
            }
            prev=h;
        }
    }
    chart=275;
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
void early(int x,int y,int q,Sky a){
    int l=day+64;
    int rise=max(0,(int(a.ay)+a.u+1)/Q);
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0)rise=max(rise,4);
    int height=2920-y+rise;
    constexpr int after[]={0,4001,8002,12003,16004,20005,24006,28007,32008,36009,40010,43180,46350,49520,52690};
    auto head=[&](int z){
        if(z<2)return 0;
        if(z>15)return max(2744,height)*1000+4001*z;
        int fast=min(z-1,10);
        int neat=max(3170*z,1+4001*fast+3170*(z-1-fast));
        return max(2744000+after[z-1],height*1000+neat);};
    constexpr int required[]={5000,5000,4677,3393,2674,2201,1849,1563,1328,1137,1012,908,798,717,649,581,515,458,413,364,0,0,0,0,0,0};
    int u=(max(int(a.r),int(a.wr[0]))+5)/6;
    bool left=l<120;
    bool neck=head(135-1-l)>=2797000;
    bool lift=u>=required[clamp(143-1-l,0,25)]&&head(143-1-l)>=2798000;
    if(!a.mark&&q!=S){
        constexpr int fresh[]={5000,5000,5000,3955,3106,2572,2161,1844,1593,1357,1199,1080,959,848,773,695,613,545,488,432,359};
        if(143-1-l<=20&&u<fresh[clamp(143-1-l,0,20)])lift=false;
        if(143-1-l<=17&&u<=460)lift=false;
        if(143-1-l<=14&&u<=750)lift=false;
    }
    if(!((unsigned(left)+2u*unsigned(neck)+4u*unsigned(lift))&7u))return;
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}
void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=421){early(x,y,q,a);return;}
    if(y>240)return;
    if(day<=21&&x<=116&&y<=64)return;
    if(x<12){
        if(day<=21||y>56||y<38){cerr<<"bad west "<<day<<" / "<<x<<" "<<y<<"\n";exit(6);}
        return;
    }
    if(x>420||y<12){cerr<<"body "<<day<<" / "<<x<<" "<<y<<"\n";exit(4);}
    if(day<=5&&inlet==1){
        if(x<36||x>52)return;
        a.r=cl(a.r,240*XS);a.l=cl(a.l,240*XS);
        if(a.r+a.l<0)return;
        if(day==5)for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],280*XS);a.wl[i]=cl(a.wl[i],280*XS);
        }
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(false){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    const int g=2920-y;
    census(0,x);
    if(x>=165)census(1,x);
    if(x>=180&&g>=2744)census(2,x);
    if(x>=221&&g<=2730)census(3,x);
    if(x>=231&&g<=2730)census(4,x);
    if(x>=325&&g>=2712)census(5,x);
    if(x>=325&&a.charged)census(6,x);
    if(x>=165)census(7,max<int>(a.r,a.wr[0]));
    if(x>=231&&g<=2730)census(8,max<int>(a.r,a.wr[0]));
    if(x>=231&&g<=2730&&a.charged)census(9,x);
    if(day<62&&(x<231||(x<269&&g>=2760))&&g>2730+14*(62-day))return;
    if(day>=62){
        if(x<231||(x<269&&g>=2760))return;
        if(max(2744,g+1)*1000+4001*(78-day)<2797000)return;
    }
    int n=stopAt-day;
    if(x<=164&&max(g,2697)+3+4*(62-day)<2752)return;
    if(x<421&&n<=24){
        int u=max({325*XS,int(a.r),int(a.wr[0])}),k=n<=12?148:179;
        if(u<HI&&(421-x-8*n)*72000>k*n*(2*u+246*(n+1)))return;
    }
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
void emit(int x,int y,int q,Sky a){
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

            if((k?s.r:s.l)<-1)continue;
            if(abs(d)==5){
                if(s.l>=-1&&s.r>=-1){
                    Sky h=s;h.l=min<int>(h.l,1);h.r=min<int>(h.r,1);
                    emit(x+d,f-1,q,h);
                }
            }else emit(x+d,f-1,q,s);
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
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void physY(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);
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
    if(x>=421){early(x,y,q,a);return;}
    if(x<10)return;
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
void physX(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);
    int h0=!a.i1;
    if(x+hi>=421&&p.edge[h0][1]>=421)early(421,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({421,x+hi,p.edge[h0][1]});j++){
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
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<10)continue;
            if(b>=421){early(421,y,q,a);continue;}
            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
thread_local bool mightHaveGrace;
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground){
        if(!mightHaveGrace&&a.i1){
            Sky b=a;b.tall();
            firstTab.put(address(x,f,q,b,1),b,parent);
            if(a.u<0)return;
            a.d=0;
        }
        a.leg=1;
    }
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    if(x>=421){early(x,f,q,a);return;}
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
    p.attack=p.extra=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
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
        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min({240*YS,int(p.d)+901,
            max((160+5*int(p.i2))*YS+1,int(p.d)-899)});
    }
    if(p.jump||p.high||p.half){
        for(int n:{105*YS,160*YS,3150}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:p.half;
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:c.half)=count-1;

            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    if((x==92||x==116)&&y>=136&&y<=146+offset())s.kick=13;
    if(((x==116||x==148)&&y<=42+far())||
        ((x==188||x==220)&&y<=82+far()))s.kick=13;
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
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
                w.tall();w.ageJump();w.zap();w.refund=w.hop=w.i2=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&!a.leg&&(rock(x-1,y)||rock(x+1,y))&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){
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
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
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
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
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
                if(sign>0){h.r=upper;h.l=-max(lower,lower==1221?-mul(-lowSK):lowSK);}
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
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void paid(int x,int y,int q,Sky b,bool support,bool optional){
    use(b);
    if(b.leg&&b.i1&&((b.wl[0]&&rock(x-1,y,1)&&!rock(x-1,y))||
                     (b.wr[0]&&rock(x+1,y,1)&&!rock(x+1,y)))){
        Sky r=b;r.tall();paid(x,y,q,r,support,optional);b.shortOnly();
    }
    use(b);
    auto &t=at(x,y);
    if(optional&&(x<92||(x>148&&x<188)||x>220)){
        b.r=min<int>(b.r,325*XS);b.l=min<int>(b.l,325*XS);
        for(auto &v:b.wr)v=min<int>(v,325*XS);
        for(auto &v:b.wl)v=min<int>(v,325*XS);
        if(b.r+b.l<0)return;
    }
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(x>=189&&x<=219&&y>=55&&y<=202)continue;
            if(optional&&(x<92||(x>148&&x<188)||x>220))continue;
            if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if((optional||!t.poison)&&b.clk>=7)a.charged=1;
        }else{
            if(!optional&&t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;mightHaveGrace=grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6){
                inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);
                if(py==112&&x>=116&&far()>=29){
                    Sky v=a;v.zeroY();
                    for(int f=py;f<=y;f++)inDash(x,f,v,q,grace);
                }
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

bool fit(int x,int y,Sky& a){
    const auto &p=at(x,y);
    if(p.in[0])return false;
    if(p.in[1])a.leg=0;
    return a.i1||a.leg;
}
inline int firstMap(){return far()?0:275;}
template<class F>inline void choice(int x,int y,int radius,int ph,Sky a,F f){
    chart=firstMap();
    if(auto b=a;fit(x,y,b))f(b);
    for(int i=0;i<(far()?3:1);i++){
        auto t=geom[i];
        if(x<t.left-radius||x>t.right+radius)continue;
        auto&p=selectT[i][ph][farAt(i)][y];
        for(int j=0;j<p.n;j++){
            chart=p.code[j];
            Sky b=a;if(fit(x,y,b))f(b);
        }
    }
    if(far()>42 && x>=116-radius && x<=116+radius){
        auto &p=selectT[0][ph][72][y];
        auto &q=selectT[1][ph][far()][y];
        for(int i=0;i<p.n;i++)for(int k=0;k<q.n;k++){
            chart=276+(p.code[i]-1)*107+q.code[k]-74;
            Sky b=a;if(fit(x,y,b))f(b);
        }
    }
}
Tank phase56;
void bank(int x,int y,int q,Sky b){
    int stop=far();
    int direct=0;
    bool floor=false;
    for(int i=0;i<3;i++){
        auto t=geom[i];int width=farAt(i);
        if(width&&x>=t.left&&x<=t.right&&y>=t.top&&y<=t.top+width+t.height+10)direct=max(direct,min(3,width));
        if(x>t.left&&x<t.right&&y<=t.top+width&&y+6>=t.top)floor=true;
    }
    if(stop>=29&&x>=117&&x<=123&&y>=109&&y<=112)b.either();
    bool edgeBound=(x==92||x==116||x==148||x==188||x==220);
    if(q>=F&&edgeBound)direct=0;
    int shift=direct+(b.kick?3:0);
    if(b.kick)b.kick--;
    if(shift){b.ay=max<int>(b.ay,Q/2);b.by=max<int>(b.by,Q/2);}
    for(int j=0;j<=shift;j++){
        int h=y+j;if(h>245||rooms[0][h][x].in[0])break;
        floor|=rooms[0][h][x].floor;
        if(j)b.freeY();
        K z=address(x,h,q,b,3);
        if(j>0)z|=K(floor?2:1)<<38;
        phase56.put(z,b,parent);
    }
}
void horizontal(int x,int y,int q,Sky a){
    chart=firstMap();
    physX(x,y,q,a);
    if(q==F||belted(q))return;
    int pos=x+down(a.ax+delta(a.r)),neg=x-down(a.bx+delta(a.l));
    for(int i=0;i<(far()?3:1);i++){
        auto t=geom[i];
        if(!(x<=t.left&&pos>t.left)&&!(x>=t.right&&neg<t.right))continue;
        auto &p=selectT[i][dash(q)&&a.d>=0&&a.u>=0?1:3][farAt(i)][y];
        for(int j=0;j<p.n;j++){
            int o=p.code[j]-code(i,0);
            if(y<=t.top+o || y>=t.top+o+t.height+11)continue;
            chart=p.code[j];Sky b=a;
            if(fit(x,y,b))physX(x,y,q,b);
        }
    }
}
void vertical(int x,int y,int q,Sky a){
    choice(x,y,5,max(a.ay+a.u+1,a.by+a.d+1)<3*Q?4:2,a,[&](Sky k){physY(x,y,q,k);});
}
void supply(int slot);
void drive(){
    daystart();
    firstTab.wipe();lastTab.wipe();dst->wipe();
    masks();phase56.wipe();
    act(*src,phase56,[](Spot&z){
        K k=z.id;
        parent=z.prev;
        if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;
        infected+=parent;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    });
    if(day==1||day==3)supply(0);
    if(day==4||day==6)supply(1);
    if(day==7||day==13){supply(0);supply(1);}
    if(day==18)supply(2);
    act(phase56,firstTab,[](Spot&v){
        K k=v.id;int x=X(k),y=Y(k),q=phase(k),t=k>>38&3;
        inlet=k>>63;parent=v.prev;
        choice(x,y,5,0,v.a,[&](Sky b){paid(x,y,q,b,t==2,t>0);});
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
constexpr char entryType='V';
void supply(int slot){
    chart=275;
    blank=false;
    for(int x:{148})for(int y=33;y<=114;y++)for(int q:{N,C})for(int tag:{0,1}){
        if(x==148?y>82:y<73)continue;
        if(rock(x,y))continue;
        Sky a{};a.either();a.mark=tag;a.freeX();a.freeY();
        a.fresh(170*XS);a.u=160*YS;a.d=240*YS;
        if(q==C){a.vx(0);a.u=45*YS+2;a.d=80*YS+2;}
        else for(int i=0;i<4;i++)(x==188?a.wr[i]:a.wl[i])=HI;
        a.kick=0;a.charged=1;a.clk=12;a.refund=12;a.hop=1;
        a.grace=5;a.jump=11;a.high=14;a.half=11;
        a.attack=a.extra=18;a.i2=16;
        if(day<=6){
            if((day==1||day==4)?q==N:q==C)continue;
            if(q==N){
                a.d=min<int>(a.d,130*YS);
                for(int i=0;i<4;i++)a.wl[i]=min<int>(a.wl[i],300*XS);
            }
        }
        if(slot==0)a.charged=0;
        if(slot<2){
            int lo=day<=6?(slot?78:74):day==7?(slot?67:59):(slot?55:49);
            if(y<lo)continue;
            if(day<=6||slot){
                a.attack=a.mark=a.high=0;
                if(q==C)a.jump=0;
                else a.u=min<int>(a.u,105*YS);
            }else if(q==C){a.high=0;a.jump=0;}
        }
        if(slot<2){
            a.grace=0;
            a.d=min<int>(int(a.d),205*YS);
            for(int i=0;i<4;i++)a.wl[i]=min<int>(int(a.wl[i]),400*XS);
        }
        if(slot<0)src->put(address(x,y,q,a,0),a,0);
        else{inlet=0;parent=0;bank(x,y,q,a);}
    }
}
void launch(){blank=false;}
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
    static_assert(sizeof(Spot)==64 && has_unique_object_representations_v<Spot>);
    req(argc==11&&src->size()==0&&support.empty()&&liveMask.empty(),"empty intake");
    int open=atoi(argv[7]),close=atoi(argv[8]);
    req(1<=open&&open<=close&&close<=stopAt,"span");
    if(open>1){
        ifstream f(argv[9],ios::binary);
        uint32_t t=0;f.read((char*)&t,4);req(f.good()&&t+1==unsigned(open),"timing");
        for(int i=0;i<BN;i++){
            uint32_t u=0;f.read((char*)&u,4);
            req(f.good()&&u<10000000,"header");
            auto &v=src->g[i].strip.z;
            v.resize(u);if(u)f.read((char*)v.data(),sizeof(Spot)*u);
            req(f.good(),"body");
            for(size_t r=0;r<v.size();r++){
                auto &p=v[r];
                req(p.prev==0&&p.score==0&&tileOf(p.id)==i&&(!r||p.id>v[r-1].id),"order");
            }
        }
        req(f.peek()==EOF,"suffix");
    }
    for(day=open;day<=close;day++){
        req(!history,"no history");
        drive();
        report(*src,firstTab,lastTab,*dst);
        swap(src,dst);
    }
    if(!support.empty()){
        uint32_t tail=0;net.read((char*)&tail,4);req(net.good()&&tail==0&&net.peek()==EOF,"support end");
    }
    if(close<stopAt){
        ofstream f(argv[10],ios::binary);
        uint32_t t=close;f.write((char*)&t,4);
        for(auto &g:src->g){
            auto &v=g.strip.z;
            uint32_t u=v.size();
            req(u==v.size()&&u<10000000,"width");
            f.write((char*)&u,4);
            // score never enters the forward relation.
            sort(v.begin(),v.end(),[](const Spot &a,const Spot &b){return a.id<b.id;});
            for(auto &p:v){p.score=0;req(p.prev==0,"initial");}
            if(u)f.write((char*)v.data(),sizeof(Spot)*u);
        }
        f.close();req(f.good(),"end");
    }
    closeBooks();
    cout<<"Cleared "<<probed<<" red "<<redEdges<<" tainted "<<infected<<" support "<<claimed<<" terminal "<<exits<<endl;
}
#endif
