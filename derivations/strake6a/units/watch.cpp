// directedL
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
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=452, H=244, EV=5;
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
        struct Triple{__m128i a,b,c,d;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c),_mm_max_epu16(v.d,w.d)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,8>>(v)==bit_cast<array<uint64_t,8>>(*this);
    }
};
static_assert(sizeof(Sky)==64&&offsetof(Sky,m)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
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
int inlet=0;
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
if(channel>=1160 && x>=130)flags|=1;
    if(x>=100&&x<=256&&y<=205){
        if(a.u>0&&q==N)flags|=8;
        if(q==N&&y>=114){
            key|=K(bool(a.attack))<<48;
            key|=K(a.high>6)<<49;
            key|=K(a.u>105*YS)<<52;
        }
        if(q==N&&a.r>500&&y<160)key|=K(min(31,(a.r-490)/96))<<42;
    }
    if(x>=202&&y<=131&&channel>=1030){
        flags|=1+2+8+16;
        key|=K(a.wr[2]>0)<<34;
        key|=K(a.d>=0)<<35;
        key|=K(a.u>0)<<36;
        key|=K(a.jump)<<48;
        key|=K(a.ay/1280)<<52;
        key|=K(a.leg+2*a.i1)<<55;
        key|=K(min(63,1+(channel-1030)/78))<<42;
    }
    if(x>=146&&x<=252&&y<=138){
        flags|=1+2+8+16;
        key|=K(a.d>=0)<<35;
        key|=K(bool(a.high))<<36;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(a.attack>0)<<61;
        if(channel>630)key|=K(1+min(62,(channel-630)/124))<<42;
    }
    if(x>=252&&channel>1240){
        flags|=1+2+8+16;
        key|=K(a.ax/1201)<<52;
        key|=K(a.ay/1201)<<55;
        key|=K(min(63,1+max(0,channel-1420)/36))<<42;
        key|=K(a.d>0)<<54;
        key|=K(a.jump)<<48;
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
    if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<61;
    key|=K(a.grace)<<57;
    key|=K(a.refund==12)<<60;
    if(x>=183&&y<=126&&channel>1200){
        key|=K(1+min(63,(channel-1200)/148))<<42;
        key|=K(a.clk)<<38;
        key|=K(a.i1+2*a.leg)<<55;
        key|=K(bool(a.jump))<<48;
        key|=K(a.wr[1]>1220)<<52;
    }
    key|=K(inlet)<<63;
    key=(key&~(K(1)<<62))|(K(a.kick>=128)<<62);
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
struct Lists{
    vector<unsigned char> v;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        v.push_back(k);v.push_back(k>>8);v.push_back(k>>16);
    }
    unsigned get(unsigned j)const{
        unsigned k=unsigned(v[j])+(unsigned(v[j+1])<<8)+(unsigned(v[j+2])<<16);
        return k==0xffffffu?~0u:k;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=(link.v.size()-last)/3;last=link.v.size();
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<char> back(const vector<char>& live){
        vector<char> cold(start.size());
        size_t wi=0,j=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.get(j+u*3);
                if(k==~0u||live.at(k)){cold[i]=1;break;}
            }
            j+=3*n;
        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=239,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
// Public proof object: an integer cell plus upper bounds shared by all
// alternative envelopes. Round credits outward only.
struct StampL {
    uint32_t word;
    int16_t right,left,up,down,east,west;
    uint8_t ax,bx,ay,by,clk,grace,attack,jump,half,high,refund,hop,charged,shape,kick,wsr;
    static uint8_t outer(int v){return (v+14)/15;}
    static StampL take(int x,int y,int q,const Sky&a,unsigned label){
        unsigned cell=stamp(x,y,q,a);
        req(cell<(1u<<24)&&label<256&&a.kick<16,"stamp layout");
        uint8_t w=0;
        for(int i=0;i<4;i++){
            w|=unsigned(!!a.wr[i])<<i;
            w|=unsigned(!!a.wl[i])<<(4+i);
            req(a.wr[i]<=a.wr[0]&&a.wl[i]<=a.wl[0],"order");
        }
        return {cell+(label<<24),a.r,a.l,a.u,a.d,a.wr[0],a.wl[0],
              outer(a.ax),outer(a.bx),outer(a.ay),outer(a.by),
              a.clk,a.grace,a.attack,a.jump,a.half,a.high,a.refund,uint8_t(a.hop>1),a.charged,
              uint8_t(a.leg+2*a.i1),a.kick,w};
    }
    uint32_t id()const{return word&0xffffff;}
    void combined(const StampL& p){
        req(word==p.word,"same page");
        auto a=bit_cast<array<int16_t,16>>(*this),b=bit_cast<array<int16_t,16>>(p);
        for(unsigned j=2;j<8;j++)a[j]=max(a[j],b[j]);
        auto u=bit_cast<array<uint8_t,32>>(a),v=bit_cast<array<uint8_t,32>>(b);
        for(unsigned j=16;j<32;j++)u[j]=(j==29||j==31)?(u[j]|v[j]):max(u[j],v[j]);
        *this=bit_cast<StampL>(u);
    }
    bool covers(const Sky& a)const{
        if(right<a.r||left<a.l||up<a.u||down<a.d||a.ax>ax*15||a.bx>bx*15||
           a.ay>ay*15||a.by>by*15||a.clk>clk||a.grace>grace||a.attack>attack||
           a.jump>jump||a.half>half||a.high>high||a.refund>refund||
           (a.hop>1&&!hop)||a.charged>charged||a.kick>kick||
           (a.leg&&!(shape&1))||(a.i1&&!(shape&2)))return false;
        for(int i=0;i<4;i++){
            if(a.wr[i]>(wsr&(1<<i)?east:0))return false;
            if(a.wl[i]>(wsr&(16<<i)?west:0))return false;
        }
        return true;
    }
    Sky box()const{
        Sky b{};
        b.r=right;b.l=left;b.u=up;b.d=down;
        b.ax=ax*15;b.bx=bx*15;b.ay=ay*15;b.by=by*15;
        b.clk=clk;b.grace=grace;b.attack=attack;b.jump=jump;b.half=half;
        b.high=high;b.refund=refund;b.hop=hop?2:1;b.charged=charged;b.leg=shape&1;b.i1=shape>>1;b.kick=kick;
        b.ground=b.extra=b.i2=b.mark=255;
        for(int i=0;i<4;i++){
            if(wsr&(1<<i))b.wr[i]=east;
            if(wsr&(16<<i))b.wl[i]=west;
        }
        return b;
    }
};
static_assert(sizeof(StampL)==32&&offsetof(StampL,shape)==29&&offsetof(StampL,wsr)==31);
struct AtlasL {
    static constexpr unsigned slots=1<<24;
    struct Index{int from,to;};
    vector<Index> index;
    vector<StampL> raw;vector<Sky> v;
    bool active=false;ifstream input;
    void init(const char*path){
        active=true;input.open(path,ios::binary);req(input.good(),"required atlas");
        index.resize(slots);
    }
    void load(){
        if(!active)return;
        for(auto&r:raw)index[r.id()]={0,0};
        int count=0;input.read((char*)&count,4);
        req(input.good()&&0<=count&&count<30000000,"page header");
        raw.resize(count);v.resize(count);
        input.read((char*)raw.data(),count*32);req(input.good(),"page length");
        for(int i=0;i<count;i++){
            auto&w=raw[i];auto&o=index[w.id()];
            if(!i||w.id()!=raw[i-1].id()){
                req(!o.to,"nonconsecutive");
                o.from=i;
            }
            o.to=i+1;
            v[i]=w.box();
        }
    }
    bool includes(unsigned label,const Sky&a)const{
        auto o=index.at(label);
        for(int i=o.from;i<o.to;i++)if(raw[i].covers(a))return true;
        return false;
    }
    static inline bool intersect(Sky&a,const Sky&b){
        struct Triple{__m128i a,b,c,d;};
        auto v=bit_cast<Triple>(a),w=bit_cast<Triple>(b);
        a=bit_cast<Sky>(Triple{_mm_min_epi16(v.a,w.a),_mm_min_epi16(v.b,w.b),_mm_min_epu8(v.c,w.c),v.d});
        return a.r+a.l>=0&&a.u+a.d>=0&&a.ax+a.bx>=Q&&a.ay+a.by>=Q&&(a.leg||a.i1);
    }
    bool allowed(int x,int y,int q,const Sky&a)const{
        return !active||index[stamp(x,y,q,a)].to;
    }
    // No choice is made between two price bands. The union of all
    // nonempty intersections is enclosed before control is re-expanded.
    bool limit(int x,int y,int q,Sky&a)const{
        if(!active)return true;
        auto h=index.at(stamp(x,y,q,a));
        bool set=false;Sky out{};
        for(int i=h.from;i<h.to;i++){
            Sky u=a;
            if(intersect(u,v[i])){
                if(!set){out=u;set=true;}else out.join(u);
            }
        }
        if(set){
            req(!dash(q)||a.clk==out.clk,"age");
            a=out;
        }
        return set;
    }
};
AtlasL inL,warrant;
AtlasL bidPP;
bool screen(int t){return t%6==0;}
long long unchangedL=0,strictL=0,dropL=0;
template<class T>void restrictL(T &src){
    if(day!=1&&(day-1)%2==0&&inL.active){
        for(auto&z:src.z){
            auto k=z.id;auto b=z.a;
            if(!inL.limit(X(k),Y(k),phase(k),z.a)){
                z.a.leg=z.a.i1=0;
                ++dropL;
            }else if(z.a.covers(b))++unchangedL;
            else ++strictL;
        }
    }
    inL.load();
}
struct Layer{
    Arcs edge[3];vector<StampL> plane;size_t entries=0;
};
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
}
bool permitted(int x,int y,int q,Sky a){
    return (a.kick&128)||liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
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
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];here->entries=s.z.size();
    if(!(true))return;
    auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z){
        auto k=z.id; int x=X(k),y=Y(k),q=phase(k);
        Sky a=z.a;
        unsigned i=a.charged;
        if(1>=1){
            i|=unsigned(bool(a.wr[0]))<<1;
            i|=unsigned(bool(a.high))<<2;
            i|=unsigned(bool(a.half))<<3;
            i|=unsigned(bool(a.attack))<<4;
            i|=unsigned(bool(a.jump))<<5;
        }
        if(1==2)i|=unsigned(cl(max(0,int(a.r))/722,3))<<6;
        if(1==3)i|=unsigned(a.leg+a.i1*2)<<6;
        v.push_back(StampL::take(x,y,q,a,i));
    }
}
void cutDay(int t){if(recordArcs){stage=t;here->edge[stage].open();}}
string diskPP;
template<class T>void archiveP(ofstream&f,const T&v){
    uint64_t n=v.size();f.write((char*)&n,8);f.write((char*)v.data(),n*sizeof(typename T::value_type));
}
template<class T>void produceP(ifstream&f,T&v){
    uint64_t n=0;f.read((char*)&n,8);req(n<(1ull<<32),"slice");
    v.resize(n);f.read((char*)v.data(),n*sizeof(typename T::value_type));req(f.good(),"slice read");
}
void stashP(int t){
    auto &q=dag[t];ofstream f(diskPP+to_string(t),ios::binary);req(f.good(),"spill");
    uint64_t n=q.entries;f.write((char*)&n,8);archiveP(f,q.plane);
    for(auto &v:q.edge){archiveP(f,v.start);archiveP(f,v.wide);archiveP(f,v.link.v);}
    f.close();req(f.good(),"written");q=Layer{};
}
void pullP(int t){
    auto&q=dag[t];ifstream f(diskPP+to_string(t),ios::binary);
    uint64_t n=0;f.read((char*)&n,8);q.entries=n;produceP(f,q.plane);
    for(auto &v:q.edge){produceP(f,v.start);produceP(f,v.wide);produceP(f,v.link.v);}
    req(f.peek()==EOF,"wire");
}
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<StampL>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        pullP(t);auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.entries,"input");
        if((t-1)%1!=0){z=Layer{};continue;}
        req(yes.size()==z.plane.size(),"printed");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end(),[](auto&l,auto&r){
            return l.id()!=r.id()?l.id()<r.id():l.word<r.word;
        });
        size_t live=0;
        for(auto&u:v){
            if(live&&v[live-1].word==u.word)v[live-1].combined(u);
            else v[live++]=u;
        }
        v.resize(live);v.shrink_to_fit();
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=0;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*sizeof(StampL));
    }
    req(storeLens.good(),"write");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==80);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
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
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);hit(head[i]-1);return;
            }
        }
        if(here)hit(z.size());
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int y){
    if(x>=37&&x<=67&&y<=149)return 120;
    if(x>=61&&x<=99)return 168;
    if(x>=213&&x<=259)return 112;
    return 310;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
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
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}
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
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){hit(~0u);}
struct Offer{int until,pos,h,q;Sky a;};
static_assert(sizeof(Offer)==80&&offsetof(Offer,a)==16);
namespace Future {
    vector<Offer> lookup[12*83*8];
    const vector<Offer>& bids(int X,int g,int q){return lookup[((X-2012)*83+g-1128)*8+q];}
    void open(string path){
        ifstream f(path+".ask",ios::binary);req(f.good(),"ask");
        Offer p{};int i=0;
        while(f.read((char*)&p,64)){
            req(p.h>=1128&&p.h<=1210&&p.pos>=2012&&p.pos<=2023&&p.q>=0&&p.q<8,"terms");
            lookup[((p.pos-2012)*83+p.h-1128)*8+p.q].push_back(p);i++;
        }
        req(f.eof()&&f.gcount()==0&&i==192032,"orders");
    }
    bool owes(int pos,int h,int q,Sky a,int t){
        if(t<105)return true;
        if(pos>2023||q>=8)return false;
        for(auto &p:bids(pos,h,q)){
            if(p.until<t||p.a.mark!=a.mark||(dash(q)&&p.a.clk!=a.clk))continue;
            if(a.r+p.a.l+XS<0||a.l+p.a.r+XS<0||a.u+p.a.d+YS<0||a.d+p.a.u+YS<0)continue;
            return true;
        }
        return false;
    }
}
void early(int x,int y,int q,Sky a){
    if(y>120||day+66<105)return;
    const int t=day+66,h=1248-y,u=max(2012,1600+x);
    constexpr int bill[][5]={{105,1128,1135,2012,510},{105,1128,1135,2014,620},{106,1128,1135,2015,650},{109,1128,1135,2016,705},{105,1136,1169,2013,465},{107,1136,1169,2014,512},{105,1170,1189,2013,415},{107,1190,1199,2012,375},{109,1200,1210,2012,325},{109,1170,1199,2013,438},{106,1136,1141,2013,509},{106,1188,1195,2012,371},{110,1128,1137,2020,917},{110,1138,1157,2017,766},{110,1158,1187,2015,626},{110,1188,1197,2014,600},{110,1198,1207,2012,433},{110,1208,1210,2012,365},{111,1128,1137,2020,961},{111,1138,1157,2017,773},{111,1158,1187,2015,630},{111,1188,1197,2014,600},{111,1198,1207,2012,433},{111,1208,1210,2012,365},{113,1128,1137,2022,1046},{113,1138,1157,2018,822},{113,1158,1187,2015,634},{113,1188,1197,2014,600},{113,1198,1207,2012,433},{113,1208,1210,2012,365},{115,1128,1137,2023,1120},{115,1138,1157,2019,878},{115,1158,1187,2016,677},{115,1188,1197,2014,600},{115,1198,1207,2012,456},{115,1208,1210,2012,365},{119,1128,1137,2023,1124},{119,1138,1157,2023,1084},{119,1158,1167,2020,936},{119,1168,1177,2019,878},{119,1178,1187,2018,791},{119,1188,1197,2015,658},{119,1198,1207,2014,567},{119,1208,1210,2013,501},};
    int xx=0;
    for(auto& a:bill)if(t>=a[0]&&h>=a[1]&&h<=a[2]&&u<=a[3])xx=max(xx,a[4]);
    if(!xx||int(a.l)+XS*(xx+1)<0)return;
    if(t<111||t>114)return;
    if(!Future::owes(u,h,q,a,t))return;
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=405){
        req(x<=435&&y>5,"endpoint");
        if(y>=38)early(x,y,q,a);
        if(y>=43)return;
        // EnforceBounds: possible over-height; cancel X (F0
        // retains beforeDashSpeed), zero X not implied for X credit.
        x=404;a.freeX();if(q!=F)a.vx(0);
    }
    if(y>=240||x<20)return;
    req(y>=6,"vertical margin");
    if(x<99&&y<=124)return;
    if(!inlet&&x>=157&&x<=179&&y>=99&&y<=(a.leg?122:117)){
        int orig=inlet;inlet=1;
        Sky w=a;w.charged=1;
        settle(x,y,q,w);
        inlet=orig;
    }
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
    if(m.poison||(x>=61&&x<=99&&y>=169&&y<=170)){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(false){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    int n=stopAt-day;
    if(x<99&&n<16)return;
    // generously allow an extra sweep past each of three support bands
    if(y>121+3*8+5*n)return;

    if(n<=18){
        int u=max(325*XS,int(a.r));
        for(auto z:a.wr)u=max(u,int(z));
        int k=n<=12?148:179;
        if(u<HI&&(405-x-6*n)*72000LL>1LL*k*n*(2*u+246*(n+1)))return;
    }
    if(!permitted(x,y,q,a)||(day%2==0&&!inL.allowed(x,y,q,a)))return;
    if(x>=99)census(0,x);
    if(x>=99)census(1,248-y);
    if(x>=99&&a.charged)census(2,248-y);
    if(x>=157&&x<=179&&y>=97&&y<=122)census(3,1);
    if(x>=213&&y<=128)census(4,1);
    if(x>244)census(5,248-y);
    if(x>=141&&a.charged)census(6,248-y);
    if(x>=253)census(7,a.r);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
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
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if(s.u<=0|| (abs(d)==5&&(s.r<-1||s.l<-1)))continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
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
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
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
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;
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
    req(x<431,"before vertical");
    if(x<14)return;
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
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);
    int h0=!a.i1;
    req(x+hi<431||p.edge[h0][1]<431,"long transfer");
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({430,x+hi,p.edge[h0][1]});j++){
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
            if(b<12)continue;
            req(b<431,"approach hit");
            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
bool graceNow;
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
    req(x<405,"initial x");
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
        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);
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
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;p.nojump();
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
        const auto&m=at(x,y);
        const int v=m.can1[0]||m.can1[1]?20:160;
        b.u=max(min(-v*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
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
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=2;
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
    if(!cell.in[1]&&!(day>6?grace:a.ground))for(int k:{0,1}){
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
        z=b;z.i1=shortWall;z.refund=12;z.hop=max<int>(z.hop,k);z.grace=z.attack=z.extra=z.i2=0;z.nojump();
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
            if((day>6?grace:a.ground)&&(q==F||q==R))break;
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
            z=active;z.i1=shortWall;z.refund=12;z.hop=max<int>(z.hop,k);z.grace=z.attack=z.extra=z.i2=0;z.nojump();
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
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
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
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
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
void bank(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    if(b.refund&&(day==1||b.refund!=12)){
        b.optionX(130*XS);b.r=max<int>(b.r,130*XS);
        b.l=max<int>(b.l,b.hop?130*XS:-130*XS);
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
        b.reverse(100*XS);if(!t.can1[0]&&!t.can1[1])b.hop=1;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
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
            if((q==F||q==R)&&y>py&&y<=py+6&&py!=168){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        if(!z.a.i1&&!z.a.leg)continue;
        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}
void record(){
    vector<uint64_t> h;h.reserve(src->z.size());
    for(auto &z:src->z)h.push_back(((K)z.prev<<32)|(z.id&0xffffffff));
    story.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    if(!history)return;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        uint64_t i=story[k].at(j);
        cout<<"s "<<k<<' '<<X(i)<<' '<<Y(i)<<' '<<phase(i)<<' '<<(i>>21&1)<<' '<<(i>>22&15)<<' '<<(i>>26&63)<<'\n';
        j=i>>32;
    }
}

constexpr char entryType='K';
string depositF;
struct CutF{K id;Sky a;};
void launch(){
    ifstream in(depositF,ios::binary);
    req(in.good(),"cut origin");
    K k;Sky a;long cnt=0;
    while(in.read((char*)&k,8)){
        in.read((char*)&a,48);a.resetX();
        req(in.good()&&a.kick<16&&a.grace<=5&&(a.i1||a.leg),"cut row");
        inlet=k>>63;
        int x=X(k),y=Y(k),q=phase(k);
        req(x>=20&&x<=404&&y>=6&&y<=239&&q<=L,"location");
        if(bidPP.limit(x,y,q,a))src->put(address(x,y,q,a,0),a,0);
        cnt++;
    }
    req(!in.gcount()&&in.eof()&&cnt==1290623,"start count");
    cout<<"Initial "<<66<<" "<<cnt<<endl;
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    diskPP=string(argv[1])+".row";stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    Future::open(argv[1]);bidPP.init(argv[8]);bidPP.load();
    depositF=string(argv[1])+".origin";Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    if(argc>7&&string(argv[7])!="-")inL.init(argv[7]);
    for(day=1;day<=stopAt;day++){
        restrictL(*src);
        if(history)record();
        drive();if(recordArcs)stashP(day);
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<unchangedL<<' '<<strictL<<' '<<dropL;
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
