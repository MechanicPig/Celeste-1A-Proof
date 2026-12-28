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
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=330, EV=5;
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
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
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
        struct Triple{__m128i a,b,c;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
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
    K key=x+K(y)*405+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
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
    if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<57;
    key|=K(a.leg+2*a.i1)<<55;
    if(y<188){
        key|=K(a.d>=0)<<57;
        if(a.r>800)key|=K(min(31,1+(a.r-800)/250))<<42;
        key|=K(bool(a.jump||a.half))<<37;
    }
    [[maybe_unused]] int channel=max<int>(a.r,a.wr[0]);

    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;
    return key;
}
int X(K k){return (k&131071)%405;}
int Y(K k){return (k&131071)/405;}
int phase(K k){return k>>17&15;}
struct Lists{
    vector<unsigned char> v;
    unsigned pos=0,tally=0;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        tally++;
        if(k==~0u){v.push_back(0);return;}
        const int delta=int(k)-int(pos); pos=k;
        unsigned b=unsigned(delta>=0?2*delta+1:-2*delta);
        while(b>=128){v.push_back(128+(b&127u)); b>>=7;}
        v.push_back(b);
    }
    unsigned take(size_t &at,unsigned &previous){
        unsigned b=v.at(at++);
        if(!b)return ~0u;
        unsigned k=b&127u,capacity=7;
        while(b>=128){req(capacity<=21,"width");
            b=v.at(at++);k|=(b&127u)<<capacity; capacity+=7;
        }
        previous=(k&1)?previous+(k/2):previous-k/2;
        req(previous<0xffffffu,"destination");
        return previous;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=link.tally-last;last=link.tally;
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<unsigned char> back(const vector<unsigned char>& live,int t){
        vector<unsigned char> cold(start.size());
        size_t wi=0,j=0;unsigned previous=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.take(j,previous);
                int x=k==~0u?t:live.at(k);if(x&&(!cold[i]||x<cold[i]))cold[i]=x;
            }

        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
struct MemoF{
    unsigned from,count;
};
struct FieldF{
    vector<MemoF> v;
    vector<unsigned> links;
};
FieldF pricesF[200];bool trackF=false;
string baseF;
struct Layer{
    Arcs edge[3];vector<unsigned> plane;unsigned entries=0;
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=404&&y>=6&&y<=311,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+y*405+(k<<17);
}
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
    if(trackF){
        req(stage==0&&recordArcs,"receipt phase");
        pricesF[day].links.push_back(to);
    }
}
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
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z)v.push_back(stamp(X(z.id),Y(z.id),phase(z.id),z.a));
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
    vector<unsigned char> yes(end);
    vector<vector<unsigned char>> billsF(stopAt+1);
    vector<vector<unsigned>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        pullP(t);auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            if(j==0){
                auto& row=pricesF[t];
                for(auto& invoice:row.v){
                    int quote=stopAt+1;
                    for(unsigned k=0;k<invoice.count;k++){
                        unsigned u=row.links.at(invoice.from+k);
                        int cost=u==~0u?t:yes.at(u);
                        if(cost)quote=min(quote,cost);
                    }
                    req(quote>=t&&quote<=180,"duration");
                    billsF[t].push_back(quote);
                }
            }
            yes=z.edge[j].back(yes,t);
            sizes[j]=yes.size()-count(yes.begin(),yes.end(),0);
        }
        req(yes.size()==z.plane.size(),"input");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=1;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*4);
    }
    req(storeLens.good(),"write");
    ofstream bill(baseF+".price",ios::binary);req(bill.good(),"new");
    for(auto &h:billsF)if(!h.empty())bill.write((char*)h.data(),h.size());
    bill.close();req(bill.good(),"bills");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==64);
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
    if(x>=69&&x<=107&&y>=204)return 264;
    if(x>=61&&x<=83)return 104;
    if(x>=189&&x<=211&&y>=90)return 104;
    if(x>=197&&x<=219)return 64;
    return 390;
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
bool solid[46][62];int room;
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
                        int w=x+5*d;
                    bool covered=k?((w>=146&&w<=155&&y>=201&&y<=221)||(w>=210&&w<=219&&y>=233&&y<=245)):
                             ((w>=157&&w<=166&&y>=201&&y<=221)||(w>=229&&w<=238&&y>=233&&y<=245));
                    if(!covered||u<=3)a.can5[k]=true;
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
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=405){early(x,y,q,a);return;}
    if(y>311)return;
    req(y>=6,"vertical margin");
    int g=1392-y;
    if(x<52){
        census(8,g-1000);
        // through Transient: any west transit actually leading away is irrelevant here.
        if(g<=1210||g>=1296)return;
        if((a.leg&&!at(x,y).in[1]&&at(52,y).in[1])||(a.i1&&!at(x,y).in[0]&&at(52,y).in[0])){
            req(x<=44,"bypass");
            // keep visible as a separate initial cost.

            census(9,g-1000);
        }
        if(at(x,y).in[1])a.leg=0;
        if(at(x,y).in[0])return;
        x=52;a.freeX();if(q!=F)a.vx(0);
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}    // downward spike
    if(x>=149&&x<=163&&y>=219&&y<230){
        if(a.d<=0){a.leg=0;if(y<225)a.i1=0;}
        else if(!a.i1||y<225)a.u=cl(a.u,0);
        if(!a.i1&&!a.leg)return;
    }
    // (2109,-1192), (2120,-1192), (2173,-1160), (2192,-1160)
    if((x>=146&&x<=155&&y>=203&&y<=221)||(x>=210&&x<=219&&y>=235&&y<=245)){
        if(a.l<=0)return;
        a.r=cl(a.r,0);
    }
    if((x>=157&&x<=166&&y>=203&&y<=221)||(x>=229&&x<=238&&y>=235&&y<=245)){
        if(a.r<=0)return;
        a.l=cl(a.l,0);
    }
    K key=address(x,y,q,a,0);
    bool test=q==C||(q==N&&(a.kick&128));
    bool hx=(x>132&&x<172&&g==1152)||(test&&(x==132||x==172)&&g>=1126&&g<=1152);
    bool vx=(x>252&&x<300&&g==1160)||(test&&(x==252||x==300)&&g>=1134&&g<=1160);
    bool bc=x>=252&&g>=1243;
    bool ac=(x>=204&&x<=212&&g>=1307&&g<=1311);
    if(hx)census(0,x);
    if(vx)census(1,x);
    if(ac)census(2,g-1000);
    if(bc)census(3,g-1000);
    if(x>=149)census(4,g-1000);
    if(g>=1211)census(5,x);
    if(g>=1211)census(6,int(max(a.r,a.wr[0])));
    census(7,g-1000);
    if(bc){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    if(x>=365)return;
    if(max(g+1,1137)*1000+4001*(stopAt-day)<1243000)return;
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
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    if(x==6){dst->put(address(x,f,q,a,0),a,parent);return;}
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
    if(x>=405){early(x,y,q,a);return;}
    req(x>=10,"west sweep");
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
    if(x==6){lastTab.put(address(x,y,q,a,2),a,parent);return;}
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);
    int h0=!a.i1;
    req(x+lo>=9||p.edge[h0][0]>=9,"west frame");
    if(x+hi>=405&&p.edge[h0][1]>=405)early(405,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({404,x+hi,p.edge[h0][1]});j++){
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
        }else if((mode&64)&&d&&day>500&&(levelId!=2||j<104||j>136)){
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
            req(b>=10,"west collision");
            if(b>=405){early(405,y,q,a);continue;}
            Sky v=a;
            if(day>500&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
bool graceNow;
void pose(int x,int f,int q,Sky a){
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
    if(x>=405){early(x,f,q,a);return;}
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
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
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
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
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
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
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
            if(a.ground&&(q==F||q==R))break;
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
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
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
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            int lowSK=max(0,-int(sign>0?a.l:a.r));
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-max(lower,lower==1221?-mul(-lowSK):lowSK);}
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
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void purchase();
void bank(int x,int y,int q,Sky b){
    if(x==6){
        if(day<46)firstTab.put(address(6,160,N,b,1),b,parent);
        purchase();return;
    }
    use(b);
    auto &t=at(x,y);
    b.kick&=127;
    if(q==N&&b.d>=0&&(t.can1[0]||t.can1[1]))b.kick|=128;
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
            if((q==F||q==R)&&y>py&&y<=py+6){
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

constexpr char entryType='P';
void launch(){
    Sky u{};u.either();src->put(address(6,160,N,u,0),u,0);
}
struct Receipt{int date,xx,h,q;Sky a;};
static_assert(sizeof(Receipt)==64);
vector<Receipt> dataQ[160];
unsigned countQ=0;
void loadQ(string path){
    ifstream file(path+".arm",ios::binary);req(file.good(),"missing");
    constexpr int before[][5]={
    {105,1128,1135,2012,510},
    {105,1128,1135,2014,620},
    {106,1128,1135,2015,650},
    {109,1128,1135,2016,705},
    {105,1136,1169,2013,465},
    {107,1136,1169,2014,512},
    {105,1170,1189,2013,415},
    {107,1190,1199,2012,375},
    {109,1200,1210,2012,325},
    {109,1170,1199,2013,438},
    {106,1136,1141,2013,509},
    {106,1188,1195,2012,371},
    {110,1128,1137,2020,917},
    {110,1138,1157,2017,766},
    {110,1158,1187,2015,626},
    {110,1188,1197,2014,600},
    {110,1198,1207,2012,433},
    {110,1208,1210,2012,365},
    {111,1128,1137,2020,961},
    {111,1138,1157,2017,773},
    {111,1158,1187,2015,630},
    {111,1188,1197,2014,600},
    {111,1198,1207,2012,433},
    {111,1208,1210,2012,365},
    {113,1128,1137,2022,1046},
    {113,1138,1157,2018,822},
    {113,1158,1187,2015,634},
    {113,1188,1197,2014,600},
    {113,1198,1207,2012,433},
    {113,1208,1210,2012,365},
    {115,1128,1137,2023,1120},
    {115,1138,1157,2019,878},
    {115,1158,1187,2016,677},
    {115,1188,1197,2014,600},
    {115,1198,1207,2012,456},
    {115,1208,1210,2012,365},
    {137,1128,1210,2023,1132},
    {119,1128,1137,2023,1124},
    {119,1138,1157,2023,1084},
    {119,1158,1167,2020,936},
    {119,1168,1177,2019,878},
    {119,1178,1187,2018,791},
    {119,1188,1197,2015,658},
    {119,1198,1207,2014,567},
    {119,1208,1210,2013,501}};
    Receipt z{};
    while(file.read((char*)&z,sizeof(z))){
        const int h=z.h,xx=z.xx,q=z.q;
        req(z.date>0&&z.date<179&&h>=1128&&h<=1210&&xx>=2012&&xx<=2035&&q>=0&&q<=L,"field");
        req(!z.a.wr[0],"audit");if(z.date>=151)continue;
        req(q==N||q==B||q==R||q==S||q==D,"mode");
        const Sky a=z.a;
        int16_t keep[200];fill(begin(keep),end(keep),-1);
        for(auto &offer:before){
            if(h<offer[1]||h>offer[2]||xx>offer[3])continue;
            int t=max(offer[0],z.date);
            int m=min(offer[4]*XS,int(a.r)+XS);
            keep[t]=max<int>(keep[t],m);
        }
        int already=-1;
        for(int t=max(105,z.date);t<min(179,151);++t)if(keep[t]>already){
            Receipt p=z;p.date=t;
            Sky &b=p.a;
            b.r=keep[t];b.l=min(0,int(b.l)+XS);
            if(b.r+b.l<0)continue;
            already=keep[t];
            b.zap();b.zeroX();b.zeroY();b.grace=b.ground=b.kick=0;
            b.charged=1;b.hop=1;b.either();if(h>1205)b.shortOnly();
            req(!b.high,"no supers");
            int rise=q==N?120:q==B?170:0;
            b.u=cl(int(b.u)+YS,rise*YS);
            b.d=cl(int(b.d)+YS,240*YS);
            if(q==B)b.d=cl(b.d,-169*YS);
            if(q==S)b.u=cl(b.u,-169*YS);
            if(b.u+b.d<0)continue;
            if(0>=1){
                b.attack=b.extra=b.i2=18;b.jump=b.half=11;b.refund=12;
                if(q==N)b.clk=12;
            }
            if(t<=117){
                p.date=max(t,111);
                for(int low=max(0,-int(b.l));low<=int(b.r);low+=504){
                    auto sub=p;
                    sub.a.l=-low;sub.a.r=min(int(b.r),low+504);
                    dataQ[p.date-104].push_back(sub);
                    ++countQ;
                }
            }
        }
    }
    req(file.eof()&&!file.gcount()&&countQ>0,"length");
}
void purchase(){
    for(const auto &p:dataQ[day]){
        blank=false;
        const int x=p.xx-1960,y=1392-p.h;
        req(!rock(x,y),"arrival");
        req(p.date==int(day)+104,"payment date");
        auto &h=pricesF[day];
        req(!trackF,"nested");
        unsigned i=h.links.size();
        trackF=true;bank(x,y,p.q,p.a);trackF=false;
        h.v.push_back({i,unsigned(h.links.size()-i)});
    }

}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    diskPP=string(argv[1])+".row";stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    baseF=argv[1];loadQ(argv[1]);
    Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    for(day=1;day<=stopAt;day++){
        if(history)record();
        drive();if(recordArcs)stashP(day);
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
