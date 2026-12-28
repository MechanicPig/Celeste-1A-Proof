# switchback · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Switchback.lean](Switchback.lean)

- [bend.cpp](#src-bend-cpp)
- [check_switchback.py](#src-check-switchback-py)
- [drive.py](#src-drive-py)
- [local_cut.py](#src-local-cut-py)
- [makefold.py](#src-makefold-py)
- [price.py](#src-price-py)
- [search.py](#src-search-py)
- [shaft.py](#src-shaft-py)

<a id="src-bend-cpp"></a>
## bend.cpp

[回到本节](README.md)

~~~~~~cpp
// Switchback 10a. Based on Viaduct. A deadline certificate, not a forward player simulator.
// All movement resources are upper bounds. Take independent maxima,
// including for the four possible remaining checks of an old impact.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <memory>
#include <vector>
#include <smmintrin.h>
using namespace std;
static void ask(bool c,const char* s){if(!c){cerr<<s<<'\n';exit(4);}}
constexpr int W=352,Y=272,N=W*Y,Y0=-2440,INF=32767;
enum Phase{Free,Cast,North,Slant,Other,Jump};
constexpr int Count=43+7*12;
bool undashed(int q){return q==Free||q>=Jump;}
int code(int q,int clk){
    if(q>=Jump)return 43+12*(q-Jump)+clk-1;
    return q==Free?clk-1:q==Cast?12:13+10*(q-North)+clk-2;
}
int kind(int k){
    if(k>=43)return Jump+(k-43)/12;
    return k<12?Free:k==12?Cast:North+(k-13)/10;
}
constexpr int idx(int x,int f,int q=0){return x+W*f+N*q;}
constexpr int budget(int u){return u>24000?INF:u;}
constexpr int boost(int u){return budget((1201*u+999)/1000);}
constexpr int dist(int u){return u>24000?1000*(W+2):(1000*u+59)/60+2;}
struct alignas(16) A {
    // clk=1+min(11,updates since dash). n=remaining possible fast moves.
    uint16_t r,l,rx,lx,up,clk,grace,n;
    uint16_t sr[4],sl[4]; uint16_t down,stock,air,attack,fall,p1,p2,p3;
    void putR(int v){for(auto& b:sr)b=max(v,int(b));}
    void putL(int v){for(auto& b:sl)b=max(v,int(b));}
    void pass(bool R,bool L){
        for(int i=0;i<3;i++){sr[i]=R?sr[i+1]:0;sl[i]=L?sl[i+1]:0;}
        sr[3]=sl[3]=0;
    }
    void clear(){for(int i=0;i<4;i++)sr[i]=sl[i]=0;}
    bool join(A a){
        struct Pair{__m128i x,y,z;};
        auto t=bit_cast<Pair>(*this),s=bit_cast<Pair>(a);
        Pair u{_mm_max_epu16(t.x,s.x),_mm_max_epu16(t.y,s.y),_mm_max_epu16(t.z,s.z)};
        auto b=_mm_or_si128(_mm_xor_si128(u.x,t.x),_mm_xor_si128(u.y,t.y));
        b=_mm_or_si128(b,_mm_xor_si128(u.z,t.z));
        if(_mm_testz_si128(b,b))return false;
        *this=bit_cast<A>(u);return true;
    }
    bool under(A b)const{return !b.join(*this);}
};
static_assert(sizeof(A)==48);
static ostream& operator<<(ostream& o,A a){
    for(auto v:bit_cast<array<uint16_t,24>>(a))o<<' '<<v;
    return o;
}
struct Stage{
    vector<A> v;vector<int> todo,seen;vector<char> mark;
    uint64_t visits=0,tries=0,raised=0;
    Stage():v(N*Count),mark(N*Count){}
    void add(int k,A a){
        tries++;
        bool fresh=!v[k].clk;
        if(!v[k].join(a))return;
        raised++;
        if(fresh)seen.push_back(k);
        if(!mark[k]){mark[k]=1;todo.push_back(k);}
    }
    void reset(){
        for(int k:seen){mark[k]=0;v[k]={};}
        todo.clear();seen.clear();
    }
    template<class F> void map(bool full,F apply){
        auto &s=full?seen:todo;
        visits+=s.size();
        for(int k:s){mark[k]=0;apply(k%W,k/W%Y,kind(k/N),v[k]);}
        todo.clear();
    }
    uint64_t digest()const{
        uint64_t h=0x959e47;
        for(int i=0;i<int(v.size());i++)if(v[i].clk){
            h=(h^i)*0x100000001b3ULL;
            for(auto b:bit_cast<array<uint64_t,6>>(v[i]))h=(h^b)*0x100000001b3ULL;
        }
        return h;
    }
};
struct Cell{
    bool rock=false,high=false,bl=false,br=false,ml=false,mr=false;
    bool west=false,east=false,base=false,snap=false,plate=false,slip=false;
    bool hazard=false;
    int a=0,b=0,bar=0;
    unsigned corner=0,corrL=0,corrR=0;
};
struct Board{int x,y,w;};
struct Map{
    vector<Board> boards;
    string fg[Y/8];
    void get(istream& in){
        int n=-1;in>>n;ask(0<=n&&n<=4,"boards");
        boards.resize(n);
        for(auto&b:boards)in>>b.x>>b.y>>b.w;
        for(auto&s:fg){in>>s;ask(s.size()==W/8,"row");}
    }
    bool rock(int x,int y,int h)const{
        for(int j=(y-h)/8;j<=(y-1)/8;j++)
            for(int i=(x-4)/8;i<=(x+3)/8;i++)
                if(fg[j][i]=='1')return true;
        return false;
    }
};
struct Machine{
    Map geo;
    vector<Cell> z;
    Stage src,prep,mid;
    int lane,mode,x0,L,R,top,bot,age=0;
    bool full,paid=false;int hint=0;
    int deadline=999;
    vector<unsigned char> h;
    uint64_t cut=0;
    void retro(){
        // Reverse reachability in a larger graph, independently of
        // velocities. Arbitrary run along any row reached by pre-snap;
        // then independent +/-5 pixels in each axis. 2D prefix sums.
        h.assign(N,255);
        vector<int> sum(N);
        for(int y=top-5;y<=bot+9;y++)for(int x=L-5;x<=R+5;x++)
            if(x+x0<=3744||y<=top)h[idx(x,y)]=0;
        for(int d=1;d<100;d++){
            bool change=false;
            for(int y=1;y<Y;y++)for(int x=1;x<W;x++)
                sum[idx(x,y)]=sum[idx(x-1,y)]+sum[idx(x,y-1)]-sum[idx(x-1,y-1)]+(h[idx(x,y)]<d);
            for(int y=top+1;y<=bot;y++)for(int x=L;x<=R;x++){
                if(c(x,y).rock||h[idx(x,y)]<255)continue;
                int above=2;
                for(auto b:geo.boards)if(y>b.y&&y<=b.y+6)above=max(above,y-b.y);
                for(int f=y-above;f<=y+3;f++){
                    int lo=x-2,hi=x+2;
                    for(int i=x-2;i<=x+2;i++)if(!c(i,f).rock){
                        lo=min(lo,c(i,f).a);hi=max(hi,c(i,f).b);
                    }
                    lo=max(1,lo-5);hi=min(W-1,hi+5);
                    if(sum[idx(hi,f+5)]-sum[idx(hi,f-6)]-sum[idx(lo-1,f+5)]+sum[idx(lo-1,f-6)]){
                        h[idx(x,y)]=d;change=true;break;
                    }
                }
            }
            if(!change)break;
        }
    }
    // Data for independent prefix tests. Climb starts are submitted
    // after consuming the whole source, never during its iteration.
    vector<pair<int,A>> delayed;
    Cell& c(int x,int y){return z[idx(x,y)];}
    bool floor(int x,int y)const{
        if(geo.rock(x,y+1,6))return true;
        for(auto b:geo.boards)if(y==b.y&&x>b.x-4&&x<b.x+b.w+4)return true;
        return false;
    }
    Machine(Map g,int k,int m):geo(g),z(N),lane(k),mode(m){
        full=mode&1;
        x0=3664;L=3676-x0;R=3988-x0;
        top=-2411-Y0;bot=-2192-Y0;
        for(auto &b:geo.boards){b.x-=x0;b.y-=Y0;}
        for(int f=10;f<=Y-5;f++){
            for(int x=L-7;x<=R;x++){
                auto &a=c(x,f);
                a.rock=geo.rock(x,f,6);
                a.high=geo.rock(x,f,11);
                a.bl=geo.rock(x-1,f,6);a.br=geo.rock(x+1,f,6);
                a.ml=geo.rock(x-1,f,11);a.mr=geo.rock(x+1,f,11);
                a.a=(x==L-7||a.bl)?x:c(x-1,f).a;
                a.base=floor(x,f)||a.high;
                int X=x+x0,F=f+Y0;
                a.hazard=(F==-2344&&X>=3877&&X<=3899)||(F==-2336&&X>=3861&&X<=3883)||
                   (F==-2328&&X>=3845&&X<=3867)||(F==-2320&&X>=3813&&X<=3835)||
                   (F==-2296&&X>=3781&&X<=3819)||(F==-2240&&X>=3957&&X<=3987)||
                   (F==-2224&&((X>=3701&&X<=3715)||(X>=3749&&X<=3795)))||
                   (F==-2216&&X>=3709&&X<=3755)||(F==-2208&&X>=3917&&X<=3963)||
                   (F==-2200&&X>=3853&&X<=3923);
                if(a.hazard&&!(mode&512))a.base=false;
                for(int k=1;k<=5;k++){
                    a.west|=geo.rock(x-k,f,11);
                    a.east|=geo.rock(x+k,f,11);
                }
                for(auto b:geo.boards)if(x>b.x-4&&x<b.x+b.w+4&&b.y<f&&f<=b.y+16){
                    a.plate=true;
                    a.bar=f<=b.y+6?f-b.y:1;
                }
                for(int k=0;k<=3;k++)a.snap|=floor(x,f+k)||geo.rock(x,f+k,11);
                for(int i=-4;i<=4;i++)if(i!=0)
                    for(int s:{f-1,f})
                        if((floor(x,s)||geo.rock(x,s,11))&&!geo.rock(x+i,s+1,6))a.slip=true;
                if(mode&512)a.slip=floor(x,f)||floor(x,f-1)||a.high;
                for(int h:{6,11}){
                    if(geo.rock(x,f,h)&&!geo.rock(x,f+1,h))
                        for(int s:{-1,1})for(int j=1;j<=5;j++)if(!geo.rock(x+s*j,f,h)){
                            a.corner|=1u<<(5+s*j);break;
                        }
                    // H collision at (x,f). Preserve full speed for a
                    // horizontal correction, even if the V lift fails.
                    if(!geo.rock(x,f,h))for(int s:{-1,1})if(geo.rock(x+s,f,h)){
                        for(int u:{-1,1})for(int j=1;j<=4;j++){
                            int y=f+u*j;
                            if(geo.rock(x+s,y,h)||!geo.rock(x+s,y-u,h))continue;
                            for(int b=0;b<=j;b++)
                                (s<0?a.corrL:a.corrR)|=1u<<(4+u*b);
                        }
                    }
                }
            }
            for(int x=R;x>=L-7;x--)c(x,f).b=(x==R||c(x,f).br)?x:c(x+1,f).b;
        }
    }
    void done(int x,int y,int q,A a){
        ask(x>=L&&x<=R,"horizontal range");
        if(y>bot||c(x,y).rock)return;
        if(y<=top){paid=true;hint|=1;return;}
        if(c(x,y).hazard&&(q==Cast||q==Other)&&!(mode&512))return;
        if(q>=Jump&&(c(x,y-1).high||(mode&1024)))q=Free;
        if(x+x0<=3744){paid=true;hint|=16;return;}
        if((mode&32)||(abs(x+x0-3928)<=16&&abs(y+Y0+2320)<=22))a.stock=1;
        if(mode&64)a.air=19;
        if(mode&128)a.fall=240;
        if(mode&2048)a.down=1000;
        if(x+x0<=3828&&y+Y0<=-2339&&!(hint&8))sc(8);
        if(y+Y0<=-2343&&!(hint&4))sc(4);
        src.add(idx(x,y,code(q,a.clk)),a);
    }
    void sc(int b){
        hint|=b;
        cerr<<"gate "<<b<<" at "<<age<<endl;
    }
    void rise(int x,int f,int q,A p){
        int gain=q==North?4001:q==Slant?2830:q==Free?(p.air?2667:2001):q>=Jump?1751:0;
        int u=gain+p.up;
        int d=p.down+((q==Other||q==Free)?(1000*p.fall+59)/60+2:0);
        int low=f-u/1000,high=f+d/1000;
        for(int j=low;j<=high;j++){
            A v=p;v.up=min(1000,u+(j-f)*1000);
            v.down=min(1000,d+(f-j)*1000);
            auto &a=c(x,j);
            if(j==f&&c(x,j-1).high)v.down=max(500,int(v.down));
            if(j>=f&&(a.base||a.high||a.slip))v.down=max(500,int(v.down));
            if(j<f&&a.corner){
                A b=v;b.up=max(500,int(v.up));b.down=1000;
                for(unsigned r=a.corner;r;r&=r-1)
                    done(x+countr_zero(r)-5,j,q,b);
            }
            if(j>=f&&q==Other&&a.slip){
                v.rx=v.lx=v.down=1000;v.up=max(500,int(v.up));
                for(int i=x-4;i<=x+4;i++)done(i,j,q,v);
            }else if(!a.rock)done(x,j,q,v);
        }
    }
    void correction(int x,int f,int s,unsigned bands,A a){
        if(s<0)a.r=0;else a.l=0;
        a.rx=a.lx=a.up=a.down=1000;
        for(;bands;bands&=bands-1){
            int y=f+countr_zero(bands)-4;
            done(x,y,Other,a);done(x+s,y,Other,a);
        }
    }
    void sweep(int x,int f,int q,A p){
        int m=code(q,p.clk);
        if(q==Cast||q==North){mid.add(idx(x,f,m),p);return;}
        auto &a=c(x,f);
        int el=p.lx+dist(p.l),er=p.rx+dist(p.r);
        if(mode&4)el=er=1000*W;
        int left=max(a.a,x-el/1000),right=min(a.b,x+er/1000);
        ask(left>=L&&right<=R,"sweep range");
        for(int i=left;i<=right;i++){
            auto &b=c(i,f);int e=i-x;
            A v=p;
            // A reversal after the signed bank check is small once the
            // horizontal lift has expired. Keep arbitrary displacements
            // THROUGH read five and do not enable the sign veto until 11.
            if(age>((mode&8192)?10:5)&&!(mode&256)){
                if(e < -6)for(auto& t:v.sr)t=0;
                if(e > 6)for(auto& t:v.sl)t=0;
            }
            v.rx=min(1000,er-e*1000);v.lx=min(1000,el+e*1000);
            v.r=e<0?0:min(int(p.r),73*(1+e));
            v.l=e>0?0:min(int(p.l),73*(1-e));
            if(e>=0&&b.mr){
                v.putR(p.r);v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((q==Other||q==Slant)&&!b.br)v.r=p.r;
                if(q==Other&&b.corrR){A h=v;h.r=p.r;correction(i,f,1,b.corrR,h);}
            }
            if(e<=0&&b.ml){
                v.putL(p.l);v.rx=max(500,int(v.rx));v.lx=max(500,int(v.lx));
                if((q==Other||q==Slant)&&!b.bl)v.l=p.l;
                if(q==Other&&b.corrL){A h=v;h.l=p.l;correction(i,f,-1,b.corrL,h);}
            }
            if((mode&8))v.clear();
            if(!(mode&16)&&age>10){
                if(e<0&&!b.ml)for(auto& t:v.sr)t=min<int>(205,t);
                if(e>0&&!b.mr)for(auto& t:v.sl)t=min<int>(205,t);
            }
            mid.add(idx(i,f,m),v);
        }
    }
    void plan(int x,int f,int q,A p){
        if(!lane&&age<=5&&q!=North&&!(mode&4096)){p.r=p.l=INF;p.rx=p.lx=1000;}
        q=code(q,p.clk);
        auto &a=c(x,f);
        if(a.plate||a.snap)p.down=1000;
        if(a.plate)p.up=1000;
        if(a.snap)p.up=max(500,int(p.up));
        prep.add(idx(x,f,q),p);
        if(a.snap)for(int i=1;i<=3;i++){
            if(c(x,f+i).rock)break;
            A v=p;v.up=1000;prep.add(idx(x,f+i,q),v);
        }
        if(a.plate)for(int i=1;i<=a.bar;i++){
            if(c(x,f-i).rock)break;
            A v=p;v.up=1000;prep.add(idx(x,f-i,q),v);
        }
    }
    void act(int x,int f,int q,A a){
        auto& b=c(x,f);
        A v=a;
        // Wall offer under the shortest possible body. Retaining a
        // record is also allowed for the taller body.
        if(!b.br)v.r=max(a.r,a.sr[0]);
        if(!b.bl)v.l=max(a.l,a.sl[0]);
        v.pass(b.mr,b.ml);
        v.clk=min(12,a.clk+1);
        v.grace=b.base&&q<Jump?5:max(0,a.grace-1);
        v.n=0;
        v.air=max(0,a.air-1);v.attack=max(0,a.attack-1);
        v.fall=min(240,int(a.fall)+16);
        if(b.base&&q<Jump&&a.clk>=6)v.stock=1;
        bool grace=(b.base&&q<Jump)||a.grace;
        // Actual F0. No moving or fresh attack on this step.
        if(undashed(q)&&a.clk>=12&&v.stock){
            A z=v;z.clk=1;z.n=10;z.clear();z.stock=0;z.attack=z.fall=0;
            z.r=max(157,int(v.r));z.l=max(157,int(v.l));
            plan(x,f,Cast,z);
        }
        if(q==Cast){
            A s=v;s.clear();s.n=9;s.fall=0;
            s.r=max(170,int(a.r));s.l=max(170,int(a.l));
            plan(x,f,Slant,s);
            s.r=max(240,boost(a.r));s.l=max(240,boost(a.l));
            s.fall=240;plan(x,f,Other,s);
            s.r=s.l=0;s.fall=0;s.attack=17;
            plan(x,f,North,s);
            v.l=v.r=0;
        }else if(!undashed(q)&&a.n){
            A s=v;s.n=a.n-1;
            plan(x,f,q,s);
            if(q==Slant)plan(x,f,Other,s);
        }
        // A fast ordinary continuation of an unspent dash needs a
        // real jump. Natural downward ends can keep their speed.
        A k=v;
        bool coast=undashed(q)||(q==Other&&!a.n);
        k.r=coast?budget(max(205,int(v.r)-(undashed(q)?4:0))):205;
        k.l=coast?budget(max(205,int(v.l)-(undashed(q)?4:0))):205;
        plan(x,f,q>=Jump&&q<Jump+6?q+1:Free,k);
        if(grace||b.east||b.west||b.plate){
            A j=k;j.grace=0;j.fall=j.air=j.attack=0;
            int seed=!undashed(q)&&grace?260:205;
            j.r=budget(max(seed,int(v.r)-(undashed(q)?4:0)+((grace||b.east||b.plate)?49:0)));
            j.l=budget(max(seed,int(v.l)-(undashed(q)?4:0)+((grace||b.west||b.plate)?49:0)));
            plan(x,f,Jump,j);
            if(seed==260){j.r=j.l=325;plan(x,f,Jump+3,j);}
            // The -160 jump resets speed. An ordinary walljump can
            // replace a jump while its upward lock is still running.
            j.r=j.l=205;if(a.attack)j.air=18;plan(x,f,Free,j);
        }
        if(q==Free){
            // Pre-climb adjustment: no H speed, no upward main
            // motion. Also allow the board pixel and a downward fall.
            for(int i=0;i<=2;i++){
                auto& e=c(x,f-i);
                if(e.rock)break;
                if(!(e.east||e.west))continue;
                A j=v;j.rx=j.lx=j.up=j.down=1000;j.r=j.l=0;j.clear();
                for(int dx=-2;dx<=2;dx++)if(!c(x+dx,f-i).rock){
                    int bottom=f-i+5;
                    for(int y=f-i-1;y<=bottom;y++)
                        delayed.emplace_back(idx(x+dx,y),j);
                }
            }
            if(b.high){
                A j=v;j.rx=j.lx=j.down=1000;j.r=j.l=205;
                for(int i:{-1,1})if(!c(x+i,f).rock)plan(x+i,f,Free,j);
            }
        }
    }
    void advance(){
        age++;
        src.map(full,[&](int x,int f,int q,A p){if(!(mode&2)&&age+h[idx(x,f)]>deadline+1){cut++;return;}act(x,f,q,p);});
        for(auto &[key,a]:delayed)done(key%W,key/W,Free,a);
        delayed.clear();
        prep.map(full,[&](int x,int f,int q,A p){sweep(x,f,q,p);});
        mid.map(full,[&](int x,int f,int q,A p){rise(x,f,q,p);});
    }
    void init(){
        A b{};
        b.rx=b.lx=b.up=b.down=500;b.stock=1;b.attack=lane?0:17;
        b.clk=lane?12:1;
        if(lane==0){
            if(!(mode&8)){b.putR(INF);b.putL(INF);}
            for(int x=3812;x<=3828;x++)done(x-x0,-2197-Y0,Free,b);
        }else{
            done(3824-x0,-2216-Y0,Free,b);
        }
    }
    void check(istream& in){
        retro();int t,x,f,q,n=0,prev=-1,last=-1;A old{};
        while(in>>t>>x>>f>>q){
            array<uint16_t,24> fields{};
            for(auto& v:fields)ask(bool(in>>v),"sample");
            A a=bit_cast<A>(fields);
            int k=idx(x-x0,f-Y0,code(q,a.clk));
            bool finish=f-Y0<=top||x<=3744;
            ask(finish||(x-x0>=L&&f-Y0<=bot&&f-Y0>=top&&!c(x-x0,f-Y0).rock),"sample boundary");
            paid=false;hint=0;
            if(!t){age=0;init();}
            else{
                ask(prev>=0&&last+1==t,"trace gap");
                src.add(prev,old);advance();
            }
            if(finish?!paid:!a.under(src.v[k])){
                cerr<<"miss check="<<n<<" t="<<t<<" x="<<x<<" y="<<f<<" q="<<q<<" from "<<prev%W+x0<<","<<prev/W%Y+Y0<<","<<(prev<0?-1:kind(prev/N))<<"\nold"<<old<<"\nneed"<<a;
                if(!finish)cerr<<"\nhave"<<src.v[k];
                cerr<<endl;exit(5);
            }
            src.reset();prep.reset();mid.reset();n++;
            prev=finish?-1:k;last=t;old=a;
        }
        cout<<lane<<" "<<n<<endl;
    }
    void run(int limit){
        deadline=limit;retro();init();
        while(!paid&&age<limit){
            advance();
            if(age%20==0)cerr<<age<<" active "<<src.seen.size()<<" visits "<<src.visits<<endl;
        }
        cerr<<"pruned "<<cut<<" lower "<<int(h[idx(3815-x0,-2197-Y0)])<<endl;
        cout<<lane<<" "<<mode<<" "<<age<<" "<<hint;
        for(Stage*s:{&src,&prep,&mid})cout<<" "<<s->visits<<" "<<s->tries<<" "<<s->seen.size()<<" "<<s->digest();
        cout<<endl;
    }
};
int main(int argc,char**argv){
    ask(argc==5||argc==6,"span file lane mode limit [samples]");
    ifstream in(argv[1]);Map a;a.get(in);
    int lane=atoi(argv[2]);
    auto g=make_unique<Machine>(a,lane,atoi(argv[3]));
    if(argc==6){ifstream s(argv[5]);g->check(s);}else g->run(atoi(argv[4]));
}
~~~~~~

<a id="src-check-switchback-py"></a>
## check_switchback.py

[回到本节](README.md)

~~~~~~python
"""Assemble the all-route bound, read-only by default. Full grid costs
are reproduced by search.py, not a target list or success cache."""
from makefold import *
import json,sys,argparse,subprocess,copy,tempfile
import drive,search,price,shaft,meter
def logic():
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    k=subprocess.run([exe,'-DwarningAsError=true',D/'Switchback.lean'],capture_output=True,text=True,timeout=80)
    a=k.stdout.splitlines()
    names='frontier trim twoHalves room age expire charge bill rangeCut clamp merge prefixCost'.split()
    need(k.returncode==0 and not k.stderr and len(a)==len(names) and not any(s in k.stdout for s in ('sorryAx','ofReduceBool'))
         and all("'Switchback."+n+"'" in s for n,s in zip(names,a)),('lean mismatch',a))
    return a
def inputs():
    saved=read(D/'layers.json')
    need(search.start(saved,'index')==saved,'changed source or physical control')
    m=read(P/'isthmus/certificate.json')
    need(meter.control()==m['films'],'reference camera controls')
    return saved
def inject(r,a,F,rows,v,fee):
    tests=[]
    def deny(name,fn,reason):
        try:fn()
        except ValueError as e:need(reason in str(e),('other error',e,reason))
        else:raise ValueError('accepted '+name)
        tests.append(name)
    deny('open east',lambda:shaft.check(r,a,F-{(497,-285),(498,-285)}),'curtain')
    deny('higher mouth',lambda:shaft.check(r,a,F-{(467,-285)}),'portal range')
    # The first attempted fault injection (-296) hit AIR, not the
    # overhang. Require the old void and the original rock above it.
    need((466,-296) not in F and (466,-297) in F,'lost roof mutation')
    deny('remove final ceiling',lambda:shaft.check(r,a,F-{(466,-297)}),'recharge')
    q=copy.deepcopy(rows);q['rise']['flags'][3]|=16
    deny('entry on 69',lambda:search.compare(q),'wrong cutoff')
    q=copy.deepcopy(rows);q['rise']['stages'][1][3]+=1
    deny('change a stage',lambda:search.compare(q),'closure drift')
    q=copy.deepcopy(rows);q['armed']['stages'][2][0]+=1
    deny('discard original grant',lambda:search.compare(q),'reversal control drift')
    deny('two fast pulses',lambda:shaft.confirm(shaft.envelope(gift=True)),'tail price')
    deny('old foot bound',lambda:shaft.confirm(shaft.envelope(46*shaft.S+shaft.S//2)),'tail price')
    g=price.cert('landmarks')['projection'];g['7'].append('8b')
    deny('earlier 9b',lambda:price.clocks(g,price.cert('isthmus')),'earlier inlet')
    deny('extend guard',lambda:price.guard(fee['camera'],[1690,1817]),'body ceilings')
    return tests
def audit():
    m,r,at,F=atlas()
    z=inputs()
    q=price.links();p=shaft.physics();g=shaft.check(r,at,F);v=shaft.tail();k=logic()
    b=price.quote(z['layers'],v)
    tests=inject(r,at,F,z['layers'],v,b)
    # Separate interpreter so the two historical module trees cannot
    # accidentally substitute one another's room constants.
    u=subprocess.run([sys.executable,D/'local_cut.py'],capture_output=True,text=True,timeout=70)
    need(u.returncode==0,u.stderr)
    case=json.loads(u.stdout)
    extra=price.local_guard(b,case)
    return dict(files={n:sh(D/n)for n in ('bend.cpp','makefold.py','drive.py','search.py','layers.json',
                  'shaft.py','price.py','local_cut.py','Switchback.lean','check_switchback.py')},
           parents=q,physics=p,geometry=g,tail=v,lean=k,failures=tests,bill=b,
           observedCut=case,local=extra,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    z=p.parse_args()
    d=audit()
    obj=json.dumps(d,indent=1,ensure_ascii=False)+'\n'
    f=D/'certificate.json'
    if z.write:f.write_bytes(obj.encode())
    need(read(f)==json.loads(obj),'different certificate')
    print({k:v for k,v in d['bill'].items() if k not in ('camera','formal')},len(d['failures']))
~~~~~~

<a id="src-drive-py"></a>
## drive.py

[回到本节](README.md)

~~~~~~python
"""Falsification, not state injection. Dynamic measurements never give upper bounds."""
from makefold import *
import meter,tracks,subprocess,math,tempfile,json
film=meter.film
def point(p,t,F,old=None):
    a=tracks.point(p,t,F,old)
    x,y=a[1:3]
    # tracks.point clears the lock near the unrelated 6-room upper clamp.
    # Reconstruct the lock before testing 10a geometry.
    if p['StateMachine.State']!=2:
        q=0
        if t and not p['AutoJump'] and p['varJumpTimer']==.2 and p['Speed'][1] in (-105,-52.5):
            q=5 if p['Speed'][1]==-105 else 8
        elif old and 5<=old[3]<11 and p['Speed'][1]>=-105:q=old[3]+1
        if q>=5 and box(x-4,y-12,8,11)&F:q=0
        a[3]=q
    s=int(p['Dashes'])
    attack=math.ceil(max(0,p['dashAttackTimer'])*60)if p['DashDir']==[0,-1] else 0
    fall=math.ceil(max(0,p['Speed'][1]))
    oy=p['movementCounter'][1]
    hot=math.ceil(max(0,p['varJumpTimer'])*60)+3 if p['varJumpSpeed']==-160 and p['varJumpTimer']>0 else 0
    if p['StateMachine.State']!=2 and p['Speed'][1]<-120:
        hot=max(hot,math.ceil((-p['Speed'][1]-120)/15)+1)
    return a+[math.ceil(1000*(.5+oy)),s,hot,attack,fall,0,0,0]
def probes(F,folder):
    path=film.D/'10a.state'
    root=tracks.player(read(path))
    w=film.ROW[15]
    need(w==read(film.D/'10a.plan')['inputs'] and root['Position']==[3815,-2197],'start')
    tape=film.sim.expand(w)
    movie,=film.runs([dict(inputs=film.join(film.ROW),time=True,stop_on_room=False)])
    n=read(path)['frame']
    entries=[i for i,k,d in movie['events'] if k=='entered'and d=='10a']
    off=n-read(film.START)['frame']
    need(entries==[n]and movie['times'][off-1]==2072*170000 and movie['time']==2887*170000 and
         movie['events'][-1][1:]==['cutscene','end_city'],'formal path')
    keys={};tests=[]
    def add(i,seq):
        t=tape[:i]+film.sim.expand(seq)if seq else tape[:i]
        lst=[]
        for j in range(1,len(t)+1):
            w=tuple(film.sim.compress(t[:j]))
            if w not in keys:keys[w]=len(keys)
            lst.append(keys[w])
        tests.append([i,seq,lst])
    add(len(tape),[])
    for i in [0,4,10,14,21,28,35,42,51,58,63,68,73,80,88,95,106,113,122,129,135]:
        for t in [['2,R,G,K','1,G,J','6,R,J','5,L,D,X','1,L,J'],['4,R','1,R,G,J','10,R,J'],
          ['5,L,U,X','8,L','6,L,G,K'],['5,R,D,Z','3,R','1,R,J','1,R,X','5,R,D'],
          ['6,L','1,L,J','6,L,J','5,D,X'],['5,R,U,X','1,G,J','1,R,G,K','6,R,K'],
          ['5,U,X','2','1,R,J','10,R,J'],['1,L,G,K','1,G,J','8,L,J','7,D'],
          ['4','4,R','1,L,G,J','1,L,G,K','8,L,K'],['5,L,X','10,L','5,L,D']]:
            add(i,t)
    queries=[dict(inputs=list(s),player=True,rows='last',time=True,stop_on_room=False)for s in keys]
    req=[dict(state=wslpath(path))]+[dict(batch=queries[i:i+64]) for i in range(0,len(queries),64)]
    rr=[v for d in film.runs(req)[1:] for v in d['results']]
    need(len(rr)==len(keys) and all(v['ok']and not v['warnings']for v in rr),'unverified test')
    allrows=[];unique=set()
    for i,seq,lst in tests:
        rows=[point(root,0,F)]
        for raw,id in enumerate(lst,1):
            v=rr[id]
            t=v['time']//170000
            if not seq:need(v['frames'][-1]==movie['frames'][raw+off-1] and
                          movie['times'][raw+off-1]==(t+2072)*170000,'replay')
            if v['stop']!='done' or v['transitioning']:break
            if t==len(rows)-1:continue
            need(t==len(rows) and v['player']['StateMachine.State']in (0,1,2),'price timing')
            a=point(v['player'],t,F,rows[-1]);rows.append(a)
            if a[1]<=3744:break
        for before,after in zip(rows,rows[1:]):unique.add(tuple(before[1:]+after[1:]))
        allrows.append([i,seq,rows])
    test=folder/'ten.points'
    test.write_bytes((''.join(' '.join(map(str,t))+'\n' for _,_,rows in allrows for t in rows)).encode('ascii'))
    a=allrows[0][-1]
    need(a[-1][1]<=3744,'formal cutoff')
    return allrows,test,dict(full=sh(path),queries=len(keys),cases=len(tests),count=sum(len(q[2])for q in allrows),
        observations=sh(test),formalDeadline=a[-1][0],formalStop=a[-1][1:3],unique=len(unique),
        stores=sum(bool(max(x[11:19]))for x in unique))
def verify(g,p,out,exe,grid,keep=False,mode=0):
    cmd=['wsl.exe','--exec',wslpath(exe),wslpath(grid),'0',str(mode),'0',wslpath(p)]
    v=subprocess.run(cmd,capture_output=True,encoding='utf8',timeout=90)
    if v.returncode:
        ix=int(v.stderr.split('miss check=')[1].split()[0]) if 'miss check='in v.stderr else 0
        for t,seq,r in g:
            if ix<len(r):break
            ix-=len(r)
        z=dict(t=t,seq=seq,at=ix,expected=r[max(ix-2,0):ix+1],error=v.stderr[-520:])
        if keep:
            dest=D/f'miss-{t}-{ix}.json'
            if not dest.exists():dest.write_bytes((json.dumps(z)+'\n').encode())
        raise ValueError(z)
    need([0,out['count']]==list(map(int,v.stdout.split())),'check count')
if __name__=='__main__':
    g,s,o=probes(atlas()[-1],D)
    print(o,flush=True)
    verify(g,s,o,D/'bend',D/'ten.grid',True)
    print('ok')
~~~~~~

<a id="src-local-cut-py"></a>
## local_cut.py

[回到本节](README.md)

~~~~~~python
"""A *prefix* check, no assumption about the best continuation.
Reconstruct one new full-chapter west-first example outside the old table."""
import json,sys,hashlib
from pathlib import Path
QDIR=Path(__file__).resolve().parent
sys.path.insert(0,str(QDIR.parent/'sash'))
from inlet import *
def example():
    book=read(S/'certificate.json')
    need(book['proof']['total']==1419 and all(sh(S/f)==v for f,v in book['files'].items()),'old rule set changed')
    # Do not use HEAD+turn (it never reaches the other room).
    approach=read(S/'western.json')[0][2]
    word=approach[:-7]+['8,L,K','4,R,K','1,L,X','14,U','1,L','2,G,J','40']
    suffix=read(S/'challenges.json')['bridge']['suffix']
    p=HEAD+word
    entry,positive=runs([prior.flight(p),prior.expanded(p+suffix)])
    sig,x=interface(baseline(),entry,p,True)
    need(sig==(3815,'L',0,1,11,0,'-',0) and sig not in directory() and price(entry)==2462,
        'not a fresh class')
    # Underpass requires no active refund; F0 is not this kind either.
    hero=entry['player']
    need(hero['wallBoostTimer']==.18333331 and hero['wallBoostDir']==1 and hero['moveX']==0 and
         hero['wallSpeedRetentionTimer']<=0 and hero['lastLiftSpeed']==hero['currentLiftSpeed']==[0,0]
         and hero['DashDir']==[0,-1] and not hero['StartedDashing'],'outstanding register')
    visits=[[n,entry['times'][t-readframe-1]//170000] for t,k,n in entry['events']if k=='entered'and t>=3032]
    need(visits==[['9b',1968],['10',2126],['9b',2205],['10a',2462]]and
         not any(s=='11z' for _,_,s in entry['events']),'wrong gate')
    n=len(entry['frames']);later=positive['frames'][n:]
    need(positive['frames'][:n]==entry['frames']and positive['stop']=='cutscene' and
         positive['events'][-1][1:]==['cutscene','end_city'] and price(positive)==3302 and len(later)==903,
         'no positive continuation')
    need(later[0][3]==10.833354 and later[1][3]==125.66666,'unread refund')
    return dict(visits=visits,gate=list(sig),westWord=word,sameSuffix=suffix,xPeak=x,
        counters=[hero[n]for n in ('wallSpeedRetentionTimer','wallBoostTimer','moveX','dashAttackTimer')],
        digest=digest([entry['digestPlayer'],entry['digestWorld']]),original=sh(START),engine=sh(EXE),
        parent=sh(S/'certificate.json'),area=price(positive),activeToGo=2886-price(entry),increment=840,
        totalResponse=digest(later))
if __name__=='__main__':print(json.dumps(example(),separators=(',',':')))
~~~~~~

<a id="src-makefold-py"></a>
## makefold.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
P=D.parent;V=P/'viaduct'
sys.path.insert(0,str(V))
import terrain
from terrain import ROOT,need,wslpath,wsl,atlas,box,read,KB,dt,sh
def grid(F,r,folder):
    ls=[]
    b=[(o['x'],o['y'],o['width']) for o in r['10a']['entities'] if o['type']=='jumpThru']
    ls.append(str(len(b)))
    ls.extend(f'{x} {y} {w}'for x,y,w in b)
    for f in range(-2440,-2168,8):ls.append(''.join('1'if (x//8,f//8)in F else'0'for x in range(3664,4016,8)))
    file=folder/'ten.grid'
    file.write_bytes(('\n'.join(ls)+'\n').encode())
    return file
def build(folder,flags=()):
    p=folder/'bend'
    wsl('g++','-std=c++20','-O3','-msse4.1','-Wall','-Wextra','-Werror',*flags,D/'bend.cpp','-o',p,capture=False)
    return p
if __name__=='__main__':
    _,r,_,F=atlas()
    grid(F,r,D)
    build(D)
~~~~~~

<a id="src-price-py"></a>
## price.py

[回到本节](README.md)

~~~~~~python
"""Chapter accounting for the new direct 10a exclusion. No new UB."""
from makefold import *
from fractions import Fraction as Q
import collections
def cert(n):return read(P/n/'certificate.json')
def clocks(g,old):
    # Only use the short-route coverage for an exactly 14-door approach.
    # At 15 the older 37-per-door bill is already adequate.  The free
    # reset to 1 cannot lower an initial shortest route to 9b.
    def shortest(x,y,weight):
        d={x:0}
        for _ in g:
            for a in list(d):
                for b in g[a]+['1']:d[b]=min(d.get(b,10**5),d[a]+(0 if b=='1'else weight(a,b)))
        need(all(d[b]<=d[a]+(0 if b=='1'else weight(a,b)) for a in d for b in g[a]+['1']),'door metric')
        return d[y]
    need(shortest('1','9b',lambda a,b:1)==14,'earlier inlet')
    q=[['1']]
    for _ in range(14):q=[v+[w] for v in q for w in g[v[-1]] if w not in v]
    arrivals=[v for v in q if v[-1]=='9b']
    need(len(arrivals)==4 and old['closures']['walls']==[['6a','6b']] and
         old['closures']['last']==[['6b','6c']] and old['closures']['to9']==[['8b','9']],'front doors')
    short=[v for v in arrivals if v[v.index('6b')-1]=='6a' and
           [v[v.index('6c')+1:v.index('9')+1],'direct',271]in old['paths']['after6c']]
    need(short==['1 2 3 4 3b 5 6 6a 6b 6c 7 8 8b 9 9b'.split()],'new short itinerary')
    known=set(cert('mull')['geometry']['guards']['doorList'])|{'10a:11'}
    def charge(a,b):return 40 if a+':'+b in known else 37
    shortRate=sum(charge(a,b)for a,b in zip(short[0],short[0][1:]))
    front=min(15*37,shortRate)
    stem=charge('9b','10a')
    detour=charge('9b','10')+shortest('10','9b',charge)
    final=shortest('10a','end',charge)
    need([shortRate,front,detour,stem,final]==[557,555,80,40,160],'camera count')
    return dict(possible=arrivals,short=short[0],direct=shortRate,all=front,
                tolls=[front+stem+final,front+detour+stem+final])
def bounds(n,base=900):
    # Keep *negative* and positive horizontal velocity and all old banks
    # in the same absolute envelope up to this finite date.
    s={11:base};hist=[base]
    for t in range(1,n+1):
        z={}
        for i,v in s.items():
            u=(100001*v+99999)//100000+400
            k=min(i+1,11);z[k]=max(z.get(k,0),u)
            if i==11:z[0]=(1201*u+999)//1000
        hist.append(max(z.values()))
        s=z
    return hist
def local_guard(bill,film):
    cuts=bill['knownSignedOnly'];p=film['visits'][-1][1]
    need(p==2462 and p+419<2887 and p+min(bill['afterE'])==2897 and
         film['gate'][4]==11 and film['counters'][0]<=0,'late inlet')
    # A direct bounded observation at the cut, not an assumption that
    # this bound holds at every entry. Even allow a pending down marker
    # plus a fully cooled new cast and ignore all future camera costs.
    h=bounds(575,1201000)
    out=[]
    for n,g in [('E',cuts['firstE']),('W',cuts['firstW']),('film',p)]:
        t=2886-g+20
        need(0<t<len(h) and h[t]*dt+256<2**31-1,'late time range')
        out.append([n,g,t,h[t],int(2**31-1-(h[t]*dt+256))])
    need(h[-1]==8132444843 and all(a<b for a,b in zip(h,h[1:])),'propagation')
    return dict(cutRows=out,preMarkerLimit=1000000,formerly=2881,lowerForExample=2897)
def guard(camera,prices):
    stamps=[g-1-h+20 for g,h in zip(prices,camera['tolls'],strict=True)]
    need(stamps==[954,999],'body ceilings')
    basis=bounds(1001)
    need(all(x<=y for x,y in zip(basis,basis[1:])) and all(basis[n]==p for a,c,n,p in
       cert('mull')['geometry']['guards']['budget']),'velocity mismatch')
    need(max(basis[j]*dt+256 for j in stamps)<2**31-1 and basis[-1]*dt+256>2**31-1,'unsafe signed')
    return dict(dates=stamps,peaks=[basis[k] for k in stamps],
         floorSlack=[int(2**31-1-(basis[k]*dt+256))for k in stamps],failingAt1001=basis[-1])
def links():
    a=cert('portico')
    need(all(sh(P/k/'certificate.json')==v for k,v in a['parents'].items()) and
         all(sh(P/'portico'/k)==v for k,v in a['sources'].items()),'changed fee')
    m=cert('mull')
    need(all(sh(P/'mull'/k)==v for k,v in m['code'].items()) and
         all(sh(P/k)==v for k,v in m['parents'].items()),'changed terminal')
    need([m['bill'][k] for k in ('priceAfterE','priceAfterW','upper')]==[419,540,2887] and
         cert('keystone')['prices']['WtoE']==121 and cert('isthmus')['bill']['post11']==233 and
         cert('passage')['bill']['E'][1:]==[435,484]and cert('passage')['bill']['W'][-1]==567,'terminal price')
    need(cert('ridge')['cleanAdmission']['oldLift']==11 and
         cert('landmarks')['firstFrontiers']['10/10a'][1]['floorX']==[[3812,3828]]and
         cert('landmarks')['firstFrontiers']['10/10a'][1]['readyFloorY']==[-2197,-2197],'entrance')
    need(cert('shaftgate')['wide']['paid']==99,'old transfer')
    return {n:sh(P/n/'certificate.json') for n in ('portico','viaduct','mull','keystone','passage','ridge',
             'isthmus','returngate','turngate','shaftgate','landmarks','arch')} | {
             'end52/'+n:sh(P/'end52'/n) for n in ('README.md','landmark.json','chamber.json')}
def quote(results,v):
    a=cert('portico')['fees']
    need([a['firstFork'],a['firstWestIfWest']]==[1255,1259],'early forks')
    old=cert('isthmus')
    normal=results['straight']['flags'][2]+1
    restart=results['reload']['flags'][2]+1
    need(v['proper']['final']==45 and normal==70 and restart==44,'upright invoices')
    options=[normal+45+40,28+restart+45-2+40,74+102]
    room=min(options)
    # No visit to 11z before E. For the 11z branches the *old*
    # continuation figures suffice.  No integer tightening after 11z.
    afterE=[room+old['bill']['post11']+47,*cert('passage')['bill']['E'][1:]]
    e=min(afterE)
    afterW=[cert('keystone')['prices']['WtoE']+e,cert('passage')['bill']['W'][1]]
    w=min(afterW)
    whole=a['firstFork']+e;west=a['firstWestIfWest']+w
    need([room,e,w,whole,west]==[155,435,556,1690,1815],'unpaid route')
    camera=clocks(cert('landmarks')['projection'],old)
    mech=guard(camera,[whole,west])
    top=read(ROOT/'fork1/race_resume/result.json')
    need([top[k] for k in ['slot','map','side','completed','valid','recorded_from_start','native_ticks_100ns','paid_game_ticks']]
         ==[14,'Celeste/1-ForsakenCity','A',True,True,True,490790000,2887],'formal upper')
    return dict(options=options,room=room,afterE=afterE,afterW=afterW,first=[1255,1259],
        lower=min(whole,west),westLower=west,ms=whole*17,westMs=west*17,
        camera=camera,guard=mech,knownSignedOnly={'firstE':2887-e,'firstW':2887-w},
        upper=2887,formal=sh(ROOT/'fork1/race_resume/result.json'),optimality='open')
~~~~~~

<a id="src-search-py"></a>
## search.py

[回到本节](README.md)

~~~~~~python
"""Price the last full west pass by rejecting the first possible pass.
Full scan and incremental scan; neither uses the optional reverse heuristic.
"""
from makefold import *
import argparse,subprocess,tempfile,drive,json,time
CASES={'straight':(0,3,69),'rise':(0,2,69),'next':(0,2,70),'bare':(0,514,69),
       'reload':(1,3,43),'again':(1,2,43),'armed':(0,8195,69)}
RELEASE={'next','bare','armed'}
def regression(rows):
    # The initial grant of unconstrained reverse motion through day ten
    # MUST reproduce the earlier false release, not just agree on price.
    z=rows['armed']
    need(z['stages']==[[87725446,613482655,2914150,14890724614719823080],
         [89308700,272239080,2944136,13567046137885167922],
         [91499728,2676407450,2996847,11326442454811198634]],'reversal control drift')
def trial(exe,file,k):
    tier=CASES[k]
    cmd=['wsl.exe','--exec','timeout','250',wslpath(exe),wslpath(file),*map(str,tier)]
    v=subprocess.run(cmd,capture_output=True,text=True,timeout=270)
    need(not v.returncode,(k,v.returncode,v.stderr[-650:]))
    a=list(map(int,v.stdout.split()))
    need(len(a)==16 and a[:3]==list(tier) and a[3]&17==(16 if k in RELEASE else 0)
         and 'pruned 0 lower' in v.stderr,(k,a,v.stderr))
    g=[list(map(int,[u[1],u[3]]))for row in v.stderr.splitlines() if (u:=row.split())[0]=='gate']
    print(k,a[:4],a[4],a[6],g,flush=True)
    return dict(case=k,flags=a[:4],stages=[a[i:i+4] for i in range(4,16,4)],gates=g)
def compare(rows):
    for k in CASES:
        r=rows[k]
        need(r['case']==k and r['flags'][:3]==list(CASES[k]) and r['flags'][3]&17==(16 if k in RELEASE else 0),'wrong cutoff')
    regression(rows)
    for a,b in [('straight','rise'),('reload','again')]:
        need(all(p[0]>q[0]>0 and p[1]>q[1]>0 and p[2:]==q[2:] for p,q in zip(rows[a]['stages'],rows[b]['stages'],strict=True)),
             'closure drift')
def examples(exe,file,F,dest):
    rows,trace,res=drive.probes(F,dest)
    drive.verify(rows,trace,res,exe,file)
    try:drive.verify(rows,trace,res,exe,file,mode=8)
    except ValueError as exc:
        b=exc.args[0]
        need(b['at']==5 and 't=5 x=3828 y=-2210' in b['error'] and b['expected'][-1][12:16]==[193]*4,'unrelated fault')
    else:raise ValueError('lost bank not detected')
    print('control receipt',res['formalDeadline'],res['count'],res['unique'],flush=True)
    return dict(probes=res,miss=b)
def start(out,which):
    full=which=='all'
    _,r,_,F=atlas()
    with tempfile.TemporaryDirectory(dir=D) as tmp:
        dest=Path(tmp)
        file=grid(F,r,dest)
        exe=build(dest)
        data={'solver':sh(D/'bend.cpp'),'geometry':sh(file),
              'driver':{n:sh(D/n)for n in ('drive.py','search.py','makefold.py')},
              'reference':{n:sh(V/n)for n in ('tracks.py','terrain.py')}}
        if full:rows={}
        else:
            need(all(out[n]==v for n,v in data.items()),'implementation changed')
            rows=out['layers']
        test=examples(exe,file,F,dest)
        for k in CASES:
            if full or k==which:rows[k]=trial(exe,file,k)
        compare(rows)
        return dict(**data,**test,layers=rows)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--case',choices=[*CASES,'all','index'],default='all')
    a.add_argument('--write',action='store_true')
    opt=a.parse_args()
    target=D/'layers.json'
    need(not opt.write or opt.case=='all','partial build')
    data=start(None if opt.write else read(target),opt.case)
    blob=json.dumps(data,ensure_ascii=False,indent=1)+'\n'
    if opt.write:target.write_bytes(blob.encode())
    need(read(target)==json.loads(blob),'full report mismatch')
    print('verified',opt.case)
~~~~~~

<a id="src-shaft-py"></a>
## shaft.py

[回到本节](README.md)

~~~~~~python
"""Independent interface at the end of the westward full crossing.
Coordinates here (except for prices) are integer feet, or upward distances
in 1/60000 pixels from -2320.  No slat contact is presumed."""
from makefold import *
from fractions import Fraction as Q
SG=P/'shaftgate'
sys.path.insert(0,str(SG))
from turngeom import old_lift,evidence
from lastshaft import adv
from envelope import S,GOAL,step,f32
import meter
def check(r,at,F):
    z=r['10a']
    need([z[t]for t in ('x','y','width','height','spawns')]==[3672,-2416,320,224,[[3824,-2216]]]
         and at['10a']['windPattern']in (None,'None') and
         not any(at['10a'].get(k)for k in ('space','underwater','disableDownTransition')),'10a bounds')
    need({e['type']for e in z['entities']}==set('spikesUp spikesRight jumpThru refill'.split())and
         {e['type']for e in z['triggers']}=={'cameraOffsetTrigger'},'additional motion')
    def clear(x,y,h=6):return not (box(x-4,y-h,8,h)&F)
    # A one-pixel horizontal sweep cannot go beyond the curtain. Both
    # directions expand by 5 across possible final direct head corrections.
    need(all(not clear(x,y) for x in list(range(3670,3692))+list(range(3981,3996))for y in range(-2416,-2183)),'curtain')
    air=[]
    for y in range(-2191,-2183):
        for h in (6,11):
            free=[x for x in range(3670,3996)if clear(x,y,h)]
            need(free==list(range(3812,3829)) and all(clear(x,y+4,h) for x in free)and
                 -2192<=y-h/2+12<-2012,'missed 9b return')
            air.extend(free)
    for y in range(-2416,-2410):
        need([x for x in range(3670,3996)if clear(x,y)]==list(range(3708,3725)),'other roof')
    for h in (6,11):
        for x in range(3733,3748):
            need([y for y in range(-2416,-2191)if clear(x,y,h)]==list(range(-2272+h,-2215)),'portal range')
        # To move from the east to X<=3744 with only a vertical correction,
        # x<=3749 and the old body must fail the upward test at the new y.
        for x in range(3745,3750):
            for y in range(-2416,-2191):
                if not clear(x,y+1,h)or clear(x,y,h):continue
                need(not any(clear(j,y,h)for j in range(x-5,3745)),'pure vertical turn')
    need([e for e in z['entities']if e['type']=='refill']==[dict(type='refill',id=6,x=3928,y=-2320)],'crystal')
    sp=sorted([e['x'],e['y'],e['width']]for e in z['entities']if e['type']=='spikesUp')
    need(sp==[[3704,-2224,8],[3712,-2216,40],[3752,-2224,40],[3784,-2296,32],[3816,-2320,16],
              [3848,-2328,16],[3856,-2200,64],[3864,-2336,16],[3880,-2344,16],[3920,-2208,40],[3960,-2240,24]]
         and all(box(x,f,w,8)<=F for x,f,w in sp),'spike coverage')
    k=read(P/'turngate/certificate.json')
    lift=old_lift(r,F)
    need(lift==k['oldLift'] and lift['optimisticFeet'][7]==-2183 and
         lift['wholeDecrementsEvenGivingEdges']==10,'old source')
    geo=evidence(r,F)
    need(geo==k['geometry']and list(geo['surfaces']['shaft']['refunds'])==['-2320'],'recharge')
    need(geo['surfaces']['shaft']['ceilings']==[-2362,-2357,-2266,-2261]and
         geo['surfaces']['shaft']['slats']==[-2320],'last upward bonuses')
    return dict(sides=[3670,3691,3981,3995],lowChecks=len(air),foot=[-2266,-2216],
                slats=geo['surfaces']['shaft'],spikes=sp,lift=lift)
def physics():
    clk=meter.framework()
    need(clk==read(P/'isthmus/certificate.json')['clock']and clk['charges']==40,'camera time')
    sg=read(SG/'certificate.json')
    for n,x in sg['source'].items():
        need(sh((KB if n!='Coroutine'else KB.parent/'Monocle')/(n+'.cs'))==x,n)
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    def order(words):
        i=-1
        for w in words:i=p.index(w,i+1)
    order(['if (wallBoostTimer > 0f)','if (moveX == wallBoostDir)','Speed.X = 130f * (float)moveX;',
           'if (dashAttackTimer > 0f)','if (dashRefillCooldownTimer > 0f)','if (varJumpTimer > 0f)',
           'moveX = Input.MoveX.Value;','Facing = facings;','if (wallSpeedRetentionTimer > 0f)',
           'if (Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained))','Speed.X = wallSpeedRetained;',
           'if (hopWaitX != 0)','base.Update();','MoveV(-40f * Engine.DeltaTime);','MoveVExact(3);',
           'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime','Collider = hurtbox;',
           'component2.Check(this) && Dead','level.EnforceBounds(this);'])
    order(['private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;',
           'private int NormalUpdate()','Speed.Y >= 0f','if (CanDash)','return StartDash();',
           'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);','WallJumpCheck(1)','ClimbJump();','SuperWallJump(-1);',
           'private int ClimbUpdate()','if (CanDash)','return StartDash();'])
    order(['private void DashBegin()', 'dashCooldownTimer = 0.2f;', 'dashRefillCooldownTimer = 0.1f;',
           'dashAttackTimer = 0.3f;', 'Speed = Vector2.Zero;', 'DashDir = Vector2.Zero;',
           'private int DashUpdate()', 'Bottom - entity.Top <= 6f', 'SuperJump();',
           'private IEnumerator DashCoroutine()', 'value * 240f;', 'Speed.X *= 1.2f;',
           'yield return 0.15f;', 'Speed = DashDir * 160f;', 'Speed.Y *= 0.75f;'])
    sp=(KB/'Spikes.cs').read_text(encoding='utf-8-sig')
    need(all(s in p for s in ('normalHurtbox = new Hitbox(8f, 9f, -4f, -11f)',
          'duckHurtbox = new Hitbox(8f, 4f, -4f, -6f)','wallSpeedRetentionTimer = 0.06f;',
          'if (!Dead && !flag && StateMachine.State != 18)')) and 'new Hitbox(size, 3f, 0f, -3f);'in sp and
        'player.Speed.Y >= 0f && player.Bottom <= Bottom'in sp,'hurtbox')
    def ttl(x):
        y=f32(x);n=0
        while y>0:y=f32(y-float(dt));n+=1
        return n
    waits=list(map(ttl,[.06,.1,.15,.16,.2,.25,.3]))
    need(dt==Q(4473933,268435456) and waits==[4,6,9,10,12,15,18],'engine tick')
    eps=Q(1,2**18)
    need((8-2)+5>=10 and 900*dt<16 and 6*900*dt<105 and 3*900*dt<Q(105,2) and
         160-4*900*dt<120 and 240*dt+eps<5 and 325*dt+eps<6 and 170*Q(1201,1000)<205,
         'lease or reversal')
    need(all(u*dt+eps<Q(step,1000) for u,step in ((105,1751),(120,2001),(160,2667),
          (Q(169706,1000),2830),(240,4001))) and Q(169706,1000)**2>240**2//2 and
         24000*(dt-Q(1,60))+Q(1,2**13)<Q(2,1000) and 260*dt>4 and Q(1201,1000)*60<73,
         'credit margin')
    return dict(waits=waits,sources={n:sh(KB/(n+'.cs'))for n in ('Spikes','Player','Actor','Refill','Level')},
         dt=str(dt),speed=sg['geometry'],camera=clk['charges'])
def envelope(offset=48*S+S//2,gift=False):
    # Cash the single new pulse anywhere. Every branch (even F0) gets
    # all slat bonuses. Old angles last at most ten reads.
    d={-1:-offset}
    stop=None;refill=None;table=[];fast={}
    for t in range(47):
        h=max(d.values());b=h
        for v in (48,32,16,0):b=adv(b,v)
        if b>=-S//2 and refill is None:refill=t+4
        if h>=GOAL and stop is None:stop=t
        table.append([t,h,b])
        a={}
        for k,z in d.items():
            def add(j,v):
                a[j]=max(a.get(j,-1000*S),adv(z,v))
            if k<0:
                add(-1,240 if gift and t<10 else 170 if t<10 else 160)
                add(0,0)
            else:add(min(10,k+1),240 if k<10 else 160)
        d=a
    late=3*S//2+10*step(240)+18*step(160)+1
    return dict(roof=stop,buy=refill,next29=late,final=min(stop,refill+30),table=table)
def confirm(r):
    # A separate evaluation by absolute dates of the originating pulse.
    def shift(h,v):
        early=[h]
        if h>=-17*S:early.append(min(S//2,h+40001))
        if h>=-13*S//2:early.append(S//2)
        u=max(early)+v*1000+1
        for lip in (-59,-54,37,42):
            if u>=lip*S+S//2:u=max(u,(lip+1)*S)
        return u
    dates={};cols=[]
    for cast in range(48): # zero = no cast
        h=-48*S-S//2
        for t in range(47):
            c=h
            for v in (48,32,16,0):c=shift(c,v)
            if cast==0:cols.append([t,h,c])
            else:cols[t][1:]=[max(h,cols[t][1]),max(c,cols[t][2])]
            j=t+1
            v=0 if j==cast else (240 if cast and cast<j<=cast+10 else (170 if (not cast or j<cast) and j<=10 else 160))
            h=shift(h,v)
    need(cols==r['table'] and r['table'][44][1]==5390029 and r['table'][10][2]==-453981
         and (r['roof'],r['buy'],r['final'])==(45,15,45) and r['next29']<GOAL,'tail price')
    return cols
def tail():
    z=envelope()
    confirm(z)
    wrong=envelope(gift=True);old=envelope(46*S+S//2)
    need(wrong['final']<45 and old['final']<45,'not a sharp price test')
    # Last four ordinary reads of a real floor recharge cannot hit a
    # ceiling in the shaft. Even 4*(4+drift) and a generous corner.
    need(-2320-4*8>-2357 and -2320+17+4*5<-2277 and 3*16<52.5 and
       240*abs(dt-Q(1,60))+Q(1,2**20)<Q(1,S),'braking band')
    return dict(proper=z,earlierFoot=old['final'],uncleared=wrong['final'],code=sh(SG/'lastshaft.py'))
~~~~~~
