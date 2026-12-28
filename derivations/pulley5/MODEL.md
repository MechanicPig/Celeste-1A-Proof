# pulley5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Pulley.lean](Pulley.lean)

- [budget.py](#src-budget-py)
- [draft5.py](#src-draft5-py)
- [dry.inc](#src-dry-inc)
- [logic5.py](#src-logic5-py)
- [lower5.py](#src-lower5-py)
- [meter.cpp](#src-meter-cpp)
- [Prices.lean](#src-prices-lean)
- [prices5.py](#src-prices5-py)
- [probe.py](#src-probe-py)
- [probe5.py](#src-probe5-py)
- [rate5.py](#src-rate5-py)
- [rough.py](#src-rough-py)
- [sill5.py](#src-sill5-py)
- [sketch.py](#src-sketch-py)
- [spool5.py](#src-spool5-py)
- [stage5.py](#src-stage5-py)
- [static5.py](#src-static5-py)
- [verify_pulley.py](#src-verify-pulley-py)

<a id="src-budget-py"></a>
## budget.py

[回到本节](README.md)

~~~~~~python
from probe import *
@cache(None)
def budget(p,r,c,k,w):
 paid=0
 start=max(r,10)if r else 10
 for d in range(1,c+1):
  # Query cumulative charge possibilities through d.
  free=max(0,min(10,d)-(13-p))
  if r>=10 and d>=r:free=0
  u=dx(p+d-1,free+min(k,max(0,d-start)))
  if d<=r and (w==0 or d>=10 or d==r):
   u=min(u,4 if w==1 else 5)
  paid+=u
 return paid
def delta(i,r,p):
 return 0 if p else 1000+max(4001,tariff(i,1,r))-2001
def scan(n):
 hits=[];best=[];total=0;nc=0
 for j in range(29,n-22):
  t=n-j+1
  for i in range(3,min(j-20,30)+1):
   for p in range(min(j-29,12)+1):
    B=win.base(i)+win.credit(j,i,p,t)*1000
    if B+sumy(i,t)<1019000:continue
    for r in range(28):
     k0=delta(i,r,p)
     h=B+air(i,1,t,r)-k0
     if h<1019000:continue
     for a in range(1,t+1):
      ha=win.base(i)+1000*win.credit(j,i,p,a)+4001*(a-1)+win.bonus(i,min(r,a-1))-(k0 if a>1 else 0)
      if ha>=822000:break
     for c in range(a,t+1):
      day=j+c-1
      if c+aftercost(i,c,r)-1>t:break
      D=108 if day<=57 else 103 if day<=59 else 84
      if a>1:D+=10
      if win.span(p+a-1,c-a+1)<D:continue
      # Latest WB from source d<=10 with r>=10 survives until r
      k=0;price=0
      for d in reversed(range(max(11,14-p,r+1),c+1)):
       price+=min(tariff(i,d,r),4001)-2001
       if price>h-1019000:break
       k+=1
      for typ in ([0,1,2]if 10<=r<=17 else [1,2] if r>17 else [2]):
       total+=1
       x=budget(p,r,c,k,typ)-budget(p,r,a-1,k,typ)
       v=[x-D,j,i,p,r,a,c,day,k,typ,h]
       if not best or v>best:best=v
       if x>=D:
        hits.append(v);break
 print(n,len(hits),total,best,min(hits,default=0))
 return hits
if __name__=='__main__':
 for n in sys.argv[1:]:scan(int(n))
~~~~~~

<a id="src-draft5-py"></a>
## draft5.py

[回到本节](README.md)

~~~~~~python
from rough import *
@cache(None)
def px(e,k,lim=0):
 if not e:return 0
 if e>24:return 320
 if lim==2 or (lim==1 and e<=12):u=(205+49*k)*1000
 elif lim==1:u=(325+49*k)*1000
 else:u=(325+40*k)*(1201 if e>=13 else 1000)
 return (u*16667+10000+10**9-1)//10**9
# hot: 1 initial U, 2 first U then no later dash; 3 later U; 4 prior WB
# nonhot: 0 none guaranteed, 5 cold and no dash to d10
@cache(None)
def width(p,r,a,c,k,case):
 x=[]
 for d in range(a,c+1):
  e=p+d-1
  num=max(0,min(d,10)-(13-p))+min(k,max(0,d-max(r,10)))
  lim=2 if case==5 and d<=10 else case if case in(1,2) else 0
  u=px(e,min(num,max(0,e-12)),lim)
  if d<=r and (case==4 or d>=10):u=min(5,u)
  x.append(u)
 if case==3 and a<=14-p and c>=8:xsum=sum(x)-min(x)
 elif case==1 and a<=14-p:xsum=sum(x)-min(x[14-p-a:])
 else:xsum=sum(x)
 return xsum
def variants(q,p,r,c):
 e=p+c-1
 if r==0:
  if p<=1:
   yield 5,False
   yield 0,True
  else:yield 0,False
  return
 if q>=34 and r+p<=11:yield 4,False
 if r+p>=4:
  yield 2,p<=1
  if e>=13:yield 1,p<=1
 if p>=6 and p+r>=16:
  yield 3,True
def test(N,verbose=False):
 hits=[];best=[];tot=0;mx=0
 for j in range(29,N-22):
  t=N-j+1
  for i in range(3,min(30,j-20)+1):
   b=win.base(i)
   for p in range(min(j-29,12)+1):
    B=b+1000*win.credit(j,i,p,t)
    if B+sumy(i,t)<1019000:continue
    for r in range(28):
     M=B+40010+win.bonus(i,min(r,10))+air(i,11,t,r)
     if M<1019000:continue
     a=next(d for d in range(1,t+1)if b+1000*win.credit(j,i,p,d)+4001*(d-1)+win.bonus(i,min(r,d-1))>=822000)
     for c in range(a,t+1):
      day=j+c-1
      if c+aftercost(i,c,r)-1>t:break
      mx=max(mx,day)
      D=108 if day<=57 else 103 if day<=59 else 84
      if a>1:D+=10
      for v,hit in variants(j-p,p,r,c):
       if v==1 and c<14-p:continue
       m=M-4001*hit
       if m<1019000:continue
       k=0;tax=0
       for d in reversed(range(max(11,14-p,1+r),c+1)):
        tax+=min(tariff(i,d,r),4001)-2001
        if tax>m-1019000:break
        k+=1
       x=width(p,r,a,c,k,v)
       tot+=1
       val=[x-D,j,i,p,r,a,c,day,k,v,m]
       if val>best:best=val
       if x>=D:hits.append(val)
 if verbose:print(N,len(hits),tot,best,mx)
 return hits
if __name__=='__main__':
 for n in sys.argv[1:]:test(int(n),True)
~~~~~~

<a id="src-dry-inc"></a>
## dry.inc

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
constexpr int W=272, Y=328, LO=4, HI=260, N=Y*W, Q=213, INF=32767;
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
int cap(int u){return u>24000?INF:u;}
int scale(int u){return cap((u*1201+999)/1000);}
int reach(int v){return v>24000?W*1000+2000:(1000*v+59)/60+2;}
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
    array<string,47> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==51,"bad tiles");}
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
        if(a.ground&&(a.stand||a.optional||a.lip))p.rx=p.lx=1000;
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
            if(flat(source)&&!p.leg){z.fall=0;}
            if(flat(source)&&p.leg==2){z.r=z.l=0;}
            if(diag(source)||source>=69)z.r=z.l=114;
            if(active){
                if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,false);
                else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,false);
                else plan(x,f,charge,z,!p.leg);
            }else{
                auto cut=[&](A h,int v){
                     if(tick<=145)return h;

                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                if(tick<=12)plan(x,f,49+charge,z,false);
                int k=rate(source);
                if(hot(source)){
                    if(tick<=145)plan(x,f,23+charge,z,false);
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
                    A h=cut(z,240);h.late=max(1,int(h.late));h.hot=h.lease=0;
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
            require(x>=LO&&x<=HI&&y>0&&y<316,"sample outside lattice");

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

<a id="src-logic5-py"></a>
## logic5.py

[回到本节](README.md)

~~~~~~python
"""Build and kernel-check the age and second-launch certificates."""
from prices5 import *
import re
exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
def page(i,r,l,t):
    v=[fee(i,d,r)for d in range(l,t+1)]
    rs=[[TARGET-x for x in row]for row in lower5.debt(i,r,t)[l:]]
    need(len(v)+1==len(rs)and all(len(r)==12 and min(r)>=0 for r in rs)
         and max(rs[0])==tail(i,l,t,r),'backwards page')
    return v,'[\n'+',\n'.join(map(str,rs))+']'
def payload(z):
    s=[file5('Prices.lean').split('end Pulley')[0]]
    for i in range(32):
        if i==31:
            # After a vertical car slip, grant every remaining move
            # at least a fast step, independently of cooldown.
            b=841000
            v=[max(4001,fee(30,d,27))for d in range(2,40)]
            rs=repr([[sum(v[j:])]*12 for j in range(len(v)+1)])
            need(sum(v)+b==1018015<TARGET,'after a car slip')
        else:
            t,r,b=(32,0,EAST)if i==0 else(66-i,27,win.base(i))
            v,rs=page(i,r,1,t)
            need(b+tail(i,1,t,r)<TARGET,'simple')
        s+=[f'def fees{i} : List Nat := {v}',f'def table{i} : Rows := {rs}',
            f'theorem start{i}Check : sealedAt fees{i} table{i} {b} = true := by decide',
            f'theorem reject{i} '+'{a h z : Nat} (ag : a < 12) (ht : h ≤ '+str(b)+') :',
            f'    ¬Run fees{i} a h z := close start{i}Check ag ht']
    for idx,(request,orders)in enumerate(z['lateOrders']):
        _,j,i,p,r,a,c,day,_,kind,H,D=request
        t=86-j;v,rs=page(i,r,11,t)
        base=motor(j,i,p,t)+sky(i,10,r)-4001*int(p<=1)
        need(kind=='two'and D==118 and p<=2 and p+c-1<=24 and day==j+c-1 and
             1<=a<=14-p<=c and r>0 and min(v[:c-10])>=4001 and base+tail(i,11,t,r)==H,'split premise')
        need([row[0]for row in orders]==list(range(14-p,c+1))and
             all(h>=TARGET and x==lower5.cover(p,r,a,c,k,kind,u)<118 and
                 k==capacity(i,t,r,p,c,h,u) for u,h,k,x in orders),'split price')
        upper=[row[1]for row in orders]
        s+=[f'-- j={j}, i={i}, p={p}, r={r}, threshold={a}, date={day}',
            f'def bill{idx} : Ticket := ⟨{p},{r},{a},{c},{base},{v},{rs},{upper}⟩',
            f'theorem split{idx}Check : audit bill{idx} = true := by decide',
            f'theorem narrow{idx} '+'{u k a h z : Nat} (age : a < 12)',
            f'    (early : {14-p} ≤ u) (here : u ≤ {c}) (paid : h + 2000*k ≤ before bill{idx} u + z)',
            f'    (path : Run (after bill{idx} u) a h z) : width bill{idx} u k < 118 :=',
            f'  two split{idx}Check early here age paid path']
    names=re.findall(r'^theorem (\w+)','\n'.join(s),re.M)
    s+=['#print axioms '+n for n in names]+['end Pulley','']
    return '\n'.join(s),names
def run(write=False,z=None):
    s,names=payload(sweep()if z is None else z)
    f=Q5/'Pulley.lean'
    if write:f.write_bytes(s.encode())
    need(f.read_bytes()==s.encode() and len(names)==89,'source')
    res=subprocess.run([exe,'-DwarningAsError=true','-j3',f],capture_output=True,encoding='utf8',timeout=480)
    lines=res.stdout.strip().splitlines()
    if res.returncode or res.stderr or len(lines)!=len(names):
        print(res.stdout[:1050],res.stderr[:370],flush=True)
        raise ValueError('Lean checker failed')
    n=0
    for k,line in zip(names,lines,strict=True):
        need(line.startswith("'Pulley."+k+"'")and 'sorryAx'not in line and 'ofReduceBool'not in line,'axioms')
        if k.endswith('Check'):
            need('does not depend on any axioms'in line,'kernel')
            n+=1
    need(n==42,'count')
    return dict(src=sh(f),bin=sh(exe),names=len(names),checks=n,log=lines)
if __name__=='__main__':
    a=run('--write'in sys.argv)
    print(a['names'],a['checks'],a['src'])
~~~~~~

<a id="src-lower5-py"></a>
## lower5.py

[回到本节](README.md)

~~~~~~python
"""Independent inverse schedule. Start from required horizontal distance,
derive a minimum count of Jump additions, then an impossible altitude bill.
Does not call any function of the forward (spool5) estimator."""
from sill5 import *
from functools import lru_cache
from math import floor
cache=lru_cache(None)
D=cert('baton')['rails']['phases']['80']
lo,hi=D
vcaps=[t[4] for t in cert('winch')['clocks']['samples']]

def cash(i):
    return ((766 if hi[i]>=35 else 761)+hi[i])*1000
@cache
def curve(i,d,r):
    v=max(160,185 if d<=14 and i>0 else 160,160+vcaps[i]-14*max(0,d-24))
    h=1000*(v//60)+min(1000,(100*(v%60)+2)//3+1)
    return h if d<=r else min(h,4001)
def finger(j,i,p,length):
    # Enumerate the two possible extra car ticks at the boundary
    # using the stored motor position s, plus the absolute phase.
    due=0
    for lag in ([0] if p==0 else range(min(2,i)+1)):
        s=i-lag
        last=min(j+min(length-1,12-p)-20,30,s+13,s+14-p,i+length)
        due=max(due,hi[last]-lo[s])
    return 1000*due

@cache
def debt(i,r,t):
    # Cost-to-go threshold at the beginning of each day, by incoming
    # cooldown. Negative allowed. Python ints. No saturating subtraction.
    rows=[[1019000]*12]
    for d in range(t,0,-1):
        p=rows[-1]
        v=curve(i,d,r)
        rows.append([p[a+1]-max(v,4001)for a in range(10)]+[p[11]-v,min(p[11]-v,p[0])])
    return [[0]]+list(reversed(rows))
@cache
def due(i,r,a,b):
    return min(debt(i,r,b)[a])if b>=a else 1019000
@cache
def fast(i,r,l):
    return sum(max(4001,curve(i,d,r)) for d in range(1,l+1))
def categories(q,p,r,c):
    out=[]
    if r==0:
        out.append(('open',int(p<2)))
        if p<2:out.append(('quiet',0))
    else:
        if q>=34 and r<=11-p:out.append(('old',0))
        if p+r-1>=3:
            out.append(('one',int(p<2)))
            if p+c-1>12:out.append(('two',int(p<2)))
        if p>=6 and p+r-1>=15:out.append(('late',1))
    return out
def available(p,r,c,omit):
    return [d for d in range(1,c+1)if d>10 and p+d-1>=13 and d>r and d!=omit]
@cache
def lens(e,used,ty):
    if e>24:return 320
    if e<=0:return 0
    u=min(used,max(e-12,0))
    rate=(325+40*u)*(1201 if e>12 else 1000)
    if ty==1:rate=(205+49*u)*1000
    if ty==2:rate=(325+49*u)*1000
    return 1+rate//60000
@cache
def cover(p,r,a,c,count,name,s):
    active=available(p,r,c,s)
    length=0;loss=321
    for d in range(a,c+1):
        if s==d:continue
        x=p+d-1
        total=min(count,sum(1 for w in active if w<=d))+max(0,p+min(d,10)-13)
        ty=0
        if name=='quiet' and d<=10 or name=='one':ty=1
        if name=='two':ty=1 if (d<s if s else x<=12)else 2
        n=lens(x,total,ty)
        if d<=r and (d>=10 or name=='old'):n=min(n,5)
        if not s and (name=='two'and a<=14-p and x>12 or name=='late'and a<=14-p and c>=8):
            loss=min(loss,n)
        length+=n
    return length-(loss if loss!=321 else 0)

def invert(p,r,a,c,kind,hole,i,height,D):
    slots=available(p,r,c,hole)
    # Solve for required additional jumps even when all dates are
    # relaxed. Separately sort their fees, independently of X timing.
    if cover(p,r,a,c,len(slots),kind,hole)<D:return 'width',D-cover(p,r,a,c,len(slots),kind,hole)
    n,m=0,len(slots)
    while n<m:
        k=(n+m)//2
        if cover(p,r,a,c,k,kind,hole)<D:n=k+1
        else:m=k
    fee=sorted(min(4001,curve(i,d,r))-2001 for d in slots)
    shortage=sum(fee[:m])-height
    return 'height',shortage

def reverse(n=85):
    offers=0;cases=0;survive=0;second=[];best={};groups={};rejected=0;kept=0;tokens=0;exc=[];last=0
    def note(label,v):
        groups[label]=groups.get(label,0)+1
        best[label]=min(v,best.get(label,v))
    for q in range(29,n-22):
        for p in range(13):
            j=q+p
            t=n-j+1
            if t<24:continue
            for i in range(3,min(j-19,31)):
                offers+=1
                base=cash(i)
                gross=base+finger(j,i,p,t)
                if gross+fast(i,27,t)<1019000:continue
                kept+=1
                for r in range(28):
                    surplus=gross+fast(i,r,10)-due(i,r,11,t)
                    if surplus<0:continue
                    admitted=False
                    for c in range(t,0,-1):
                        if min(debt(i,r,t)[c])>899000:continue
                        a=1
                        while a<=c and base+finger(j,i,p,a)+fast(i,r,a-1)<822000:a+=1
                        if a>c:break
                        if not admitted:survive+=1;admitted=True
                        day=j+c-1;last=max(last,day)
                        D=(118 if day<=57 else 113 if day<=59 else 104)
                        if a<=1:D-=10 if day<=59 else 5
                        for kind,req in categories(q,p,r,c):
                            cases+=1
                            free=surplus-4001*req
                            if free<0:rejected+=1;continue
                            label,shortage=invert(p,r,a,c,kind,0,i,free,D)
                            if shortage>0:note(label,shortage);continue
                            key=[j,i,p,r,a,c]
                            if kind!='two' or p>2 or c+p-1>24 or a>14-p:
                                exc.append(key+[kind]);continue
                            second.append(key)
                            for f0 in range(14-p,c+1):
                                tokens+=1
                                rest=(free+due(i,r,11,t)+1019000-due(i,r,11,f0-1)-due(i,r,f0+1,t))
                                if rest<0:note('F0',-rest);continue
                                k,L=invert(p,r,a,c,kind,f0,i,rest,D)
                                note('second '+k,L)
                                if L<=0:exc.append(key+[kind,f0,L])
    return dict(offers=offers,kept=kept,dates=survive,latest=last,cases=cases,dead=rejected,
        second=sorted(second),remainders=tokens,nearest=best,groups=groups,unresolved=exc)
if __name__=='__main__':
    z=reverse();print({k:v for k,v in z.items()if k not in ('unresolved','second')},len(z['second']),len(z['unresolved']),z['unresolved'][:2])
~~~~~~

<a id="src-meter-cpp"></a>
## meter.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct {
    int t=0,near=0,left=0,right=0,stand=0,low=0,top=0,gap=0,walk=0,exit=0,slip=0;
    int east=0,north=0,over=0,cap=0;
    long long cut=0;
    void note(int& d){if(!d)d=t;}
} g;
static bool hit(int stage,int key,A a){
    if(!g.t)return false;
    int x=key%W+1024,h=1024-key/W%Y;
    if(!stage){
        if(x>=1124&&x<=1164&&h>=734&&h<=760)g.note(g.near);
        if(x==1124&&h<760)g.note(g.left);
        if(x==1164&&h<760)g.note(g.right);
        if(x>=1125&&x<=1163&&h==760)g.note(g.stand);
        if(x>=1132&&x<=1156&&h>=803)g.note(g.low);
        if(x>=1132&&x<=1156&&h>=824)g.note(g.top);
        if(x>=1157&&h>=824)g.note(g.gap);
        g.north=max(g.north,h);
    }
    if(x>=1213&&h>=872)g.note(g.walk);
    g.east=max(g.east,x);
    if(x>=1157&&h>=824)g.over=max(g.over,x);
    if(x>=1132&&x<=1156&&h>=803&&h<=823)g.cap=max(g.cap,int(a.r));
    if(x>=1284){g.note(g.exit);g.cut++;return true;}
    return false;
}
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){g.note(g.slip);}
int main(int argc,char**argv){
    require(argc==5||argc==6,"geometry n open options [samples]");
    ifstream inp(argv[1]);Map m,o;m.read(inp);o.read(inp);
    int n=atoi(argv[2]),open=atoi(argv[3]),opts=atoi(argv[4]);
    require(n>=5&&n<=100&&open>=6,"bounds");
    m.foot=o.foot=5;
    auto create=[&](Map u){
        auto ptr=make_unique<Game>(u,n,32|8388608|131072|(opts&16));
        ptr->prepared.stage=1;ptr->swept.stage=2;
        ptr->start.exact=ptr->prepared.exact=ptr->swept.exact=true;
        return ptr;
    };
    auto s=create(m);
    if(argc==6){
        if(opts&2)s=create(o);
        s->start.exact=s->prepared.exact=s->swept.exact=false;
        ifstream in(argv[5]);s->probes(in);require(in.eof(),"test points");return 0;
    }
    A a{};a.clk=1;a.down=a.rx=a.lx=a.cred=500;a.attack=18;a.lease=12;
    for(int x=28;x<=52;x++)s->start.add(adr(x,283,36),a);
    vector<array<int,18>> rows;uint64_t nr=0;
    while(s->tick<n&&!g.exit){
        if(s->tick==5){
            A z{};z.clk=6;z.rx=z.lx=z.cred=z.down=1000;z.lease=12;
            z.r=z.l=289;z.saveR(337);z.saveL(337);
            for(int x=28;x<=52;x++)for(int h=741;h<=753;h++)for(int q:{1,36,38,40,42,44})
                s->start.add(adr(x,1024-h,q),z);
        }
        if(s->tick+1==open){
            auto y=create(o);nr=s->rows;g.t=0;
            s->start.drain([&](int x,int f,int q,A z){y->start.add(adr(x,f,q),z);});
            y->tick=s->tick;s=move(y);
        }
        g.north=g.east=g.over=g.cap=0;g.t=s->tick+1;s->advance();
        rows.push_back({g.t,g.near,g.left,g.right,g.stand,g.low,g.top,g.gap,g.walk,g.exit,g.slip,
           g.east,g.north,g.over,g.cap,int(s->start.list.size()),int(g.cut),s->won});
    }
    cout<<n<<" "<<open<<" "<<opts<<" "<<nr+s->rows<<" "<<g.cut<<'\n';
    for(auto v:rows){for(int x:v)cout<<x<<' ';cout<<'\n';}
}
~~~~~~

<a id="src-prices-lean"></a>
## Prices.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 90000000
set_option maxRecDepth 16384

namespace Pulley

-- Absolute height and optional debits, in 1/1000 of a pixel.
-- The witness can stop early. Stock and all geometrical tests are dropped.
abbrev Rows := List (List Nat)
def cell (rs : Rows) (a : Nat) := (rs.headD []).getD a 0
def val (v a : Nat) := if a < 10 then max 4001 v else v
def nextAge (a : Nat) := min 11 (a+1)
inductive Run : List Nat → Nat → Nat → Nat → Prop where
  | halt {ds a h} (hi : 1019000 ≤ h) : Run ds a h 0
  | step {v ds a h y tax z} (up : y + tax ≤ h + val v a)
      (go : Run ds (nextAge a) y z) : Run (v::ds) a h (tax+z)
  | fire {v ds h y z} (down : y ≤ h)
      (go : Run ds 0 y z) : Run (v::ds) 11 h z

def check : List Nat → Rows → Bool
  | [], _ => true
  | v::ds, rs =>
    ((List.range 12).all fun a =>
      decide (val v a + cell rs.tail (nextAge a) ≤ cell rs a)) &&
    decide (cell rs.tail 0 ≤ cell rs 11) &&
    check ds rs.tail

theorem price {ds : List Nat} {a h z : Nat} {rs : Rows}
    (path : Run ds a h z) (age : a < 12) (ok : check ds rs = true) :
    1019000 + z ≤ h + cell rs a := by
  induction path generalizing rs with
  | halt _ => omega
  | @step v ds b x y tax z up _ ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at ok
    have t := of_decide_eq_true
      (List.all_eq_true.mp ok.1.1 b (List.mem_range.mpr age))
    have a1 : nextAge b < 12 := by unfold nextAge; omega
    have w := ih a1 ok.2
    omega
  | fire down _ ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at ok
    have := of_decide_eq_true ok.1.2
    have w := ih (by decide) ok.2
    omega

theorem later {ds : List Nat} {rs : Rows} (ok : check ds rs = true)
    (n : Nat) : check (ds.drop n) (rs.drop n) = true := by
  induction n generalizing ds rs with
  | zero => exact ok
  | succ n ih =>
    cases ds with
    | nil => simp [check]
    | cons v ds =>
      rw [check, Bool.and_eq_true] at ok
      cases rs <;> simpa using ih ok.2

def sealedAt (ds : List Nat) (rs : Rows) (b : Nat) :=
  check ds rs &&
    ((List.range 12).all fun a => decide (b + cell rs a < 1019000))

theorem close {ds : List Nat} {rs : Rows} {b a h z : Nat}
    (ok : sealedAt ds rs b = true) (age : a < 12) (init : h ≤ b) :
    ¬Run ds a h z := by
  intro path
  unfold sealedAt at ok
  rw [Bool.and_eq_true] at ok
  have t := price path age ok.1
  have := of_decide_eq_true (List.all_eq_true.mp ok.2 a (List.mem_range.mpr age))
  omega

-- The last ten schedules. Values start at d=11. grant includes the
-- platform, the remote credit and payments for the first ten moves.
structure Ticket where
  p : Nat
  r : Nat
  first : Nat
  gate : Nat
  grant : Nat
  rates : List Nat
  rs : Rows
  upper : List Nat

def width (b : Ticket) (u k : Nat) :=
  ((List.range (b.gate+1)).map fun d =>
    if d < b.first ∨ d = u then 0 else
    let j := d - max (13-b.p) b.r - (if b.r < u ∧ u ≤ d then 1 else 0)
    let rate := (if d < u then 205 else 325) + 49 * min k j
    let w := 1 + rate / 60
    if 10 ≤ d ∧ d ≤ b.r then min 5 w else w).sum

def before (b : Ticket) (u : Nat) :=
  b.grant + ((b.rates.take (u-11)).map (max 4001)).sum

def after (b : Ticket) (u : Nat) := b.rates.drop (u-10)
def bound (b : Ticket) (u : Nat) := b.upper.getD (u-(14-b.p)) 0
def dates (b : Ticket) := (List.range (b.gate+1)).filter fun u => decide (14-b.p ≤ u)

def audit (b : Ticket) :=
  check b.rates b.rs && (dates b).all fun u =>
     ((List.range 12).all fun a =>
        decide (before b u + cell (b.rs.drop (u-10)) a ≤ bound b u)) &&
     ((List.range ((bound b u - 1019000)/2000 + 1)).all fun k =>
        decide (width b u k < 118))

-- A second launch at u splits the age account in two. The incoming
-- phase in the right half is again arbitrary, not necessarily zero.
theorem two {b : Ticket} {u k a h z : Nat} (ok : audit b = true)
    (early : 14 - b.p ≤ u) (here : u ≤ b.gate) (age : a < 12)
    (paid : h + 2000*k ≤ before b u + z)
    (path : Run (after b u) a h z) : width b u k < 118 := by
  have dt : u ∈ dates b :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true early⟩
  unfold audit at ok
  rw [Bool.and_eq_true] at ok
  have q := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok.2 u dt)
  have t := of_decide_eq_true (List.all_eq_true.mp q.1 a (List.mem_range.mpr age))
  have r := price path age (later ok.1 (u-10))
  have m : k < (bound b u - 1019000)/2000 + 1 := by omega
  exact of_decide_eq_true (List.all_eq_true.mp q.2 k (List.mem_range.mpr m))

theorem cutoff (pre t middle post : Nat)
    (one : 104+119+207+105 ≤ pre)
    (room : 86+40 ≤ t ∨ 26+60+40 ≤ t ∨ 127 ≤ t)
    (mid : 691 ≤ middle) (tail : 710 ≤ post ∨ 791 ≤ post) :
    2062 ≤ pre+t+middle+post ∧
    (791 ≤ post → 2143 ≤ pre+t+middle+post) := by omega
end Pulley
~~~~~~

<a id="src-prices5-py"></a>
## prices5.py

[回到本节](README.md)

~~~~~~python
"""Independent invoices outside the attached/no-spring case."""
from stage5 import *
def staticbook(d):
    a=stationary(d)
    need(a['east']==1277 and a['limit']==1017028 and a['north']==906,'cold fee')
    return a

def cliffs():
    # Gate and motion counts always refer to dates no later than the
    # permitted horizon. Only need height to price free vertical corners
    # until first gate or spring, not a global bound on every history.
    possible=list(families5())
    samples=[]
    for through in (57,59,62):
        m=max([motor(j,i,p,through-j+1)+sky(i,through-j+1,27),j,i,p]
              for j,i,p in possible if j<=through)
        samples.append(m)
    need(samples==[[947000,39,19,1],[957000,39,19,1],[972000,39,19,1]],'height corridor')
    need(all(h[0]+8000<=k*1000 for h,k in zip(samples,(956,965,1050),strict=True)),'sampling')
    prices=[barrier(t)+extra(t)*start for t in (57,59,62)for start in (0,1)]
    need(prices==[108,118,103,113,99,104],'aperture')
    # Prior to an expired pointer no row can pay even the lowest fee.
    first=[next(d for d in range(1,28)if win.span(p,d)>=99) for p in range(13)]
    need(all(c>13-p for p,c in enumerate(first))and min(first)==10,'pointer spent')
    cap=max([766+win.hi[i]+80-win.lo[max(0,i-2)],i]for i in range(31))
    need(cap==[855,29]and cap[0]+17+23*5<1019,'last short')
    return dict(high=samples,columns=prices,last=cap,crossing=first)

def unattached(n=N):
    # Last direct j after 62 is locally cheap to exclude even if the car
    # is already on the way back: see cliffs(). Through 62 only rising.
    v=[]
    for j in range(21,63):
        for i in range(1,min(j-20,30)+1):
            h=win.base(i)+tail(i,1,n-j+1,27)
            need(h==win.base(i)+TARGET-lower5.due(i,27,1,n-j+1),'free hand')
            v.append([h,j,i])
    need(max(v)[0]<TARGET,'without pointer')
    return win.norm(v)

def bounce(free=4):
    # First spring AT OR AFTER j. Pre-spring H>=886, at X>=1309.
    D1=[];D2=[];D3=[]
    for j in range(21,63):
        for i in range(1,min(j-20,30)+1):
            for d in range(1, min(86-j,36)+1):
                if win.base(i)+sky(i,d,27)>=886000:
                    D1.append([j+d-1,d,j,i])
    need(min(D1)[0]>=49 and min(d[1]for d in D1)>=8,'bare spring')
    need(min(u[0] for u in D1 if u[1]<=10)>=57,'early lift')
    for j,i,p in families5():
        if j>57:continue
        a=earliest(j,i,p,86-j,27)
        for d in range(1,59-j):
            if a>d or motor(j,i,p,d)+sky(i,d,27)<886000:continue
            # Grant every additional slide column unconditionally,
            # even on dates earlier than the first eligible car height.
            price=108+(10-free if a>1 else 0)
            D2.append([j+d-1,d,j,i,p,a])
            if win.span(p+a-1,d-a+1)>=price:D3.append(D2[-1])
    need(min(D3)[0]==49 and min(u[1]for u in D3)==11,'spring with pointer')
    # Late sweep has at least 10 updates after the last direct contact.
    need(cliffs()['crossing'][-1]==10 and 8+3>10,'no hot rebound')
    # If a source remains, the earliest bounce date is already 57.
    # If not, grant the full last-bounce program of Winch.
    final=fountain.flight()
    need(final==cert('winch')['spring']['late']and max(map(max,final))==1018183,'last rebound')
    need(903000+28*4001<TARGET and 49+37==86,'after spring')
    def bound(v):
        return dict(size=len(v),first=min(v),lag=min((d for d in v),key=lambda x:x[1]),digest=sha(json.dumps(v)))
    return dict(noGrip=bound(D1),before=bound(D2),after=bound(D3),extra=free,hot=903000+28*4001,winch=sha(json.dumps(final)))

def combine(b):
    need(b['cold']['limit']==1017028 and b['direct'][1][0]==1012013 and
         b['bounce']['after']['first'][0]==49 and b['bounce']['extra']==4 and b['bounce']['after']['size']==3275
         and b['carLimit']==1018015 and b['layers']['latest']==59 and
         not b['layers']['unresolved'] and not b['back']['unresolved'],'room')
    last=b['reset']['cost'];side=min(b['detour']['price'])
    need((last,side)==(126,127)and b['oldRange']['cost']==127,'special starts')
    term=[86+40,last,side]
    inc=min(term)-118
    prev=cert('alcove9')['bill']
    need([prev['first6'],prev['mid'],prev['first9'],prev['after9']]==[653,691,1344,[710,791]],'prefix')
    # The upper timing certificate is the preexisting verified tape,
    # not an artificial derivation from any lower-bound computation.
    b=prev.copy()
    b['first6']=104+119+207+105+min(term)
    b['first9']=b['first6']+b['mid']
    b['fork']=[b['first9']+v for v in b['segment']]
    b['lower']=b['first9']+min(b['after9'])
    b['west']=b['first9']+b['after9'][1]
    b.update(ms=b['lower']*17,westMs=b['west']*17,gap=2887-b['lower'],terms5=term)
    need(inc==8 and [b[k]for k in ('first6','first9','lower','west','ms','westMs','upper','gap','optimal')]==
        [661,1352,2062,2143,35054,36431,2887,825,False],'5 totals')
    return b
def ledger(d):
    z=sweep();v=lower5.reverse()
    need(not z['unresolved']and not v['unresolved'],'payment failure')
    need([z[k]for k in ('offers','kept','dates','latest','count','dead')]==
         [v[k]for k in ('offers','kept','dates','latest','cases','dead')]==[8541,1538,15966,59,333902,27827],'coverage')
    need(z['classes']=={'quiet':887,'one':186754,'two':79001,'open':873,'old':18893,'late':19667}and
         sum(z['classes'].values())==v['cases']-v['dead']==sum(v['groups'][k]for k in ('height','width'))+10,'class counts')
    seen=sorted([s[1:7]for s,t in z['lateOrders']])
    need(seen==v['second']and len(seen)==10 and sum(len(t)for s,t in z['lateOrders'])==v['remainders']==119,'inversion')
    need(min(v['nearest'].values())>0 and max(x[0]for x in z['most'].values())<0,'strictness')
    car=slips(carCorners(atlas()[3]))
    a=dict(cold=staticbook(d),direct=unattached(),cliffs=cliffs(),bounce=bounce(len(car['union'])),
           carLimit=car['peak'],reset=recovery(),
           oldRange=recovery(60),detour=circles(),layers=z,back=v)
    b=combine(a)
    return dict(**a,bill=b,security=old.security(b))
def raw():return read(Q5/'mill-53-21-0.json')
if __name__=='__main__':
    z=ledger(raw())
    print(z['bill']);print(z['direct'],z['bounce']['noGrip'])
~~~~~~

<a id="src-probe-py"></a>
## probe.py

[回到本节](README.md)

~~~~~~python
from rough import *
from functools import lru_cache as cache
def gates(j,i,p,r,t):
 b=win.base(i)
 for a in range(1,t+1):
  h=b+1000*win.credit(j,i,p,a)+4001*(a-1)+win.bonus(i,min(r,a-1))
  if h>=822000:break
 return a
@cache(None)
def dx(e,k):
 if e==0:return 0
 u=325+40*min(k,max(0,e-12))
 w=win.Q(u)*win.Q(1201,1000)**((e-1)//12)
 return win.math.ceil(w*win.Q(16667,1000000)+win.Q(1,100000))
@cache(None)
def horiz(p,r,a,c,k):
 width=sum(dx(p+d-1,k+max(0,10-max(1,14-p)+1))for d in range(a,c+1))
 to=min(r,c)
 if not r or r<a:return (width,width,width)
 def total(old,vr):
  z=0
  for d in range(a,c+1):
   x=dx(p+d-1,k+max(0,10-max(1,14-p)+1))
   if d<=to and (old or d>=10 or d==r):x=min(x,vr)
   z+=x
  return z
 return (total(True,5)if r<=17 else 0,total(False,4),total(False,5))
def trial(n,tag=True):
 hits=[];ct=0
 for j in range(29,n-22):
  t=n-j+1
  for i in range(3,min(j-20,30)+1):
   for p in range(min(j-29,12)+1):
    B=win.base(i)+win.credit(j,i,p,t)*1000
    if B+sumy(i,t)<1019000:continue
    for r in range(28):
     h=B+air(i,1,t,r)
     if h<1019000:continue
     a=gates(j,i,p,r,t)
     # costs only from d>10
     for c in range(a,t+1):
      day=j+c-1
      if c+aftercost(i,c,r)-1>t:break
      D=108 if day<=57 else 84
      if a>1:D+=10
      if win.span(p+a-1,c-a+1)<D:continue
      # Earliest +40 free before 11
      k=0;price=0
      for d in reversed(range(max(11,14-p),c+1)):
       price+=min(tariff(i,d,r),4001)-2001
       if price>h-1019000:break
       k+=1
      dxs=horiz(p,r,a,c,k)
      for typ,x in enumerate(dxs):
       ct+=1
       if x>=D:
        hits.append([x-D,j,i,p,r,a,c,day,k,typ,h]);break
 if tag:
  print(n,len(hits),ct,max(hits,default=0),min(hits,default=0))
 return hits
if __name__=='__main__':
 for n in sys.argv[1:]:trial(int(n))
~~~~~~

<a id="src-probe5-py"></a>
## probe5.py

[回到本节](README.md)

~~~~~~python
"""Compare the static solver with the chapter-start tape and independent
one-read variants. The hot branch and live pointer are separately checked."""
from stage5 import *
from sample9 import dk
import sample5, kick5
def verify():
    for m in (sample5,kick5):
        need(Path(m.__file__).resolve().parent==W5,'old film modules')
    s=sample5
    data=s.rightful.local('5',s.rightful.chapter())
    tape,samples,hot,attempts,skips=s.endpoints(data)
    need(data[0]==cert('winch')['physical'][0]['film']and len(tape)==121 and
         [attempts,len(hot),skips]==[748,0,13]and cert('winch')['physical'][0]['burst'][0]==0,'5 starting film')
    need(tape[0]['Position'][1]==-741 and all(-p['Position'][1]<886 for p in tape[:68]),'entrance')
    seq=[dk.sl.extended(tape[0],0,None)]
    sets=[[],[]];keys=set()
    for t,j,p in samples:
        if t>28:continue
        need(p['liftSpeedTimer']<=0 and p['Speed'][1]>=-240 and p['lastLiftSpeed'][1]==0,'not cold')
        prev=seq[t-1]
        out=dk.sl.extended(p,t,prev)
        keys.add(tuple(prev+out))
        if j==0:
            need(len(seq)==t,'chronology');seq.append(out)
        sets[t>=21].extend([[0]+prev[1:],out])
    receipts=[]
    with tempfile.TemporaryDirectory(dir=Q5)as td:
        t=Path(td)
        b,r,v=build(t,clean(),grid5(True)+grid5(False),file5('meter.cpp'))
        for n,items in enumerate(sets):
            u=t/f'compare{n}';dk.sl.emit(u,items)
            try:text=wsl(b,r,'53','21',str(2*n),u,timeout=64)
            except subprocess.CalledProcessError as e:
                print(e.stderr[:437],flush=True)
                if 'after 'in e.stderr:
                    j=int(e.stderr.split('after ')[1].split()[0])
                    print(items[2*j:2*j+2]);raise
                raise
            need(text.strip()=='1 tested '+str(len(items)//2),'film')
            receipts.append([text.strip(),sh(u)])
    c=kick5.candidates(data);h=kick5.follow(data)
    need([c,h]==cert('winch')['physical'][1:] and c['hot']==125 and c['best'][-1]==[-170,-290],'powered witnesses')
    paid=next(i for i,p in enumerate(tape)if p['Position'][0]>=1284)
    spring=next(i for i,p in enumerate(tape) if p['Speed'][1]==-185 and p['varJumpTimer']==.2)
    need(paid==79 and spring==83,'original positions')
    return dict(edges=sum(map(len,sets))//2,distinct=len(keys),stages=receipts,src=v,film=data[0],
          fast=c,follow=h,east=paid,spring=spring,variants=[attempts,len(hot),skips])
if __name__=='__main__':
    a=verify();print(a['edges'],a['distinct'],a['stages'],a['variants'])
~~~~~~

<a id="src-rate5-py"></a>
## rate5.py

[回到本节](README.md)

~~~~~~python
from budget import *
@cache(None)
def paid(e,k,early,quiet=False):
 if not e:return 0
 if (early or quiet) and e<=12:return 4
 if early and e<=24:return (325+49*k)//60+1
 return dx(e,k)
def bill(p,r,a,c,k,typ,early,quiet):
 x=0
 for d in range(a,c+1):
  n= max(0,min(d,10)-(13-p)) + min(k,max(0,d-10))
  if r and d>=r:n=max(0,min(10,d)-max(r,13-p))+min(k,max(0,d-max(r,10)))
  e=p+d-1
  v=paid(e,min(n,max(0,e-12)),early,quiet)
  if r and d<=r and (d>=10 or d==r or typ==0):
   v=min(v,4 if typ==1 else 5)
  x+=v
 return x
def walk(n):
 hits=[];sample=[]
 for j in range(29,n-22):
  t=n-j+1
  for i in range(3,min(j-20,30)+1):
   for p in range(min(j-29,12)+1):
    B=win.base(i)+win.credit(j,i,p,t)*1000
    if B+sumy(i,t)<1019000:continue
    for r in range(28):
     if r and win.speed[i]<=80:continue
     early=r and j-p<=33 and p<=5
     k0=delta(i,r,p)
     h0=B+air(i,1,t,r)-k0
     if h0<1019000:continue
     for hit in ([0,1] if p<=1 and not early else [int(bool(early and p<=1))]):
      h=h0-4001*hit
      if h<1019000:continue
      # hit: within first D=1..10 F0 once (if early: first pure U).
      # quiet: p<=1 with no requests through j+9
      quiet=p<=1 and not hit
      for a in range(1,t+1):
       ha=win.base(i)+1000*win.credit(j,i,p,a)+4001*(a-1)+win.bonus(i,min(r,a-1))-(k0 if a>1 else 0)
       if ha>=822000:break
      for c in range(a,t+1):
       day=j+c-1
       if c+aftercost(i,c,r)-1>t:break
       D=108 if day<=57 else 103 if day<=59 else 84
       if a>1:D+=10
       if win.span(p+a-1,c-a+1)<D:continue
       k=0;price=0
       for d in reversed(range(max(11,14-p,r+1),c+1)):
        price+=min(tariff(i,d,r),4001)-2001
        if price>h-1019000:break
        k+=1
       for typ in ([0,1,2]if 10<=r<=17 else [1,2] if r>17 else [2]):
        x=bill(p,r,a,c,k,typ,early,quiet)
        v=[x-D,j,i,p,r,a,c,day,k,typ,h,hit]
        sample.append(v)
        if x>=D:
         hits.append(v);break
 print(n,len(hits),len(sample),max(sample,default=0),min(hits,default=0))
 return hits
if __name__=='__main__':
 for n in sys.argv[1:]:walk(int(n))
~~~~~~

<a id="src-rough-py"></a>
## rough.py

[回到本节](README.md)

~~~~~~python
from sketch import *
@cache(None)
def tariff(i,d,r):
    base=min(win.lift(i,d),5000 if d<=r else 4001)
    return base
@cache(None)
def air(i,d,n,r):
    # no-heat requests may be placed anywhere, including in active
    # phases, at most 10 quick steps after each one.
    v=tariff(i,d,r)
    y=[0]*12
    for t in range(d,n+1):
        v=tariff(i,t,r)
        y=[y[11]]+[x+max(4001,v)for x in y[:10]]+[max(y[10:])+v]
    return max(y)
@cache(None)
def aftercost(i,c,r):
    y=[0]*12
    for d in range(c,c+50):
        v=tariff(i,d,r)
        y=[y[11]]+[x+max(4001,v)for x in y[:10]]+[max(y[10:])+v]
        if max(y)>=120000:return d-c+1
def work(n=85):
    for j in range(29,63):
        t=n+1-j
        for i in range(3,min(j-20,30)+1):
            b=win.base(i)
            for p in range(min(j-29,12)+1):
                s=b+1000*win.credit(j,i,p,t)
                if s+sumy(i,t)<1019000:continue
                for r in range(28):
                    if s+4001*t+win.bonus(i,r)<1019000:continue
                    if s+air(i,1,t,r)<1019000:continue
                    for a in range(1,t+1):
                        if b+1000*win.credit(j,i,p,a)+4001*(a-1)+win.bonus(i,min(r,a-1))>=824000:break
                    for c in range(a,t+1):
                        day=j+c-1
                        if day>n-23:break
                        D=108 if day<=54 else 84
                        if win.span(p+a-1,c-a+1)<D:continue
                        if c+aftercost(i,c,r)-1>t:break
                        yield (j,i,p,r,a,c,D)
@cache(None)
def arm(p,r,a,c,cap=360):
    # dt=max span at q + e; e=0 post ClimbHop has zero H movement
    def bound(d):
        if d+p==1:return 0
        return min(cap,win.dx(d+p-1))
    def length(i,j):
        return sum(bound(d)for d in range(i,j+1))
    u=length(a,c)
    if r<10:return u
    k=min(c,r)
    A=length(a,c) if k<a else length(k+1,c)
    old=5*max(0,k-a+1)+A if r<=17 else 0
    start=max(10,a)
    new=u-length(start,k)+5*max(0,k-start+1)
    return max(old,new)
def run(n):
    z=list(work(n))
    print(n,len(z))
    for top in (360,10,8,7,6):
        u=[v for v in z if arm(*v[2:6],top)>=v[6]]
        print(top,len(u),min(u,default=0),min((j+c-1 for j,i,p,r,a,c,D in u),default=0))
if __name__=='__main__':
    for n in sys.argv[1:]:run(int(n))
~~~~~~

<a id="src-sill5-py"></a>
## sill5.py

[回到本节](README.md)

~~~~~~python
"""First approach to the flush motor, and branches never drawing
motion, lift or remote displacement. Inputs here are upper envelopes."""
from pathlib import Path
import sys,time,tempfile,subprocess,json
Q5=Path(__file__).resolve().parent
sys.path.insert(0,str(Q5.parent/'alcove9'))
from arch9 import *
sys.path.insert(0,str(Q5.parent/'winch'))
import sweep5 as win
import corridor as co5
def file5(f):return (Q5/f).read_text(encoding='utf8')
def grid5(fixed):
    F=atlas()[3]
    if fixed:F=F|box(1128,-760,32,16)
    movers=[] if fixed else [[104,264-i,32,16]for i in range(81)]
    lines=['1 1024 -1024 28 52 283 32 303 -1000 -1000',
           '1 24 272 32 5','0','0',str(len(movers))+' '+' '.join(' '.join(map(str,e))for e in movers)]
    for j in range(-3,44):
        lines.append(''.join('1' if (128+i,-128+j)in F else '0'for i in range(-3,48)))
    return '\n'.join(lines)+'\n'
def cbase():
    s=static11()
    s=change(s,'W=360, Y=328, LO=4, HI=356','W=272, Y=328, LO=4, HI=260')
    s=change(s,'>2400?','>24000?',2)
    s=change(s,'if(f>m.foot+90){z.r=z.l=160;}','')
    # Optional wall may give an unduck. 5 has NO rightward acceleration by a motor.
    s=change(s,'if(a.ground&&(a.stand||a.optional))','if(a.ground&&(a.stand||a.optional||a.lip))')
    s=change(s,'if(f>m.sy)return;', '''if(f>m.sy)return;
        if(!start.testing && max(754,1025-f)*1000+4001*(horizon-tick)<872000)return;''')
    return s
def whole():
    # Both A and the washed W grant. The switch takes effect only at
    # the first potentially moving epoch.  No subsidy on the cold branch.
    return cbase(),grid5(True)+grid5(False),file5('meter.cpp')
def run(n,phase=21,mode=0,save=False):
    cfg=f'{n}-{phase}-{mode}'
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(dir=Q5)as t:
        b,r,s=build(Path(t),*whole())
        try:txt=wsl(b,r,*cfg.split('-'),timeout=517)
        except subprocess.CalledProcessError as e:print(e.stderr[:330]);raise
    rows=[list(map(int,v.split()))for v in txt.splitlines()]
    data=dict(cfg=cfg,src=s,head=rows[0],rows=rows[1:])
    f=Q5/f'cold-{cfg}.json'
    if save or f.exists():record(f,data,save)
    print(cfg,rows[0],rows[-1],round(time.monotonic()-t0,1),flush=True)
    print([v for v in rows[1:]if v[0]in(5,13,17,22,24,30,40,50,55)][:8],flush=True)
    return data
if __name__=='__main__':
    for q in sys.argv[1:]:
        if not q.startswith('--'):run(*[int(i)for i in q.split('-')],save='--write'in sys.argv)
~~~~~~

<a id="src-sketch-py"></a>
## sketch.py

[回到本节](README.md)

~~~~~~python
from sill5 import *
from functools import lru_cache as cache
@cache(None)
def travel(p,e,c):
    return win.span(e+p-1,c-e+1)
@cache(None)
def cap(i,d):
    return max(4001,win.lift(i,d))
@cache(None)
def sumy(i,d):
    return 4001*d+win.bonus(i,d)
@cache(None)
def late(i,d,t):
    # even free first ten boosts in any suffix; after that pay.
    return min(sumy(i,t)-sumy(i,d-1),sumy(i,t)-sumy(i,d-1)-win_loss(t-max(d-1,34)))
@cache(None)
def win_loss(l):
    return 0 if l<=10 else l*4001-max((j*4001+(l-m-j)*3000)for m in range(l+1)for j in [min(l-m,10+10*m)])
def sample(n=86,show=True,attached=True,offset=0):
    rows=[];count=0
    for j in range(21+offset,n+1):
        t=1+n-j
        for i in range(1,min(30,j-20-offset)+1):
            b=win.base(i)
            for p in (range(13)if attached else [13]):
                if p!=13 and (j-p<29+offset or i<3):continue
                B=b+win.credit(j-offset,i,p,t)*1000
                top=B+late(i,1,t)
                if top<1019000:continue
                e=next((d for d in range(1,t+1)if b+sumy(i,d)+win.credit(j-offset,i,p,d)*1000>=824000),1)
                # c first east after j. 1167+ reach.
                for c in range(e,t+1):
                    finish=j+c-1
                    D=108 if finish<=54 else 84
                    if p<13 and travel(p,e,c)<D:continue
                    gate=899000+late(i,c,t)
                    count+=1
                    rows.append([min(top,gate),j,i,p,e,c,finish,top,gate,B])
                    break
    if show:print(n,attached,count,len([x for x in rows if x[0]>=1019000]),max(rows,default=None))
    return rows
if __name__=='__main__':
    for n in (80,82,84,86,87,88,89,90):
        for p in (True,False):sample(n,True,p)
~~~~~~

<a id="src-spool5-py"></a>
## spool5.py

[回到本节](README.md)

~~~~~~python
"""Joint motor/height/column necessities for the first visit to 5.
Integer lengths are in 1/1000 px. c,d are one-based from the last
direct contact j; e=d+p-1 is zero-based from the active ClimbHop q.
No trajectory, sim-generated or otherwise, is consulted here."""
from sill5 import *
from functools import lru_cache as memo
N=85
TARGET=1019000
ARM=824000
EAST=899000
TOLL=TARGET-EAST
def barrier(day):
    # column minima; 5 of the far-west columns may be free after day 59
    return 108 if day<=57 else 103 if day<=59 else 99
def extra(day):return 10 if day<=59 else 5
def motor(j,i,p,d):
    return win.base(i)+1000*win.credit(j,i,p,d)
@memo(None)
def speed(i,d):
    # Cold, with i=0, never needs a spring boost in the no-spring case.
    return max(160,160+win.speed[i]-14*max(0,d-24),185 if i and d<=14 else 0)
@memo(None)
def fee(i,d,r):
    return min(win.slope(speed(i,d)),5000 if d<=r else 4001)
@memo(None)
def sky(i,d,r):
    return d*4001+win.bonus(i,min(d,r))
@memo(None)
def tail(i,l,u,r):
    """All 12 starting ages. Allow permanent stock and any reset to
    a slower motion.  No free F0.  The first ten active moves are fast."""
    if u<l:return 0
    a=[0]*12
    for d in range(l,u+1):
        v=fee(i,d,r)
        a=[a[11]]+[x+max(4001,v)for x in a[:10]]+[max(a[10:])+v]
    return max(a)
@memo(None)
def limit(i,t,r):
    # Last c which can possibly fit the residual bill. Can always
    # spend zero height in an extra step (grant every initial age).
    l,u=0,t+1
    while l+1<u:
        m=(l+u)//2
        if tail(i,m,t,r)>=TOLL:l=m
        else:u=m
    return l
def earliest(j,i,p,t,r):
    return next((d for d in range(1,t+1)
        if motor(j,i,p,d)+sky(i,d-1,r)+2000>=ARM),t+1)

# Horizontal envelopes; limited paid columns, not net signed velocity.
# Rate A: first dash after q was up, no second launch yet, or no launch.
# Rate B: same but a second launch allowed. Other: Winch bound with a
# counted number of possible additional +40 impulses.
@memo(None)
def step(e,k,rate):
    if e==0:return 0
    if e>24:return 320
    k=min(k,max(0,e-12))
    if rate==1:u=(205+49*k)*1000
    elif rate==2:u=(325+49*k)*1000
    else:u=(325+40*k)*(1201 if e>12 else 1000)
    return (u*16667+10000+10**9-1)//10**9

# kind 'quiet' or 'open': no hot read. 'old': hot source before q.
# 'one','two': a hot source via the first dash (no second request
# through c / second request through c). 'late': a later up dash.
def families(q,p,r,c):
    if not r:
        if p<=1:
            yield 'quiet',False
            yield 'open',True
        else:yield 'open',False
        return
    if q>=34 and r+p<=11:yield 'old',False
    if r+p>=4:
        yield 'one',p<=1
        if c>=14-p:yield 'two',p<=1
    if p>=6 and p+r>=16:yield 'late',True

def capacity(i,t,r,p,c,H,skip=0):
    # Cheapest possible jumps first; applying Jump requires a non-F0
    # motion. Replacing it with an envelope step retains the same clock.
    k=0;tax=0
    for d in range(c,max(10,13-p,r),-1):
        if d==skip:continue
        tax+=min(4001,fee(i,d,r))-2001
        if tax>H-TARGET:break
        k+=1
    return k

@memo(None)
def width(p,r,a,c,k,kind):
    widths=[]
    for d in range(a,c+1):
        e=p+d-1
        free=max(0,min(d,10)-(13-p))
        earned=min(k,max(0,d-max(r,10)))
        rate=1 if kind=='quiet'and d<=10 or kind=='one'or kind=='two'and e<=12 else (2 if kind=='two' else 0)
        v=step(e,free+earned,rate)
        if d<=r and (kind=='old'or d>=10):v=min(5,v)
        widths.append(v)
    # A later pure U issuing the hot source has F0 in [14-p,8].
    if kind=='late'and a<=14-p and c>=8:return sum(widths)-min(widths)
    if kind=='two'and a<=14-p:return sum(widths)-min(widths[14-p-a:])
    return sum(widths)

def second(i,t,p,r,a,c,H):
    """Refine only survivors of 'two' with e<=24 and p<=2. The actual
    second F0 is u. Grant all initial phases again on BOTH sides of u."""
    need(p<=2 and p+c-1<=24 and a<=14-p,'second request scope')
    out=[]
    for u in range(14-p,c+1):
        h=H+tail(i,11,u-1,r)+tail(i,u+1,t,r)-tail(i,11,t,r)
        if h<TARGET:
            out.append([u,h,-1,-1]);continue
        k=capacity(i,t,r,p,c,h,u)
        x=0
        for d in range(a,c+1):
            if d==u:continue
            v=max(0,d-max(13-p,r)-int(r<u<=d))
            rate=1 if d<u else 2
            w=step(p+d-1,min(k,v),rate)
            if 10<=d<=r:w=min(5,w)
            x+=w
        out.append([u,h,k,x])
    return out

def families5(n=N):
    # For the no-spring branch c can be at most n-23. Include j=61.
    for j in range(29,n-22):
        for i in range(3,min(30,j-20)+1):
            for p in range(min(j-29,12)+1):
                yield j,i,p
def sweep(n=N):
    offers=signs=0;dead=bad=0;rows=[];front={};late=0;worst={};reject=[];first=[];count=0
    for j,i,p in families5(n):
        offers+=1
        t=n-j+1
        B=motor(j,i,p,t)
        if B+sky(i,t,27)<TARGET:continue
        signs+=1
        for r in range(28):
            M=B+sky(i,10,r)+tail(i,11,t,r)
            if M<TARGET:continue
            a=earliest(j,i,p,t,r)
            z=limit(i,t,r)
            if a>z:continue
            late=max(late,j+z-1)
            first.append([j,i,p,r,a,z,M])
            for c in range(a,z+1):
                day=j+c-1
                D=barrier(day)+(extra(day) if a>1 else 0)
                for kind,hit in families(j-p,p,r,c):
                    count+=1
                    H=M-4001*hit
                    if H<TARGET:dead+=1;continue
                    k=capacity(i,t,r,p,c,H)
                    x=width(p,r,a,c,k,kind)
                    front[kind]=front.get(kind,0)+1
                    paid=[x-D,j,i,p,r,a,c,day,k,kind,H,D]
                    if x<D:
                        worst[kind]=max(worst.get(kind,[]),paid)
                        continue
                    if kind!='two' or p>2 or p+c-1>24 or a>14-p:
                        reject.append(paid);continue
                    finer=second(i,t,p,r,a,c,H)
                    rows.append([paid,finer])
                    if not finer or max(o[3]for o in finer)>=D:reject.append(paid)
    return dict(offers=offers,kept=signs,dates=len(first),dayHash=sha(json.dumps(first,separators=(',',':'))),
        latest=late,classes=front,most=worst,count=count,dead=dead,lateOrders=rows,unresolved=reject)
if __name__=='__main__':
    for n in sys.argv[1:]:
        z=sweep(int(n))
        print(n,z['offers'],z['kept'],z['dates'],z['count'],z['latest'],len(z['unresolved']),len(z['lateOrders']))
        print(z['classes'],{k:v[0]for k,v in z['most'].items()},z['unresolved'][:1])
~~~~~~

<a id="src-stage5-py"></a>
## stage5.py

[回到本节](README.md)

~~~~~~python
"""Spatial and clock cuts for room 5. Everything is offline."""
from spool5 import *
from static5 import clean
import fountain,lower5
from fractions import Fraction
W5=P/'winch'
def history():
    import portal,verify_alcove
    need(Path(verify_alcove.__file__).resolve().parent==A9,'import')
    a=read(A9/'certificate.json')
    f=A9/'certificate.json'
    need(sh(f)=='4023a1e7d82fe2a7bd42d178052341962668f9435d06dda552fdd9f844a56293','Alcove')
    need(portal.pins()==a['parents'] and all(sh(A9/k)==m for k,m in a['files'].items()),'ancestors')
    need(portal.anchors()==a['sources']and portal.restart()==a['respawn']and
         verify_alcove.logic()==a['logic'],'upstream')
    x=portal.graph();pr=portal.profile(x)
    need(json.loads(json.dumps(pr))==a['profile'] and portal.total(pr)['bill']==a['bill'],'prior costs')
    for k in ('winch','abutment','beam3','isthmus'):
        b=cert(k)
        files=b['impl'] if k=='isthmus' else b['files']
        need(files and sh(P/k/'certificate.json')==a['parents'][k]and
             all(sh(P/k/q)==z for q,z in files.items()),'file chain '+k)
    need(cert('winch')['bill']['terms']==[118,118,120] and
         cert('beam3')['bill']['first6']==653 and
         [cert('abutment')['opening'][k][0]for k in ('padA','padW')]==[13,13],'previous fifth')
    return dict(**a['parents'],alcove9=sh(f))
def refs():
    kb=co5.rails.KB
    query=[
      ('Player',['if (forceMoveXTimer > 0f)','forceMoveXTimer -= Engine.DeltaTime;', 'moveX = forceMoveX;',
            'climbHopSolid = null;', 'climbHopSolid.Position != climbHopSolidPosition','MoveVExact((int)vector.Y);',
            'if (wallSpeedRetentionTimer > 0f)']),
      ('Player',['public void Jump(bool particles', 'Speed.X += 40f * (float)moveX;', 'Speed.Y = -105f;',
                 'varJumpSpeed = Speed.Y;', 'private void SuperJump()', 'Speed.X = 260f', 'Speed.X *= 1.25f;',
                 'private void WallJump(int dir)','else if (moveX != 0)', 'Speed.X = 130f', 'private void SuperWallJump(int dir)',
                 'varJumpTimer = 0.25f;', 'Speed.X = 170f','Speed.Y = -160f;','Speed += LiftBoost;']),
      ('Player',['private void NormalEnd()', 'wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;',
                 'private void ClimbBegin()', 'Speed.X = 0f;', 'Speed.Y *= 0.2f;', 'climbNoMoveTimer = 0.1f;',
                 'wallBoostTimer = 0f;', 'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;',
                 'private int ClimbUpdate()', 'climbNoMoveTimer -= Engine.DeltaTime;', 'ClimbHop();','return 0;',
                 'if (climbNoMoveTimer <= 0f)','else if (SlipCheck())','ClimbHop();','return 0;']),
      ('Player',['private void ClimbHop()', 'climbHopSolid = CollideFirst<Solid>', 'climbHopSolidPosition = climbHopSolid.Position;',
              'hopWaitXSpeed = (float)Facing * 100f;', 'Speed.Y = Math.Min(Speed.Y, -120f);','forceMoveX = 0;',
              'forceMoveXTimer = 0.2f;']),
      ('Player',['private void DashBegin()', 'dashCooldownTimer = 0.2f;', 'dashAttackTimer = 0.3f;',
              'Speed = Vector2.Zero;', 'private int DashUpdate()', 'if (SuperWallJumpAngleCheck)','SuperWallJump(-1);',
              'private IEnumerator DashCoroutine()', 'Vector2 speed = value * 240f;', 'Speed = speed;',
              'yield return 0.15f;', 'StateMachine.State = 0;']),
      ('Player',['private void OnCollideH', 'Rebound(', 'if (Speed.Y == 0f && Speed.X != 0f)',
             'MoveVExact(i * num);','MoveHExact(Math.Sign(Speed.X));','wallSpeedRetentionTimer = 0.06f;',
             'Speed.X = 0f;', 'dashAttackTimer = 0f;']),
      ('Actor',['public float LiftSpeedGraceTime = 0.16f;', 'lastLiftSpeed = value;', 'liftSpeedTimer = LiftSpeedGraceTime;',
          'base.Update();', 'liftSpeedTimer -= Engine.DeltaTime;', 'lastLiftSpeed = Vector2.Zero;']),
      ('Input',['GetAimVector(Facings','ThreeSixtyDashing','LastAim = new Vector2(0f, -1f);',
               'LastAim = new Vector2(Math.Sign(value.X), Math.Sign(value.Y)).SafeNormalize();']),
      ('Checkpoint',['SaveData.Instance.SetCheckpoint']),
      ('DashBlock',['Celeste.Freeze(0.05f);','return DashCollisionResults.Rebound;'])]
    ans=[]
    for k,words in query:
        f=kb/(k+'.cs')
        a=f.read_text(encoding='utf-8-sig')
        ans.append([k,sh(f),old.parent.hem.terms3.pl.order(a,words)])
    return ans
def clock():
    dt=Fraction(cert('switchback')['physics']['dt'])
    f=co5.portals.f32;D=f(dt)
    waits=[]
    for x in (.3,.25,.2,.16,.15,.1):
        q=f(x);k=0
        while q>0:q=f(q-D);k+=1
        waits.append(k)
    need(waits==[18,15,12,10,9,6]and D<0.016667,'read ages')
    a=co5.timing()
    need(a==cert('winch')['clocks'] and win.hi[:4]==[0,0,0,1]and win.speed[6]<=80<win.speed[7],'first pixel / heat')
    need(13+8+2==23 and 23+6==29 and 27+7==34 and 12+6>=18,'earliest hop')
    need(10+14+3==27 and 11+7-1==17 and 160+130-4*14<240,'hot expiry')
    checks=0
    for e in range(1,25):
        for k in range(max(0,e-12)+1):
            for rate in (0,1,2):
                u=Fraction((325+40*k)*(1201 if e>12 else 1000),1000)if not rate else Fraction((205 if rate==1 else 325)+49*k)
                need(f(f(u)*D)+2**-17<=step(e,k,rate) and step(e,k,rate)==lower5.lens(e,k,rate),'horizontal cover')
                checks+=1
    return dict(raw=a,timers=waits,checked=checks)
def cuts5(F,ceiling,start):
    # start is first column which HAS to be paid: column x is the
    # crossing from x to x+1. Wall corrections substitute one pixel.
    def solid(x,g,h):return bool(box(x-4,-g-h,8,h)&F)
    free=set()
    for x in range(start-5,1284):
        for g in range(824 if x<1239 else 700,ceiling+1):
            for h in (6,11):
                if solid(x,g,h):continue
                for v,k in ((1,5),(-1,4)):
                    if not solid(x,g+v,h):continue
                    z=next((j for j in range(1,k+1) if not solid(x+j,g+v,h)),0)
                    free.update(range(max(x,start,1244 if g<824 else start),min(1284,x+z)))
    return [ceiling,start,1284-start-len(free),sorted(free)]
def carCorners(F):
    # A solid high enough to change even a static edge's first valid
    # correction must intersect either the source probe or a shifted
    # probe. X>=1164 and g>=841 have no such right-going probes.
    # Only crossings with terminal g>=824 enter the western toll.
    steps=[]
    for i in range(31):
        for y in range(760+win.lo[i],761+win.hi[i]):
            for x in range(1152,1164):
                for g in range(823,842):
                    for h in (6,11):
                        def s(X,G):
                            return bool(box(X-4,-G-h,8,h)&F) or (1124<X<1164 and G<y and G+h>y-16)
                        if s(x,g):continue
                        for v,k in ((1,5),(-1,4)):
                            if g+v<824 or not s(x,g+v):continue
                            z=next((j for j in range(1,k+1) if not s(x+j,g+v)),0)
                            if z and x+z>1157:steps.append([i,y,g,x,h,v,z])
    return steps
def slips(rows):
    union=sorted({a for _,_,_,x,_,_,z in rows for a in range(max(1157,x),x+z)})
    need(len(rows)==40 and union==[1160,1161,1162,1163]and
         all(y==g and v==-1 and x+z==1164 for i,y,g,x,h,v,z in rows),'slide surface')
    first=20+min(t[0]for t in rows)
    need(first==47 and rows[0]==[27,827,827,1160,6,-1,4],'slide calendar')
    # The stored pointer, if active, has just sampled the current
    # integer car position BEFORE the down slip in the main V move.
    # Remaining positive credits plus g therefore never exceed 840.
    cap=max(1+g+(840-y) for i,y,g,x,h,v,z in rows)
    peak=1000*cap+sky(30,1+85-first,27)-sky(30,1,27)
    need(peak==1018015<TARGET and win.hi[26]==63,'slide tail')
    inv=841000+sum(max(4001,lower5.curve(30,d,27))for d in range(2,40))
    need(inv==peak,'slide reverse')
    return dict(steps=rows,union=union,first=first,roof=cap,peak=peak)
def geometry(F):
    a=co5.cuts()
    need(a==cert('winch')['geometry'],'parent floor')
    movable=box(1128,-760,32,16)
    initial=F|movable
    n=0
    for x,d in ((1124,1),(1164,-1)):
        for g in range(721,901):
            for h in (6,11):
                if not box(x-4,-g-h,8,h)&initial:
                    need(not box(x-4+d,-g-h,8,h)&initial,'flush grip')
                    n+=1
    need(all(box(x-4,-g-6,8,6)&F for x in range(1157,1244)for g in range(811,824)),'beam')
    need(all(box(x-4,-g-6,8,6)&F for x in range(1221,1236)for g in range(704,872)),'column')
    need(all(box(x-4,-g-h,8,h)&F or not box(x-4,-g-h+4,8,h)&F
        for x in range(1028,1285)for g in range(709,721)for h in(6,11)),'bottom gap')
    # Outward door on the left from 5z to 5. The wall reaches well above
    # the possible side sweep, even with the room-top clamp loosened.
    need(all(box(x-4,-g-6,8,6)&F for x in range(1021,1036)for g in range(779,1057)),'west lintel')
    arms=[cuts5(F,level,x)for level in (956,965,1050) for x in (1167,1157)]
    need([x[2]for x in arms]==[108,118,103,113,99,104],'tolls')
    return dict(ground=a,grips=n,prices=arms,car=slips(carCorners(F)))
def stationary(d):
    need(d['cfg']=='53-21-0' and d['head']==[53,21,0,64374447,0],'cold counts')
    need(d['src']==[sha(s)for s in [clean(),grid5(True)+grid5(False),file5('meter.cpp')]],'cold identity')
    v=d['rows']
    need(len(v)==53 and all(len(r)==18 and r[0]==i and not any(r[k]for k in (9,10,16,17))
                and r[11]<1284 and r[12]<1014 and r[15]>0 for i,r in enumerate(v,1)),'cold gate')
    need(all(r[12]<900 for r in v[:22])and not any(r[2]or r[3]for r in v[:20]),'no earlier latch')
    days=[13,13,22,28,29,46]
    for k,x in zip((1,4,5,6,7,8),days,strict=True):
        need(all(r[k]==(x if r[0]>=x else 0)for r in v),'front')
    cost=tail(0,1,32,0)
    need(EAST+cost<TARGET and 54+37>85,'unpowered tail')
    return dict(first=days,visits=d['head'][3],east=max(r[11]for r in v),north=max(r[12]for r in v),limit=EAST+cost)
def circles():
    # Enumerate up to 3 charged edges; "1" is a free return but takes
    # at least six charged edges to reach 6 again.
    G=cert('bubblegate')['cut']['adj'];routes=[]
    def walk(v):
        if v[-1]=='6':
            routes.append(v);return
        if len(v)>=4:return
        for x in G[v[-1]]:
            if x!='1':walk(v+[x])
    walk(['5'])
    need(sorted(routes)==[['5','3b','5','6'],['5','5a','5','6'],['5','5z','5','6'],['5','6']],'routes')
    r=atlas()[1]
    pos=[[r[j][k]for k in ('x','y','width','height')]for j in ('3b','5a','5z','5')]
    need(pos==[[872,-736,320,180],[1344,-824,320,200],[704,-1024,320,288],[1024,-1024,320,288]],'sides')
    need(all(t['type']!='zipMover'for t in r['5z']['entities']+r['3b']['entities']),'side movers')
    need([(d['y'],d['nodes'])for d in r['5a']['entities']if d['type']=='zipMover']==[(-696,[[1512,-728]])],'side lift')
    # static passage back at <=880 (west 5z <=783), give instant spring
    # and top for free, 8 x 5 before a ride could contribute, waive two.
    need(903+8*5<1019 and 3*40+9-2==127 and 4*37==148,'loop')
    return dict(routes=routes,anchors=pos,price=[127,148,6*37])
def recovery(n=59):
    b=cert('baton')['rails']['reentry']
    columns=[max(t[d]for t in b)for d in range(7)]
    need(max(columns[:5])<68 and 1124-1056==68 and 1336-1164>68,'restart reach')
    # Grant the first rider at 5 and a motor phase at 13.
    v=[]
    for j in range(13,n+1):
        for i in range(1,min(30,j-12)+1):
            reach=max(win.hi[min(30,j+12-12,s+13)]-win.lo[s]for s in range(max(i-2,0),i+1))
            v.append([(766+win.hi[i]+reach+17)*1000+sky(i,n-j+1,27),j,i])
    # The stationary car is not able to perform a five-pixel squish.
    # Even raising the actual two H<=753 spawns to its roof plus
    # a full pixel gives 761, which also dominates both low slats.
    need(all(y==-752 for x,y in atlas()[1]['5']['spawns']),'reset points')
    need(766000+17000+4001*59==1019059,'old reset near miss')
    v.append([761000+17*1000+4001*n,0,0])
    need(max(v)[0]<TARGET,'restart altitude')
    return dict(bounds=columns,receipt=win.norm(v),cost=26+n+1+40)
if __name__=='__main__':
    print('sources',len(refs()),clock()['checked'])
    print('geometry',geometry(atlas()[3])['grips'],circles()['price'])
    print('cold',stationary(read(Q5/'mill-53-21-0.json')))
    print('reset',recovery())
~~~~~~

<a id="src-static5-py"></a>
## static5.py

[回到本节](README.md)

~~~~~~python
"""No early altitude discard, including after a fall beyond the tall lip."""
from sill5 import *
def clean():
    return change(cbase(),'        if(!start.testing && max(754,1025-f)*1000+4001*(horizon-tick)<872000)return;','')
def generate(dates=53,save=False,mode=0):
    cfg=f'{dates}-21-{mode}';a=time.monotonic()
    with tempfile.TemporaryDirectory(dir=Q5)as tmp:
        b,r,s=build(Path(tmp),clean(),grid5(True)+grid5(False),file5('meter.cpp'))
        try:txt=wsl(b,r,*cfg.split('-'),timeout=542)
        except subprocess.CalledProcessError as e:print(e.stderr[:330]);raise
    rows=[list(map(int,v.split()))for v in txt.splitlines()]
    data=dict(cfg=cfg,src=s,head=rows[0],rows=rows[1:])
    f=Q5/f'mill-{cfg}.json'
    if save or f.exists():record(f,data,save)
    print(cfg,rows[0],rows[-1],round(time.monotonic()-a,1),flush=True)
    return data
if __name__=='__main__':
    generate(int(sys.argv[1]),'--write'in sys.argv,16 if '--dense'in sys.argv else 0)
~~~~~~

<a id="src-verify-pulley-py"></a>
## verify_pulley.py

[回到本节](README.md)

~~~~~~python
"""Offline: rebuild five's necessities, test cuts, run kernel and old-film probes.
--full also reruns both orders of the C++ contour; neither order is a beam."""
import copy
from prices5 import *
import logic5,probe5,static5
def cold(d,write):
    src={'dry.inc':clean(),'field.txt':grid5(True)+grid5(False)}
    for k,v in src.items():
        path=Q5/k
        if write:path.write_bytes(v.encode())
        need(path.read_bytes()==v.encode(),'artifact '+k)
    dense=read(Q5/'mill-53-21-16.json')
    need(dense=={**d,'cfg':'53-21-16','head':[53,21,16,64374447,0]},'cold order')
    need(sh(Q5/'mill-53-21-0.json')=='e0b5cb2314a728ad542a0cd99a53e42f2859e3e59551b5a8fe0ed465263a6978',
         'first clean film')
    return {'queue':d['head'],'dense':dense['head'],'last':d['rows'][-1]}
def noise(d,a):
    out={}
    def reject(name,why,fn):
        try:fn()
        except ValueError as e:
            need(str(e)==why,(name,str(e)))
            out[name]=why
            return
        raise ValueError('missed '+name)
    for i,k,v,msg in ((20,9,21,'cold gate'),(22,10,1,'cold gate'),(49,15,0,'cold gate'),(12,1,0,'front'),
                      (18,2,19,'no earlier latch'),(1,4,2,'front'),(47,11,1284,'cold gate')):
        u=copy.deepcopy(d);u['rows'][i][k]=v
        reject('cold '+str((i+1,k)),msg,lambda:staticbook(u))
    u=copy.deepcopy(d);u['src'][0]=sha(cbase())
    reject('old height rule','cold identity',lambda:staticbook(u))
    F=atlas()[3]
    for t,msg in [((153,-102),'column'),((151,-103),'beam'),((128,-117),'west lintel')]:
        need(t in F,'lost cell')
        reject('tile '+str(t),msg,lambda:geometry(F-{t}))
    for k in ('layers','back'):
        u=copy.deepcopy(a);u[k]['unresolved']=[1]
        reject('not empty '+k,'room',lambda:combine(u))
    for k,v in [('reset','cost'),('detour','price')]:
        u=copy.deepcopy(a);u[k][v]=125 if k=='reset'else[125,148,222]
        reject('price '+k,'special starts',lambda:combine(u))
    u=copy.deepcopy(a['layers']);u['lateOrders'][0][1].pop()
    reject('drop a launch','split price',lambda:logic5.payload(u))
    pre=Q5/'before-slip.json'
    need(sh(pre)=='a30af4db2a0ef731d991d56aac32e90b87cc325a63857ef91e23478264d256ef','first uncovered motion')
    stale=bounce(0)
    need(stale['after']==read(pre)['bounce']['after']and stale['after']['size']==3000,'old spring')
    u={**a,'bounce':stale}
    reject('static only','room',lambda:combine(u))
    rows=carCorners(F)
    reject('skip slide','slide surface',lambda:slips(rows[1:]))
    rows[0][0]=26
    reject('earlier slide','slide calendar',lambda:slips(rows))
    reject('unpaid slide','room',lambda:combine({**a,'carLimit':1019000}))
    return out
def guard(a):
    z=a['layers'];margins=[];cut=[];split=[]
    for s,orders in z['lateOrders']:
        _,j,i,p,r,b,c,day,k,kind,H,D=s
        after=max(x[3]for x in orders)
        absent=max(lower5.cover(p,r,b,c,k,kind,u)for u,h,n,x in orders)
        margins.append(D-after);cut.append(D-absent)
        split.append([j,i,p,r,c,H,D,len(orders),after,absent])
    need(min(margins)==7 and sum(x<=0 for x in cut)==9,'second fee relevant')
    tooFar=sweep(86)
    need(len(tooFar['unresolved'])==1000,'86 not excluded')
    return dict(noSecondTime=cut,margins=margins,split=split,overrun=[len(tooFar['unresolved']),tooFar['unresolved'][0]],
                failedReset=766000+17000+59*4001,corrected=a['reset']['receipt'][1][0])
def verify(write=False,full=False):
    parents=history()
    d=raw()
    if full:
        for m in (0,16):
            static5.generate(53,mode=m)
    orders=cold(d,write)
    anchors=refs();terrain=geometry(atlas()[3]);clocks=clock()
    a=ledger(d);tests=noise(d,a);sensitivity=guard(a)
    need(terrain['grips']==470 and clocks['checked']==306 and len(parents)==40,'coverage')
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==a['security']['official']and u['valid']and u['recorded_from_start']and u['completed']
         and u['map']=='Celeste/1-ForsakenCity'and u['side']=='A'and u['slot']==14
         and u['paid_game_ticks']==2887 and u['native_ticks_100ns']==2887*170000,'native')
    print('accounts',a['bill']['terms5'],a['back']['cases'],a['back']['nearest'],len(tests),flush=True)
    controls=probe5.verify()
    need([controls['edges'],controls['distinct']]==[498,84]and controls['src']==d['src']
         and [x[0]for x in controls['stages']]==['1 tested 354','1 tested 144'],'physical')
    print('film',controls['edges'],controls['fast']['hot'],flush=True)
    h=logic5.run(write,a['layers'])
    names=['sill5.py','meter.cpp','static5.py','dry.inc','field.txt','mill-53-21-0.json','mill-53-21-16.json','before-slip.json',
           'spool5.py','lower5.py','stage5.py','prices5.py','probe5.py','logic5.py','Prices.lean','Pulley.lean','verify_pulley.py']
    return dict(parents=parents,files={k:sh(Q5/k)for k in names},sources=anchors,terrain=terrain,clocks=clocks,
                **a,orders=orders,controls=controls,rejected=tests,sensitivity=sensitivity,logic=h,liveGameAdvanced=False)
if __name__=='__main__':
    make='--write'in sys.argv
    z=verify(make,'--full'in sys.argv)
    f=Q5/'certificate.json'
    v=(json.dumps(z,ensure_ascii=False,indent=1)+'\n').encode()
    if make:f.write_bytes(v)
    need(f.read_bytes()==v,'sealed Pulley')
    print('verified',z['bill']['ms'],z['bill']['westMs'],z['logic']['checks'],sh(f))
~~~~~~
