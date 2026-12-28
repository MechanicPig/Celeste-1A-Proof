# keystone12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Keystone.lean](Keystone.lean)

- [audit12.py](#src-audit12-py)
- [Base.lean](#src-base-lean)
- [carry12.py](#src-carry12-py)
- [control.cpp](#src-control-cpp)
- [control.inc](#src-control-inc)
- [duplex.py](#src-duplex-py)
- [formal12.py](#src-formal12-py)
- [interval.py](#src-interval-py)
- [invoice12.py](#src-invoice12-py)
- [law12.py](#src-law12-py)
- [line12.py](#src-line12-py)
- [master.cpp](#src-master-cpp)
- [master.inc](#src-master-inc)
- [passage12.py](#src-passage12-py)
- [pilot12.py](#src-pilot12-py)
- [probe.cpp](#src-probe-cpp)
- [screen.py](#src-screen-py)
- [shadow12.py](#src-shadow12-py)
- [spotlight.py](#src-spotlight-py)
- [verify_keystone.py](#src-verify-keystone-py)
- [wide.cpp](#src-wide-cpp)
- [wide.inc](#src-wide-inc)

<a id="src-audit12-py"></a>
## audit12.py

[回到本节](README.md)

~~~~~~python
"""Falsification controls. No editing upstream approvals."""
from shadow12 import *
def probe(p):
    s,r,d=line(p)
    d=d.split('int main(int argc')[0]+(Z/'probe.cpp').read_text(encoding='utf8')
    with tempfile.TemporaryDirectory(dir=Z)as f:
        m,g,src=b.build(Path(f),s,r,d)
        raw=wsl(m,g,timeout=60)
    f=[list(map(int,w.split()))for w in raw.splitlines()]
    w=205 if p=='pair'else 240
    v=max(222,w)
    need(f==[[205,240,240,240,0,w,w,w,0],[240,v],[v,v],[0,0]],'split control')
    return dict(sample=f,digest=src)
def fail_tests():
    table={k:loadtask(k)for k in tasks};s=cert('sieve')['upperRooms']['sensor']
    main='line-M-pair-68';R='grid-R-pair-45';neg={}
    def fails(tag,reason,fn):
        try:fn()
        except ValueError as e:
            need(str(e)==reason,'wrong failure '+tag+':'+str(e))
            neg[tag]=reason;return
        raise ValueError('missed negative '+tag)
    def mutate(tag,msg,alter,key=main,rates=False):
        t=copy.deepcopy(table)
        alter(t[key])
        fn=(lambda:handoff(t,s))if rates else (lambda:validate(key,t[key]))
        fails(tag,msg,fn)
    def ahead(v,j,d):
        for r in v['rows']:r[j]=d if r[0]>=d else 0
    mutate('low-22','arm',lambda v:ahead(v,1,22))
    mutate('high-38','arm',lambda v:ahead(v,2,38))
    mutate('early-hop','arm',lambda v:ahead(v,5,32))
    mutate('west-return','outside',lambda v:ahead(v,4,39))
    mutate('raw-as-pair','implementation',lambda v:v.update(src=table['line-M-raw-68']['src']))
    mutate('rebuild-short','chronology',lambda v:v['rows'].pop(),R)
    mutate('wrong-layer','lane',lambda v:v.update(l='A'))
    mutate('unpriced-sentinel','bounded field',lambda v:v['rows'][9].__setitem__(18,2450))
    mutate('precredit','pre',lambda v:v['rows'][65].__setitem__(32,2785001))
    mutate('double-corner','hour',lambda v:v['rows'][65].__setitem__(34,2785000),rates=True)
    mutate('fast-last','reserve',lambda v:v['rows'][64].__setitem__(18,1201),rates=True)
    mutate('rise','comparison',lambda v:v['rows'][60].__setitem__(11,2787000),rates=True)
    fails('super-ticket','rise',lambda:den([0,4002]+s[2:]))
    fails('old-window','scope',lambda:total(70))
    fails('one-less','scope',lambda:total(69,46,53))
    fails('over-charge','graph',lambda:total(corner=12))
    link=handoff(table,s);loose=shadow(link)
    blocks=loose['blocks']
    fails('merge-across-gap','continuity',lambda:decode(blocks[:3]+blocks[4:]))
    fails('drop-terminal','end',lambda:decode(blocks[:-1]))
    return neg
if __name__=='__main__':
    print(len(fail_tests()),probe('pair')['sample'],probe('raw')['sample'])
~~~~~~

<a id="src-base-lean"></a>
## Base.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxRecDepth 5000
set_option maxHeartbeats 7000000
namespace Keystone

-- The two components may have different maxima. The larger raw
-- amplitude is never a lower bound on what can be spent.
structure Ledger where
  raw : Nat
  usable : Nat

def Covers (d : Ledger) (u : Nat) (ok : Prop) :=
  u ≤ d.raw ∧ (ok → u ≤ d.usable)

def ledgerJoin (d e : Ledger) : Ledger :=
  ⟨max d.raw e.raw, max d.usable e.usable⟩

theorem merge {u : Nat} {ok : Prop} {d e : Ledger}
    (h : Covers d u ok ∨ Covers e u ok) : Covers (ledgerJoin d e) u ok := by
  simp only [Covers,ledgerJoin] at *
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> exact ⟨by omega, fun p => by have := h' p; omega⟩

theorem reject {d : Ledger} {u : Nat} {ok : Prop} (z : Covers d u ok)
    (cut : 205 < u → ¬ ok) : Covers ⟨d.raw,min d.usable 205⟩ u ok := by
  refine ⟨z.1,fun p => ?_⟩
  have := z.2 p
  have c : u ≤ 205 := Nat.le_of_not_gt (fun h => cut h p)
  exact Nat.le_min.mpr ⟨this, c⟩

theorem payable {u v w f : Nat} {d : Ledger} {ok : Prop}
    (covered : Covers d u ok) (same : ok → w ≤ max f (max (v+49) u))
    (elsewhere : ¬ok → w ≤ max f (v+49)) : w ≤ max f (max (v+49) d.usable) := by
  by_cases h : ok
  · have := covered.2 h; have := same h; omega
  · have := elsewhere h; omega

theorem eastAligned {x col d : Int} (probe : 0 < d) (cap : d ≤ 5)
    (hit : 8*col < 8*x+d) : 8*col < 8*x+1 := by omega

-- First physical movement; two direct updates and two through the
-- following pointer are paid for even if the actor order were to flip.
theorem firstMove {l h a b : Nat} (low : 23 ≤ l) (high : 39 ≤ h)
    (A : l+15 ≤ a) (B : h+15 ≤ b) : 38 ≤ a ∧ 53 < b := by omega
theorem shift {d s t w : Nat} (a : d ≤ 3) (b : s ≤ 3) (c : t ≤ 3) (e : w ≤ 3) :
    t+w ≤ 6 ∧ d+s+t+w ≤ 12 := by omega
theorem pointer {p q : Nat} (arm : 34 ≤ p) (later : p ≤ q) (elapsed : q-p ≤ 13) :
    q-p ≤ min (q-34) 13 := by omega

-- g is the integer foot coordinate at first horizontal contact.
-- In the sole difficult phase a 4 px corner at g=2785 is not available.
theorem lip {g next : Nat} (hi : g ≤ 2785)
    (motion : next ≤ g+3 ∨ (g < 2785 ∧ next ≤ g+4)) : next ≤ 2788 := by omega

def Eligible (k f : Nat) :=
  2 ≤ k ∧ (15 ≤ k ∨ 2797000 ≤ 1000*f + 4001*k)
def Finishes (t h l f : Nat) := t ≤ l ∧ 1000*f ≤ h + 4001*(l-t)

theorem sealedMouth {f k : Nat} (cap : f ≤ 2792)
    (rise : 15 ≤ k ∨ 2797000 ≤ 1000*f + 4001*k) : Eligible k f := by
  exact ⟨by omega,rise⟩

theorem earliest {t h l k f : Nat} (early : 54 ≤ t)
    (closed : h + 4001*68 < 2797000+4001*t)
    (continues : Finishes t h l f) (able : Eligible k f) : 69 ≤ l+k := by
  unfold Eligible at able
  unfold Finishes at continues
  omega
theorem sole {l k f : Nat} (seen : 66 ≤ l)
    (cap : l = 66 → f ≤ 2788) (able : Eligible k f) : 69 ≤ l+k := by
  unfold Eligible at able
  omega
theorem later {t l k f : Nat} (d : 54 ≤ t) (continues : Finishes t 2735001 l f)
    (able : Eligible k f) : 69 ≤ l+k := by
  apply earliest d _ continues able
  omega
theorem rawPre {t h l k f : Nat} (early : 54 ≤ t)
    (closed : h + 4001*64 < 2797000+4001*t)
    (continues : Finishes t h l f) (able : Eligible k f) : 65 ≤ l+k := by
  unfold Eligible at able
  unfold Finishes at continues
  omega

-- No extension of a short-window price to the return stroke.
theorem through {l k r : Nat} (first : 54 ≤ l) (head : 69 ≤ l+k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ l+r := by omega
theorem second {l k r : Nat} (first : 54 ≤ l) (head : 15 ≤ k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ l+26+r := by omega
theorem restart {l k r : Nat} (first : 46 ≤ l) (head : 1 ≤ k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ 26+l+r := by omega
theorem both {l k r : Nat} (first : 46 ≤ l) (head : 15 ≤ k)
    (tail : r ≤ 65 → k+51 ≤ r) : 120 ≤ 52+l+r := by omega
theorem pillar {t : Nat} (high : 2749 ≤ 2698+5*t) : 11 ≤ t := by omega
theorem entry {n : Nat} (doors : 120+80 ≤ n ∨ 160+11+37 ≤ n ∨ 160+54 ≤ n ∨
    160+26+37 ≤ n ∨ 185+26 ≤ n ∨ 222 ≤ n) : 200 ≤ n := by omega
theorem east {n a : Nat} (through12 : 200 ≤ a)
    (path : 344+102+40+a+47 ≤ n ∨ 344+86+31+40+a+47 ≤ n ∨ 344+400 ≤ n ∨ 166+582 ≤ n) :
    733 ≤ n := by omega
theorem chapter {n pre tail : Nat} (first : 1371 ≤ pre)
    (branch : 733 ≤ tail ∨ 791 ≤ tail) (sum : pre+tail ≤ n) : 2104 ≤ n := by omega
theorem rangeCheck : 2104*17 = 35768 ∧ 2887-2104 = 783 ∧ 2162 ≤ 2192 := by decide
~~~~~~

<a id="src-carry12-py"></a>
## carry12.py

[回到本节](README.md)

~~~~~~python
"""Compare inert and coupled carriers, no fork of concrete inputs."""
from interval import *
def program(p,T,dy):
    s,r,d=edit('pws',T,dy)
    if 'b'not in p:
        # Keep all of the westward reserves, even those about to expire.
        d=change(d,'(w,n,32)','(w,n,32|8388608)')
        s=change(s,'if(e>0&&!a.mayR)','if(false)')
    if 'u'in p:
        a=s.index('                int n=x+3408')
        s=s[:a]+'                int n=12;\n'+s[s.index('                for(int i=1;i<=n&&f+i<=m.sy;',a):]
    if 'f'in p:
        s=change(s,'if(tick>10&&!(mode&131072))','if(false)')
    if 'e'in p:
        # compare broad fields: remove anticipatory grip filters
        for j,m in [('x<=z.x-4','+'),('x>=z.x+z.w+4','-')]:
            s=change(s,j+'&&z.hits(x'+m,'z.hits(x'+m,2)
    if 'm'in p:
        d=change(d,"l=='A'||l=='I'","l=='A'||l=='M'||l=='I'")
        d=change(d,'        e.advance();', '''        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        e.advance();''')
    return s,r,d
def check(p,l,n,T,dy,write=False):
    r=program(p,T,dy)
    y=run(p,l,n,write,recipe=r,name=f'c{T}_{dy}')
    print(evals(False,y)[:6],flush=True)
    return y
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        p,l,n,cut,dy=arg.split(':')
        check(p,l,int(n),int(cut),int(dy),'--write'in sys.argv)
~~~~~~

<a id="src-control-cpp"></a>
## control.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
    int n=0,east=0,west=0,peak=0,side=0,hold=0,opening=0,lane=0,speed=0,maxH=0;
    void note(int&d){if(!d)d=t;}
    bool check(int st,int key,A p){
        int x=3408+key%W,h=2912-key/W%Y;
        if(!t)return false;
        int H=h*1000+max(0,2*int(p.cred)-1000);
        if(x>=3815){
            note(exit);n++;
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(x<3413||h>=2900)note(guard);
        if(h>=2805)note(broad);
        if(x>=3565&&h>=2752)note(stone);
        if(x>=3621&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(!st){
            if(t>=53&&(x<3625||(h>=2760&&x<=3668)))return true;
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }
            if(x>=3492&&x<=3516&&h>=2750)note(arm);
            if(x>=3480&&x<=3529&&h>=2778)note(lip);
            if((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))note(high);
            peak=max(peak,h);
            if(x>=3480&&x<=3530){side=max(side,h);hold=max(hold,max(int(p.r),int(p.sr)));}
            if(x>=3621&&h<=2730)opening=max(opening,max(int(p.r),int(p.sr)));
            speed=max(speed,max(int(p.r),int(p.sr)));lane=max(lane,x);maxH=max(maxH,H);
        }
        return false;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static bool hit(int st,int key,A p){return o.check(st,key,p);}
int main(int argc,char**argv){
    require(argc==4||argc==5,"board lane n [test]");
    ifstream f(argv[1]);Map w,after;w.read(f);after.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|8388608);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    if(argc==5){ifstream in(argv[4]);e.probes(in);require(in.eof(),"partial");return 0;}
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    A b{};b.clk=1;b.cred=b.down=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(32,216,1),b);}
    else if(l=='S'){
        e.tick=o.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=b.down=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }else{
        require(l=='A'||l=='M'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        if(o.t==38){e.m=after;e.layout();}
        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<endl;
    }
}
~~~~~~

<a id="src-control-inc"></a>
## control.inc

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
constexpr int W=416, Y=264, LO=4, HI=413, N=Y*W, Q=213, INF=32767;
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
    uint16_t fall,down,leg,pad[5];
    void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);full();}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();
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
    array<string,39> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==58,"bad tiles");}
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
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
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
                a.threeR|=x<=z.x-4&&z.hits(x+3,y,11);
                a.threeL|=x>=z.x+z.w+4&&z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=x>=z.x+z.w+4&&z.hits(x-i,y,11);
                    a.right|=x<=z.x-4&&z.hits(x+i,y,11);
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
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+40)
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
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            // The actual register survives to the next query.
            // Only the part usable in that query gets a smaller bound.
            if(tick>10&&e<0&&!a.mayL)for(int j=0;j<4;j++)
                v.pad[j]=min<int>(205,v.pad[j]);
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
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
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
        if(!a.blockedR)v.r=max(p.r,p.pad[0]);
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
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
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
            if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }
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
        start.drain([&](int x,int f,int q,A a){
            if(tick>=38&&tick<=53&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]={3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614};
            if(tick>=38&&tick<=53&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=(x+3408>=3480&&x+3408<=3523)?12:6;
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });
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
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                pre.full();start.add(old,pre);advance();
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

<a id="src-duplex-py"></a>
## duplex.py

[回到本节](README.md)

~~~~~~python
"""Raw east WSR and possibly payable WSR are different coordinates."""
from passage12 import *
def duplex(s,ablate=False):
    s=change(s,'void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;}', '''void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}''')
    s=change(s,'sr4=max(sr4,v);}', 'sr4=max(sr4,v);full();}')
    # Every tick has at most one release attempt before any new sweep.
    s=change(s,'sr=right?sr2:0;sr2=right?sr3:0;sr3=right?sr4:0;sr4=0;',
             'sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();')
    s=change(s,'if(!a.blockedR)v.r=max(p.r,p.sr);','if(!a.blockedR)v.r=max(p.r,p.pad[0]);')
    s=change(s,'sr>p.r){','pad[0]>p.r){')
    old='''            if(tick>5&&!(mode&8388608)&&e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(tick>5&&!(mode&8388608)&&e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;
'''
    s=change(s,old,'')
    a=s.index('            if(tick>10&&!(mode&131072)){')
    b=s.index('            if(e>=0&&a.mayR)',a)
    s=s[:a]+('' if ablate else '''            // The actual register survives to the next query.
            // Only the part usable in that query gets a smaller bound.
            if(tick>10&&e<0&&!a.mayL)for(int j=0;j<4;j++)
                v.pad[j]=min<int>(205,v.pad[j]);
''')+s[b:]
    # Test sources without history import all raw fields as usable.
    s=change(s,'start.add(old,pre);advance();','pre.full();start.add(old,pre);advance();')
    return s
def recipe(test='pair'):
    need(test in ('pair','both','raw','guard'),'version')
    s,r,d=code('invoice')
    s=duplex(s,test=='raw')
    s=change(s,'&&x+3408>=3480&&x+3408<=','&&x+3408<=',2)
    s=change(s,'int n=12;', 'int n=(x+3408>=3480&&x+3408<=3523)?12:6;')
    # ignore the direction of wall availability in the widest trial only
    if test=='both':
        for j,m in [('x<=z.x-4','+'),('x>=z.x+z.w+4','-')]:
            s=change(s,j+'&&z.hits(x'+m,'z.hits(x'+m,2)
    if test=='guard':
        s=change(s,'if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r)','if(false)')
    return s,r,d
def rebuild(k,x='pair',write=False):
    y=run(x,k,days[k],write,recipe=recipe(x),name='grid')
    print(evals(False,y)[:5],flush=True)
    return y
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        rebuild(*arg.split(':'),'--write'in sys.argv)
~~~~~~

<a id="src-formal12-py"></a>
## formal12.py

[回到本节](README.md)

~~~~~~python
from audit12 import *
def document(x):
    r=(Z/'Base.lean').read_text(encoding='utf8').strip()+'\n'
    L=x['link'];s=x['shadow']
    rows=[(t,h)for t,h,c in L['test']]
    raw=[tuple([v[0],v[3]])for v in L['prices']['line-M-raw-68']['rows']]
    r+="""
def sealedOn (n : Nat) (p : Nat × Nat) : Bool :=
  decide (54 ≤ p.1 ∧ p.2 + 4001*n < 2797000+4001*p.1)
def invoice (f : Nat) (p : Nat × Nat) : Nat :=
  let t := p.1
  let base := t+(1000*f-p.2+4000)/4001
  if t == 66 && f > 2788 then max 67 base else base
def cost (f : Nat) (cs : List (Nat × Nat)) :=
  cs.foldl (fun a b => min a (invoice f b)) 200
theorem addShared {u v d : Nat} (q : u ≤ v) : u+d ≤ v+d := by omega
theorem membership {n t h : Nat} {xs : List (Nat × Nat)} (w : (t,h) ∈ xs)
    (test : xs.all (sealedOn n) = true) : 54 ≤ t ∧ h + 4001*n < 2797000+4001*t := by
  have k := List.all_eq_true.mp test (t,h) w
  exact of_decide_eq_true k
"""
    r+='def earlier : List (Nat × Nat) := '+str(rows)+'\n'
    r+='def priorWide : List (Nat × Nat) := '+str(raw)+'\n'
    r+="""
theorem earlyCheck : earlier.all (sealedOn 68) = true := by decide
theorem weakerCheck : priorWide.all (sealedOn 64) = true := by decide
theorem certify {l k f t h : Nat} (able : Eligible k f)
    (inList : (t,h) ∈ earlier) (path : Finishes t h l f) : 69 ≤ l+k :=
  let a := membership inList earlyCheck
  earliest a.1 a.2 path able
theorem wider {l k f t h : Nat} (able : Eligible k f)
    (inList : (t,h) ∈ priorWide) (path : Finishes t h l f) : 65 ≤ l+k :=
  let a := membership inList weakerCheck
  rawPre a.1 a.2 path able
def all : List (Nat × Nat) := (54,2735001)::(66,2789501)::(69,2792000)::earlier
def small : List (Nat × Nat) := [(54,2735001),(62,2770501),(66,2789501)]
def store (v : Nat × Nat × Nat) : Bool :=
  let f := v.1
  decide (cost f all = v.2.1 ∧ cost f small = v.2.1 ∧ 69 ≤ v.2.1 + v.2.2)
"""
    d=[(f,u,v)for f,(u,v)in enumerate(decode(s['blocks']),2680)]
    for n in range(0,113,15):
        r+='theorem span'+str(n)+'Check : ('+str(d[n:n+15])+ ' : List (Nat × Nat × Nat)).all store = true := by decide\n'
    r+="""
theorem mustKeepCheck :
    cost 2720 (small.filter (fun p => p.1 != 54)) > cost 2720 all ∧
    cost 2768 (small.filter (fun p => p.1 != 62)) > cost 2768 all ∧
    cost 2787 (small.filter (fun p => p.1 != 66)) > cost 2787 all := by decide
theorem hiddenCheck : invoice 2791 (67,2791501) + 2 = 69 ∧
    cost 2791 small + 2 = 69 := by decide
"""
    names=re.findall(r'^theorem (\w+)',r,re.M)
    r+=''.join('#print axioms '+n+'\n'for n in names)+'end Keystone\n'
    return r,names
def formal(data,write=False):
    r,names=document(data)
    f=Z/'Keystone.lean'
    if write:f.write_bytes(r.encode())
    need(f.read_bytes()==r.encode(),'Lean source')
    v=subprocess.run([P.parent/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',f],
        capture_output=True,encoding='utf8',timeout=150)
    z=v.stdout.strip().splitlines()
    if v.returncode or v.stderr or len(z)!=len(names):
        print(v.stdout[:1061],v.stderr[:280])
        if v.returncode:(Z/'lean-errors.log').write_text(v.stdout+v.stderr,encoding='utf8')
        raise ValueError('kernel')
    for s,t in zip(names,z,strict=True):
        need(t.startswith("'Keystone."+s+"' ")and 'sorryAx'not in t and 'ofReduceBool'not in t,s)
        if s.endswith('Check'):need('does not depend on any axioms'in t,s)
    return dict(count=len(z),report=z)
if __name__=='__main__':
    a=inspect_all();a['shadow']=shadow(a['link'])
    print(formal(a,'--write'in sys.argv)['count'])
~~~~~~

<a id="src-interval-py"></a>
## interval.py

[回到本节](README.md)

~~~~~~python
"""A finite interval for unseen lower block phases; screen only."""
from screen import *
def layout(data,dy):
    v=data.splitlines()
    for i in range(3):
        j=5+3+16+i;x=3+11
        s=v[j]
        need(s[x:x+2]=='11','stone tiles')
        v[j]=s[:x]+'00'+s[x+2:]
    v[4]=' '.join(map(str,[1+dy]+[s for i in range(1+dy)for s in [88,128+i,16,24]]))
    return '\n'.join(v)+'\n'
def edit(p,T,dy):
    d=price(p)
    d=change(d,'Map w;w.read(f);','Map w,after;w.read(f);after.read(f);')
    d=change(d,'        e.advance();','''        if(o.t==38){e.m=after;e.layout();}
        e.advance();''')
    d=change(d,'        if(!st){','''        if(!st){
            if(t>='''+str(T)+'''&&(x<3625||(h>=2760&&x<=3668)))return true;''')
    src=body(p)
    src=change(src,'cells(N),horizon(lim),mode(what){','''cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});''')
    for dir,op,sign in [('R','x<=z.x-4','+'),('L','x>=z.x+z.w+4','-')]:
        for k in ['3','i']:
            u='z.hits(x'+sign+k+',y,11)'
            src=change(src,u,op+'&&'+u)
    src=change(src,'a.corner=2047;','a.corner=2047;',2)
    lim=b.radii()[0]
    src=change(src,'{begin(x,f,q,a);});','''{
            begin(x,f,q,a);
            static const int lim[]={'''+','.join(map(str,lim))+'''};
            if(tick>=38&&tick<='''+str(T)+'''&&x+3408>=3480&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=x+3408<3524?12:6;
                if(x+3408>=3524){
                    z.r=min<int>(z.r,391);
                    z.sr=min<int>(z.sr,391);
                    z.sr2=min<int>(z.sr2,391);
                    z.sr3=min<int>(z.sr3,391);
                    z.sr4=min<int>(z.sr4,391);
                }
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });''')
    return src,board('p'in p)+layout(board('p'in p),dy),d
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        p,l,n,cut,dy=arg.split(':')
        r=edit(p,int(cut),int(dy))
        y=run(p,l,int(n),'--write'in sys.argv,recipe=r,name=f'i{cut}_{dy}')
        print(evals(False,y)[:5],flush=True)
~~~~~~

<a id="src-invoice12-py"></a>
## invoice12.py

[回到本节](README.md)

~~~~~~python
"""Price dates and all door words independently of goal/root inputs."""
from law12 import *
tasks={'line-M-pair-68':(line,'M','pair',3821),'line-M-raw-68':(line,'M','raw',3821),
       'grid-M-pair-68':(recipe,'M','pair',3815),'grid-R-pair-45':(recipe,'R','pair',3815)}
def loadtask(key):return read(Z/(key+'.json'))
def validate(key,x):
    method,l,p,east=tasks[key];n=days[l]
    need([x['p'],x['l'],x['n']]==[p,l,n],'lane')
    need(x['src']==list(map(sha,method(p))),'implementation')
    rows=x['rows']
    need(len(rows)==n and all(len(r)==(35 if east==3821 else 32) and r[0]==d+1 for d,r in enumerate(rows)),'chronology')
    for i in range(1,10):
        hit=rows[-1][i]
        need((hit==0 or 1<=hit<=n) and all(r[i]==(hit if hit and r[0]>=hit else 0)for r in rows),'hit '+str(i))
    need(not rows[-1][4]and all(r[17]<east and r[22]>0 for r in rows),'outside')
    need(rows[-1][1]>=23 and rows[-1][5]>=33 and (rows[-1][2]or n+1)>=39,'arm')
    need(all(r[18]<=2400 or r[18]==32767 for r in rows),'bounded field')
    for r in rows:
        need(bool(r[10])==bool(max(r[11:13])),'empty')
        if east==3821:need(max(r[32:34])==r[11] and r[34]<=r[33],'pre')
    ids=[r[0]for r in rows if r[10]]
    need(rows[-1][9]==min(ids,default=0),'first')
    if l=='M':need(not ids or min(ids)>T,'early')
    else:need(not ids,'restart escape')
    return dict(sensors=rows[-1][1:10],last=rows[-1][20:23],east=ids,checked=n)
def den(s,extra=0):
    need(s[0]==0 and s[1]==4001 and s[14]==52690 and s[15]>=53000 and
         all(z<=4001*d for d,z in enumerate(s)),'rise')
    return [next(i for i,r in enumerate(s)if r+1000*max(2744,h+extra)>=2797000)for h in range(2680,2793)]
def handoff(d,v):
    f=den(v)
    need(f[-1]==2 and min(f)==2 and f[0]==15,'calendar')
    def least(t,h):
        return min([b.sleeve(t,h,i)+a,i,a]for i,a in enumerate(f,2680))
    long=least(T+1,2735001)
    need(long==[69,2680,15] and T+1==54,'late')
    costs={}
    for k,x in d.items():
        if tasks[k][1]=='R':continue
        receipts=[]
        for a in x['rows']:
            if not a[10]:continue
            h=max(a[11]+4001,a[12])+500
            receipts.append([a[0],a[11],a[12],h,*least(a[0],h)])
        costs[k]=dict(fee=min([long[0],69+min(f)]+[r[4]for r in receipts]),rows=receipts)
    need([a['fee']for a in costs.values()]==[68,65,68],'comparison')
    key='line-M-pair-68'
    r=d[key]['rows']
    # Sole surviving date before this final disjunction. l+k<=68 implies
    # l=t=66, k=2, because entry into the next map zeroes the remainder.
    rows=costs[key]['rows']
    need([(v[0],v[4]) for v in rows if v[4]<=68]==[(66,68)],'target')
    a=r[65]
    need(a[11]==2785000 and a[12]==0 and a[32:]==[0,2785000,0],'hour')
    need(r[64][18]<=1200 and r[64][17]<=3820,'reserve')
    # Loose one-step bound from current and deferred X, no huge room clipping.
    need((1200+400)*1201<2000*1000 and 2000*b.arc12.dt+Q(1,2**10)<34 and 3820+35+1<=3900,'speed')
    need(170*b.arc12.dt+Q(1,2**10)<3 and 2784+4==2785+3==2788,'headroom')
    need(2788000+2*4001==2796002<2797000 and f[2788-2680]>=3,'exact boundary')
    test=[[v[0],v[3],v[3]+4001*(68-v[0])]for v in rows if v[0]!=66]
    need(all(t>=54 and a>=2735001 and h<2797000 for t,a,h in test),'envelope')
    return dict(prices=costs,clock=f,late=long,apex=r[64][18],split=a[32:],test=test,price=69)
def total(through=69,reset=46,earliest=54,corner=11):
    base=cert('fulcrum11')['bill']
    need([base[u]for u in ['first9','east','after9','segment','through11','prices11','lower','upper']]==
         [1371,[726,744,748],[726,791],[166,163],[344,346],[102,110],2097,2887],'bill')
    U=cert('sluice12');p=U['vertical']['price']
    # r arms: only from LAST reconstruction after a single 26 debit.
    bodies=[through+p,earliest+26+15+p,26+reset+1+p,26*2+reset+15+p]
    arm=[earliest,earliest+26,26+reset,26*2+reset]
    windows=[min(bodies)-1-k for k in arm]
    need(max(windows)<=65,'scope')
    need(len(b.loops()['orders'])==6 and p==51 and corner<=11,'graph')
    # The last 12 on a 12-down-12 word needs a first high column.
    need(2698000+10*5000<2749000 and 53>=26>=corner,'return')
    alts=[160+corner+37,160+min(earliest,26+reset),160+26+37,5*37+26,6*37]
    post=min(min(bodies)+80,min(alts))
    direct=min(base['prices11'])+40+post
    detour=min(6+80,3*37)+31+40+post
    via=min(direct,detour)
    east=[min(base['through11'])+via+47,344+400,166+582]
    west=[121+min(174+via+47,174+400,521),135+148+345]
    after=[min(east),163+min(west)]
    low=base['first9']+min(after)
    bnew=dict(base,after12=post,ordinary=direct,detour=detour,east=east,westWays=west,after9=after,
              lower=low,ms=17*low,gap=2887-low)
    return dict(bill=bnew,windows=windows,bodies=bodies,others=alts)
def inspect_all():
    geom=geo();obs={k:loadtask(k)for k in tasks}
    ref={k:validate(k,v)for k,v in obs.items()}
    link=handoff(obs,geom['series'])
    prices=total(link['price'],ref['grid-R-pair-45']['checked']+1,T+1)
    k=prices['bill']
    need([k['after12'],k['after9'],k['east'],k['lower'],k['west'],k['ms'],k['gap']]==
          [200,[733,791],[733,744,748],2104,2162,35768,783],'result')
    bounds=b.old.security(k)
    target=P.parent/'fork1/race_resume/result.json'
    u=read(target)
    need(sh(target)==bounds['official']and u['valid']and u['completed']and u['recorded_from_start']and
        [u[key]for key in ('slot','map','side','paid_game_ticks','native_ticks_100ns')]==[14,'Celeste/1-ForsakenCity','A',2887,490790000],'record')
    return dict(geo=geom,layers=ref,link=link,**prices,security=bounds)
if __name__=='__main__':
    r=inspect_all();print(r['bill'],r['windows'],r['bodies'],r['others'])
~~~~~~

<a id="src-law12-py"></a>
## law12.py

[回到本节](README.md)

~~~~~~python
"""Check actual tile dimensions, temporal envelopes and ancestors."""
from line12 import *
from fractions import Fraction as Q
import copy,re
K=b.old.parent.hem.terms3.aq.spill.portals.rails.KB
PIN='d4e89d276b05d55b96eb73ec477da049774e36fcd3e350fb31e34597e6fb7664'
def lineage():
    need(sh(P/'fulcrum11/certificate.json')==PIN,'anchor')
    par=cert('fulcrum11')
    for k,v in par['parents'].items():need(sh(P/k/'certificate.json')==v,'ancestor '+k)
    for k in ('fulcrum11','elbow6','cleft11','sluice12','lock12','capstan','sieve','tidelock'):
        for f,v in cert(k)['files'].items():need(sh(P/k/f)==v,'parent file '+k+'/'+f)
    need(par['security']==b.old.security(par['bill']),'scope')
    w=cert('sluice12')
    need(w['graph']==b.loops()and w['vertical']==b.arc12.check(),'last chamber')
    need(b.shaft()==cert('lock12')['shaft']and b.barrier()==cert('lock12')['bands'],'initial shaft')
    need(w['sources']==b.physical12()and w['link']['sensors']==b.sensor(),'original anchors')
    need(w['vertical']['price']==51 and min(f[2]for f in w['vertical']['wide'])==39 and
         w['seams']==[113,129,116,156] and w['other']==197,'old link')
    return dict(**par['parents'],fulcrum11=PIN)
def anchors():
    result=[]
    def seq(key,*clips):
        f=K/(key+'.cs');s=f.read_text(encoding='utf-8-sig');pos=0;z=[]
        for c in clips:
            i=s.index(c,pos)
            z.append(s.count('\n',0,i)+1);pos=i+len(c)
        result.append([key,sh(f),z])
    seq('Player','public override void Update()', 'onGround = true;', 'jumpGraceTimer = 0.1f;',
        'dashRefillCooldownTimer -=','climbHopSolid.Position - climbHopSolidPosition',
        'MoveVExact((int)vector.Y);','if (wallSpeedRetentionTimer > 0f)',
        'Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)','Speed.X = wallSpeedRetained;',
        'if (hopWaitX != 0)','base.Update();','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
        'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);')
    seq('Player','public bool TransitionTo(', 'if (Position == target)', 'ZeroRemainderX();','ZeroRemainderY();',
        'public void BeforeSideTransition()', 'public void BeforeUpTransition()', 'Speed.X = 0f;', 'Speed.Y = -105f;')
    seq('Player','private void OnCollideH(', 'wallSpeedRetained = Speed.X;', 'wallSpeedRetentionTimer = 0.06f;', 'Speed.X = 0f;')
    seq('Level','Vector2 playerTo = player.Position;', 'while (direction.X != 0f && playerTo.Y >= (float)Bounds.Bottom)',
        'for (; !IsInBounds(playerTo, dirPad); playerTo += direction)','while (!player.TransitionTo(playerTo, direction) || cameraAt < 1f)')
    seq('Level','else if (player.Right > (float)bounds.Right)','player.BeforeSideTransition();')
    seq('Spikes','case Directions.Up:', 'if (player.Speed.Y >= 0f && player.Bottom <= Bottom)')
    seq('Solid','public override void MoveVExact(int move)','GetRiders();','Y += move;', 'entity.MoveVExact(moveV, entity.SquishCallback, this);', 'entity.MoveVExact(move);')
    seq('FallingBlock','private bool PlayerFallCheck()','HasPlayerRider()', 'private IEnumerator Sequence()',
        'yield return 0.2f;', 'float speed = 0f;', '500f * Engine.DeltaTime','MoveVCollideSolids(')
    return result
def stone():
    f=b.arc12.F32;dt=f(b.arc12.dt);age=b.arc12.span(.2)
    speed=res=total=0;out=[]
    for j in range(1,T-23-age+1):
        speed=min(f(speed+f(500*dt)),160)
        res=f(res+f(speed*dt));v=round(res);total+=v;res=f(res-v)
        out.append([23+age+j,speed,res,v,total])
    need(age==12 and out[-1][0]==53 and out[-1][4]==DROP and
         min(q[0]for q in out if q[-1])==38 and max(q[3]for q in out)<=3,'fall')
    return out
def geo():
    _,r,_,F=atlas()
    need(T==53 and DROP==24 and days=={'M':68,'R':45},'days')
    q=r['12'];s=[]
    for a in q['entities']:
        if a['type']=='spikesUp'and a['y']!=-2848:
            x,y,w=(a[c]for c in ('x','y','width'))
            need(box(x,y,w,1)<=F and not box(x,y-3,w,3)&F,'spikes')
            s.append([x,y,w])
    # A top-mounted stroke must be fixed, not attached to a moving stone.
    need(len(s)==12 and [q['x'],q['y'],q['width'],q['height']]==[3408,-2912,416,232],'room')
    raw=board();after=layout(raw,DROP)
    a,c=[x.splitlines()for x in [raw,after]]
    vals=list(map(int,c[4].split()))
    need(vals==[25]+sum([[88,128+i,16,24]for i in range(25)],[]),'poses')
    for i,j in [(x,y)for x in range(58)for y in range(39)]:
        u=a[5+j][i];v=c[5+j][i]
        need((u=='1'and v=='0')if (14<=i<16 and 19<=j<22)else u==v,'board')
    # An old assumption "all columns are empty" includes impossible
    # bodies inside the west overhang. Test every separated preimage.
    obstruction=[3492,-2749,11]
    need(box(3488,-2760,8,11)&F=={(436,-345)},'west control')
    count=0
    for x in range(3493,3516):
        for h in (6,11):
            for lift in range(DROP):
                for top in range(-2760+lift,min(-2760+lift+3,-2760+DROP)):
                    if box(x-4,top,8,h)&F:continue
                    count+=1
                    need(not box(x-4,top+1,8,h)&F,'pushed into floor')
                    need(top+h+1<-2712,'moving support')
    for h in (6,11):
        for x in range(3813,3836):
            for g in range(2716,2800):
                free=not(box(x-4,-g-h,8,h)&F)
                need(free==(2720<=g<=2792-h),'mouth')
    need(all(not box(x-4,-2791,8,6)&F for x in range(3821,3901)),'corridor')
    lim,corr=b.radii()
    need(lim==cert('sluice12')['grids']['pressure']['coverage']['extent'] and
         corr==cert('sluice12')['grids']['pressure']['coverage']['ledge'],'old follow')
    need(b.arc12.span(.2)<=13 and max(lim)==3614<3625 and 3516+8<3565,'pointer')
    return dict(spikes=s,lim=lim,poses=vals[0],width=DROP,fall=stone(),series=cert('sieve')['upperRooms']['sensor'],
                control=obstruction,forced=count)
if __name__=='__main__':print(len(lineage()),len(anchors()),geo()['fall'][-1])
~~~~~~

<a id="src-line12-py"></a>
## line12.py

[回到本节](README.md)

~~~~~~python
"""Concretely tested changes to the hand-off condition; do not clamp to an earlier column."""
from duplex import *
def line(x='pair'):
    s,r,d=recipe(x)
    d=change(d,'if(x>=3815){','if(x>=3821){')
    # Keep all stages, before/after-Y incl corner corrections. Additional
    # diagnostics on the last horizontal sweep and vertical attack grades.
    d=change(d,'int t=0,arm=','int inStep=0,atStep=0,after=0;int t=0,arm=')
    d=change(d,'note(exit);n++;','''note(exit);n++;
            if(st==1)inStep=max(inStep,H);
            if(st==2)atStep=max(atStep,H);
            if(st==2&&(up(key/N)||stuck(key/N)||key/N==2))after=max(after,H);''')
    d=change(d,'        e.advance();','''        o.inStep=o.atStep=o.after=0;
        e.advance();''')
    d=change(d,'<<o.lowMax<<endl;',"<<o.lowMax<<' '<<o.inStep<<' '<<o.atStep<<' '<<o.after<<endl;")
    return s,r,d
def compute(k,x,write=False):
    v=run(x,k,days[k],write,recipe=line(x),name='line')
    print(evals(False,v)[:5],flush=True)
    return v
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        compute(*arg.split(':'),'--write'in sys.argv)
~~~~~~

<a id="src-master-cpp"></a>
## master.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int inStep=0,atStep=0,after=0;int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
    int n=0,east=0,west=0,peak=0,side=0,hold=0,opening=0,lane=0,speed=0,maxH=0;
    void note(int&d){if(!d)d=t;}
    bool check(int st,int key,A p){
        int x=3408+key%W,h=2912-key/W%Y;
        if(!t)return false;
        int H=h*1000+max(0,2*int(p.cred)-1000);
        if(x>=3821){
            note(exit);n++;
            if(st==1)inStep=max(inStep,H);
            if(st==2)atStep=max(atStep,H);
            if(st==2&&(up(key/N)||stuck(key/N)||key/N==2))after=max(after,H);
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(x<3413||h>=2900)note(guard);
        if(h>=2805)note(broad);
        if(x>=3565&&h>=2752)note(stone);
        if(x>=3621&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(!st){
            if(t>=53&&(x<3625||(h>=2760&&x<=3668)))return true;
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }
            if(x>=3492&&x<=3516&&h>=2750)note(arm);
            if(x>=3480&&x<=3529&&h>=2778)note(lip);
            if((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))note(high);
            peak=max(peak,h);
            if(x>=3480&&x<=3530){side=max(side,h);hold=max(hold,max(int(p.r),int(p.sr)));}
            if(x>=3621&&h<=2730)opening=max(opening,max(int(p.r),int(p.sr)));
            speed=max(speed,max(int(p.r),int(p.sr)));lane=max(lane,x);maxH=max(maxH,H);
        }
        return false;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static bool hit(int st,int key,A p){return o.check(st,key,p);}
int main(int argc,char**argv){
    require(argc==4||argc==5,"board lane n [test]");
    ifstream f(argv[1]);Map w,after;w.read(f);after.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|8388608);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    if(argc==5){ifstream in(argv[4]);e.probes(in);require(in.eof(),"partial");return 0;}
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    A b{};b.clk=1;b.cred=b.down=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(32,216,1),b);}
    else if(l=='S'){
        e.tick=o.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=b.down=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }else{
        require(l=='A'||l=='M'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        if(o.t==38){e.m=after;e.layout();}
        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        o.inStep=o.atStep=o.after=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<' '<<o.inStep<<' '<<o.atStep<<' '<<o.after<<endl;
    }
}
~~~~~~

<a id="src-master-inc"></a>
## master.inc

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
constexpr int W=416, Y=264, LO=4, HI=413, N=Y*W, Q=213, INF=32767;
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
    uint16_t fall,down,leg,pad[5];
    void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);full();}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();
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
    array<string,39> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==58,"bad tiles");}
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
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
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
                a.threeR|=x<=z.x-4&&z.hits(x+3,y,11);
                a.threeL|=x>=z.x+z.w+4&&z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=x>=z.x+z.w+4&&z.hits(x-i,y,11);
                    a.right|=x<=z.x-4&&z.hits(x+i,y,11);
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
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+40)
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
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
            // The actual register survives to the next query.
            // Only the part usable in that query gets a smaller bound.
            if(tick>10&&e<0&&!a.mayL)for(int j=0;j<4;j++)
                v.pad[j]=min<int>(205,v.pad[j]);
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
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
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
        if(!a.blockedR)v.r=max(p.r,p.pad[0]);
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
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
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
            if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }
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
        start.drain([&](int x,int f,int q,A a){
            if(tick>=38&&tick<=53&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]={3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614};
            if(tick>=38&&tick<=53&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=(x+3408>=3480&&x+3408<=3523)?12:6;
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });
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
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                pre.full();start.add(old,pre);advance();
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

<a id="src-passage12-py"></a>
## passage12.py

[回到本节](README.md)

~~~~~~python
"""A single transition operator for first arrival AND local reconstruction."""
from carry12 import *
T=53
DROP=24
def code(x='invoice'):
    # Keep literal westward registers: signs never limit travel to the left.
    s,r,d=program('mu',T,DROP)
    # A moving obstruction can lengthen the first successful corner probe.
    s=change(s,'y<=z.y+19','y<=z.y+40')
    # A blocked Shift at position f may zero rY. On a zero-row drop
    # also allow standing credit without requiring displacement.
    s=change(s,'begin(x,f,q,a);\n            static const int lim[]=', '''if(tick>=38&&tick<=53&&x+3408>=3480&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]=''')
    if x=='loose':
        s=change(s,'if(tick>10&&!(mode&131072))','if(false)')
    elif x=='blind':
        # Old handoff at equal cost, includes every extra vertical shift;
        # throw away Y, states and clock only. For diagnostics.
        s=change(s,'begin(x,f,q,a);\n            static','begin(x,f,q,a);\n            static')
    elif x=='renew':
        # Turn off alignment restriction but keep the one-sided sign test.
        s=change(s,'if((x&7)==4&&!grace&&!align&&p.sr>p.r)','if(false)')
    else:need(x=='invoice','version')
    return s,r,d
days={'M':68,'R':45}
def test(k,x,write=False):
    v=run(x,k,days[k],write,recipe=code(x),name='day')
    print(evals(False,v)[:5],flush=True)
    return v
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        test(*arg.split(':'),'--write'in sys.argv)
~~~~~~

<a id="src-pilot12-py"></a>
## pilot12.py

[回到本节](README.md)

~~~~~~python
"""Testing feasibility of a stronger room 12 ceiling. Source generated in memory."""
from pathlib import Path
import sys,hashlib,json,time,tempfile,subprocess
Z=Path(__file__).resolve().parent
P=Z.parent
sys.path.insert(0,str(P/'sluice12'))
import bill12 as b
from bill12 import wsl,need,change,sh,sha,read,cert,atlas,box
def board(spikes=True):
    v=b.western().splitlines()
    if spikes:
        a=[[w['x']-3408,2912+w['y']-3,w['width'],3]for w in atlas()[1]['12']['entities']if w['type']=='spikesUp'and w['y']!=-2848]
        v[2]=' '.join(map(str,[len(a)]+sum(a,[])))
    return '\n'.join(v)+'\n'
def wedge(s):
    ins='z.r=cap(max(fixed,int(v.r)-base+(((!active&&grace)||canR||align)?49:0)));'
    return change(s,ins,ins+'''
            if((x&7)==4&&!grace&&!align&&p.sr>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }''')
def body(p):
    s=b.cold()
    if 'w'in p:s=wedge(s)
    return s
def price(p):
    v=b.still()
    if 's'in p:v=change(v,'32|131072|8388608','32')
    elif 'l'in p:v=change(v,'32|131072|8388608','32|131072')
    v=change(v,'int t=0,','int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int t=0,')
    v=change(v,'        if(!st){','''        if(!st){
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }''')
    v=change(v,'        e.advance();','''        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        e.advance();''')
    v=change(v,'<<e.start.list.size()<<endl;', '''<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<endl;''')
    return v
def save(f,z,w):
    data=(json.dumps(z,separators=(',',':'))+'\n').encode()
    if w:f.write_bytes(data)
    need(f.read_bytes()==data,f.name)
def run(p,l,n,write=False,recipe=None,name='p'):
    with tempfile.TemporaryDirectory(dir=Z)as f:
        d=Path(f);t=time.monotonic()
        m,r,src=b.build(d,*(recipe or (body(p),board('p'in p),price(p))))
        try:raw=wsl(m,r,l,str(n),timeout=510)
        except subprocess.CalledProcessError as exc:
            (Z/('fail-'+str(time.time_ns())+'.txt')).write_text(str(exc.stdout)+'\n'+str(exc.stderr),encoding='utf8')
            print(exc.stdout[-300:],exc.stderr[:260]);raise
        v=[list(map(int,x.split()))for x in raw.splitlines()]
        print(p,l,n,round(time.monotonic()-t),v[-1],flush=True)
        q=dict(p=p,l=l,n=n,src=src,rows=v)
        save(Z/f'{name}-{l}-{p}-{n}.json',q,write)
        return v
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('--'):continue
        p,l,n=arg.split(':')
        d=run(p,l,int(n),'--write'in sys.argv)
        for t in d:
            if t[0]%5==0 or t[0]in t[1:10]or t[0]in [37,38]:print(t[0],*t[16:19],*t[23:])
~~~~~~

<a id="src-probe-cpp"></a>
## probe.cpp

[回到本节](README.md)

~~~~~~cpp
// At the case that failed (#1108), read the real assembled field
// at the output, not just the condition for its existence.
int main(int argc,char**argv){
    require(argc==2,"board");
    ifstream f(argv[1]);Map w;w.read(f);
    auto a=make_unique<Game>(w,68,32|8388608);auto&g=*a;
    g.prepared.stage=1;g.swept.stage=2;
    g.start.testing=g.prepared.testing=g.swept.testing=true;
    A z{};
    z.clk=10;z.cred=959;z.rx=z.lx=500;z.down=42;z.saveR(240);
    g.tick=39;
    g.start.add(adr(156,195,33),z);
    g.advance();
    A q{};
    for(int k:g.start.touched)
        if(k%N==adr(154,193)&&unpack(k/N)==35)q.grow(g.start.m[k]);
    cout<<q.l<<' '<<q.sr<<' '<<q.sr2<<' '<<q.sr3<<' '<<q.sr4<<' '
        <<q.pad[0]<<' '<<q.pad[1]<<' '<<q.pad[2]<<' '<<q.pad[3]<<endl;
    A c{};c.saveR(222);q.grow(c);
    cout<<q.sr<<' '<<q.pad[0]<<endl;
    q.pass(true,false);cout<<q.sr<<' '<<q.pad[0]<<endl;
    q.clearWall();cout<<q.sr<<' '<<q.pad[0]<<endl;
}
~~~~~~

<a id="src-screen-py"></a>
## screen.py

[回到本节](README.md)

~~~~~~python
"""Egress tests, independent of witness inputs."""
from pilot12 import *
def make(p,cut):
    v=change((b.Z12/'wake.cpp').read_text(encoding='utf8'),'49',str(cut),2)
    if 's'in p:v=change(v,'32|131072|8388608','32')
    elif 'l'in p:v=change(v,'32|131072|8388608','32|131072')
    return v
def cal(cap,cut):
    lim,_=b.radii()
    a=[]
    for t in range(38,cut+1):
        n=t-37
        u=lim[min(13,t-34)]
        v=cap+49*n
        for _ in range((n+11)//12):v=(1201*v+999)//1000
        x=3523+(v+59)//60+8
        a.append([t,v,x,u])
    return a
def evals(hot,v):
    i=8 if hot else 11
    s=b.sensor()
    scores=[[min(b.sleeve(t,max(pred+4001,post)+500,f)+k for f,k in enumerate(s,2680)),t,pred,post] for t,*w in v for pred,post in [w[i-1:i+1]] if pred or post]
    return sorted(scores)
def pressure(p,cal,n,source=None,tag='exp',write=True):
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        d=Path(tmp)
        t=time.monotonic()
        m,r,src=b.build(d,*(source or(body(p),board('p'in p),make(p,cal[-1][0]))))
        f=d/'calendar'
        f.write_bytes(''.join(' '.join(map(str,q))+'\n' for q in cal).encode())
        try:raw=wsl(m,r,f,str(n),timeout=508)
        except subprocess.CalledProcessError as exc:
            (Z/('error-'+str(time.time_ns())+'.txt')).write_text(str(exc.stdout)+'\n'+str(exc.stderr),encoding='utf8')
            print(exc.stdout[-300:],exc.stderr[:260]);raise
        v=[list(map(int,x.split()))for x in raw.splitlines()]
        print(tag,n,round(time.monotonic()-t),v[-1],flush=True)
        q=dict(p=p,calendar=cal,n=n,src=src+[sh(f)],rows=v)
        save(Z/f'{tag}.json',q,write)
        print(evals(True,v)[:5]);return v
if __name__=='__main__':
    p,cap,t,n=sys.argv[1:5]
    pressure(p,cal(int(cap),int(t)),int(n),tag='screen-'+p+cap+'-'+t)
~~~~~~

<a id="src-shadow12-py"></a>
## shadow12.py

[回到本节](README.md)

~~~~~~python
"""The min-plus lower projection can be compressed; certified upgrades need more."""
from invoice12 import *
from itertools import groupby,combinations
def build_matrix(j):
    price=j['prices']['line-M-pair-68']['rows']
    a=[(T+1,2735001)]+[(z[0],z[3])for z in price]+[(69,2792000)]
    # Last low after the clip (54), first line hits on each day, all later hits (69).
    # A hit in the middle of a sweep need not be a room change that same day.
    out={}
    for t,h in a:
        row=[]
        for f in range(2680,2793):
            best=b.sleeve(t,h,f)
            if t==66 and f>2788:best=max(67,best)
            # Integer inversion by stepping the altitude, not a second division.
            first=next(l for l in range(t,111) if h+4001*(l-t)>=1000*f and
                       (t!=66 or l>66 or f<=2788))
            need(first==best,'stair inverse')
            row.append(best)
        out[t]=row
    return out
def covers(L):
    def best(S):
        return [min(v)for v in zip(*(L[t]for t in S),strict=True)]
    optimum=best(L)
    for size in range(1,len(L)+1):
        good=[list(S)for S in combinations(L,size)if best(S)==optimum]
        if good:return good,optimum
    raise ValueError('no cover')
def runlength(seq):
    i=2680;z=[]
    for (l,k),items in groupby(seq):
        n=sum(1 for _ in items);z.append([i,i+n-1,l,k]);i+=n
    return z
def decode(blocks):
    idx=2680;rows=[]
    for a,c,u,v in blocks:
        need(idx==a and a<=c,'continuity');idx=c+1
        rows.extend([[u,v]]*(c-a+1))
    need(idx==2793,'end')
    return rows
def bill(L,K):
    return min(t+p for t,p in zip(L,K,strict=True))
def shadow(j):
    L=build_matrix(j);K=j['clock']
    S,U=covers(L)
    need(S==[[54,62,66]] and len(U)==len(K)==113,'minimal cover')
    blocks=runlength(list(zip(U,K,strict=True)))
    need(len(blocks)==25 and decode(blocks)==[[u,v]for u,v in zip(U,K,strict=True)],'roundtrip')
    need(bill(U,K)==69 and min(U)+min(K)==56,'joined')
    col=[u+k for u,k in zip(U,K)]
    amounts=[[d,bill(z,K),sum(u+k==69 for u,k in zip(z,K))]for d,z in L.items()]
    blockers=[[j,[d for d,u,_ in amounts if u<j],sum(c<j for c in col)]for j in [70,71,72,74,76,80]]
    need(blockers[0]==[70,[54,62,66,67],72]and blockers[1]==[71,[54,62,63,64,65,66,67,68],97],
        'shadow')
    def improved(days):
        return min(u+(d in days)for d,u,_ in amounts)
    need(improved(S[0])==69 and improved(blockers[0][1])==70,'hidden day')
    only=[next(i for i in range(40,113)if L[t][i]==U[i]and all(L[w][i]>U[i]for w in L if w!=t))+2680 for t in S[0]]
    return dict(rows=[[k,*v]for k,v in L.items()],basis=S[0],required=only,blocks=blocks,
                prices=amounts,reprice=blockers,independent=56,same=69)
def compare(a):
    race=P.parent/'fork1/race_resume'
    stamps={};sources={};sessions=set()
    for k in '1 6 9 10a 11 12 12a end'.split():
        f=race/(k+'.obs');r=read(f)['obs']['level']
        need(r['room']==k and r['chapterTimeValid'] and r['chapterRecordedFromStart'],'source')
        sessions.add(r['chapterSessionId'])
        n,q=divmod(r['chapterTimeTicks'],170000)
        need(q==0,'quantum')
        stamps[k]=n;sources[k]=sh(f)
    need(len(sessions)==1 and list(stamps.values())==[0,818,1837,2072,2298,2484,2659,2834],'paid')
    b=a['bill']
    ref=list(stamps.values())+[b['upper']]
    actual=[n-m for m,n in zip(ref,ref[1:])]
    fees=[b['first6'],b['mid'],166,344-166,102+40,b['after12'],47]
    gaps=[m-n for m,n in zip(actual[:5]+[sum(actual[5:7]),actual[-1]],fees,strict=True)]
    need(gaps==[155,311,69,48,44,150,6] and sum(gaps)==b['gap'],'distance')
    # Works on the obligations, not on the route. H and A may be raised
    # independently only if there is a price for both the short and long r.
    def amount(H,A=69,tail=51,early=54,res=46,turn=11):
        branches=[]
        for P,short in [(early,A+tail),(early+26,early+26+15+tail),
                        (26+res,26+res+1+tail),(52+res,52+res+15+tail)]:
            branches.append(80+min(short,P+H+1))
        paths=branches+[160+turn+37,160+min(early,26+res),160+26+37,5*37+26,6*37]
        return paths+[1371+min(344+142+min(paths)+47,744,748,791)]
    experiments={'base':amount(65),'fasterHandoffOnly':amount(65,80),'chargeOnly':amount(65,69,80),
          'noLongLimit':amount(90),'directOnly':amount(90,80),'plusRebuild':amount(90,80,res=60),
          'withReturn':amount(90,80,res=60,turn=14),'cap':amount(90,90,80,67,60,22)}
    need([z[-1]for z in experiments.values()]==[2104,2104,2104,2104,2108,2112,2115,2115],'scope screen')
    return dict(stamps=stamps,hashes=sources,reference=actual,fees=fees,gaps=gaps,experiments=experiments,
                caution='Scenarios, not paid receipts. No future branch upgrade follows from enhancing only the short tail.')
if __name__=='__main__':
    a=inspect_all();x=shadow(a['link']);print(x['basis'],x['required'],x['prices'])
    print(compare(a)['experiments'])
~~~~~~

<a id="src-spotlight-py"></a>
## spotlight.py

[回到本节](README.md)

~~~~~~python
"""Authentic films and a stricter transition test, not an optimality criterion."""
from duplex import *
import spot12
def audittest(data,kind,variant='pair'):
    old,s=Z/'trouble.txt',Z/'samples.json'
    with tempfile.TemporaryDirectory(dir=Z)as td:
        tmp=Path(td);f=tmp/'cases'
        spot12.dk.sl.emit(f,[w for z in data for w in z])
        i,r,t=recipe(variant)
        if kind=='changed':
            r=r.splitlines(keepends=True)
            r=''.join(r[len(r)//2:])*2
        m,g,src=b.build(tmp,i,r,t)
        try:x=wsl(m,g,'A','68',f,timeout=84)
        except subprocess.CalledProcessError as err:
            errline=err.stderr
            a=errline.split('after ')
            if len(a)>1:
                j=int(a[1].split()[0])
                print(j,data[j])
            print(errline[:430])
            with old.open('a',encoding='utf8')as v:
                v.write(variant+' / '+kind+'\n'+errline+'\n')
            raise
        need(x.split()==['1','tested',str(len(data))],'tested')
        return dict(hash=sh(f),impl=src,passage=x.strip())
def controls(write=False):
    a,c,w=spot12.films12();u=cert('sluice12')['controls']
    need(all(u[k]==v for k,v in a.items()),'raw inputs changed')
    need([len(c),len(w)]==[2818,154] and u['first']['pair']==list(c[740]),'canary')
    # old failure must still occur for the unchanged two-direction reduction
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        raw=spot12.probe(Path(tmp),c+w,True)
        need(json.loads(json.dumps(raw))==u['first'],'stale handoff')
    x=audittest(c+w,'all');need(x['hash']==u['check']['hash'],'sample hash')
    y=audittest([z for z in c+w if 38<=z[1][0]<=53],'changed')
    v=dict(**a,old=raw,full=x,change=y)
    save(Z/'samples.json',v,write)
    print(x['passage'],y['passage'])
    return v
if __name__=='__main__':controls('--write'in sys.argv)
~~~~~~

<a id="src-verify-keystone-py"></a>
## verify_keystone.py

[回到本节](README.md)

~~~~~~python
"""Read-only replay by default. --write emits ONLY this certificate set."""
from formal12 import *
import argparse,spotlight
def source(name,body,write):
    f=Z/name;data=body.encode()
    if write:f.write_bytes(data)
    need(f.read_bytes()==data,'source: '+name)
    return sh(f)
def verify(write=False):
    need(__debug__,'plain python')
    parents=lineage();refs=anchors()
    account=inspect_all()
    account.update(shadow=shadow(account['link']),sensitivity=compare(account))
    bad=fail_tests()
    print('all',account['bill']['lower'],'basis',account['shadow']['basis'],
          'bands',len(account['shadow']['blocks']),'negative',len(bad),flush=True)
    logic=formal(account,write)
    need(logic['count']==38,'lean count')
    print('Lean',logic['count'],flush=True)
    samples=read(Z/'samples.json')
    base=cert('sluice12')['controls']
    need(samples['old']==base['first']and samples['full']['hash']==base['check']['hash'] and
         samples['full']['passage']=='1 tested 2972'and samples['change']['passage']=='1 tested 399'and
         samples['full']['impl']==loadtask('grid-M-pair-68')['src'],'sample ledger')
    need(sh(Z/'trouble.txt')=='86aed2961e4e8e8d5d7214ed00671ec6d973e297cae9a906e3af0f3fd547f3fd','preserve failure')
    demos={k:probe(k)for k in ('pair','raw')}
    files={}
    for name,driver,k in [('master',line,'pair'),('wide',line,'raw'),('control',recipe,'pair')]:
        for ext,data in zip(('inc','map','cpp'),driver(k),strict=True):
            n=name+'.'+ext;files[n]=source(n,data,write)
    modules=['pilot12','screen','interval','carry12','passage12','duplex','spotlight','line12',
             'law12','invoice12','shadow12','audit12','formal12']
    need(all(Path(sys.modules[k].__file__).resolve().parent==Z for k in modules),'import')
    for k in [n+'.py'for n in modules]+['verify_keystone.py','Base.lean','Keystone.lean','probe.cpp','samples.json',
                 'trouble.txt']+[n+'.json'for n in tasks]:files[k]=sh(Z/k)
    out=dict(parents=parents,files=files,anchors=refs,**account,tests=bad,negativeControls=demos,
             controls=samples,logic=logic,liveGameAdvanced=False)
    dest=Z/'certificate.json';buf=(json.dumps(out,indent=1,ensure_ascii=False)+'\n').encode()
    if write:dest.write_bytes(buf)
    need(dest.read_bytes()==buf,'certificate mismatch')
    print('checked',out['bill']['ms'],out['bill']['westMs'],sh(dest),flush=True)
    return out
def redo(what):
    if what=='samples':spotlight.controls()
    elif what in tasks:
        fn,k,x,_=tasks[what]
        if fn is line:compute(k,x)
        else:rebuild(k,x)
    else:
        p={'fulcrum11':'verify_fulcrum.py','sluice12':'verify_sluice.py'}[what]
        subprocess.run([sys.executable,P/what/p],timeout=380,check=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    p.add_argument('--redo',choices=['samples','fulcrum11','sluice12',*tasks])
    args=p.parse_args()
    if args.redo:redo(args.redo)
    verify(args.write)
~~~~~~

<a id="src-wide-cpp"></a>
## wide.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int cap=0,sX=0,sG=0,sQ=0,sGrace=0,sR=0,sLeft=0,sTimer=0,sAge=0,lowMax=0,loY=0;int inStep=0,atStep=0,after=0;int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
    int n=0,east=0,west=0,peak=0,side=0,hold=0,opening=0,lane=0,speed=0,maxH=0;
    void note(int&d){if(!d)d=t;}
    bool check(int st,int key,A p){
        int x=3408+key%W,h=2912-key/W%Y;
        if(!t)return false;
        int H=h*1000+max(0,2*int(p.cred)-1000);
        if(x>=3821){
            note(exit);n++;
            if(st==1)inStep=max(inStep,H);
            if(st==2)atStep=max(atStep,H);
            if(st==2&&(up(key/N)||stuck(key/N)||key/N==2))after=max(after,H);
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(x<3413||h>=2900)note(guard);
        if(h>=2805)note(broad);
        if(x>=3565&&h>=2752)note(stone);
        if(x>=3621&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(!st){
            if(t>=53&&(x<3625||(h>=2760&&x<=3668)))return true;
            if(x>=3625&&h<=2730&&x>lowMax)lowMax=x;
            if((x>=3480&&x<=3532)&&max(p.r,p.sr)>cap){
                cap=max(p.r,p.sr);sX=x;sG=h;sQ=key/N;sGrace=p.grace;sR=p.r;sLeft=p.sr;sTimer=p.clk;sAge=p.sr4;
            }
            if(x>=3492&&x<=3516&&h>=2750)note(arm);
            if(x>=3480&&x<=3529&&h>=2778)note(lip);
            if((x>=3516&&x<=3548&&h>=2838)||(x>=3588&&x<=3620&&h>=2806))note(high);
            peak=max(peak,h);
            if(x>=3480&&x<=3530){side=max(side,h);hold=max(hold,max(int(p.r),int(p.sr)));}
            if(x>=3621&&h<=2730)opening=max(opening,max(int(p.r),int(p.sr)));
            speed=max(speed,max(int(p.r),int(p.sr)));lane=max(lane,x);maxH=max(maxH,H);
        }
        return false;
    }
}o;
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static bool hit(int st,int key,A p){return o.check(st,key,p);}
int main(int argc,char**argv){
    require(argc==4||argc==5,"board lane n [test]");
    ifstream f(argv[1]);Map w,after;w.read(f);after.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|8388608);auto& e=*a;
    e.prepared.stage=1;e.swept.stage=2;
    if(argc==5){ifstream in(argv[4]);e.probes(in);require(in.eof(),"partial");return 0;}
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    A b{};b.clk=1;b.cred=b.down=b.rx=b.lx=500;b.lease=12;
    if(l=='R'){b.clk=12;e.start.add(adr(32,216,1),b);}
    else if(l=='S'){
        e.tick=o.t=5;b.r=b.l=289;b.saveR(337);b.saveL(337);
        b.clk=6;b.cred=b.rx=b.lx=b.down=1000;
        for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
            for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),b);
    }else{
        require(l=='A'||l=='M'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        o.cap=o.sX=o.sG=o.sQ=o.sGrace=o.sR=o.sLeft=o.sTimer=o.sAge=o.lowMax=0;
        if(o.t==38){e.m=after;e.layout();}
        if(o.t==6&&l=='M'){
            A z{};z.r=z.l=289;z.saveR(337);z.saveL(337);z.lease=12;
            z.clk=6;z.cred=z.rx=z.lx=z.down=1000;
            // Same timestamp as the S-only source.
            o.t=5;
            for(int x=w.left;x<=w.right;x++)for(int y=215;y<=227;y++)
                for(int q:{1,36,38,40,42,44})e.start.add(adr(x,y,q),z);
            o.t=6;
        }
        o.inStep=o.atStep=o.after=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<' '<<o.sX<<' '<<o.sG<<' '<<o.sQ<<' '<<o.sGrace<<' '<<o.sR<<' '<<o.sLeft<<' '<<o.sTimer<<' '<<o.sAge<<' '<<o.lowMax<<' '<<o.inStep<<' '<<o.atStep<<' '<<o.after<<endl;
    }
}
~~~~~~

<a id="src-wide-inc"></a>
## wide.inc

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
constexpr int W=416, Y=264, LO=4, HI=413, N=Y*W, Q=213, INF=32767;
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
    uint16_t fall,down,leg,pad[5];
    void full(){pad[0]=sr;pad[1]=sr2;pad[2]=sr3;pad[3]=sr4;}
    void clearWall(){sr=sl=sr2=sl2=sr3=sl3=sr4=sl4=0;full();}
    void saveR(uint16_t v){sr=max(sr,v);sr2=max(sr2,v);sr3=max(sr3,v);sr4=max(sr4,v);full();}
    void saveL(uint16_t v){sl=max(sl,v);sl2=max(sl2,v);sl3=max(sl3,v);sl4=max(sl4,v);}
    void pass(bool right,bool left){
        sr=right?pad[1]:0;sr2=right?pad[2]:0;sr3=right?pad[3]:0;sr4=0;full();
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
    array<string,39> tiles;
    void read(istream& in){
        in>>room>>bx>>by>>left>>right>>foot>>sx>>sy>>gx>>gy;
        for(auto v:{&plates,&spikes,&springs,&crumble}){
            int t;in>>t;v->resize(t);for(auto &b:*v)in>>b.x>>b.y>>b.w>>b.h;
        }
        for(auto &s:tiles){in>>s;require(s.size()==58,"bad tiles");}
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
    explicit Game(Map map,int lim,int what):m(map),cells(N),horizon(lim),mode(what){layout();}
    void layout(){
        cells.assign(N,Cell{});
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
                a.threeR|=x<=z.x-4&&z.hits(x+3,y,11);
                a.threeL|=x>=z.x+z.w+4&&z.hits(x-3,y,11);
                for(int i=1;i<=5;i++){
                    a.left|=x>=z.x+z.w+4&&z.hits(x-i,y,11);
                    a.right|=x<=z.x-4&&z.hits(x+i,y,11);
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
                    if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+40)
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
            v.r=e>=0?keep(p.r,e):0;
            v.l=e<=0?keep(p.l,-e):0;
            v.rx=min(1000,east-1000*e);v.lx=min(1000,west+1000*e);
            if(mode&1)v.rx=v.lx=1000;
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
        if(a.ground&&(a.stand||a.optional))p.rx=p.lx=1000;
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
        if(!a.blockedR)v.r=max(p.r,p.pad[0]);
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
            if(flat(source)&&!p.leg){if(f>m.foot+90){z.r=z.l=160;}z.fall=0;}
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
            if((x&7)==4&&!grace&&!align&&p.pad[0]>p.r){
                int bound=max({fixed,int(v.r)-base,int(p.r)+49-base});
                z.r=min(int(z.r),cap(bound));
            }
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
        start.drain([&](int x,int f,int q,A a){
            if(tick>=38&&tick<=53&&x+3408<=3614){
                a.cred=max(500,int(a.cred));a.down=max(500,int(a.down));
            }
            begin(x,f,q,a);
            static const int lim[]={3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614};
            if(tick>=38&&tick<=53&&x+3408<=lim[min(tick-34,13)]){
                A z=a;z.cred=z.down=1000;
                int n=(x+3408>=3480&&x+3408<=3523)?12:6;
                for(int i=1;i<=n&&f+i<=m.sy;i++){
                    if(at(x,f+i-1).ground){z.grace=6;z.clk|=16;}
                    if(at(x,f+i).inside)break;
                    begin(x,f+i,q,z);
                }
            }
        });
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
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

            int k=adr(x,y,q);
            if(t){
                require(last==0&&t>=1&&t<401,"pair date");
                won=false;tick=t-1;
                pre.full();start.add(old,pre);advance();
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
