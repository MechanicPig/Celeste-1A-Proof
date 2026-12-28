# iris1 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Iris.lean](Iris.lean)

- [adaptive.py](#src-adaptive-py)
- [controller.cc](#src-controller-cc)
- [Core.lean](#src-core-lean)
- [driver.cc](#src-driver-cc)
- [effects.cc](#src-effects-cc)
- [facet.py](#src-facet-py)
- [filament.py](#src-filament-py)
- [foundation.py](#src-foundation-py)
- [frame.cc](#src-frame-cc)
- [host.py](#src-host-py)
- [inspect_lens.py](#src-inspect-lens-py)
- [lean.py](#src-lean-py)
- [ledger.py](#src-ledger-py)
- [lens.py](#src-lens-py)
- [matrix.py](#src-matrix-py)
- [permit.cc](#src-permit-cc)
- [pipeline.py](#src-pipeline-py)
- [pitch.py](#src-pitch-py)
- [plumb.py](#src-plumb-py)
- [probe.cc](#src-probe-cc)
- [proofcheck.py](#src-proofcheck-py)
- [replay.py](#src-replay-py)
- [review.cc](#src-review-cc)
- [samples.py](#src-samples-py)
- [shutter.py](#src-shutter-py)
- [suite.py](#src-suite-py)
- [verify_iris.py](#src-verify-iris-py)

<a id="src-adaptive-py"></a>
## adaptive.py

[回到本节](README.md)

~~~~~~python
"""Alternative disjoint covers per coordinate and per transfer stage.
No binary mask created here is a proof by itself."""
from pipeline import *
def inject(a,match,to):
    need(a.count(match)==1,match[:120]);return a.replace(match,to)
def expr(b):return 'int flags=mode;'+b+'\n'
def schedule(rule,B=build):
    a=B()
    top=a.index('K address(');end=a.index('int X(K',top)
    h=a[top:end].replace('mode&','flags&')
    h=inject(h,'    K key=','unsigned group=0;'+expr(rule)+'    K key=')
    h=inject(h,'    return key;','    req(group<128,"refine");return key|(K(group)<<57);')
    return a[:top]+h+a[end:]
# fine flags at the mouth, not throughout a large volume of dead space
policies={
 'grain':'''flags|=63;group=min(24, (a.ay+149)/150)+25*min(4,max(0, -a.d/1350));''',
 'impulse':'''flags|=191;group=(a.jump?min(11,int(a.jump)):a.half?a.half+11:0)+23*min(4,a.ay/850);''',
 'volley':'''int w=max(a.wr[0],a.r);flags|=63;group=w>650?min(126,(w-640)/12):0;''',
 'wing':'''flags|=159;int h=max(a.jump,a.half);group=h*9+min(8,(int(a.ay)+449)/450);''',
 'clasp':'''flags|=255;int w=max(a.wr[0],a.r);group=min(120,max(0,(w-800)/60)*5)+min(4,int(a.ay)/740);''',
 'joint':'''flags|=191;int w=max(a.wr[0],a.r);group=min(112,max(0,(w-820)/168)*16)+min(15,int(a.ay)/235);''',
 'cruise':'''flags|=191;int w=max(a.wr[0],a.r);group=min(116,max(0,(w-750)/17))+min(11,int(max(a.jump,a.half)));''',
 'grit':'''int w=max(a.wr[0],a.r);
 if(w>760){
    flags|=63;
    group=min(127,(w-760+29)/30);
 }
 if(x<70&&y<95)flags|=4099;
 if(x>=137&&x<=155&&y>=70&&y<=100)flags|=191;
 ''',
 'hang':'''int w=max(a.wr[0],a.r);
 if(w>700)flags|=63;
 if(x<=80&&y>=120||x>=133&&x<190&&y>66)flags|=4095;
 group=a.jump?min(11,int(a.jump)):a.half?a.half+11:0;
 ''',
 'flute':'''int w=max(a.wr[0],a.r);
 if(w>700)flags|=63;
 if(x<=80&&y>=120||x>=133&&x<190&&y>66)flags|=191;
 if(y<90||day<28)group=min(31,a.ay/225+int(a.d>0)*15);
 ''',
 'fan':'''if(x>=42&&y<=140){
 if(x<=80&&y>=124)flags|=31+512;
 if(x>80&&x<=140)flags|=127;
 if(x>140&&x<=231)flags|=63;
 if(x>231)flags|=47;
}
if(x<=42&&y<=100)flags|=4099;
''',
 'lip':'''if(a.r>1020||a.wr[0]>1020)flags|=63;
 if((x<82&&y>=116&&day<=24)||(x>=136&&x<=180&&y>=65&&y<=100))flags|=183;
 if(x<56&&y<90)flags|=4099;
''',
 'rate':'''if(x>38&&a.r>=540)flags|=63;
 if(x<48&&y<100)flags|=4099;''',
 'pulse':'''if(a.r>=1010||a.wr[0]>0)flags|=57;
 if(x<45&&y<76)flags|=4099;''',
 'band':'''if(x<142&&day<=33&&a.r>=780)flags|=61;
 if(x>=139&&a.r>=780)flags|=63;
 if(x<64)flags|=4097;''',
}
def run(rule,f=64,before='grip1',n=79,after=None,**kw):
    fn=policies[rule].replace('x<=80&&y>=120||x>=133&&x<190&&y>66','(x<=80&&y>=120)||(x>=133&&x<190&&y>66)')
    w=step(n,f,before,after,src=lambda:schedule(fn),log=after or rule,trace=int(not after),**kw)
    if not after:peek(D/(rule+'.out'),21)
    return w
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),*sys.argv[5:])
~~~~~~

<a id="src-controller-cc"></a>
## controller.cc

[回到本节](README.md)

~~~~~~cpp
// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.role=0;p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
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
        b.d=min(240*YS,int(p.d)+901);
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
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q){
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
    if(a.role){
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
        z=b;z.i1=shortWall;z.refund=12;z.role=z.grace=z.attack=z.extra=z.i2=0;z.nojump();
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
void inDash(int x,int y,Sky a,int q){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&a.role){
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
            z=active;z.i1=shortWall;z.refund=12;z.role=z.grace=z.attack=z.extra=z.i2=0;z.nojump();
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
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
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
void bank(int x,int y,int q,Sky b){
    auto &t=at(x,y);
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
    if(b.hop)b.reverse(100*XS);
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;a.role=1;
            if(!t.poison&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.role=bool(b.grace);a.grace=dec(b.grace);
        }
        if(dash(q))inDash(x,y,a,q);else normal(x,y,a,q);
    }
}
~~~~~~

<a id="src-core-lean"></a>
## Core.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
namespace Iris

-- A path may have several representatives. We do not equate the time-to-go.
inductive Finishes {A : Type} (step : A → A → Prop) (goal : A → Prop) : A → Prop
 | last {a : A} : goal a → Finishes step goal a
 | earlier {a b : A} : step a b → Finishes step goal b → Finishes step goal a

theorem pull {A : Type} {s : A → A → Prop} {g keep : A → Prop}
    (last : ∀ i, g i → keep i)
    (closed : ∀ i j, s i j → keep j → keep i)
    {i} (h : Finishes s g i) : keep i := by
  induction h with
  | last z => exact last _ z
  | earlier edge _ ih => exact closed _ _ edge ih

theorem transfer {A B : Type} {p : A → A → Prop} {s : B → B → Prop}
    {target : A → Prop} {goal : B → Prop} (covers : A → B → Prop)
    (base : ∀ a b, covers a b → target a → goal b)
    (advance : ∀ a a' b, covers a b → p a a' →
      ∃ b', s b b' ∧ covers a' b')
    {a b} (done : Finishes p target a) (cur : covers a b) :
    Finishes s goal b := by
  induction done generalizing b with
  | last g => exact Finishes.last (base _ b cur g)
  | earlier e _ ih =>
    obtain ⟨w,edge,c⟩ := advance _ _ b cur e
    exact Finishes.earlier edge (ih c)

theorem guard {A B O : Type} {s : B → B → Prop} {g keep : B → Prop}
    {physical : A → O} {visible : B → O} (covers : A → B → Prop)
    (same : ∀ a b, covers a b → physical a = visible b)
    (last : ∀ i, g i → keep i) (closed : ∀ i j, s i j → keep j → keep i)
    {a b} (c : covers a b) (h : Finishes s g b) :
    ∃ j, keep j ∧ visible j = physical a :=
  ⟨b,pull last closed h,(same _ _ c).symm⟩

-- Integer units. One millionth of a pixel is S; S = 60*2^149
-- clears any binary32/60 denominator. No rounding down of physical evidence.
abbrev S : Int := @@S@@
theorem scaleCheck : S = 60 * 2^149 := by decide

def fee : Nat → Int
 | 0 => 0
 | n+1 => fee n + n + 9

inductive Err : Nat → Int → Prop
 | start : Err 0 0
 | next {n : Nat} {e h : Int} : Err n e →
      -((n:Int)+9)*S ≤ h → h ≤ ((n:Int)+9)*S → Err (n+1) (e+h)

theorem sumErr {n : Nat} {e : Int} (z : Err n e) :
    -(fee n)*S ≤ e ∧ e ≤ fee n*S := by
  induction z with
  | start => simp [fee]
  | next _ l r ih => simp only [fee,S] at *; omega

theorem feeCheck : fee 50 = 1675 ∧ fee 15 = 240 ∧ fee 7 = 84 := by decide

-- A half-diagonal is represented by 1414214 millionths; an ordinary
-- 7.5 speed increment gives 125000 millionths. No sampled input here.
theorem pitchCheck : ∀ a : Fin 30,
    let r := (1414214 * ((a.val : Int) + 1)) % 125000
    2424 ≤ r ∧ r ≤ 125000-2424 := by decide

theorem pitch {k m : Int} (h : 1 ≤ k) (h' : k ≤ 30) :
    125000*m - 1414214*k ≤ -2424 ∨ 2424 ≤ 125000*m - 1414214*k := by
  have p := pitchCheck ⟨(k-1).toNat,by omega⟩
  have kp : (((k-1).toNat : Int)+1) = k := by omega
  dsimp only at p
  rw [kp] at p
  by_cases u : m ≤ 1414214*k / 125000
  · left; omega
  · right; omega

theorem upperPitch {k m e y : Int}
    (h : 1 ≤ k) (h' : k ≤ 30) (w : Err 50 e)
    (eq : y = (125000*m - 1414214*k)*S + e)
    (g : 79500000*S ≤ y) : 79500749*S ≤ y := by
  have l := sumErr w
  rw [feeCheck.1] at l
  have r := pitch (m:=m-636) h h'
  simp only [S] at *
  omega

-- The seven updates inclusive of the launch at 44 carry at least
-- 7*52.5 - (1+...+6)*15 = 52.5 px/s summed rising velocities.
theorem stopped {y e : Int} (w : Err 7 e)
    (cash : y ≤ 80000000*S - 875000*S + e)
    (ground : 79500000*S ≤ y) : False := by
  have p := sumErr w
  rw [feeCheck.2.2] at p
  simp only [S] at *
  omega

theorem slideDeadline {slide jump refill : Nat}
    (first : 35 ≤ slide) (later : slide < jump)
    (recharge : jump+7 ≤ refill) (limit : refill ≤ 42) : False := by omega

theorem oneShort {x : Int} (h : x ≤ 241) : x+4+3 ≤ 248 := by omega
theorem probeStrictCheck :
   53+3 = 56 ∧ 54+3 > 56 ∧ 54+1 ≤ 56 ∧ 53+1 ≤ 56 := by decide
theorem sumRiseCheck : 12*1750000 + 1500000 + 2*1750000 = 26000000 := by decide

theorem lastDrop {z y e : Int} (z0 : 79500749*S ≤ z) (a : Err 15 e)
    (rise : z-y ≤ 26000000*S+e) : 53500509*S ≤ y := by
  have p := sumErr a
  rw [feeCheck.2.1] at p
  simp only [S] at *
  omega

theorem noEarly {k m e f z y p q : Int}
    (pos : 1 ≤ k) (lim : k ≤ 30)
    (t : Err 50 e) (u : Err 15 f)
    (land : z = (125000*m-1414214*k)*S + e)
    (ground : 79500000*S ≤ z) (rise : z-y ≤ 26000000*S+f)
    (credit : y ≤ p*1000000*S+500000*S)
    (site : p = 53 ∨ p = 54) (following : q = 53 ∨ q = 54)
    (snap : p = 54 → q = 56) : False := by
  have b := lastDrop (upperPitch pos lim t land ground) u rise
  simp only [S] at *
  omega

theorem sumCheck :
    80 + 40 = 120 ∧ 120*17 = 2040 ∧
    120+119+207+105+128 = 679 ∧ 679+708 = 1387 ∧
    1387+755 = 2142 ∧ 1387+791 = 2178 ∧
    2142*17 = 36414 ∧ 2178*17 = 37026 ∧
    2887-2142 = 745 ∧ 2178 < 2357 := by decide
theorem charge {a b c f g h i j : Nat}
    (body : 80 ≤ a) (cam : 40 ≤ b)
    (two : 119 ≤ c) (threeFour : 207 ≤ f) (low : 105 ≤ g)
    (five : 128 ≤ h) (mid : 708 ≤ i) (tail : 755 ≤ j) :
    2142 ≤ (a+b)+c+f+g+h+i+j := by omega
~~~~~~

<a id="src-driver-cc"></a>
## driver.cc

[回到本节](README.md)

~~~~~~cpp
void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        parent=i;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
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
void launch(){
    Sky a{};a.clk=12;a.charged=1;a.zeroX();a.zeroY();a.tall();
    src->put(address(19,144,N,a,0),a,0);
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=100,"time");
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
        drive();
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
~~~~~~

<a id="src-effects-cc"></a>
## effects.cc

[回到本节](README.md)

~~~~~~cpp
Tank *src,*dst,firstTab,lastTab;
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void census(int key,int x){gauge[key]=max(gauge[key],x);}
void emit(int x,int y,int q,Sky a){
    if(y>=196)return;
    if(x<4||x>316||y<0){cerr<<"at "<<x<<" "<<y<<endl;req(false,"margin");}
    if(y>EV+1+4*(stopAt-day))return;
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison&&a.u<=0)return;
    K key=address(x,y,q,a,0);
    if(y<=EV){
        hit(~0u);
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    if(y<=128)census(0,x);
    if(y<=80)census(1,x);
    if(y<=56)census(2,x);
    if(x>76)census(3,196-y);
    if(x>140)census(4,196-y);
    if(x>244)census(5,196-y);
    if(x>=141&&a.charged)census(6,196-y);
    if(x>=245&&a.charged)census(7,196-y);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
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
                    if(!at(z,f+1).in[h])emit(z,f+1,q,m);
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
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small])z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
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
            while(f-i>lo&&!at(x,i+1).in[h])i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    if(y>EV+1+4*(stopAt-day+1))return;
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
                while(i!=b&&!at(x,i+v).in[h])i+=v;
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
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;
    for(int j=max(x+lo,p.edge[h0][0]);j<=min(x+hi,p.edge[h0][1]);j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d){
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
            req(b>4&&b<316,"unbounded");
            Sky v=a;
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
void pose(int x,int f,int q,Sky a){
    if(f>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground)a.leg=1;
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void prepare(int x,int f,int q,Sky a){
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h])y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}
~~~~~~

<a id="src-facet-py"></a>
## facet.py

[回到本节](README.md)

~~~~~~python
"""Finer partitions for the viable slice. Equation only changes which
contributions may be joined (not the per-contribution transition)."""
from adaptive import *
# lower 22 fields must remain x,y,q,token; dash age and mark must stay split.
codes={
 'u':'min(68,max(0,(-a.u+14500)/440))',
 'd':'min(68,max(0,(-a.d+14500)/440))',
 'p':'(a.d>0)+(a.u>0)*2+(a.u==0)*4+(a.d==0)*8',
 'z':'min(60,max(0,int(a.ay)/60))',
 'b':'min(60,max(0,int(a.by)/60))',
 'a':'min(60,max(0,int(a.ax)/60))',
 'i':'min(60,max(0,int(a.bx)/60))',
 'x':'min(126,max(0,int(a.r)+6)/20)',
 'w':'min(126,max(0,int(a.wr[0])+6)/20)',
 'y':'min(126,max(0,max(a.wr[0],a.r)+6)/20)',
 'e':'min(124,max(0,int(a.r)-1160)/8)',
 's':'(bool(a.i1)+bool(a.leg)*2)',
 'h':'(a.half?12+a.half:a.jump)',
 'c':'a.clk',
 'g':'a.grace',
 'k':'min(30,max(0,int(a.l)+1800)/65)',
 'm':'a.r<0?2:a.l<0?1:0',
 'l':'int(a.wr[0]>0)+int(a.refund>0)*2',
 'j':'max(0,min(15,(-a.d+6900)/880))',
 'n':'max(0,min(15,(a.u+5900)/880))',
 't':'min(15,a.ay/230)',
 'q':'min(15,a.ax/230)',
 'r':'min(15,a.by/230)',
 'v':'min(30,max(0,int(max(a.wr[0],a.r)))/65)',
 'o':'min(7,a.ay/470)',
 'f':'a.half?1:a.jump?2:a.high?3:0',
 'F':'(int(a.d>=0)+2*int(a.u>=0))',
 'S':'(int(a.d>0)+2*int(a.u>0))',
 'G':'bool(a.grace)',
 'P':'int(a.ay>=1800)+2*int(a.by>=1800)',
 'V':'(a.r>=1080?2:a.r>=660?1:0)+(a.wr[0]>900?3:0)',
 'U':'min(30,max(0,int(a.u)+450)/225)',
 'H':'bool(a.jump||a.half)',
 'T':'a.ground',
}
bits=dict(zip(codes,[7,7,4,6,6,6,6,7,7,7,7,2,5,4,3,5,2,2,4,4,4,4,4,5,3,2,2,2,1,2,3,5,1,1],strict=True))
def hashpart(row):
    t=30
    parts=[]
    for k in row:
        parts.append('key|=K('+codes[k]+')<<'+str(t)+';')
        t+=bits[k]
    need(t<=64,(row,t))
    return ''.join(parts)
def fac(spec,B=build):
    # Split by whichever rule applies. If separate rules use overlapping
    # encodings, equality of the mandatory low fields is still required.
    if isinstance(spec,str):spec=[('true',spec)]
    b=B()
    a=b.index('    if((mode&1)||ph==1)');z=b.index('    return key;',a)
    return b[:a]+'else '.join('if('+cond+'){'+hashpart(s)+'}'for cond,s in spec)+'\n'+b[z:]
def draft(spec,inp='grip10',out=None,m=64,n=79,lab='f',B=build):
    return step(n,m,inp,out,src=lambda:fac(spec,B),log=out or lab,trace=int(not out))
if __name__=='__main__':
    p=sys.argv[1];old=sys.argv[2]
    for i,k in enumerate(sys.argv[3:]):
        out=p+str(i)
        a=draft(k,old,out)
        if 'root 0' in a:break
        old=out
~~~~~~

<a id="src-filament-py"></a>
## filament.py

[回到本节](README.md)

~~~~~~python
"""Auxiliary binary32 vertical projection. Can start all over
the slope mask; no exact x compatibility is required. Only a
diagnostic: the separate grid-gap argument is insensitive to
the exact residue of a particular engine frame."""
from plumb import *
DT=float(dt)
DIAG=f32(f32(1/math.sqrt(2))*240)
TAIL=f32(f32(f32(1/math.sqrt(2))*160)*.75)
@lru_cache(None)
def delta(v):return f32(v*DT)
def move(y,r,v):
    d=f32(r+delta(v));h=round(d)
    return y+h,f32(d-h),v
@lru_cache(None)
def fall(v):
    return [f32(v+delta(900))]+([f32(v+delta(450))] if abs(v)<40 else [])
def ordinary(t,p,v):
    if t==51:return [-105.]
    if p=='F' or p.startswith('R'):return [-105.,-52.5]
    if p.startswith('B'):return [-105.]+([-TAIL] if p=='B10'else [])
    need(p=='N','old')
    nxt=fall(v)
    if t<=42 or 52<=t<=62 or t>=64:nxt=nxt+[-105.]
    if t<=19 or 45<=t<=50:nxt=nxt+[-52.5]
    return nxt
def reveal(name=ROOTMASK):
    lang=cut(name)
    geometry=proof_shape(lang)
    G={(t,y)for t,x,y,q in geometry['ground']}
    rows={(144,0.,0.,'N')}
    tab=[];t0=[]
    for t in range(1,66):
        allowed=collections.defaultdict(set)
        for x,y,q in lang[t]:allowed[q].add(y)
        out=set()
        for y,r,v,p in rows:
            for q in allowed:
                if q=='N':
                    v1=ordinary(t,p,v)
                    if (t-1,y) in G and v>=0 and p=='N' and t<=42:v1=v1+[v]
                elif q=='F':
                    if p!='N':continue
                    v1=[0.]
                elif q.startswith('R'):
                    if p!=('F' if q=='R1' else 'R'+str(int(q[1:])-1)):continue
                    v1=[0.]
                elif q.startswith('B'):
                    if p!=('F' if q=='B1'else'B'+str(int(q[1:])-1)):continue
                    v1=[-DIAG]
                else:raise ValueError('tag')
                for vel in v1:
                    yy,rr,vv=move(y,r,vel)
                    if yy in allowed[q]:
                        out.add((yy,rr,vv,q))
                        if q=='F' and t==43:out.add((yy,0.,0.,q))
                    if vel>0 and p=='N':
                        for j in range(y,yy):
                            if j in allowed[q]and(t,j)in G:out.add((j,0.,0.,q))
        rows=out
        if not rows:print('empty',t);break
        limits=[min(y+r for y,r,v,p in rows),max(y+r for y,r,v,p in rows)]
        tab.append([t,len(rows),len({r for y,r,v,p in rows}),*limits])
        if t in [42,43,50,65]:t0.append(tab[-1])
    print('extrema',t0)
    return tab
if __name__=='__main__':reveal()
~~~~~~

<a id="src-foundation-py"></a>
## foundation.py

[回到本节](README.md)

~~~~~~python
"""Independent checks of numeric and level prerequisites for Iris 1."""
from samples import *
def facts():
    raw=read(g.START)
    board=raw['solids']
    need([board[k]for k in ('origin','cellWidth','cellHeight','cellsX','cellsY')]==[[-32,-32],8,8,48,31],'crop')
    s=raw['level']['session']
    need(s['area']=='Celeste/1-ForsakenCity'and s['mode']==s['deaths']==0 and s['startedFromBeginning'],'run')
    need(raw['level']['bounds']==[0,0,320,180] and raw['engine']['deltaTime']==raw['engine']['rawDeltaTime']==.0166667,'level')
    _,rooms,orig,F=atlas()
    a=rooms['1']
    need(a['spawns']==[[19,144]]and not a['triggers'] and a['x']==a['y']==0,'spawn')
    names=[w['type'] for w in a['entities']]
    need(collections.Counter(names)==dict(spikesUp=4,spikesLeft=1,goldenBerry=1),'non-static')
    sp=[e for e in a['entities']if e['type'].startswith('spikes')]
    need(sorted([[e['x'],e['y']] for e in sp])==sorted([v['f']['Position'] for v in raw['entities']if v['type']=='Celeste.Spikes']),'spikes')
    k=cert('landmarks')
    need(k['projection']['1']==['2']and k['conditionedRoof']['1']['ok'],'seam')
    real=board['rows'];ref=world().splitlines()
    need(len(real)==31 and ref[5:35]==[v[1:-1]for v in real[1:]],'independent tiles')
    def inside(x,y,h):
        return any(real[j][i]!='0' for i in range((x-4+32)//8,(x+3+32)//8+1)
                   for j in range((y-h+32)//8,(y-1+32)//8+1))
    calls=0;drop=0;duck=[];align=0;free=[]
    for y in range(1,196):
        for h in [6,11]:
            cells=[x for x in range(4,317)if not inside(x,y,h)]
            if not cells:continue
            need(min(cells)>=12 and max(cells)<=308,'side gap')
            for x in cells:
                calls+=1
                s=inside(x,y+1,h)
                need(s==inside(x,y+1,6),'support')
                if not s:continue
                need(not y%8,'top')
                if h==6 and inside(x,y,11):
                    duck.append([x,y])
                    if any(not inside(x+q,y,11)for q in range(-4,5)):free.append([x,y])
                for k in [-1,1]:
                    for n in range(1,5):
                        if not inside(x+k*n,y+1,h):
                            need(not any(inside(x+k*j,y,h) for j in range(1,n+1)),'drop clearance')
                            drop+=1
                for z in range(1,4):
                    if inside(x,y-z,h):continue
                    need(inside(x,y-z+3,6)==(z<3),'strict probe')
                    align+=1
    need(free==[[x,24] for x in range(45,49)],'duck translation')
    g0=[]
    for x in range(247,250):
        for y in [53,54]:
            for h in [6,11]:
                target=[v for v in range(y,58) if inside(x,v,h)]
                need(target==[57],'first wall')
                for w in sp:
                    if w['type']=='spikesUp':a,b,l,r=w['x'],w['y']-3,w['width'],3
                    else:a,b,l,r=w['x']-3,w['y'],3,w['height']
                    need(x+4<=a or x-4>=a+l or y+3-h>=b+r or y+3<=b,'blocker')
                snap=inside(x,y+3,h)
                need(snap==(y==54),'equality or penetration')
                g0.append([x,y,h,56 if snap else y])
    need(begin()==[19,144,0,0,0,0,0]+[1800]*4+[0]*8+[12,5,0,0,0,0,0,0,0,0,1,1,0,0,0,0],'initial')
    return dict(tiles=46*30,reachableOrNot=calls,atLedge=drop,snap=align,shortGround=duck,preShift=free,
                snapCut=g0,witness=begin(),foreground=hashlib.sha256(world().encode()).hexdigest())
def float_floor(a):
    v=f32(a/6)
    i,=struct.unpack('<I',struct.pack('<f',v))
    j=1 if a>=0 else -1
    if 6*v>a:i-=j
    def get(bits):return struct.unpack('<f',struct.pack('<I',bits))[0]
    v=get(i)
    need(6*v<=a<6*get(i+j),'tight')
    return v
def table():
    tick=float(dt)
    need(tick==f32(.0166667)and dt==Q(4473933,268435456),'tick')
    turn=lambda v:max(-29999,min(30000,math.ceil(f32(v)*6)))
    def approach(v,g,d):
        return turn(max(g,f32(v-d)) if v>g else min(g,f32(v+d)))
    # Every upper endpoint at 1/6 incl. possible clipped large successors.
    data=bytearray()
    for a in range(-30000,30001):
        if a==30000:m=[30000]*6
        else:
            v=float_floor(a)
            def vel(f,g=90):
                d=f32(f32((400 if v>g and g else 1000)*f32(f))*tick)
                return approach(v,g,d)
            m=[vel(.65),vel(1),vel(.65,0),turn(v+40),turn(v-40),turn(v*f32(1.2))]
        data.extend(struct.pack('<6h',*m))
    return data
PRINT=r"""
int main(int argc,char**argv){
    req(argc==3,"args");ifstream f(argv[1]);make_board(f);
    static_assert(sizeof(XSlope)==12);
    ofstream o(argv[2],ios::binary);o.write((const char*)xslope,sizeof(xslope));o.flush();req(o.good(),"table");
}"""
def verify_curve():
    data=table()
    with tempfile.TemporaryDirectory(dir=D)as t:
        p=Path(t)/'numeric'
        compute([p],src=lambda:'#define PROFILE\n'+build()+'\n'+PRINT)
        need(p.read_bytes()==data,'horizontal exact')
    # Input widths come from the engine itself (componentwise f32 arithmetic).
    cal=[]
    for length,n in [(0.06,4),(0.1,6),(0.15,9),(0.2,12),(0.25,15),(0.3,18)]:
        c=f32(length);i=0
        while c>0:c=f32(c-float(dt));i+=1
        need(i==n,'clock')
        cal.append([length,n])
    # Exact scaled credit guards; two binary32 roundings plus error of dt.
    drift=[]
    for v,unit in ((5000,Q(1,2**18)),(240,Q(1,2**22))):
        # both operations <128 or <8 absolute respectively
        g=(v*(dt-Q(1,60))+2*unit)*3600
        need(0<g<1,'credit');drift.append([v,*g.as_integer_ratio()])
    d=f32(f32(1/math.sqrt(2))*240)
    e=f32(f32(1/math.sqrt(2))*160)
    need(1018<6*d<1019 and 10182<60*d<10183 and 1221<6*f32(d*f32(1.2))and
        678<6*e<679 and 5091<60*f32(e*.75)<5092,'angle')
    return dict(count=len(data)//2,numeric=hashlib.sha256(data).hexdigest(),timers=cal,error=drift,diagonal=[d,e])
def pin():
    files=['Player','Actor','AreaData','Level','LevelExit','LevelLoader','Input','SolidTiles','Spikes','LedgeBlocker',
           '../Monocle/Calc','../Monocle/StateMachine','../Monocle/Engine','../Monocle/Entity','../Monocle/ComponentList','../Monocle/Coroutine']
    return {k:sh(KB/(k+'.cs')) for k in files}
if __name__=='__main__':
    print(begin());print(facts());print(verify_curve());print(len(pin()))
~~~~~~

<a id="src-frame-cc"></a>
## frame.cc

[回到本节](README.md)

~~~~~~cpp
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
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=320, H=208, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,role,extra,i1,i2;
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
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?(a.u+899)/900:0)<<22);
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
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
struct Arcs{
    vector<unsigned> start,link;
    void open(){req(link.size()<uint64_t(~0u),"offset overflow");start.push_back(link.size());}
    vector<char> back(const vector<char>& live){
        req(!start.empty(),"csr");
        vector<char> old(start.size()-1);
        for(int i=int(old.size())-1;i>=0;i--){
            for(unsigned j=start[i];j<start[i+1];j++){
                unsigned k=link[j];
                if(k==~0u||live.at(k)){old[i]=1;break;}
            }
        }
        return old;
    }
};
struct Layer{
    Arcs edge[3];vector<unsigned> plane;
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=316&&y>=6&&y<=195,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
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
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<unsigned>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.plane.size(),"input");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(yes.size()==1,"origin");
    cout<<"root "<<int(yes[0])<<endl;
    for(int t=1;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*4);
    }
    req(storeLens.good(),"write");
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
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta board[H+4][W];
bool solid[33][46];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return board[y][x];}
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
    for(auto &r:solid){string s;f>>s;req(s.size()==46,"row");for(int i=0;i<46;i++)r[i]=s[i]=='1';}
    for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        Meta &a=at(x,y);
        a.floor=rock(x,y+1);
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
        for(int i=1;i<=3;i++)if(!a.snap&&rock(x,y+i))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}
~~~~~~

<a id="src-host-py"></a>
## host.py

[回到本节](README.md)

~~~~~~python
"""Local command-line runs of the numerical cover, unrelated to game I/O."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,math,hashlib,subprocess,time,tempfile
D=Path(__file__).resolve().parent;P=D.parent;ROOT=P.parent
sys.path.insert(0,str(P/'tumbler'))
from bore import atlas,cert,read,need,sh,box,order,dt,KB
sys.path.insert(0,str(P/'stride'))
from config import wsl
need(Path(sys.modules['config'].__file__).resolve()==P/'stride/config.py','WSL wrapper')
def code(p):return (D/p).read_text(encoding='utf8')
def keep(f,obj,write=False):
    b=(json.dumps(obj,indent=1,ensure_ascii=False)+'\n').encode()
    if write:f.write_bytes(b)
    need(f.read_bytes()==b,f.name)
def world(k=1):
    _,r,a,F=atlas()
    w=r[str(k)];l,t,wi,h=[w[u]for u in ('x','y','width','height')]
    need(wi==320 and h==180,'size')
    fg=[''.join('1' if(x,y)in F else '0'for x in range(l//8-3,l//8+43))for y in range(t//8-3,t//8+30)]
    sp=[[s['x']-l,s['y']-t-3,s['width'],3]for s in w['entities']if s['type']=='spikesUp']
    return str(len(sp))+'\n'+''.join(' '.join(map(str,e))+'\n'for e in sp)+'\n'.join(fg)+'\n'
def compile(path,data,flags=()):
    f=path/'goal.cc';x=path/'check'
    f.write_bytes(data.encode())
    wsl('g++','-std=c++20','-O3','-msse4.1','-Wall','-Wextra','-Werror','-fmax-errors=3',*flags,f,'-o',x)
    return x
def build():return '\n'.join(code(n+'.cc')for n in ('frame','effects','controller','driver'))
def compute(args,src=build,k=1,save=None,timeout=296,flags=()):
    with tempfile.TemporaryDirectory(dir=D)as d:
        begin=time.perf_counter()
        with_name=Path(d);m=with_name/'room';m.write_text(world(k),encoding='ascii')
        try:
            bin=compile(with_name,src(),flags)
            a=wsl(bin,m,*[p if isinstance(p,Path)else str(p)for p in args],timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            h=D/('initial-'+str(time.time_ns())+'.log');y=str(ex.stderr)+'\n'+str(ex.stdout)+'\n'+str(ex)
            h.write_text(y,encoding='utf8')
            print(h.name,y[:1360],flush=True);raise SystemExit(1)
        print('elapsed',round(time.perf_counter()-begin,2),flush=True)
        if save:(D/save).write_text(a,encoding='utf8')
        return a
if __name__=='__main__':print(compute(sys.argv[1:],save='view.txt')[-1060:])
~~~~~~

<a id="src-inspect-lens-py"></a>
## inspect_lens.py

[回到本节](README.md)

~~~~~~python
from host import *
import struct
def readmask(name):
    b=(D/(name+'.bin')).read_bytes();p=0;days=[[]]
    while p<len(b):
        n,=struct.unpack_from('<I',b,p);p+=4
        vals=struct.unpack_from('<%dI'%n,b,p)
        need(list(vals)==sorted(set(vals)),'sorted')
        p+=4*n;tags=[]
        for v in vals:
            x=v&511;f=v>>9&255;m=v>>17
            mode,age=(m,0)if m<3 else(m-73,0)if m>=73 else(3+(m-3)//10,1+(m-3)%10)
            tags.append((x,f,'NCFUBRSDTL'[mode]+('+'if m>=73 else str(age) if age else '')))
        days.append(tags)
    return days
def report(name,start=1,end=79):
    from collections import Counter
    for i,d in enumerate(readmask(name)):
        if not start<=i<=end or not d:continue
        xs,ys,q=zip(*d)
        print(i,len(d),f'x{min(xs)}..{max(xs)} f{min(ys)}..{max(ys)}',' '.join(f'{a}={v}'for a,v in Counter(q).most_common(8)))
if __name__=='__main__':report(sys.argv[1],*map(int,sys.argv[2:]))
~~~~~~

<a id="src-lean-py"></a>
## lean.py

[回到本节](README.md)

~~~~~~python
from host import *
import re
def checked(write=False):
    s=code('Core.lean').replace('@@S@@',str(60*2**149))
    names=re.findall(r'^theorem (\w+)',s,re.M)
    s+='\n'+''.join('#print axioms '+n+'\n'for n in names)+'end Iris\n'
    file=D/'Iris.lean'
    if write:file.write_bytes(s.encode())
    need(file.read_bytes()==s.encode(),'proof source')
    p=subprocess.run([ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe','-j3','-DwarningAsError=true',file],
        capture_output=True,encoding='utf8',timeout=180)
    r=p.stdout.strip().splitlines()
    if p.returncode or p.stderr or len(r)!=len(names):
        bad=D/('lean-'+str(time.time_ns())+'.txt')
        bad.write_text(p.stdout+'\n'+p.stderr,encoding='utf8')
        print(bad.name,p.stdout[:1700],p.stderr[:260])
        raise ValueError('Lean')
    for n,u in zip(names,r,strict=True):
        need(u.startswith("'Iris."+n+"' ")and 'sorryAx'not in u and 'ofReduceBool'not in u,n)
        if n.endswith('Check'):need('does not depend on any axioms'in u,n)
    return r
if __name__=='__main__':print(len(checked('--write'in sys.argv)))
~~~~~~

<a id="src-ledger-py"></a>
## ledger.py

[回到本节](README.md)

~~~~~~python
"""Pullback labels, plus a separate forward check of their sufficiency.
Schedule controls *only* representation of the outer hull."""
from facet import *
import struct,gzip
def chosen(rule):
    if rule in policies:
        body=policies[rule].replace('x<=80&&y>=120||x>=133&&x<190&&y>66','(x<=80&&y>=120)||(x>=133&&x<190&&y>66)')
        return schedule(body)
    if not rule:return build()
    return fac(rule)
def original(src):
    a=inject(src,'ofstream storeLens;','ofstream coloured,storeLens;')
    a=inject(a,'req(argc>=4,"arg");','''req(argc==8,"arg");coloured.open(argv[7],ios::binary);req(coloured.good(),"save");''')
    a=inject(a,'sizes[j]=count(yes.begin(),yes.end(),1);',r'''
            sizes[j]=count(yes.begin(),yes.end(),1);
            unsigned length=yes.size();
            vector<uint8_t> bits((length+7)/8);
            for(unsigned l=0;l<length;l++)if(yes[l])bits[l/8]|=1u<<(l%8);
            coloured.write((char*)&length,4);coloured.write((char*)bits.data(),bits.size());
            req(coloured.good(),"labels");''')
    return a
def reference(s):
    # Delete the DAG builder; use scalar field join, another bucket mixer, and a new
    # traversal that fails on *any* edge contradicting reverse reachability.
    s=s[:s.index('void drive(){')]
    s=s[:s.index('struct Arcs{')]+s[s.index('constexpr int floorSize'):]
    s=s[:s.index('bool recordArcs=')]+code('permit.cc')+'\n'+s[s.index('bool permitted('):]
    s=s[:s.index('template<class T>void openDay')]+s[s.index('struct Spot{'):]
    s=s[:s.index('        struct Triple{')]+'''        using V=array<int16_t,24>;using B=array<uint8_t,48>;
        V r=bit_cast<V>(*this),u=bit_cast<V>(p);
        B b=bit_cast<B>(*this),c=bit_cast<B>(p);
        for(int j=0;j<16;j++)r[j]=max(r[j],u[j]);
        b=bit_cast<B>(r);
        for(int j=32;j<48;j++)b[j]=max(b[j],c[j]);
        *this=bit_cast<Sky>(b);
    }
'''+s[s.index('    bool covers('):]
    s=s[:s.index('        x^=x>>30;')]+'''        x ^= x>>33; x*=0xff51afd7ed558ccdULL;
        x ^= x>>33; x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
'''+s[s.index('    void init('):]
    s=inject(s,'if(here)hit(z.size());','witness(z.size());')
    s=inject(s,'b.a.join(a);hit(head[i]-1);return;', 'b.a.join(a);witness(head[i]-1);return;')
    s=inject(s,'hit(~0u);','witness(~0u);')
    need('hit(' not in s and 'recordArcs'not in s,'reverse-free')
    return s+code('review.cc')
def bodyhash(s):return hashlib.sha256(s.encode()).hexdigest()
def processed(y,rev):
    a=y.splitlines();nums=[[int(x) for x in t.split()] for t in a if t and t[0].isdigit()]
    need(len(nums)==79 and [x[0]for x in nums]==list(range(1,80)),'coverage')
    core=[t[:5]for t in nums]
    need(all(s[4]==t[1]for s,t in zip(core,core[1:])),'continuity')
    if rev:
        bill=[int(k)for k in a[-1].split()[1:]]
        need(a[-1].startswith('checked ') and len(bill)==4 and bill[1:]==nums[-1][6:],'review')
        first=min([r[0]for r in nums if r[-1]]+[80]);v=[r[5]for r in nums]
        isroot=bill[0]
    else:
        bill=None;isroot=int(a[-1].split()[1])
        need(a[-1].startswith('root '),'last')
        vv=[list(map(int,k.split()[1:]))for k in a if k.startswith('V ')][::-1]
        need([r[:2]for r in vv]==[[r[0]-1,r[1]] for r in core],'sources')
        v=[r[2]for r in vv];first=min([int(k.split()[1])for k in a if k.startswith('Goal ')]+[80])
    need(v[0]==isroot,'origin')
    return dict(first=first,initial=isroot,slots=sum(v[1:]),peak=max(t[1]for t in nums),banks=[sum(t[i]for t in core)for i in (1,2,3)],geometry=shrows(core),maskCounts=shrows(v)),bill
def shrows(x):return bodyhash(json.dumps(x,separators=(',',':')))
def read_route(y):
    data=gzip.decompress(y.read_bytes())
    h=0
    for i in range(79*3):
        n,=struct.unpack_from('<I',data,h)
        h+=4+(n+7)//8
        need(n<=1<<26 and h<=len(data),'prefix bits')
    need(h==len(data),'num bits')
    return data
def one(folder,label,spec,before=None,mode=64,make=False,review=True,flags=(),dest=None):
    folder=Path(folder)
    if dest is None:dest=folder
    dest.mkdir(exist_ok=True)
    arch=folder/(label+'.colour.gz');out=dest/(label+'.bin')
    target=folder/(label+'.row.json')
    src=chosen(spec)
    old=Path(before)if before else '-'
    parent=sh(old)if before else '-'
    if not make:
        memo=read(target)
        need(memo['input']==parent and memo['files']['arch']==sh(arch),'parent')
    else:memo={}
    with tempfile.TemporaryDirectory(dir=dest)as tmp:
        p=Path(tmp)/'flags'
        if make:
            s=original(src)
            w=compute([79,mode,0,out,old,p],src=lambda:s)
            info,_=processed(w,False)
            codep=bodyhash(s)
            (folder/(label+'.out')).write_bytes(w.encode())
            arch.write_bytes(gzip.compress(p.read_bytes(),compresslevel=2,mtime=0))
            memo=dict(spec=spec,mode=mode,input=parent,source=bodyhash(src),
                files=dict(program=codep,reference=bodyhash(reference(src)),arch=sh(arch),output=sh(out),tally=bodyhash(w)),
                info=info)
            keep(target,memo,True)
            print('pass',label,spec,mode,info['first'],info['slots'],info['peak'],arch.stat().st_size,flush=True)
        if review:
            p.write_bytes(read_route(arch))
            s=reference(src)
            need([spec,mode,bodyhash(src),bodyhash(s),bodyhash(original(src))]==[memo[k] for k in ('spec','mode','source')]+
                 [memo['files'][k]for k in ('reference','program')],'program')
            # Reverse producer is not linked.
            shot=Path(tmp)/'checked'
            w=compute([79,mode,shot,old,p],src=lambda:s,flags=flags)
            info,bill=processed(w,True)
            need(sh(shot)==memo['files']['output']and info==memo['info'],'prices')
            if not make:out.write_bytes(shot.read_bytes())
            keep(folder/(label+'.audit.json'),dict(bill=bill,audit=bodyhash(w)),make)
            print('audited',label,bill,'ledger',info['first'],info['slots'],flush=True)
    return memo
def chain(suite,folder,prefix='c',make=True,review=True,before=None,first=0,flags=(),dest=None):
    folder=Path(folder);dest=dest or folder
    for i,z in enumerate(suite,first):
        label=prefix+str(i)
        m=one(folder,label,z[0],before,z[1],make,review,flags=flags,dest=dest)
        if not m['info']['initial']:break
        before=dest/(label+'.bin')
~~~~~~

<a id="src-lens-py"></a>
## lens.py

[回到本节](README.md)

~~~~~~python
from host import *
from concurrent.futures import ThreadPoolExecutor
def menu(jobs,src=build,label='try',n=3,t=262):
    with tempfile.TemporaryDirectory(dir=D)as d:
        folder=Path(d)
        try:
            cmd=compile(folder,src())
        except subprocess.CalledProcessError as ex:
            p=D/('log-'+str(time.time_ns())+'.txt');p.write_text(ex.stderr,encoding='utf8')
            print(p,ex.stderr[:1300]);raise SystemExit(1)
        m=folder/'board';m.write_bytes(world().encode())
        def one(args):
            dest=D/(label+'_'+'_'.join(map(str,args))+'.txt')
            begin=time.perf_counter()
            try:y=wsl(cmd,m,*map(str,args),timeout=t)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
                p=D/('stalled-'+str(time.time_ns())+'.txt');p.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
                print(args,p.name,str(ex.stderr)[:332],flush=True);raise
            dest.write_bytes(y.encode())
            a=list(map(int,y.splitlines()[0].split()))
            rows=[list(map(int,q.split()))for q in y.splitlines()if q[0].isdigit()]
            go=next(q for q in y.splitlines() if q.startswith('Goal')or q.startswith('excluded'))
            print(args,round(time.perf_counter()-begin,2),go[:26],[next((r[0]for r in rows if r[i]>=v),0)
                  for i,v in [(5,77),(6,141),(7,245),(11,116),(12,140)]],max(z[1]for z in rows),flush=True)
            return dest
        with ThreadPoolExecutor(max_workers=n)as pool:return list(pool.map(one,jobs))
def peek(file,start=0,end=100):
    s=Path(file).read_text().splitlines()
    a=sorted([list(map(int,k.split()[1:]))for k in s if k.startswith('s ')])
    print(' '.join('%d/%d.%d.%d%s'%(j,x,y,k,'*'if c else '')for j,x,y,k,c,*_ in a if start<=j<=end))
if __name__=='__main__':
    label,t,*v=sys.argv[1:]
    menu([[int(t),int(w),1]for w in v],label=label)
~~~~~~

<a id="src-matrix-py"></a>
## matrix.py

[回到本节](README.md)

~~~~~~python
"""Broad stress set: whole native active prefixes with unrelated late words.
No position, button, RNG or timer injection."""
from samples import *
import random
def extras(scale=1024):
    rng=random.Random(576121)
    raw=g.sim.expand(g.ROW[0])
    dirs=['','L','R','U','D','L,U','L,D','R,U','R,D']
    actions=['','G','G,J','J','K','G,K','G,J,K','X','Z','X,J','V','Y','']
    def btn(d,a):return ','.join(x for x in (d,a)if x)
    def roll():return btn(rng.choice(dirs),rng.choice(actions))
    seqs={}
    def add(t,s):
        if len(s)>1:seqs.setdefault(tuple(s),t)
    for offset in (0,1,8,12,15,16,17,21,33,36,38,40,41,43,46,48,53,56,69,71,74,76):
        for d in ('L','R'):
            for n in (4,12,20):
                u=raw[:offset]+[d+',G']*n
                for s in ('',d+',G,U',d+',G,D','G,J',d+',G,J',d+',G,X','L,G,J','R,G,J'):
                    add('climb',u+[s])
    for i in range(scale):
        u=raw[:rng.randrange(79)]
        for j in range(rng.randrange(1,6)):u+=[roll()]*rng.randrange(1,14)
        add('scramble',u+[roll()])
    for off in (0,8,11,14,18,25,30,38,40,42,46,49,55,57,60,68,73):
        for d in dirs:
            for r in ('L','R'):
                for n in (1,5,10,12):
                    add('dash',raw[:off]+[r+',Z']+['']*3+[d]*n+[roll()])
    return seqs
def pairs(scale=1024):
    seqs=extras(scale)
    jobs=[a for s in seqs for a in(job(list(s[:-1])),job(list(s)))]
    pack=iter(batch(jobs))
    tags=collections.Counter();out={}
    for k,(s,t)in enumerate(seqs.items()):
        past=next(pack);end=next(pack)
        need(past['ok']and end['ok']and not end.get('warnings'),'official')
        if end['stop']=='death':tags['death']+=1;continue
        if end['room']!='1' or end['transitioning']:tags['room']+=1;continue
        if end['time']==past['time']:tags['hold']+=1;continue
        need(end['time']==past['time']+170000 and past['stop']==end['stop']=='done','active')
        row=tuple(real(past['player'])+real(end['player']))
        out.setdefault(row,(end['time']//170000,len(s),t,jobs[2*k+1]['inputs']))
    return summarize(out,len(seqs),tags)
def save(args,folder):
    d,b,k=args
    (folder/'matrix.rows').write_bytes(b)
    keep(folder/'matrix.json',[d,k],True)
def fetch(folder):
    d,k=read(folder/'matrix.json')
    b=(folder/'matrix.rows').read_bytes()
    need(hashlib.sha256(b).hexdigest()==d['hash'],'rows')
    return d,b,k
if __name__=='__main__':
    mode=sys.argv[1]if len(sys.argv)>1 else 'generate'
    if mode=='generate':
        args=pairs();save(args,D)
    else:args=fetch(D)
    print(args[0],flush=True)
    audit(args,int(sys.argv[2])if len(sys.argv)>2 else 64,True)
~~~~~~

<a id="src-permit-cc"></a>
## permit.cc

[回到本节](README.md)

~~~~~~cpp
// Finite proof cut: colour all registered stage vertices, never need
// to trust the producer's reverse trace.  Little-endian count, then
// bit i (lsb first): 1 means "could still be used before the deadline".
struct Paint{
    uint32_t n=0;
    vector<uint8_t> bits;
    void load(ifstream &in){
        in.read((char*)&n,4);
        req(in.good()&&n<=1u<<26,"colours");
        bits.resize((n+7)/8);
        in.read((char*)bits.data(),bits.size());
        req(in.good(),"bits");
        if(n%8)req(bits.back()>>(n%8)==0,"padding");
    }
    bool live(unsigned i)const{
        req(i<n,"painting");
        return bits[i>>3]>>(i&7)&1;
    }
};
struct Colours{Paint open,pre,post;};
vector<Colours> route;
void read_route(ifstream &in){
    route.resize(stopAt+2);
    for(int i=stopAt;i>=1;i--){
        route[i].post.load(in);
        route[i].pre.load(in);
        route[i].open.load(in);
    }
    req(in.peek()==EOF&&in.eof(),"extra bytes");
    req(route[1].open.n==1,"entrance");
}
const Paint* nextLabel;
bool accepted=false;
uint64_t audited=0,redFrom=0,terminalArcs=0;
inline void witness(unsigned i){
    if(!day)return; // launch occurs before inspecting the first layer
    audited++;
    if(i==~0u){
        terminalArcs++;
        req(accepted,"unmarked goal");
    }else if(!accepted){
        redFrom++;
        if(nextLabel)req(!nextLabel->live(i),"colour leak");
    }
}
void beginPass(const Paint &p){
    if(day==stopAt+1)return;
    nextLabel=&p;
}
~~~~~~

<a id="src-pipeline-py"></a>
## pipeline.py

[回到本节](README.md)

~~~~~~python
from lens import *
def step(n,f,before=None,after=None,src=build,log=None,trace=0):
    args=[n,f,trace,D/(after+'.bin')if after else '-',D/(before+'.bin')if before else '-']
    if not log:log=after or 'recent'
    w=compute(args,src,save=log+'.out')
    lines=w.splitlines()
    z=[list(map(int,x.split()))for x in lines if x[0].isdigit()]
    v=[list(map(int,x.split()[1:]))for x in lines if x.startswith('V ')]
    first=next((q for q in lines if q.startswith('Goal')or q.startswith('excluded')),'no goal')
    print(log,first, 'peak',max(r[1]for r in z),'total',sum(r[1]for r in z),
          'back',sum(r[2]for r in v),'lens',sum(r[3]for r in v),flush=True)
    return w
if __name__=='__main__':
    n=int(sys.argv[1]);arg=sys.argv[2:];v=arg.pop(0);v=None if v=='-'else v
    for d in arg:
        f,label=d.split(':')
        if label.endswith('!'):step(n,int(f),v,None,trace=1,log=label[:-1]);continue
        step(n,int(f),v,label)
        v=label
~~~~~~

<a id="src-pitch-py"></a>
## pitch.py

[回到本节](README.md)

~~~~~~python
"""Integer checks for the vertical residue and chronology of the last cut."""
from plumb import *
from filament import DIAG,TAIL,DT
MIC=10**6
def verify_error():
    # Deduced physical interval before 65: -170..160, no direct upward or
    # downward dash until the final launch. Use 171 including a trial update.
    e=Q(1,2**17)
    v=(900*dt-Q(15)+e)/60
    r=(170*(dt-Q(1,60))+2*Q(1,2**23))
    need(f32(900*DT)==900*DT or abs(f32(900*DT)-900*DT)<Q(1,2**20),'binary gravity')
    need((900*dt-15+e+Q(1,2**20))*MIC<60,'one speed')
    need(r*MIC<7 and float(v)>0,'one position')
    z=[abs(Q(DIAG)*MIC/60-2*1414214),abs(Q(TAIL)*MIC/60-1414214)]
    need(max(z)<2,'impulse')
    # Affine 8th-pixel grid with perturbation charged even on reset frames.
    fees={n:sum(j+8 for j in range(1,n+1)) for n in (50,7,15)}
    need(fees=={50:1675,7:84,15:240},'errors')
    return dict(heightError=r.as_integer_ratio(),velocityError=(v+Q(1,60*2**20)).as_integer_ratio(),
        angle=[h.as_integer_ratio()for h in z],fees=[[a,b]for a,b in fees.items()])
def angular():
    parts=[]
    for start in range(22,26):
        for last in range(32,min(start+10,35)+1):
            n=last-start
            need(1<=n<=10,'age')
            # From B through its cancellation, or after natural end plus
            # an integer number of further updates that retain its velocity offset.
            cases=[2*n]
            if n==10:cases+=list(range(2*n+1,2*n+43-last))
            need(min(cases)>=1 and max(cases)<=30,'theta window')
            parts.append([start,last,n,min(cases),max(cases)])
    return parts
def heights(z,n=30):
    need(z['fees']==[[50,1675],[7,84],[15,240]],'drift')
    points=[((1414214*k+62500)%125000-62500)for k in range(1,n+1)]
    need(n==30 and min(map(abs,points))==2424,'pitch set')
    # 50 passes from the origin, 15 more from the landing. Positive
    # displacement here means further DOWN.
    f=79500000+min(map(abs,points))-1675
    j=12*1750000+1500000+2*1750000
    bottom=f-j-240
    need(j==26000000 and (f,bottom)==(79500749,53500509),'margin')
    return dict(eighth=125000,diagonal=1414214,remainders=points,gap=min(map(abs,points)),
            arrival=f,allowRise=j+240,at65=bottom,margin=bottom-53500000)
def check(name=ROOTMASK):
    d=cut(name);g=proof_shape(d)
    need(g['volume']==1128 and all(22<=t<=25 or t==43 or t==1 or t>=66 for t,row in enumerate(d)if any(z=='F'for x,f,z in row)),'funnel')
    need(all(147<=x<=149 or x==146 for x,f,c in d[44]),'launch band')
    need(all(x<=140 for t in range(15,41)for x,y,q in d[t])and
         all(y==80 for t in [41,42,43]for x,y,q in d[t]),'left step')
    need(all(y==79 for x,y,q in d[49]),'rising threshold')
    last=collections.defaultdict(list)
    for t,x,y in g['wall']:last[t].append([x,y])
    need(set(last)=={15,*range(34,41),63},'slide epochs')
    need(max(y for x,y,q in d[16])<min(y for x,y in last[15]) and
         max(y for x,y,q in d[64])<min(y for x,y in last[63]),'rises')
    need(not any(17<=t<=40 for t,x,y,q in g['ground']),'recharge')
    # For ordinary motion and no external pushes, reaching final vy>=159
    # would require each of the last 4 post-speeds to exceed 110.  One
    # collision or impulse reset in this range is already impossible.
    need(159-16*3>110 and 4*110*dt-1>g['maxFourDown'],'no fast fall')
    need(Q(105)>6*(900*dt+Q(1,2**16)) and 36+7>42,'new jump')
    # No upward jump may be renewed before action 64 after leaving the
    # top surface; t=62 admits X=241 but the contact comparison is strict.
    need(not [q for q in g['jump']if 51<=q[0]<=62] and max(x for x,y,q in d[62])==241 and 241+4+3==248,'wall 62')
    need(7*525-15*210==525 and 79500000>80000000-875000+84,'stopped')
    z=verify_error()
    return dict(geometry=g,chords=angular(),errors=z,grid=heights(z))
if __name__=='__main__':print(check()['grid'])
~~~~~~

<a id="src-plumb-py"></a>
## plumb.py

[回到本节](README.md)

~~~~~~python
"""Check the final observable language separately from the 3-stage controller.
All numeric names t denote player updates since gaining control (not raw input).
The residue argument in Iris.lean does not require this optional f32 oracle."""
from foundation import *
from inspect_lens import readmask
from functools import lru_cache
ROOTMASK='passes/r13'
def cut(name=ROOTMASK):
    d=readmask(name)
    need(len(d)==80 and not d[-1]and all(d[t]for t in range(1,79)),'viable dates')
    d[0]=[(19,144,'N')]
    return d
def proof_shape(d):
    f=read(g.START)['solids']['rows']
    @lru_cache(None)
    def solid(x,y,h=6):
        return any(f[j][i]!='0' for i in range((x-4+32)//8,(x+3+32)//8+1)
                   for j in range((y-h+32)//8,(y-1+32)//8+1))
    phase={j:collections.Counter(q for x,y,q in ds)for j,ds in enumerate(d)}
    groups=[(0,0,'N'),(1,1,'F'),(2,2,'R'),(3,7,'NR'),(8,21,'N'),(22,24,'NFB'),
            (25,25,'FB'),(26,32,'B'),(33,35,'NB'),(36,42,'N'),(43,43,'F'),(44,65,'N'),(66,66,'F')]
    for l,h,s in groups:
        for i in range(l,h+1):
            need(all(q[0]in s and '+'not in q for q in phase[i]),'tag '+str(i))
    # B1 can only arise from F. The allowed times therefore force one straight block.
    for t,ps in phase.items():
        for tag in ps:
            if tag.startswith('B'):
                need(22<=t-int(tag[1:])<=25 and 1<=int(tag[1:])<=10,'single angular')
    need([i for i,p in phase.items()if 'F'in p and 1<i<42]==[22,23,24,25],'starts')
    need(d[1]==[(19,144,'F')]and d[2]==[(23,144,'R1')],'initial')
    grounds=[];sides=[];gap=[];checks=0;impulse=[]
    for t,row in enumerate(d[:66]):
        for x,y,q in row:
            if solid(x,y+1):
                grounds.append([t,x,y,q])
                need((t<=7 and y==144)or (t==16 and y==128)or(t in (41,42,43,44,50)and y==80),'support')
                if t==44:need(146<=x<=149 and y==80 and q=='N','on the lip during ascent')
            if q=='N' and (solid(x+1,y,11)or solid(x-1,y,11)):
                sides.append([t,x,y])
                need((t==15 and x==76 and y==130)or(34<=t<=40 and x==140 and y>80)or
                     (t==63 and x==244 and y==57),'wall slide set')
            for sign in (-1,1):
                if solid(x+3*sign,y,11):
                    impulse.append([t,x,y,sign])
                    need(not(43<=t<=62),'extra wall jump')
            if t>=1 and q=='F':
                if t<22:need(t==1,'early')
                if 22<=t<=25:need(not any(solid(x,y+j)for j in range(4)),'no F snap')
            if q.startswith('R'):
                need(y==144 and 23<=x<=43 and 2<=t<=7,'horizontal')
            if 44<=t<=49:need(y<=80,'short')
            if t==50:need(y==80 and 175<=x<=179,'ground')
            if 51<=t<=62:need(y<80 and x<=241,'no grace renewal')
            if t==63:need(242<=x<=244 and y==57,'clock')
            if t==64:need(x==244 and y==55,'lip')
            if t>=1:
                for old in {b for _,b,_ in d[t-1]}:
                    # If an upward nudge occurred, its horizontal component
                    # was at most 5. Check both heights at the possible x.
                    if old-5<=y<=old:
                        for u in range(x-5,x+6):
                            for h in (6,11):
                                if not solid(u,old,h):
                                    checks+=1
                                    need(not any(solid(u,v,h) for v in range(y,old+1)),'head')
        if t>=4:gap.append((max(y for x,y,q in row)-min(y for x,y,q in d[t-4]),t))
    need(max(z[0]for z in gap)==2,'fall')
    # R1..6 cannot hit a wall even when taking their maximum integral move.
    for x in range(18,49):need(not solid(x,144,11),'side R')
    for t in [42,43]:need(all(y==80 and 141<=x<=143 for x,y,q in d[t]),'takeoff')
    need(max(y for x,y,q in d[45])==79 and max(y for x,y,q in d[49])==79 and max(y for x,y,q in d[51])==78,'short')
    for n in (65,66):
        need({(x,y)for x,y,q in d[n]}=={(x,y)for x in range(247,250)for y in [53,54]},'gun')
    # F43 on solid at y=80: if no starting onGround, F0 requests three
    # downward steps, stopped instantly at that floor (hence still zero).
    return dict(tags=[dict(z)for z in phase.values()],checks=checks,wall=sides,ground=grounds,
                jump=impulse,maxFourDown=max(gap)[0],volume=sum(map(len,d))-1)
def translations(name=ROOTMASK):return proof_shape(cut(name))
if __name__=='__main__':print(translations()['volume'])
~~~~~~

<a id="src-probe-cc"></a>
## probe.cc

[回到本节](README.md)

~~~~~~cpp
// Independent replay test of one *abstract* transfer, driven by simulator samples.
// An input is never used as an engine checkpoint.
struct Sample{
    int x,y,q;Sky a;
};
bool take(ifstream&file,Sample &p){
    if(!(file>>p.x>>p.y>>p.q))return false;
    int v;array<int16_t,24> bits{};
    for(int i=0;i<16;i++){
        file>>v;bits[i]=v;req(v==bits[i],"short");
    }
    auto bytes=bit_cast<array<unsigned char,48>>(bits);
    auto *c=bytes.data()+32;
    for(int i=0;i<16;i++){
        file>>v;c[i]=v;req(c[i]==v,"byte");
    }
    p.a=bit_cast<Sky>(bytes);
    req(file.good(),"row");
    return true;
}
void dump(Sky s){
    auto a=bit_cast<array<int16_t,24>>(s);
    for(int j=0;j<16;j++)cout<<' '<<a[j];
    auto c=bit_cast<array<uint8_t,48>>(s);
    for(int j=32;j<48;j++)cout<<' '<<int(c[j]);
}
void probe(Tank &tab,Sample &w,bool all){
    int i=0;
    for(auto &z:tab.z)if(all||(X(z.id)==w.x&&Y(z.id)==w.y)){
        cout<<" cand "<<X(z.id)<<' '<<Y(z.id)<<' '<<phase(z.id);dump(z.a);cout<<'\n';
        if(++i>=8)break;
    }
}
int main(int argc,char**argv){
    req(argc>=4,"args");ifstream f(argv[1]),file(argv[2]);make_board(f);
    Tank a,b;src=&a;dst=&b;stopAt=98;day=1;mode=atoi(argv[3]);
    int n=0,fail=0,term=0;
    Sample o{},w{};int u;
    while(file>>u){
        req(take(file,o)&&take(file,w),"sample");n++;
        victory=-1;
        src->wipe();src->put(address(o.x,o.y,o.q,o.a,0),o.a,0);
        drive();bool ok=false;
        if(w.y<=EV){term++;ok=victory>=0;}
        else{
            for(auto &z:dst->z)if(X(z.id)==w.x&&Y(z.id)==w.y&&phase(z.id)==w.q&&z.a.covers(w.a)){
                ok=true;break;
            }
        }
        if(!ok){
            cout<<"miss "<<u<<' '<<o.x<<' '<<o.y<<' '<<o.q<<' '<<w.x<<' '<<w.y<<' '<<w.q<<'\n';
            if(++fail<=8){
                cout<<" base";dump(o.a);cout<<"\n want";dump(w.a);cout<<'\n';
                probe(*dst,w,false);
                if(argc>4){probe(firstTab,w,true);probe(lastTab,w,true);}
            }
        }
    }
    req(n>0&&file.eof(),"length");cout<<"tested "<<n<<" miss "<<fail<<" terminal "<<term<<'\n';
}
~~~~~~

<a id="src-proofcheck-py"></a>
## proofcheck.py

[回到本节](README.md)

~~~~~~python
"""Local, read-only cross-checks. This is not a wrapper for live-game tools."""
from suite import *
from foundation import facts,verify_curve,pin
import replay,pitch
from inspect_lens import readmask
from lean import checked
from bore import pins
import copy
def lines(i):
    p=HALL/f'r{i}.row.json'
    a=read(p)
    h=a['files'];w=HALL/f'r{i}.out'
    obs,bill=processed(w.read_text(encoding='utf8'),False)
    need(sh(w)==h['tally'] and obs==a['info']and bill is None,'tally')
    prev=HALL/f'r{i-1}.bin' if i else None
    need(a['input']==(sh(prev) if prev else '-'),'order')
    s,m=SPECS[i]
    src=chosen(s)
    need(a['mode']==m and a['spec']==s and a['source']==bodyhash(src),'signature')
    need(h['output']==sh(HALL/f'r{i}.bin') and h['arch']==sh(HALL/f'r{i}.colour.gz'),'labels')
    need(h['program']==bodyhash(original(src))and h['reference']==bodyhash(reference(src)),'generators')
    r=read(HALL/f'r{i}.audit.json')
    h0=obs['first']
    need(r['bill'][0]==obs['initial']==1 and 0<r['bill'][2]<r['bill'][1] and
         r['bill'][-1]>0 and h0<=79,'checker')
    return dict(check=r,record=a)
def lobby():
    rows=[lines(i)for i in range(len(SPECS))]
    sizes=[x['record']['info']['slots']for x in rows]
    first=[x['record']['info']['first']for x in rows]
    need(sizes==sorted(sizes,reverse=True)and sizes[0]==6533131 and sizes[-1]==1128,'stages')
    need(first==[70,70,75,77,78,78,78,78,78,78,78,79,79,79],'dates')
    v=[sum(r['check']['bill'][i]for r in rows)for i in [1,2,3]]
    need(sh(HALL/'r13.bin')=='dc0fbff37d4d04e3243000b04ba333a463d3e48d92c259fb046991a7dff5af37'and first[-1]==79,'last')
    return dict(stages=rows,sizes=sizes,active=first,totals=v)
def bill():
    par=pins()
    prev='5178eeba9a9960572d9f7c1a2cdf681825cc4e18f4cac667637aa922f4db419e'
    need(sh(P/'tumbler/certificate.json')==prev,'prior')
    z=cert('tumbler')
    for k,h in z['files'].items():need(sh(P/'tumbler'/k)==h,'guard')
    b=cert('cam9')['bill']
    f=cert('piston')['early'];bridge=cert('beam3')['bill']
    need(z['bound']==b and z['guard']==2357 and b['upper']==2887 and b['lower']==2126 and b['west']==2162,'parent')
    need([f['first'],*f['choices'],f['second']]==[104,119,144,120,119],'old two')
    need(bridge['bridge']==[207,207,207]and bridge['body3b']==105 and b['terms5']==[128]*3,'old gaps')
    need(b['first6']==104+119+207+105+128==663 and b['mid']==708 and b['after9']==[755,791],'bills')
    items=[120,f['second'],min(bridge['bridge']),bridge['body3b'],min(b['terms5'])]
    base=sum(items);nine=base+b['mid']
    east,west=[nine+x for x in b['after9']]
    need((base,nine,east,west)==(679,1387,2142,2178)and west<z['guard'],'update')
    return {**par,'tumbler':prev},dict(first=120,activeCalls=80,items=items,first6=base,first9=nine,
            offset=16,mid=708,segment=b['segment'],fork=[nine+t for t in b['segment']],
            after9=b['after9'],lower=east,west=west,ms=17*east,westMs=17*west,
            upper=b['upper'],gap=b['upper']-east,optimal=False)
def fail_ink():
    h=read_route(HALL/'r13.colour.gz')
    need(h[-5:]==b'\x01\0\0\0\x01','first vertex')
    n,=struct.unpack_from('<I',h)
    need(n>0,'last vertices')
    w=4+(n+7)//8
    k=bytearray(h);k[4:w]=bytes(w-4)
    spec,mode=SPECS[-1]
    wrong={}
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        v=Path(tmp)
        c=compile(v,reference(chosen(spec)))
        m=v/'map';m.write_bytes(world().encode())
        for reason,buf in [('colour leak',h[:-1]+b'\0'),('unmarked goal',k),('extra bytes',h+b'\0')]:
            lab=v/'broken';lab.write_bytes(buf)
            try:wsl(c,m,'79',str(mode),v/'positions',HALL/'r12.bin',lab)
            except subprocess.CalledProcessError as ex:
                need(ex.returncode==4 and ex.stderr.strip()==reason,'checker negative '+ex.stderr[:128])
                wrong[reason]=ex.returncode
            else:raise ValueError('accepted '+reason)
    return wrong
def mutations(q):
    label=pitch.cut()
    failures=[]
    def expect(f,why):
        try:f()
        except ValueError as err:failures.append([why,str(err)])
        else:raise ValueError('accepted '+why)
    for t,x,f,m in [(16,76,130,'C'),(26,113,110,'N'),(15,76,132,'N'),(65,245,53,'N'),
                    (50,176,79,'N'),(62,242,59,'N'),(43,142,80,'R1'),(33,136,86,'U1'),
                    (32,136,91,'B1'),(51,175,80,'N'),(64,244,56,'N'),(44,150,80,'N')]:
        plan=copy.deepcopy(label)
        plan[t].append((x,f,m))
        expect(lambda:pitch.proof_shape(plan),str([t,x,f,m]))
    v=copy.deepcopy(q['errors']);v['fees'][-1][1]+=1
    expect(lambda:pitch.heights(v),'fee:15')
    expect(lambda:pitch.heights(q['errors'],31),'angle horizon')
    bad=read(D/'initial-snap.json');extra=read(D/'initial-support.json')
    need(bad['first']==[277,16,6,3]and bad['free']==facts()['preShift']and bad['error']=='ValueError: snap','bad edge')
    need([44,149,80,'N']in extra['observed']and extra['error']=='ValueError: support','bad floor')
    return failures
def tests(films=False):
    high=pitch.check()
    below=pitch.verify_error()
    need(below==high['errors'],'errors')
    trace=__import__('filament').reveal()
    need(len(trace)==65 and trace[-1][3]>53.5 and trace[49][3]>79.5,'1D repeat')
    edge=facts()
    return dict(shapes=edge,control=high,oracle=trace,negatives=mutations(high),bitTest=fail_ink(),curve=verify_curve(),
                lean=checked(),film=replay.control()if films else None)
if __name__=='__main__':
    print(lobby()['totals'])
    print(bill()[1])
    print(fail_ink());print(mutations(pitch.check()))
~~~~~~

<a id="src-replay-py"></a>
## replay.py

[回到本节](README.md)

~~~~~~python
"""All engine requests are button sequences from the same chapter-start state.
The artificial widening below is solely in the interval membership test."""
from matrix import *
import numpy as np
INITIAL='counter-1797759906511025100.json'
def control():
    raw=g.sim.expand(g.ROW[0])
    base,=g.runs([dict(inputs=g.join(g.ROW),time=True,stop_on_room=False)])
    need(base['time']==2887*170000 and base['stop']=='cutscene' and base['events'][-1][1:]==['cutscene','end_city'],'recorded movie')
    frame=read(g.START)['frame']
    need(frame==914 and [frame+92,'room','2']in base['events'] and [frame+132,'entered','2']in base['events'],'stamp')
    def ix(t):return base['times'].index(t*170000)+1
    need(ix(80)==len(raw)==92 and ix(120)==132 and all(ix(t)==t+12 for t in range(80,121)),'time')
    need(g.SCORE['native_ticks_100ns']==490790000,'official')
    # X=246 and X=248 both overlap the left end of the SAME ledge.
    high=raw[:67]+['R,J']*5+['G,K','L','R']
    probes=[raw[:ix(65)],high]
    tests=[]
    plans=[]
    for row in probes:
        for q in [[],['U,X'],['U,Z']]:
            plans.append(job(row+q))
    for k,r in enumerate(batch(plans)):
        need(r['ok'] and r['stop']=='done' and not r.get('warnings'),'variant')
        pl=r['player'];x,y=pl['Position'];u,v=pl['movementCounter']
        j=k//3
        need(r['time']==(65+j+int(k%3>0))*170000 and x==248-2*j,'fresh time')
        if k%3:
            start=tests[-(k%3)]
            need(pl['StateMachine.State']==2 and pl['Dashes']==0 and pl['DashDir']==[0,0] and
                pl['wasDucking']==(k%3==2)and u==start[3] and
                (y==56 and v==0 if not j else y==53 and v==start[4]),'exact edge')
        else:
            need(pl['StateMachine.State']==0 and y==54-j and pl['Dashes']==1,'intake')
        tests.append([r['time']//170000,x,y,u,v,*pl['Speed'],pl['StateMachine.State'],pl['wasDucking']])
    rows=[]
    ask=[1,16,17,24,34,35,41,42,43,44,49,50,51,62,63,64,65,66,67,68,78,79,80]
    for t,r in zip(ask,batch([job(raw[:ix(t)])for t in ask]),strict=True):
        p=r['player'];x,y=p['Position'];u,v=p['movementCounter']
        need(r['frames'][-1]==base['frames'][ix(t)-1],'control')
        rows.append([t,ix(t),x,y,u,v,*p['Speed'],p['Dashes'],p['StateMachine.State']])
    return dict(start=sh(g.START),sim=sh(g.EXE),movie=sh(g.MOVIE),
           origin=g.ROW[0],high=g.sim.compress(high),choices=tests,evidence=rows,
           times=[ix(t) for t in range(1,121)])
def wide(signals):
    rng=random.Random(13634)
    C=[]
    for signal in signals:
        original=np.fromstring(signal[1].decode(),sep=' ',dtype=np.int32).reshape(-1,71)
        for o in original:
            row=o.tolist();row[0]=len(C)
            C.append(row)
            for n in range(4):
                b=row.copy()
                a=b[4:36];q=b[3]
                for j,top in enumerate([30000,30000,14400,14400,3600,3600,3600,3600]+[30000]*8+
                                            [12,5,0,18,11,11,14,12,1,0,1,1,0,18,1,18]):
                    if not top or(q>=2 and j==16):continue
                    if n==0:a[j]=top
                    elif rng.randrange(3)==0:a[j]=rng.randrange(a[j],top+1)
                b[4:36]=a;b[0]=len(C)
                C.append(b)
    return ''.join(' '.join(map(str,c))+'\n'for c in C).encode(),len(C)
def tested(r,write=False,films=False):
    origin=read(D/INITIAL)
    narrow=fetch(D)
    need(origin['samples']==narrow[0]and origin['detail'].splitlines()[-1]=='tested 2254 miss 16 terminal 0','failure')
    need(len(origin['table'])==16 and all(int(k[1].split()[3])==1 for k in origin['table']),'grip')
    loads=[]
    for n,builder in [('control',samples),('pulse',pairs),('extra',lambda:pairs(8400))]:
        where=D/n
        a=fetch(where)
        if films:
            v=builder()
            need(v[:2]==a[:2]and json.loads(json.dumps(v[2]))==a[2],n)
        loads.append(a)
    need({z[0]['hash'] for z in loads}==set(r),'input sets')
    w,t=wide([loads[0],loads[2]])
    a=sh(D/INITIAL)
    b=hashlib.sha256(w).hexdigest()
    info={}
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        root=Path(tmp);room=root/'chamber';room.write_bytes(world().encode())
        seq=root/'test';seq.write_bytes(w)
        exe=compile(root,prover())
        for mode in (64,67,4223):
            q=wsl(exe,room,seq,str(mode),timeout=50)
            if not q.startswith(f'tested {t} miss 0 '):
                f=D/('wide-failure-'+str(time.time_ns())+'.txt')
                f.write_bytes(q.encode())
                print(f,q[:580]);raise AssertionError('rows')
            info[str(mode)]=q.strip()
        # Make the original missing grant fail, using the SAME empirical rows
        # (newer signal query also checks the postures).
        seq.write_bytes(loads[1][1])
        q=wsl(exe,room,seq,'64')
        need(q.startswith('tested 2276 miss 0 '),'restored')
        loss=prover().replace('after(x,y,a,0,true);','after(x,y,a,0,false);')
        exe=compile(root,loss)
        bad=wsl(exe,room,seq,'64')
        ids=[int(k.split()[1])for k in bad.splitlines() if k.startswith('miss ')]
        miss=[loads[1][2][k][-1]for k in ids]
        need(len(miss)==16 and sorted(miss)==sorted(k[0][-1]for k in origin['table']),'counterexample')
    return dict(first=a,negative=ids,sets=[b[0]for b in loads],wide=b,rows=t,result=info)
def stress(films=False):
    k=[read(D/n/'matrix.json')[0]['hash']for n in ('control','pulse','extra')]
    return tested(k,films=films)
if __name__=='__main__':
    a=control()
    print(a['choices'])
    b=stress('--films'in sys.argv)
    print(b['result'])
~~~~~~

<a id="src-review-cc"></a>
## review.cc

[回到本节](README.md)

~~~~~~cpp
void playerDay(){
    firstTab.wipe();lastTab.wipe();dst->wipe();
    selectDay();
    auto&c=route[day];
    req(c.open.n==src->z.size(),"source count");
    nextLabel=&c.pre;
    vector<unsigned> mask;
    for(unsigned i=0;i<src->z.size();i++){
        accepted=c.open.live(i);
        auto &o=src->z[i];K k=o.id;parent=i;
        if(accepted)mask.push_back(stamp(X(k),Y(k),phase(k),o.a));
        bank(X(k),Y(k),phase(k),o.a);
    }
    sort(mask.begin(),mask.end());
    mask.erase(unique(mask.begin(),mask.end()),mask.end());
    if(day>1){
        unsigned n=mask.size();
        storeLens.write((char*)&n,4);
        storeLens.write((char*)mask.data(),n*4);
    }
    req(c.pre.n==firstTab.z.size(),"prepared count");
    nextLabel=&c.post;
    for(unsigned i=0;i<firstTab.z.size();i++){
        accepted=c.pre.live(i);auto &o=firstTab.z[i];K k=o.id;
        horizontal(X(k),Y(k),phase(k),o.a);
    }
    req(c.post.n==lastTab.z.size(),"swept count");
    nextLabel=day==stopAt?nullptr:&route[day+1].open;
    for(unsigned i=0;i<lastTab.z.size();i++){
        accepted=c.post.live(i);auto &o=lastTab.z[i];K k=o.id;
        vertical(X(k),Y(k),phase(k),o.a);
    }
    cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' '<<mask.size()<<" "<<audited<<" "<<redFrom<<" "<<terminalArcs<<'\n';
}
void launch(){
    Sky a{};a.tall();a.clk=12;a.charged=1;a.ax=a.bx=a.ay=a.by=1800;
    src->put(address(19,144,N,a,0),a,0);
}
int main(int argc,char**argv){
    req(argc==7,"args");
    ifstream f(argv[1]),paint(argv[6],ios::binary);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);req(stopAt==79,"deadline");
    read_route(paint);
    storeLens.open(argv[4],ios::binary);req(storeLens.good(),"out");
    if(string(argv[5])!="-"){
        readLens.open(argv[5],ios::binary);req(readLens.good(),"previous");
        liveMask.resize(floorSize);
    }
    Tank u,v;src=&u;dst=&v;launch();
    for(day=1;day<=stopAt;day++){
        playerDay();swap(src,dst);
    }
    uint32_t zero=0;storeLens.write((char*)&zero,4);storeLens.flush();
    req(storeLens.good()&&(liveMask.empty()||readLens.peek()==EOF),"io");
    cout<<"checked "<<route[1].open.live(0)<<" "<<audited<<" "<<redFrom<<" "<<terminalArcs<<endl;
}
~~~~~~

<a id="src-samples-py"></a>
## samples.py

[回到本节](README.md)

~~~~~~python
"""Standalone controller membership tests from genuine C# engine prefixes.
Timestamp is player's non-freeze step number. Freeze inputs are not dropped."""
from host import *
from proofreads import g
import struct,collections
fields='r l u d ax bx ay by wr1 wr2 wr3 wr4 wl1 wl2 wl3 wl4 clk grace mark attack jump half high refund hop ground charged tall role extra duck angled'.split()
def f32(x):return struct.unpack('<f',struct.pack('<f',x))[0]
def clocks(x):return max(0,math.ceil(x*60-1e-5))
def real(p):
    x,y=map(int,p['Position'])
    v,d=map(f32,p['Speed'])
    mx,my=map(f32,p['movementCounter'])
    dx,dy=p['DashDir']
    q=p['StateMachine.State']
    need(q in [0,1,2],'state')
    if q==2:
        if not(dx or dy):v=f32(p['beforeDashSpeed'][0])
        elif dy<0:q=(3 if not dx else 4)+(5 if not d else 0)
        elif not dy:q=5
        else:q=6 if dx else 7
    w=f32(p['wallSpeedRetained'])
    m=clocks(p['wallSpeedRetentionTimer'])
    effective=130*p['moveX'] if p['wallBoostTimer']>0 and p['moveX']==p['wallBoostDir'] else p['Speed'][0]
    if effective*w<0:m=0
    z=[math.ceil(a)for a in [6*v,-6*v,-60*d,60*d,
        3600*(.5+mx),3600*(.5-mx),3600*(.5-my),3600*(.5+my)]]
    for s in (w,-w):z+=[math.ceil(max(0,6*s)) if i<m else 0 for i in range(4)]
    n=clocks(p['dashAttackTimer'])
    t=max(0,clocks(p['varJumpTimer'])-1)
    speed=-p['varJumpSpeed']
    need(not t or speed in(105,52.5,160),'origin of varjump')
    z.extend([12-clocks(p['dashCooldownTimer']),max(0,clocks(p['jumpGraceTimer'])-1),int(dx!=0 and dy>0),
        n if dy==-1 else 0,t if speed==105 else 0,t if speed==52.5 else 0,t if speed==160 else 0,
        clocks(p['wallBoostTimer']),int(bool(p['hopWaitX'])),0,p['Dashes'],int(not p['wasDucking']),0,n if not dy else 0,int(p['wasDucking']),n if dy not in(0,-1) else 0])
    need(len(z)==32,'arity')
    return [x,y,q]+z
def begin():
    p=next(w for w in read(g.START)['entities']if w['type']=='Celeste.Player')
    s=next(w['f']['state']for w in p['c']if w['type']=='Monocle.StateMachine')
    f={**p['f'],'StateMachine.State':s}
    a=real(f)
    need(a[:3]==[19,144,0] and f['Speed']==[0,0] and f['movementCounter']==[0,0] and a[29]==1 and s==0,'initial frame')
    return a
def batch(arr):
    data=[dict(batch=arr[i:i+64])for i in range(0,len(arr),64)]
    for i in range(0,len(data),60):
        for pack in g.runs(data[i:i+60]):
            for r in pack['results']:yield r
def job(seq):
    return dict(inputs=g.sim.compress(seq),time=True,player=True,rows='last',stop_on_room=False)
def samples(keys=None):
    raw=g.sim.expand(g.ROW[0])
    keys=keys or ['','R','L','U','D','R,D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
       'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','L,G,U','R,G,U','R,D,J,K','L,D,J,K',
       'J','K','G','D,G','Z','X','R,G,J','L,G,K','L,U,Z','R,U,J','R,G,D','L,D,G,K,J','L,G,X,J,K']
    paths=[]
    ref,=g.runs([dict(inputs=g.ROW[0],time=True,stop_on_room=False)])
    need(ref['time']==80*170000 and not ref.get('warnings') and ref['transitioning'],'80')
    for i,key in enumerate(raw):
        if i and ref['times'][i-1]==ref['times'][i]:continue
        t=ref['times'][i]//170000
        for j,b in enumerate(dict.fromkeys([key]+keys)):
            paths.append((i,t,j,job(raw[:i]+[b])))
    history=[begin()];pairs={};tags=collections.Counter()
    for (i,t,j,data),r in zip(paths,batch([p[-1]for p in paths]),strict=True):
        need(r['ok']and not r.get('warnings'),'result')
        if r['stop']=='death':tags['death']+=1;continue
        need(r['stop']=='done' and r['time']==t*170000,'paid')
        a=real(r['player'])
        if r['transitioning']:
            tags['transition']+=1
            need(a[1]<=5,'upper cut')
        if not j:
            need(t==len(history) and ref['frames'][i]==r['frames'][-1],'pair')
            history.append(a)
        item=tuple(history[t-1]+a)
        if item not in pairs:pairs[item]=(t,i,j,data['inputs'])
    need(len(history)==81,'control')
    return summarize(pairs,len(paths),tags)
def summarize(pairs,n,tags):
    material=''.join(' '.join(map(str,[i,*v]))+'\n'for i,v in enumerate(pairs)).encode()
    d=dict(paths=n,pairs=len(pairs),stops=dict(tags),transitions=dict(collections.Counter(str(v[2])+'-'+str(v[37])for v in pairs)),
           source=[sh(g.START),sh(g.EXE),sh(g.MOVIE)],hash=hashlib.sha256(material).hexdigest())
    return d,material,list(pairs.values())
def prover():return '#define PROFILE\n'+build()+'\n'+code('probe.cc')
def audit(args,variant=64,more=False,source=prover):
    d,b,k=args
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        m=Path(tmp)/'signals';m.write_bytes(b)
        text=compute([m,variant]+(['extra']if more else []),src=source)
    print(text.splitlines()[-1],flush=True)
    err=[int(p.split()[1]) for p in text.splitlines()if p.startswith('miss')]
    if err:
        name='counter-'+str(time.time_ns())
        keep(D/(name+'.json'),dict(samples=d,program=source(),table=[(k[i],b.splitlines()[i].decode())for i in err[:30]],detail=text),True)
        print(name,k[err[0]],text[:840])
        raise AssertionError(len(err))
    need(text.startswith('tested '+str(d['pairs'])+' miss 0 '),'record')
    return d
if __name__=='__main__':
    args=samples()
    print(args[0]);audit(args,int(sys.argv[1])if len(sys.argv)>1 else 64,True)
~~~~~~

<a id="src-shutter-py"></a>
## shutter.py

[回到本节](README.md)

~~~~~~python
from adaptive import *
slides=r'''
void window(){
    int best[16]{};
    int chosen[16];fill(begin(chosen),end(chosen),-1);
    for(int j=0;j<int(dst->z.size());j++){
        auto &b=dst->z[j];Sky a=b.a;
        int x=X(b.id),y=Y(b.id),q=phase(b.id);
        auto take=[&](int i,int u){if(chosen[i]<0||u>best[i]){best[i]=u;chosen[i]=j;}};
        int v=max(a.r,a.wr[0]);
        if(x>=77&&x<=107&&y==128&&a.d>=0&&a.clk>=5)take(0,25*v+x);
        if(x>=72&&x<=120&&y<=128&&q==F)take(1,(x-y)*240+a.r*3);
        if(x>=137&&x<=140&&y>=81&&v>=890)take(2,-y*300+v);
        if(x==140&&y==80&&q==N)take(3,v*2000+a.ay);
        if(x>140&&y==80&&x<180&&a.d>=0)take(4,400*v+x);
        if(x>140&&x<200&&y<=80&&a.charged&&q==N){
            take(5,x*200+v*2);
            if(a.u>=6300)take(6,x*200+v*2);
        }
        if(x>=186&&x<=248&&y<=80&&a.charged){
            take(7,x*400+v*7);
            if(y<=56)take(8,x*400+v*7);
        }
        if(x>=227&&x<=280&&y<=56&&q==F){
            take(9,x*180-240*y);
        }
        if(x>=248&&y<=56&&a.charged)take(10,x*200-340*y);
        if(x<=139&&a.charged&&x>=62&&y<=128)take(11,(x-y)*180+v*2);
        if(x>=61&&y<=126&&x<145&&q==B)take(12,x*200-180*y+v*2);
    }
    for(int i=0;i<16;i++)if(chosen[i]>=0){
        auto &b=dst->z[chosen[i]];auto &a=b.a;
        cout<<"W "<<day<<" "<<i<<" ";print(b.id,a);
        cout<<" "<<a.by<<" "<<a.bx<<" "<<int(a.high)<<" "<<int(a.refund)<<" "<<int(a.leg)<<" "<<int(a.i1)<<"\n";
    }
}
'''
def rule(name):return policies[name].replace('x<=80&&y>=120||x>=133&&x<190&&y>66','(x<=80&&y>=120)||(x>=133&&x<190&&y>66)')
def shoot(name='lip',before='grip2',lab='tele',n=79,f=64):
    def code():
        h=schedule(rule(name))
        h=inject(h,'void record(){',slides+'\nvoid record(){')
        return inject(h,'        drive();','        drive();window();')
    step(n,f,before,src=code,log=lab,trace=1)
def fmt(file,j,low,high):
    vals=[]
    for ln in (D/(file+'.out')).read_text().splitlines():
        if ln.startswith('W '):
            t,k,x,y,q,c,b,v,l,u,d,wr,wl,g,h,r,z,mark,jump,half,by,bx,hi,ref,tall,duck=map(int,ln.split()[1:])
            if k==j and low<=t<=high:
                vals.append('%d %d,%d %s%s:%d x%.3f,%.3f y%.3f,%.3f →%.2f..%.2f ↑%.2f..%.2f W%d g%d v%d/%d z%d/%d'%(t,x,y,'NCFUBRSDTL'[q],'*'if c else '',b,.5-bx/3600,r/3600-.5,z/3600-.5,.5-by/3600,-l/6,v/6,-d/60,u/60,wr//6,g,jump,half,tall,duck))
    print('w',j,len(vals));print('\n'.join(vals))
if __name__=='__main__':shoot(*sys.argv[1:])
~~~~~~

<a id="src-suite-py"></a>
## suite.py

[回到本节](README.md)

~~~~~~python
"""The frozen challenge is 79 active player calls, no assistance.
Every projection is read out from the next proof layer rather than from
a previously sampled route. All labels are disjunctive, not equivalences."""
from ledger import *
SPECS=[('',64),('',67)]+[(x,64)for x in
    ('lip','grit','hang','flute','impulse','volley','clasp','joint','grain',
     'UjzbhmFl','hyzbcp','hdtqmclp')]
HALL=D/'passes'
def compute_passes(lo=0,hi=None,new=False,review=True,flags=(),dest=HALL):
    hi=hi if hi is not None else len(SPECS)
    old=None if not lo else HALL/('r'+str(lo-1)+'.bin')
    need(0<=lo<hi<=len(SPECS),'range')
    chain(SPECS[lo:hi],HALL,'r',new,review,old,lo,flags,dest)
if __name__=='__main__':
    action=sys.argv[1];low,high=map(int,sys.argv[2:4])
    need(action in ('make','check','new','sanitize'),'choice')
    if action in ('make','new'):compute_passes(low,high,True,action=='make')
    else:
        with tempfile.TemporaryDirectory(dir=D)as tmp:
            flags=['-O2','-fsanitize=undefined','-fno-sanitize-recover=all']if action=='sanitize'else[]
            compute_passes(low,high,flags=flags,dest=Path(tmp))
~~~~~~

<a id="src-verify-iris-py"></a>
## verify_iris.py

[回到本节](README.md)

~~~~~~python
"""Assemble or check the first-intersection certificate. No connected game."""
from proofcheck import *
import argparse
PROGRAMS='''host.py frame.cc effects.cc controller.cc driver.cc lens.py pipeline.py adaptive.py
facet.py ledger.py permit.cc review.cc suite.py inspect_lens.py samples.py matrix.py probe.cc
foundation.py plumb.py pitch.py filament.py replay.py Core.lean Iris.lean lean.py proofcheck.py
verify_iris.py initial-support.json initial-snap.json counter-1797759906511025100.json
lean-1797762205580972200.txt initial-1797760925423051900.log matrix.rows matrix.json'''.split()
def files():
    m={k:sh(D/k) for k in PROGRAMS}
    for folder in ['control','pulse','extra']:
        for n in ('json','rows'):
            fn=folder+'/matrix.'+n
            m[fn]=sh(D/fn)
    for n in range(len(SPECS)):
        for ext in ['out','bin','audit.json','row.json','colour.gz']:
            fn='passes/r%d.%s'%(n,ext)
            m[fn]=sh(D/fn)
    return m
def do_all(write=False,films=False,motion=False,arc=None):
    if arc:
        a,b=arc
        with tempfile.TemporaryDirectory(dir=D)as tmp:
            compute_passes(a,b,dest=Path(tmp))
    c=files()
    obs=lobby();parent,total=bill()
    logic=tests()
    control=D/'video-test.json'
    if films or write:
        f=replay.control();keep(control,f,write)
    f=read(control)
    need(f['times'][-1]==132 and f['times'][79]==92 and f['movie']==sh(replay.g.MOVIE)and f['start']==sh(replay.g.START),'reference')
    checks=D/'moves.json'
    if motion or films or write:keep(checks,replay.stress(films),write)
    z=read(checks)
    need(z['rows']==44625 and all('miss 0 terminal 15'in s for s in z['result'].values())and
         len(z['negative'])==16 and len(z['sets'])==3,'tests')
    for p in [control,checks]:c[p.name]=sh(p)
    imports={v:sh(P/v)for v in ['tumbler/bore.py','sieve/socketcut.py','tumbler/proofreads.py','sieve/sealclock.py',
                             'stride/config.py','passgraph/spine.py']}
    data=dict(parents=parent,files=c,imports=imports,engine=pin(),passes=obs,
        proof=logic,observations=f,coverage=z,bill=total,liveGameAdvanced=False,
        scope='Only the initial solo segment through first reception of 2 is closed. Prior prices elsewhere.')
    x=D/'certificate.json'
    keep(x,data,write)
    print('Iris 1',total['first'],total['lower'],total['west'],total['gap'],obs['totals'],len(logic['lean']),sh(x))
    return data
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--films',action='store_true')
    ap.add_argument('--motion',action='store_true')
    ap.add_argument('--arcs',nargs=2,type=int,metavar=('LO','HI'))
    a=ap.parse_args()
    do_all(a.write,a.films,a.motion,a.arcs)
~~~~~~
