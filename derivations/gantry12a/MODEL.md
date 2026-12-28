# gantry12a · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[GantryUpper.lean](GantryUpper.lean)

- [arc_tail12.py](#src-arc-tail12-py)
- [bill_rise.py](#src-bill-rise-py)
- [Chronicle.lean](#src-chronicle-lean)
- [duct.py](#src-duct-py)
- [gate_top12.py](#src-gate-top12-py)
- [heater.py](#src-heater-py)
- [incline.py](#src-incline-py)
- [jaws.py](#src-jaws-py)
- [last_heat.py](#src-last-heat-py)
- [lift_panel12.py](#src-lift-panel12-py)
- [sail_align.py](#src-sail-align-py)
- [sail_test.py](#src-sail-test-py)
- [springline.py](#src-springline-py)
- [upstairs.py](#src-upstairs-py)
- [verify_gantry_upper.py](#src-verify-gantry-upper-py)
- [wheels.py](#src-wheels-py)

<a id="src-arc-tail12-py"></a>
## arc_tail12.py

[回到本节](README.md)

~~~~~~python
from jaws import *
def battery(src,vers='ordinary'):
    if vers!='ordinary':
        # May be used by the cold branch with a real 18-unit boost too.
        return src
    for old,new in [
       ('p.vy(160*YS);p.u+=oldLift();','p.vy(160*YS);'),
       ('n+lease(n==160*YS?15:12)','n+(n==160*YS?0:lease(12))')]:
        src=chan.inject(src,old,new)
    return src
def track(f='F',b=130,n=31,r=0,mode=0,start=2911,end=2915,cap=5000,x=48,i=0,lock=0,v0=0,hold=14,low=1):
    west=6*cap
    wd=(x,332)
    if f=='L':
        launch0=launch('H',b,start,end-start+1,wd,(west,west),upper=v0 or 60*(160+b),high=hold,ws=6*lock)
        ctl='max'
    else:
        need(f in 'KNEAURF','tag')
        # K charged, N spent normal, E no-charge no-charge-age, U upward dashes
        # R ordinary leases after first approach; A fully universal.
        v=60*max(185,105+b) if f!='A' else 60*max(240,160+b)
        z='K' if f=='K' else 'A'
        launch0=launch(z,b,start,end-start+1,wd,(west,west),upper=v0 or v,high=hold,ws=6*lock,q0=low)
        if f in 'NEU':launch0=launch0.replace('c<=1','c<=0')
        if f in 'UNR':launch0=launch0.replace('a.grace=5','a.grace=0')
        if f in 'NK':launch0=between(launch0,'            for(int q:{U,B,L,T}', '        }\n    }\n}\n') if f=='N'else launch0
        if f=='U':launch0=between(launch0,'            for(int q:{N,C}', '            for(int q:{U,B,L,T}')
        ctl='max'if f in 'A'else 'ordinary'
    if f in 'URNEFA':
        launch0=chan.inject(launch0,'if(q==U)w.vy(240*YS);','''if(q==U)w.vy(240*YS);
                if(q==U||q==T){w.zap();w.vx(0);}''')
    if i:
        launch0=chan.inject(launch0,'a.attack=18;',f'a.attack={max(0,i)};')
    z=cone(n,b,r,start,end-start+1,mode,launch0)
    s=battery(z.source,ctl)
    return Scheme('apex',n,mode,s)
def batch(cmd):
    params=cmd.split('_')
    f=params[0]
    b,n,r,m,cap,x,*lst=map(int,params[1:])
    z=track(f,b,n,r,m,cap=cap,x=x,lock=lst[0]if lst else cap)
    return z
if __name__=='__main__':
    for cmd in sys.argv[1:]:hist('q'+cmd,batch(cmd))
~~~~~~

<a id="src-bill-rise-py"></a>
## bill_rise.py

[回到本节](README.md)

~~~~~~python
"""Each supplier is a universal allowance for a date interval."""
from arc_tail12 import *
sweeps=D0/'trials'
def packet(role,boost,ticks,rem,x=48,v=5000,mode=1,hi=2915,air=None,lo=2911,mod=False):
    # N: no stock, no exceptional wallbounce. G: free, no exceptional WB.
    k={'N':'E','G':'K','V':'L','A':'A'}[role]
    upper=60*(air or (max(240,160+boost)if k=='A'else max(160+boost,185)if k=='L'else max(185,105+boost)))
    z=track(k,boost,ticks,rem,mode,start=lo,end=hi,cap=v,x=x,lock=v,v0=upper)
    s=z.source
    if k=='A':
        s=between(s,'constexpr char entryType=', '#ifndef PROFILE',begin(lo,hi,x0=x,vwest=v*6,veast=v*6,heat=boost,up=upper))
    if k=='K':s=chan.inject(s,'a.grace=0;','a.grace=5;')
    if k=='L':
        # Include a later ordinary lease or CJump after losing the WB.
        s=chan.inject(s,'a.grace=0;','a.grace=5;')
        s=battery(s)
    return Scheme('high'+role,ticks,mode,s)
def recipes(s):
    f=s[0]
    return packet(f,*list(map(int,s[1:].split('_'))))
def seed(k):
    return recipes(k),None
def trygrid(cmds):
    for k in cmds:
        t=recipes(k)
        hist('t'+k,t)
if __name__=='__main__':trygrid(sys.argv[1:])
~~~~~~

<a id="src-chronicle-lean"></a>
## Chronicle.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace GantryUpper

-- If a cheaper history is covered at one of the time-indexed gates,
-- it would have to be shorter than that gate's checked deadline.
theorem suffixCut (budget spent remaining reject : Int)
    (cut : spent + remaining ≤ budget-1)
    (paid : budget-1-spent ≤ reject)
    (openClock : reject < remaining) : False := by omega

theorem firstRise (s u : Int)
    (beg : s ≤ 2910) (gain : u ≤ s+5)
    (ending : 2911 ≤ u) : 2906 ≤ s ∧ u ≤ 2915 := by omega

theorem lowReturn (activation final lo : Int)
    (hot : 8 ≤ activation) (slow : activation + 7 ≤ lo)
    (limit : final ≤ 40) : final - lo ≤ 25 := by omega

theorem noReturnHigh (first second last : Int)
    (atHigh : 34 ≤ first) (drop : 7 ≤ second-first) (recover : second < last) :
    40 < last := by omega

theorem noReturnLower (first second last : Int)
    (atHeight : 32 ≤ first) (drop : 8 ≤ second-first) (recover : second < last) :
    40 < last := by omega

theorem spare (t j alpha : Int)
    (use : 9 ≤ t) (n : 1 ≤ j) (time : t+j=alpha) (window : alpha ≤ 40) :
    t ≤ 39 ∧ j ≤ 31 ∧ alpha ≤ 40 := by omega

theorem afterGate (t alpha beta : Int)
    (elapsed : t < alpha) (window : alpha ≤ 40) (fresh : alpha < beta)
    (lastLift : beta ≤ t+11) : 1 ≤ beta-1-t ∧ beta ≤ 50 ∧ beta-1-t ≤ 10 := by omega

theorem paidAgain (t refill beta : Int)
    (floor : 43 ≤ refill) (down : t+7 ≤ refill)
    (request : refill+3 ≤ beta) (lease : beta ≤ t+11) :
    beta ≥ 46 ∧ beta-1-refill ≤ 3 ∧ refill-t ≤ 8 := by omega

theorem farWall (start offset : Int)
    (origin : start ≥ 4095) (pre : offset ≤ 151) : start-offset>3924 := by omega

theorem noStack (start finish : Int)
    (high : start ≤ 4132) (spent : finish ≤ start - 38) :
    finish < 4101 := by omega

theorem lateEffect (r k a : Int) (short : r ≤ 76) (asc : k ≤ a)
    (cost : 51 ≤ r-a) : k+40 ≤ 65 := by omega

theorem twoClocks (l k r : Int)
    (g : l+k ≥ 95) (app : l ≥ 80)
    (post : r > 76 ∨ r-k ≥ 62) : l+r+80 ≥ 237 := by omega

theorem fourClocks (l k r : Int)
    (paid : l ≥ 11) (minimum : k ≥ 2)
    (post : r > 76 ∨ r-k ≥ 62) : 160+3+l+r ≥ 238 := by omega

theorem otherWords (b : Int)
    (paid : b ≥ 160+80 ∨ b ≥ 160+26+53 ∨ b ≥ 5*40+11+37 ∨
      b ≥ 6*40 ∨ b ≥ 7*37) : b ≥ 239 := by omega

theorem eastCost (b : Int) (total : 237 ≤ b)
    (q : Int) (arms : q ≥ 376+142+b+47 ∨ q ≥ 925 ∨ q ≥ 990 ∨ q ≥ 1032) :
    802 ≤ q := by omega

theorem westCost (b : Int) (total : 237 ≤ b)
    (q : Int) (arms : q ≥ 458+142+b+47 ∨ q ≥ 1007 ∨ q ≥ 926 ∨ q ≥ 968) :
    884 ≤ q := by omega

theorem totals : min (1531+802) (1531+884) = 2333 ∧ 1531+884 = 2415 ∧
    2415 < 2502 ∧ 2333*17 = 39661 ∧ 2415*17=41055 ∧ 2887-2333=554 := by decide
~~~~~~

<a id="src-duct-py"></a>
## duct.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys
# The archived project shares proof kernels across more than 100 modules.
sys.setrecursionlimit(max(5000,sys.getrecursionlimit()))
D0=Path(__file__).resolve().parent
sys.path.insert(0,str(D0.parent/'delta12'))
from verify_delta import *
import math
from functools import lru_cache
Arc=P/'arc12a'
vers=cert('sluice12')['vertical']['physics']['speed']
cal=[a[:4] for a in cert('lock12')['ceiling']['rows']]
Qhit=3019000
def height(v):  # milli-pixels, generous even on tie to even
    k=v//60
    return min((k+1)*1000,k*1000+((v%60)*2000+59)//60+1)
@lru_cache(None)
def bonus(h,port=0,snap=True):
    if not h:return 0
    n=h
    for s in ((2944,2976,2984,2992)if not port else(2976,2984)):
        f=s*1000
        if h>=f-19000:n=max(n,min(h+1000,f+1000))
        if snap and h>=f-6000:n=max(n,min(h+7000,f+1000))
    if port and h>=2925000:n=max(n,min(h+1000,2931000))
    return n
def move(t,h,d,snap=True):
    return bonus(h,t,snap)+d if h else 0
def low(p,n=55):
    v=min(vers[p],130)
    return [height(max(160,max(185,105+v)-max(0,j-22)*14))for j in range(1,n+1)]
def cost(h,ds,snap=True,pad=4001):
    e=w=h;z=0; ee=ww=zz=0
    for j,d in enumerate(ds):
        if e>=2944000:ee=max(ee,2945000);ww=max(ww,2931000)
        if e>=2976000:zz=max(zz,w,z);ee=max(ee,e)
        e,w,z=move(0,e,d,snap),move(1,w,d,snap),move(1,max(z,2979000 if e>=2992000 else 0),d,snap)
        ep=max(pad,d)
        ee,ww,zz=move(0,ee,ep),move(1,ww,ep),move(1,max(zz,2979000 if ee>=2992000 else 0),ep)
        if max(z,zz,w,ww)>=Qhit:return j+1
    return 999
def waves(p,h,quick=0,snap=True):
    b=low(p)
    for j in range(len(b)):
        ds=b[:j]+[max(d,4001)for d in b[j:j+10]]+b[j+10:]
        if j>quick:ds[j-1]=1
        yield cost(h,ds,snap),j
if __name__=='__main__':
    for opt in [True,False]:
        q=[]
        for p,t,h,u in cal[1:]:
            d,j=min(waves(p,h,0,opt))
            q.append([p,t+d,j])
        print(q)
~~~~~~

<a id="src-gate-top12-py"></a>
## gate_top12.py

[回到本节](README.md)

~~~~~~python
"""Isolate a static top corridor. Origin (3800,-3040).
Do not assume anything about the penultimate entrance until specified."""
from duct import *
from dataclasses import dataclass
def terrain(tag=None):return tile(3800,3040)
hi_slats=[2944,2976,2984,2992]
def upto(n,boost=0,cold=26,limit=3019):
    v=[limit*1000]
    for i in reversed(range(1,n+1)):
        d=height(max(240,160+boost-14*max(i-cold,0)))
        lo=2000000;hi=v[-1]
        while lo<hi:
            mid=(lo+hi)//2
            if plus(mid,hi_slats)+d>=v[-1]:hi=mid
            else:lo=mid+1
        v.append(lo)
    return v[::-1]
def pipe(s,heat=0,rem=10):
    # Upper stationary terrain. No first-car x lift and no new contact.
    # Allow a jump lease from before the static segment through its last possible date.
    COLD=rem
    need(0<=heat<=130,'effective lift')
    # A hot wallbounce changes the physical maximum upward velocity,
    # not the maximum fall rate. Check it also before each phase.
    u0=60*max(240,160+heat)
    s=chan.inject(s,'a.u<=14400&&a.d<=14400&&a.d>=-14400',
                    f'a.u<={u0}&&a.d<=14400&&a.d>=-{u0}&&a.u+a.d>=0')
    s=chan.inject(s,'void after(int x,int y,Sky p,int i,bool fromGrip=false){',f'''constexpr int heat={heat}*YS;
inline int oldLift(){{return day<={COLD}?heat:0;}}
inline int lease(int extra){{return day<={COLD}+extra?heat:0;}}
void after(int x,int y,Sky p,int i,bool fromGrip=false){{''')
    s=s.replace('p.vy(105*YS);','p.vy(105*YS);p.u+=oldLift();').replace('p.vy(160*YS);','p.vy(160*YS);p.u+=oldLift();')
    s=s.replace('p.vy(3150);','p.vy(3150);p.u+=oldLift();')
    s=s.replace('z.vy(105*YS);z.jump=11;', 'z.vy(105*YS);z.u+=oldLift();z.jump=11;')
    s=su.overlay(s,[
      ('Sky c=b;c.u=max(int(b.u),n);', 'Sky c=b;c.u=max(int(b.u),n+lease(n==160*YS?15:12));'),
      ('s.u=45*YS+2;s.d=80*YS+1;','s.u=45*YS+2+oldLift();s.d=80*YS+1;'),
      ('    auto &cell=at(x,y);','''    if(oldLift() && a.d>=0)a.u=max<int>(a.u,oldLift());
    auto &cell=at(x,y);'''),
      ('                inDash(x,py,a,q,grace);','''                inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);''')])
    return s
def air_gate(start=2911,heat=0,rem=10,n=24):
    s=fixed12()
    s=between(s,'inline int boardAt(','inline bool lip(','''inline int boardAt(int x,int y){
    if((x>=117&&x<=139)||(x>=165&&x<=203))return 64;
    if(x>=213&&x<=235)return 56;
    if(x>=277&&x<=315&&y<80)return 48;
    if(x>=277&&x<=323)return 96;
    return 310;
}
''')
    s=between(s,'    if((x>92&&x<116','    for(int b=(y-h0')
    s=between(s,'    if(x>=421){early(x,y,q,a);return;}\n    if(y>240)', '    Meta &m=at(x,y);',f'''    if(y>{3040-start})return;
    req(x>=44&&x<=333&&y>=12,"top");
''')
    s=between(s,'    const int g=2920-y;','    trans[2]++;',f'''    const int g=3040-y;
    constexpr int cost[]={cpp(upto(n,heat,rem+16))};
    if(1000*(g+1)<cost[day])return;
    census(0,x);
    census(1,g-2800);
    if(x<=108)census(2,g-2800);
    if(a.charged)census(3,g-2800);
    if(x>=124&&x<=140)census(4,g-2800);
''')
    s=chan.inject(s,'    if(false){','    if(y<=21){')
    s=pipe(s,heat,rem)
    # The lower third never reaches the axis clipping at x=421.
    return compress_arcs(s)
def begin(start,stop,x0=48,x1=332,vwest=30000,veast=30000,
          heat=0,hold=15,up=0,downward=0):
    # Default panel deliberately keeps even impossible poses.
    return f'''constexpr char entryType='A';
void launch(){{
    blank=false;
    for(int x={x0};x<={x1};x++)for(int y={3040-stop};y<={3040-start};y++){{
        if(rock(x,y))continue;
        Sky a{{}};a.either();a.charged=1;a.freeX();a.freeY();
        if(rock(x,y,1))a.leg=0;
        a.clk=12;a.jump=11;a.high={hold};a.half=11;
        a.r={veast};a.l={vwest};a.u={up or (160+heat)*60};a.d={downward};
        for(int j=0;j<4;j++)a.wr[j]={veast},a.wl[j]={vwest};
        a.attack=a.extra=a.i2=18;a.hop=1;a.refund=12;a.grace=5;
        auto put=[&](int q,Sky b){{src->put(address(x,y,q,b,0),b,0);}};
        for(int c=0;c<=1;c++){{
            a.charged=c; a.mark=0;
            for(int q:{{N,C}}){{
                put(q,a);Sky w=a;w.mark=1;put(q,w);
            }}
            for(int q:{{U,B,L,T}})for(int j=1;j<=10;j++){{
                Sky w=a;w.clk=j;
                if(q==U)w.vy(240*YS);
                if(q==B)w.u=10183,w.d=-10182;
                if(q==L||q==T)w.vy(0);
                put(q,w);
            }}
        }}
    }}
}}
'''
def cone(n,heat=0,rem=10,start=2911,band=5,mode=64,source=None):
    s=air_gate(start,heat,rem,n)
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',
       source or begin(start,start+band-1,heat=heat,up=max(240,heat+160)*60))
    return Scheme('crown',n,mode,s)
def hist(tag,z,tail=0,prev=None,seconds=125,grid=terrain):
    with tempfile.TemporaryDirectory(dir=D0)as folder:
        d=Path(folder);f=d/'map';f.write_bytes(grid().encode())
        a=time.monotonic()
        try:r=wsl(chan.hall.compile(d,z.source),f,str(z.ticks),str(z.mode),str(tail),'-',prev or '-',timeout=seconds)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            bad=D0/f'reject-{time.time_ns()}.log'
            bad.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(bad.name,str(err.stderr)[:450],str(err.stdout)[-250:]);raise
        (D0/(tag+'.out')).write_bytes(r.encode())
        print(tag,round(time.monotonic()-a,1),r.splitlines()[-1][:112],flush=True)
        return r
if __name__=='__main__':
    for k in sys.argv[1:]:hist(k,cone(36,int(k)))
~~~~~~

<a id="src-heater-py"></a>
## heater.py

[回到本节](README.md)

~~~~~~python
from bill_rise import *
def wing(b,n,r,x,west=250,mode=1,y=2915,ww=0,freeze=False):
    z=packet('V',b,n,r,x-3800,west,mode,y)
    s=z.source
    s=chan.inject(s,f'a.r={6*west};a.l={6*west};',f'a.r=HI;a.l={6*west};')
    s=chan.inject(s,f'a.wr[j]={6*west},a.wl[j]={6*west}',f'a.wr[j]=HI,a.wl[j]={6*ww}')
    if freeze:
        s=chan.inject(s,'a.d=0;',f'a.d=-160*YS;')
        s=chan.inject(s,'a.attack=0;a.extra=a.i2=18;a.hop=1;a.refund=12;a.grace=5;',
                      'a.attack=0;a.extra=a.i2=0;a.hop=0;a.refund=0;a.grace=0;')
    return Scheme('grip',n,mode,s)
def trialw(tag):return wing(*map(int,tag.split('_')))
if __name__=='__main__':
    for k in sys.argv[1:]:hist('v'+k,trialw(k))
~~~~~~

<a id="src-incline-py"></a>
## incline.py

[回到本节](README.md)

~~~~~~python
from springline import *
greenhill=D0/'evidence'
def stepspec(z):
    if z[0]=='J':
        east=z.endswith('E')
        v=detail(z[1:].rstrip('E'))
        if east:
            s=chan.inject(v.source,'for(int x=48;x<=332;x++)for(int y=','for(int x=269;x<=332;x++)for(int y=')
            v=Scheme('lastLeapE',v.ticks,v.mode,s)
        return v
    if z[0]=='H':return trialw(z[1:])
    return recipes(z)
def job(z,which='both',san=False):
    sc=stepspec(z)
    need(which!='make' or not (greenhill/(z+'.entry.json')).exists(),'sealed')
    return go(z,sc,terrain,None,greenhill,which,san,timeout=520)
def runs(zs):
    kind='test';san=False
    for k in zs:
        if k in ('test','both','make','check','read'):kind=k;continue
        if k=='san':san=True;continue
        if kind=='test':hist('r'+k,stepspec(k))
        else:job(k,kind,san)
if __name__=='__main__':runs(sys.argv[1:])
~~~~~~

<a id="src-jaws-py"></a>
## jaws.py

[回到本节](README.md)

~~~~~~python
"""High re-entry static caps. Classify actual stocks, never assume reaching
the maximum of one variable permits another less generous bound."""
from gate_top12 import *
def launch(Family,boost=0,start=2911,j=5,xx=(48,332),caps=(30000,30000),
           upper=0,high=14,jump=11,q0=1,attack=18,ws=30000):
    # A: universal, K: ordinary free, E: paid any, J: no hot jump, L: jump used.
    # H: after strong wallbounce, not yet at high resources
    need(Family in 'AKEJLH','sources')
    paid=Family in 'EJLH'
    unspent=Family=='K'
    no_advanced=Family in 'KJ'
    wb=Family in 'LH'
    h=high if not no_advanced else 0
    s=begin(start,start+j-1,x0=xx[0],x1=xx[1],vwest=caps[0],veast=caps[1],heat=boost,hold=h,
            up=upper or 60*max(120,(105 if no_advanced else 160)+boost))
    s=chan.inject(s,'a.jump=11;',f'a.jump={jump};')
    if ws<30000:s=chan.inject(s,f'a.wr[j]={caps[1]},a.wl[j]={caps[0]};',
                               f'a.wr[j]={ws},a.wl[j]={ws};')
    if paid:s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=0;c<=0;c++)')
    if unspent:s=chan.inject(s,'for(int c=0;c<=1;c++)','for(int c=1;c<=1;c++)')
    s=chan.inject(s,'a.attack=a.extra=a.i2=18;',f'a.attack={0 if wb or unspent else attack};a.extra=a.i2=18;')
    # The last rise does not start from a low support within five steps.
    if Family!='A':s=chan.inject(s,'a.grace=5;','a.grace=0;')
    if wb or unspent:
        s=between(s,'            for(int q:{U,B,L,T}', '        }\n    }\n}\n')
    else:s=chan.inject(s,'for(int j=1;j<=10;j++)',f'for(int j={q0};j<=10;j++)')
    if wb or unspent:s=chan.inject(s,'put(q,a);Sky w=a;w.mark=1;put(q,w);','put(q,a);' if wb else 'put(q,a);Sky w=a;w.mark=1;put(q,w);')
    return s
def unit(fam,boost=130,n=27,rem=10,mode=0,start=2911,width=5,**kwargs):
    a=launch(fam,boost,start,width,**kwargs)
    return cone(n,boost,rem,start,width,mode,a)
def menu(cmd):
    f,b,n,r,*q=cmd.split('_')
    a=q or ['0']
    heat=int(b)
    cap=30000 if len(q)<2 else int(q[1])*6
    west=48 if len(q)<3 else int(q[2])
    reserve=30000 if len(q)<4 else int(q[3])*6
    z=unit(f,heat,int(n),int(r),int(a[0]),caps=(cap,cap),xx=(west,332),
          upper=60*max(240 if f not in ('K','L','H')else 0, (105 if f in ('K','J')else 160)+heat),ws=reserve)
    return z
if __name__=='__main__':
    for k in sys.argv[1:]:hist('m'+k,menu(k))
~~~~~~

<a id="src-last-heat-py"></a>
## last_heat.py

[回到本节](README.md)

~~~~~~python
"""Account for a final hot WB at/after y>=2911 and late-stock alternatives."""
from upstairs import *
from fractions import Fraction
def phases():
    routes=[]
    for t in range(9,40):
        p,h,v=ramp(t)
        w=h
        for j in range(1,9):
            w=bonus(w)+5000
            if w>=2944000:routes.append([t,p,j,t+j])
    need(routes and min(q[2]for q in routes)==7 and min(q[-1]for q in routes)==43,'renewal threshold')
    w=2906000
    for _ in range(10):w=bonus(w,1)+4001
    any_side=2906000
    for _ in range(10):any_side=bonus(any_side)+5000
    need(w==2947010 and 2944-8>2930 and any_side==2966000 and any_side<2992000,'east')
    # All heights in a ten-read prime window also follow from the unrestricted iteration.
    allowed=[];candidates=[]
    panels=[(26,2924,False),(22,2938,False),(18,2949,False),(16,2966,True)]
    path=[]
    for b in range(10,51):
        for t in range(max(9,b-11),min(b-1,39)+1):
            p,h,v=ramp(t)
            t0=h
            for _ in range(b-t-1):h=bonus(h)+4001
            if b>=46:
                # A newly activated second WB requires a prior high
                # recharge on the east side. The request and U remove
                # two of at most three intervening principal drops.
                y=t0
                for _ in range(b-t-1):y=bonus(y)+5000
                need(y<2992000,'still in the eastern wing')
                path.append([b,t,h,y])
                parts=[(False,min(w,h)),(True,max(h,y))]
            else:parts=[(False,h)]
            for east,H in parts:
                if H<2911000:continue
                tags=[i for i,(tall,lim,loc)in enumerate(panels)
                    if (east or not loc)and tall>=62-b and lim>=H//1000]
                need(tags,(b,t,H,east))
                k=tags[0]
                allowed.append([b,t,p,62-b,H,int(east),overhead[k]])
    use=Counter(q[-1]for q in allowed)
    need(set(use)==set(overhead)and min(z[0]for z in allowed)==36,'post clocks')
    return dict(renew=routes,west=w,post=path,cover=allowed,use=dict(use))

def distances():
    dt=F(4473933,2**28)
    # After a western collision, either still against the western
    # obstacle or subject to the velocity/adjacency test on that read.
    need(3916+16+7+2*8<3960 and (260+250)*F(5,4)*F(1201,1000)*dt<13,'west stored')
    # Trace a speed of 750 back over the last six readings (no new dash
    # direction other than pure up where control is possible).
    prev=F(750000,1201)-41*6
    need(prev>325 and prev*dt>6 and 6*6>4132-4098,'west paid')
    step=[F(1201,1000)*(750+41*i)*dt for i in range(1,9)]
    need(sum(step)+1<4095-3924 and 9*171*dt+1<4095-3924,'remote wall')
    # To stack a third west-adding jump, the coyote timer of the first
    # and second must each have been repurchased on the car.
    need(105>6*F(15001,1000) and F(15001,1000)*21*dt+1<2917-2904,'support gaps')
    need(2*7*170*dt-1>4132-4101,'support width')
    need(2*40+170==250 and min(map(west,range(1,32)))>=3960,'budget')
    return dict(old=str(prev),before=[str(s)for s in step],back=[west(j)for j in range(32)])
def source_check():
    return [
      checklines('Actor','public override void Update()','base.Update();','LiftSpeed = Vector2.Zero;',
                   'liftSpeedTimer -= Engine.DeltaTime;','lastLiftSpeed = Vector2.Zero;'),
      checklines('Player','private Vector2 LiftBoost','liftSpeed.X = 250f','liftSpeed.Y = -130f;',
             'wallSpeedRetentionTimer > 0f','Speed.X = wallSpeedRetained;','base.Update();',
             'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime',
             'private bool WallJumpCheck','int num = 3;', 'private void WallJump(',
             'if (LiftSpeed == Vector2.Zero)','Vector2.UnitX * 3f * -dir','LiftSpeed = solid.LiftSpeed;',
             'private void SuperWallJump(','varJumpTimer = 0.25f;', 'dashAttackTimer = 0f;',
             'Speed.X = 170f','Speed.Y = -160f;', 'Speed += LiftBoost;','varJumpSpeed = Speed.Y;',
             'private void NormalEnd()','wallSpeedRetentionTimer = 0f;', 'hopWaitX = 0;', 'private int NormalUpdate()',
             'return StartDash();','900f * num7', 'private void ClimbBegin()', 'Speed.Y *= 0.2f;','private void ClimbEnd()',
             'wallSpeedRetentionTimer = 0f;', 'private int ClimbUpdate()', 'num = 80f;','900f * Engine.DeltaTime);'),
      checklines('Player','public override bool IsRiding(Solid', 'climbTriggerDir != 0', 'private void OnCollideH(',
         'if (wallSpeedRetentionTimer <= 0f)', 'wallSpeedRetained = Speed.X;', 'Speed.X = 0f;',
         'private void OnCollideV(', 'if (Speed.X >= -0.01f)','if (Speed.X >= -0.01f)'),
      checklines('ZipMover','private IEnumerator Sequence()', 'if (!HasPlayerRider())','yield return 0.1f;',
         'yield return null;', 'Ease.SineIn(at)', 'MoveTo(vector);','yield return 0.5f;'),
      checklines('Spikes','new Hitbox(size, 3f','private void OnCollide(Player player)','player.Speed.Y >= 0f'),
      checklines('Solid','public override void MoveHExact(', 'player.MoveV(1f);','entity.MoveHExact(moveH,',
         'public override void MoveVExact(', 'entity.MoveVExact(moveV,','entity.LiftSpeed = LiftSpeed;')]
if __name__=='__main__':
    print(phases()['use']);print(distances()['back'][-1])
    print([x[-1]for x in source_check()])
~~~~~~

<a id="src-lift-panel12-py"></a>
## lift_panel12.py

[回到本节](README.md)

~~~~~~python
from heater import *
def postpanel(n,gmax=2966,xc=0,free=True,mark=1,mode=1):
    # Pre-jump in 2911..gmax, true +170 w.r.t. wall with a <=130 vertical boost.
    # Start just after that jump and accept *more* than a physically possible panel.
    extra=10
    src=f'''constexpr char entryType='B';
void launch(){{
    blank=false;
    for(int x=48;x<=332;x++)for(int y={3040-gmax-5};y<=129;y++){{
        if(rock(x,y))continue;
        for(int dir:{{-1,1}}){{
            if(dir>0? x>90&&x<192 : x<192)continue;
            if(x<{xc})continue;
            Sky a{{}};a.either();a.clk=12;a.freeX();a.freeY();
            if(rock(x,y,1))a.leg=0;
            a.high=14;a.r=dir>0?1020:0;a.l=dir<0?1020:0;
            if(dir>0)a.wr[0]=1020;else a.wl[0]=1020;
            a.u=290*60;a.d=0;
            a.refund=12;a.hop=1;
            for(int j=0;j<={int(free)};j++){{
                a.charged=j;
                src->put(address(x,y,N,a,0),a,0);
            }}
        }}
    }}
}}
'''
    z=cone(n,130,extra,2911,5,mode,src)
    return Scheme('last',n,mode,battery(z.source))
def solve(z):
    n,b,x,c=map(int,z.split('_'))
    return postpanel(n,b,x,bool(c))
if __name__=='__main__':
    for z in sys.argv[1:]:hist('post'+z,solve(z))
~~~~~~

<a id="src-sail-align-py"></a>
## sail_align.py

[回到本节](README.md)

~~~~~~python
"""Restore a missing negative control from actual R demos entering the next board."""
from sail_test import *
def clips0():
    w=g.sim.expand(g.ROW[18])[:121]
    paths=[g.sim.compress(w)+[str(k)+',R','13,R,Z']for k in range(16,28)]
    labels=[];jobs=[]
    for i,case in enumerate(paths):
        a=g.sim.expand(case)
        for n in range(135,len(a)+1):
            labels.append((i,n))
            jobs.append(dict(inputs=g.sim.compress(a[:n]),player=True,time=True,rows='last'))
    obs={};rows={};fast=[];seen={}
    for (i,n),v in zip(labels,m.bat('12a',jobs),strict=True):
        need(v['stop']=='done'and v['time']%170000==0,'board test')
        d=v['time']//170000
        b=m.S.real(v['player']);b[0]-=3800;b[1]+=3040
        need(21<b[1]<=129 and v['player']['liftSpeedTimer']<=0,'test scope')
        if seen.get(i)==d:continue
        if i in obs:
            need(seen[i]==d-1,'adjacent')
            a=obs[i]
            rows.setdefault(tuple([d,0,*a,*b]),[i,n])
            if a[2]==b[2]==5 and a[1]>b[1] and b[1]==64:
                fast.append([i+16,n,*a[:2],*b[:2]])
        seen[i]=d;obs[i]=b
    need(len(fast)>=4 and any(p[3]==70 for p in fast),'real snap')
    return dict(snap=fast,inputs=paths,frames=list(rows.values()),samples=list(map(list,rows)))
def twice(reset=False,films=False):
    f=D0/'arches.json';f1=D0/'slats.json'
    if films:keep(f,hot_samples())
    if films or reset:keep(f1,clips0(),reset and not f1.exists())
    fst=read(f);extra=read(f1)
    rows=fst['samples']+extra['samples']
    out={}
    hitcount(['base','drift','restore','hold','align'],rows,out)
    need(min(out['align']['miss'])>=len(fst['samples']),'old test was blind')
    return dict(rolls=out,shape=[len(z['samples'])for z in [fst,extra]],clips=extra['snap'],old=sh(f),new=sh(f1))
if __name__=='__main__':
    q=twice('--write'in sys.argv,'--films'in sys.argv)
    print(q['shape'],[a['roll']for a in q['rolls'].values()],q['clips'])
~~~~~~

<a id="src-sail-test-py"></a>
## sail_test.py

[回到本节](README.md)

~~~~~~python
"""Actual and edited last moves of a genuine whole-room input.
No constructed player or entity states sent to either game simulator."""
from wheels import *
def hot_samples():
    actor='12a'
    word=g.sim.expand(g.ROW[18])
    all_=g.sim.expand(g.join(g.ROW));k=read(m.game(actor))['frame']-read(g.START)['frame']
    need(all_[k:k+len(word)]==word,'handoff')
    w=g.runs([dict(inputs=g.sim.compress(all_),time=True,stop_on_room=False)])[0]
    z=next(m.bat(actor,[dict(inputs=g.ROW[18],time=True)]))
    need(z['frames']==w['frames'][k:k+len(word)]and z['time']==135*170000
        and z['stop']=='room'and z['detail']=='end'and w['time']==2887*170000
        and w['events'][-1][1:]==['cutscene','end_city'],'room handoff')
    raw=['','L','R','U','L,D','R,D','D','R,J','G','L,K','U,G','L,G','R,G','G,K','R,J,G',
         'L,J,G','U,J,G','R,G,K','G,L,K','G,U,K','L,Z','R,Z','L,X','R,X','U,X','U,Z',
         'L,U,Z','L,U,X','R,U,X','R,D,X','U,X,K','K','J','G,U','D,J','R,U,G','L,U,G']
    data=[];cmd=[]
    dates=[a//170000 for a in z['times']]
    j0=next(j for j,t in enumerate(z['frames'])if t[2]<=-2910.51)
    for j in range(j0,len(word)):
        if dates[j-1]==dates[j]:continue
        for i,key in enumerate(dict.fromkeys([word[j],*raw])):
            cmd.append(dict(inputs=g.sim.compress(word[:j]+[key]),time=True,player=True,rows='last'))
            data.append((j,i,key))
    samples={};stats=Counter();base={};route=[]
    for obj,(j,i,key)in zip(m.bat(actor,cmd),data,strict=True):
        need(obj['time']==dates[j]*170000,'price')
        if obj['stop']=='room':
            need(obj['detail']=='end','only summit')
            stats['summit']+=1
            if not i:continue
            b=[96,21,0]+[0]*32
        else:
            need(obj['stop']=='done','actor')
            t=obj['player'];b=m.S.real(t);b[0]-=3800;b[1]+=3040
            if b[1]>129:
                need(i,'last entry');stats['below']+=1;continue
            need(b[1]>=22 and t['liftSpeedTimer']<=0,'stationary')
        d=dates[j]
        if not i:base[d]=b;route.append([d,*b[:3]])
        a=base.get(d-1)
        if a is None:continue
        row=[d,0,*a,*b];need(len(row)==72,'width')
        if a[2]==2:stats['direction']+=1
        if b[29]and not a[29]:stats['recharge']+=1
        if any(a[11:19]):stats['wall']+=1
        samples.setdefault(tuple(row),[j,key])
    need(len(route)==135-dates[j0],'complete')
    return dict(samples=list(map(list,samples)),edits=list(samples.values()),first=dates[j0],
            cases=len(cmd),stats=dict(stats),clip=route,source=[sh(x)for x in (g.START,g.MOVIE,g.EXE,m.game(actor))])
def hitcount(names,rows,mark=None):
    for tag in names:
        z=stepspec('A130_20_10')
        s=chan.inject(z.source,'if(1000*(g+1)<cost[day])return;','(void)cost;')
        if tag=='drift':s=chan.inject(s,'if(a.ground||a.u<0||!overlay(x,f,1))','if(true)')
        elif tag=='restore':s=chan.inject(s,'if(!t.poison&&b.clk>=6)a.charged=1;', 'if(false)a.charged=1;')
        elif tag=='hold':s=chan.inject(s,'if(p.jump||p.high||p.half||(p.kick&127))','if(false)')
        elif tag=='align':s=chan.inject(s,'if((q==F||q==R)&&y>py&&y<=py+6)','if(false&&y==py)')
        else:need(tag=='base','option')
        s=chan.inject(m.probe_code(s),'if(w.y<=EV){','if(w.y<=21){')
        with tempfile.TemporaryDirectory(dir=D0)as t:
            f=Path(t);dst=f/'terrain';dst.write_bytes(terrain().encode())
            p=f/'tests';p.write_bytes(''.join(' '.join(map(str,[i,*a]))+'\n'for i,a in enumerate(rows)).encode())
            try:y=wsl(chan.hall.compile(f,s),dst,p,str(z.mode),'full')
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
                log=D0/f'probe-{time.time_ns()}.log'
                log.write_text(str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
                print(log.name,str(err.stderr)[:400]);raise
        last=y.strip().splitlines()[-1].split()
        if last[:2]!=['tested',str(len(rows))]or (int(last[3])==0)!=(tag=='base'):
            file=D0/f'{tag}-{time.time_ns()}.log';file.write_text(y,encoding='utf8')
            print(file.name,y[:479]);raise ValueError(last)
        dct=dict(roll=list(map(int,last[1::2])),miss=[int(u.split()[1])for u in y.splitlines()if u.startswith('miss ')])
        if mark is not None:mark[tag]=dct
        else:print(tag,dct['roll'],flush=True)
if __name__=='__main__':
    tape=D0/'arches.json'
    if not tape.exists()or '--films'in sys.argv:
        keep(tape,hot_samples(),not tape.exists())
    h=read(tape)
    print(h['stats'],h['first'],len(h['samples']),flush=True)
    hitcount([k for k in sys.argv[1:] if k!='--films'],h['samples'])
~~~~~~

<a id="src-springline-py"></a>
## springline.py

[回到本节](README.md)

~~~~~~python
"""A last hot WB above the cut; start at that check, not a fictional floor."""
from lift_panel12 import *
def salute(n,gmax=2966,mode=1,free=1,heats=10):
    src=f'''constexpr char entryType='B';
void launch(){{
    blank=false;
    for(int x=48;x<=332;x++)for(int y={3040-gmax};y<=129;y++){{
        if(rock(x,y,1))continue;
        if(!at(x,y).can5[0]&&!at(x,y).can5[1])continue;
        Sky a{{}};a.tall();a.freeX();a.freeY();
        a.clk=12;
        for(int j=0;j<={free};j++){{
            a.charged=j;
            src->put(address(x,y,N,a,0),a,0);
        }}
    }}
}}
'''
    z=cone(n,130,heats,2911,5,mode,src)
    s=chan.inject(battery(z.source),'void bank(int x,int y,int q,Sky b){','''void bank(int x,int y,int q,Sky b){
    if(day==1){
        for(int i:{0,1})if(at(x,y).can5[i]){
            Sky a=b;a.vx(i?-1020:1020);a.u=290*60;a.d=-160*60;a.high=14;
            a.hop=1;
            prepare(x,y,N,a);
        }
        return;
    }''')
    return Scheme('lastLeap',n,mode,s)
def detail(tag):return salute(*map(int,tag.split('_')))
if __name__=='__main__':
    for z in sys.argv[1:]:hist('j'+z,detail(z))
~~~~~~

<a id="src-upstairs-py"></a>
## upstairs.py

[回到本节](README.md)

~~~~~~python
"""Pure map and budget checks. No step traces are trusted as motion bounds."""
from wheels import *
def geo_apex():
    _,r,a,V=atlas()
    room=r['12a']
    need([room[k] for k in ('x','y','width','height')]==[3824,-3024,320,344],'bounds')
    need(a['12a']['windPattern']=='None' and not a['12a'].get('space',False),'rate')
    obj=room['entities']
    need(set(e['type']for e in obj)=={'zipMover','wire','spikesUp','jumpThru','spring'},'entities')
    boards=sorted([[t['x'],t['x']+t['width'],-t['y']]for t in obj if t['type']=='jumpThru'])
    need(boards==[[3872,3880,2736],[3920,3936,2976],[3968,4000,2976],[4016,4032,2984],
        [4080,4112,2992],[4080,4120,2944]],'boards')
    moving=sorted([[t['x'],t['width'],t['height'],-t['y'],t['nodes']]for t in obj if t['type']=='zipMover'])
    need(moving==[[3840,16,24,2816,[[3896,-2816]]],[4104,24,32,2840,[[4104,-2904]]]],'cars')
    @lru_cache(None)
    def ok(x,y,h=6):
        return all((i,j)not in V for i in range((x-4)//8,(x+3)//8+1)
                   for j in range((-y-h)//8,(-y-1)//8+1))
    def price(x,y):
        if 3917<=x<=3939 or 3965<=x<=4003:return 2976
        if 4013<=x<=4035:return 2984
        if 4077<=x<=4115 and y>2960:return 2992
        return 2944 if 4077<=x<=4123 else -1
    samples=[];record=Counter()
    initial=top=0;remote=[]
    for y in range(2911,3019):
        for x in range(3824,4144):
            if not ok(x,y):continue
            top+=1
            if y<=2915:initial+=1
            need(3848<=x<=4124,'fixed high boundaries')
            q=[w for l,r,w in boards if x+4>l and x-4<r and abs(w-y)<=17]
            need(len(q)<=1,'separation')
            if q and price(x,y)!=q[0]:
                # Track ALL changes in this symmetric audit. The lookup when
                # over a board is only for stand / within 3 below / floor.
                remote.append((x,y,q[0],price(x,y)))
                need(y-q[0]>6 and price(x,y)-y>16,'outside all probe ranges')
            if not ok(x,y-1):need(y in (2984,2992),'floor')
            if y<=2943:need(ok(x,y-1),'static drop')
            if q:
                record[q[0]]+=1
                # If a dash aligns to a board, immovable solids cannot truncate
                # the partial ascent. Count blocker alternatives independently.
                if 1<=q[0]-y<=6:
                    for h in (6,11):
                        if ok(x,y,h):
                            p=next((i for i in range(y+1,q[0]+1) if not ok(x,i,h)),None)
                            if p:samples.append([x,y,h,q[0],p])
    need(top>0 and initial==1325,'upper row count')
    need(remote==[(x,2961,2944,2992)for x in range(4084,4109)],'extraneous upper strips')
    # A genuine truncated alignment may have a third target, not just
    # start / end.  Check it explicitly rather than quietly discarding it.
    need(not any(f+1<p for x,f,h,k,p in samples),('partial',samples[:5]))
    need(all((not ok(x,y)) or 3892<=x<=3908 for y in range(3019,3026) for x in range(3824,4144)),'only top')
    # Enclose gate arrivals: neither a new climb probe nor a landing
    # horizontal corner can walk around this line.
    for x in range(3824,4144):
        for y in range(2908,2911):
            if not ok(x,y):continue
            for d in [-2,2]:
                need(ok(x+d,y,11)==ok(x+d,y+2,11),'lip nudge')
        for y in range(2907,2911):
            for h in [6,11]:
                if not ok(x,y,h):continue
                for d in [-1,1]:
                    need(ok(x+d,y,h) or all(not ok(x+d,z,h) for z in range(2911,y+5)),'rise by side')
    # Left impacts cannot renew a west loan on this band; the rear
    # side of the hot car coincides with the right rock above g=2808.
    zone=0;rim=0
    for y in range(2744,2926):
        for x in range(3924,4144):
            for h in (6,11):
                if not ok(x,y,h):continue
                need(ok(x-1,y,h) and ok(x-3,y,h),'west support')
                need(x<=4132 and (y+h<=2808 or x<=4124),'east stop')
                if x<=4094:need(ok(x+5,y,h),'open hall')
                if x<=4094 and x>=3924 and y>=2798:
                    # This is a query on static terrain; the east motor
                    # is farther than a wallbounce probe.
                    need(x+5+4<=4104 and x-5-4>=3912 and ok(x-5,y,h),'hot site')
                    rim+=1
                zone+=1
    # A WB may take place even if temporarily lower than 2798.
    need(all(ok(x,y,h)for x in range(3917,4100) for y in range(2744,2926) for h in (6,11)),'spill')
    for x in range(4069,4084):
        for y in range(2931,2992):need(not ok(x,y),'ceiling belt')
    return dict(moving=moving,boards=boards,entries=initial,high=top,touches=dict(record),
          partial=samples,remote=remote,band=zone,near=rim,solid=hashlib.sha256(terrain().encode()).hexdigest())

def cuts():
    f=cert('spout')['motors']['64']
    need(f['low']==f['high'] and f['speed']==vers,'motor')
    need(cal==[[0,0,2801001,4001]]+[[p,p+6,1000*(2842+f['high'][p]),int(c[3])]
        for p,c in zip(range(3,31),cal[1:],strict=True)],'base')
    # A low epoch following a hot contact. Allow the earliest possible
    # renewed contact to take all remaining motor displacement, plus a
    # further phase on either side of the interval.
    def D(j):return f['high'][min(30,max(0,j))]
    lows=[]
    for radius in range(26):
        cap=2744+5*radius
        for i in range(1,radius+1):
            for p in range(1,31):
                if 2744+5*i>=2798+D(p-1):
                    cap=max(cap,2744+5*radius+D(p+radius-i+1)-D(p-1))
        lows.append(cap)
    need(max(lows)<2911 and 2798-7*5-8*2>2744 and 2816-7*8-7*2>2744 and 2744+8+2+11<2792,'low')
    # Warm band arrivals before the selected static cut.
    left=[];middle=[];sluice=[]
    for p,t,h,u in cal:
        v=min(vers[p],130)
        if t<31:left.append([p,h+meter('H',v,31-t)])
        if t<33:
            w=h
            for _ in range(33-t):w=bonus(w)+u
            middle.append([p,w])
        need(u>=height(max(240,160+v)),'old primary')
    need(max(v[1]for v in left)<2926000 and max(v[1]for v in middle)<2944000,'high road')
    # The right slat starts at 2944. Up to seven reads from the lower
    # side cannot support y>=2944 and come back to <=2910 in six.
    need(2944-8-5*5>2910,'return after high')
    dt=F(4473933,2**28)
    need((7*49+16*28)*dt+1<16 and 32+8==40,'drop from grip')
    return dict(low=lows,limit31=left,limit33=middle)
if __name__=='__main__':
    print(cuts()['low'])
    print(geo_apex())
~~~~~~

<a id="src-verify-gantry-upper-py"></a>
## verify_gantry_upper.py

[回到本节](README.md)

~~~~~~python
"""Replay all scalar layers, recheck ascending cuts and add prices on actual graph arms."""
from last_heat import *
import sail_align as films12a
import argparse
tied_delta='148cc2087f2f493dc98179d1a875ceb4a21714a8f6d2d6722114ca40de6d7278'
def accounts_12a(fee=62):
    c=cert('delta12')
    need(sh(DE/'certificate.json')==tied_delta,'Delta')
    for k,s in c['files'].items():need(sh(DE/k)==s,'Delta source '+k)
    need(parents12()==c['parents']and c['bill']==accounting()['bill'],'entry')
    need(c['upper']==upper12()and c['payout']==stathash12(),'coupled handoff')
    need(c['payout']['witness']['stats'][0]==[666,2792008,2796009],'powered boundary')
    # No-fly, ordinary passage only. Last fourteen calls from the low
    # restart and earlier cut, and the non-teleportation already in Delta.
    need(2796009<2797000 and c['payments']['plus51']==[95,95],'joint')
    need(cert('arc12a')['cold']['minimum']==62 and cert('sluice12')['vertical']['price']==51,'prelude')
    # l or l + 26 tax. A restart in 12a pays 26 in addition.
    terrain,counts=continuations()
    need(terrain==c['payments']['lines'],'words')
    short_rooms=sorted({v for k,paths in terrain.items()for history in paths for v in history})
    need(set(short_rooms)=={'12','12a','12z','11:E','10a','9b','end'},'normal cameras')
    passes=[[95,fee],[80+15,fee],[26+67+2,fee],[26+54+15,fee],[80+26+15,fee]]
    amount=min(sum(row)for row in passes)
    need(amount==157 and amount-1-80==76,'width')
    detours=[160+3+11+2+fee,160+80,160+26+53,5*40+11+37,6*40,7*37]
    need(detours==[238,240,239,248,240,259]and 237-1-160-3-11<=76,'side')
    local=min(80+amount,min(detours))
    z=whole12(local)
    need(z['raw']==[2333,2415]and z['upper_guard']==2502 and z['bill']['gap']==554,'branch sum')
    return dict(passes=passes,short=short_rooms,doors=detours,common=local,**z)
def family():
    keys=tops+wings+overhead
    out=[];bulk={};data={};sums=[0,0,0]
    for k in keys:
        sc=stepspec(k)
        a=chan.row(greenhill,k,sc)
        stats=a['entry']['data']
        need(stats['first']==stats['slots']==0 and stats['roots'][0]==stats['roots'][2]==0,'accepted '+k)
        need(a['checked']['checks'][2]==0,'terminal')
        need(stats['roots'][1]>0,'empty root')
        out.append([k,sc.ticks,stats['roots'][1],stats['peak'],a['checked']['checks'][0]])
        sums=[l+m for l,m in zip(sums,a['checked']['checks'],strict=True)]
        bulk[k]=a
        for p in ['entry.json','checked.json','out','bin','gz']:
            rel=k+'.'+p
            data[rel]=sh(greenhill/rel)
    need(sums==[4970595819,4970595819,0],'checks')
    return dict(keys=out,stats=bulk,total=sums,files=data)
def chart():
    a=find();v=phases();ng=sums=0
    need(set(a['use'])==set(tops[1:]+wings),'sources')
    need(set(v['use'])==set(overhead),'activated leaps')
    need(len(a['suppliers'])==624 and len(v['cover'])==101,'credits')
    # Check necessity without first scheduling a covering panel.
    for t in range(9,40):
        _,h,r=ramp(t)
        for f in 'GNH':
            primary=height(max(185,(160 if f=='H'else 105)+r))
            u=h
            for j in range(1,41-t):
                u+=max(4001,primary)if f!='G'and j<=10 else primary
                if u<2911000:continue
                labels=[item for item in a['suppliers'] if item[0]==f and item[1]==t and item[3]==j]
                need(len(labels)==1,'sufficient owners')
                _,_,p,_,b,v0,n,rem,x,k=labels[0]
                top,price,last,*limit=map(int,k[1:].split('_'))
                need(k[0]==f and b==h and v0==r<=top and p==min(30,t-6)
                     and t+j+price>=61 and 11-j<=last,'actual')
                if f=='H':need((4095-limit[0])*2**28>=j*250*4473933+2**18,'scope')
                ng+=1
    for beta,t,p,n,h,e,k in v['cover']:
        action,upper=map(int,k[1:].rstrip('E').split('_'))
        need(n==62-beta and n<=action and h//1000<=upper and (not k.endswith('E')or e),'post')
        sums+=1
    need((ng,sums)==(624,101),'two clocks')
    return dict(left=a,right=v)
def validate(films=False,write=False):
    receipt=D0/'certificate.json';need(not write or not receipt.exists(),'sealed')
    b=accounts_12a()
    d=cuts();g=geo_apex();s=source_check();z=distances()
    price=chart()
    rows=family()
    ln=chan.panes.proofs(write,D0,'Chronicle.lean','GantryUpper')
    tests=films12a.twice(False,films)
    scores=[v['roll']for v in tests['rolls'].values()]
    need(scores==[[320,i,1]for i in (0,39,16,27,5)],'bench')
    parents={**cert('delta12')['parents'],'delta12':tied_delta,'spout':sh(P/'spout/certificate.json')}
    for k,v in parents.items():need(sh(P/k/'certificate.json')==v,'parent')
    names=[p.name for p in D0.glob('*.py')]+['GantryUpper.lean','Chronicle.lean']
    files={n:sh(D0/n)for n in sorted(names)}
    result=dict(parents=parents,files=files,source=s,geometry=g,warm=d,turn=z,calendar=price,
               layers=rows,controls=tests,logic=ln,original=upper12(),**b,gameAdvanced=False)
    keep(receipt,result,write)
    print('GantryUpper',b['raw'],b['bill']['gap'],len(ln),rows['total'],sh(receipt))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for k in ('films','write','sanitize'):a.add_argument('--'+k,action='store_true')
    a.add_argument('--arcs',choices=tops+wings+overhead)
    t=a.parse_args()
    if t.arcs:
        need(not(t.write or t.films),'independent check')
        job(t.arcs,'read',t.sanitize)
    else:validate(t.films,t.write)
~~~~~~

<a id="src-wheels-py"></a>
## wheels.py

[回到本节](README.md)

~~~~~~python
from incline import *
from collections import Counter
# Each number is a price to EXCLUDE. Faster local histories are included.
tops=['A130_20_10','G70_30_-6','G110_29_-4','G130_28_0','G130_26_10',
      'N50_33_-6','N90_30_-4','N125_29_-3','N130_27_0','N130_26_10']
overhead=['J26_2924','J22_2938','J18_2949','J16_2966E']
wings=['H80_33_-3_3986','H130_31_5_3998','H130_26_10_3960']
def ramp(t):
    # number t of updates after k already consumed
    p=min(t-6,30)
    row=cal[p-2]
    need(3<=p<=30 and p==row[0] and row[1]==min(t,36),'phase')
    v=min(vers[p],130)
    return p,row[2],v
def meter(cls,v,j):
    main=height(max(185,v+(160 if cls=='H' else 105)))
    return j*main+(0 if cls=='G'else min(10,j)*max(0,4001-main))
def west(j):return 4095- (j*250*4473933+2**18+2**28-1)//2**28
def fits(w,cls,v,n,r,x):
    if cls!=w[0]:return False
    b,h,rem,*left=map(int,w[1:].split('_'))
    if b<v or h<n or rem<r:return False
    return not left or left[0]<=x
def find(vectors=None,target=62,miss=False):
    totals=Counter();pairs={};duty=[]
    if vectors is None:vectors=tops+wings
    for cls in 'GNH':
        for t in range(9,40):
            p,base,temp=ramp(t)
            for j in range(1,41-t):
                if base+meter(cls,temp,j)<2911000:continue
                y=t+j;left=target-1-y;r=11-j
                # A velocity-only breakpoint at X=4095, not a demand
                # that the protagonist stood on top of the moving car.
                x=west(j)if cls=='H'else 0
                tags=[w for w in vectors if fits(w,cls,temp,left,r,x)]
                if not tags:
                    if not miss:raise ValueError([cls,p,t,j,y,temp,left,r,x])
                    pairs.setdefault((cls,temp,left),[]).append((r,x,t,j))
                    continue
                u=tags[0]
                totals[u]+=1;duty.append([cls,t,p,j,base,temp,left,r,x,u])
    if miss:
        for k,a in list(pairs.items())[:32]:print(k,a[0],a[-1])
        print('totals',totals,'left',len(pairs),sum(map(len,pairs.values())))
    return dict(suppliers=duty,use=dict(totals))
if __name__=='__main__':find(miss=True)
~~~~~~
