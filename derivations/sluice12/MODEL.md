# sluice12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Sluice.lean](Sluice.lean)

- [arc12.py](#src-arc12-py)
- [base12.py](#src-base12-py)
- [bill12.py](#src-bill12-py)
- [field.inc](#src-field-inc)
- [Head.lean](#src-head-lean)
- [proof12.py](#src-proof12-py)
- [spot12.py](#src-spot12-py)
- [still.cpp](#src-still-cpp)
- [verify_sluice.py](#src-verify-sluice-py)
- [wake.cpp](#src-wake-cpp)
- [wake.py](#src-wake-py)
- [west.cpp](#src-west-cpp)

<a id="src-arc12-py"></a>
## arc12.py

[回到本节](README.md)

~~~~~~python
"""Vertical last-carrier and last high-wing certificates; no x-speed assumption."""
from base12 import *
from pass11 import clock11
import cliff
from fractions import Fraction as Fr
import struct
F32=lambda u:struct.unpack('f',struct.pack('f',float(u)))[0]
dt=Fr(cert('switchback')['physics']['dt'])
def span(v):
    q=F32(v);n=0
    while q>0 and n<100:
        q=F32(q-float(dt));n+=1
    return n
def portals(F,pieces):
    # Keep the distinction between the east fork (low <=2930 or high >=2992)
    # and the solid bridge which is obligatory after visiting the high fork.
    low=lambda x,g:not box(x-4,-g-6,8,6)&F
    pairs=[[4069,4083,2931,2991],[4037,4051,2979,3034]]
    for a,b,h,y in pairs:
        need(not any(low(x,g)for x in range(a,b+1)for g in range(h,y+1)),'beam')
    need([q for q in pieces if len(q)==4 and q[2] and -q[1]>2800]==
        [[3920,-2976,16,0],[3968,-2976,32,0],[4016,-2984,16,0],[4080,-2992,32,0],[4080,-2944,40,0]],'higher slats')
    need(4080-3>4069+6 and 4069-4051>12 and 4104-10>4083 and 3908<4037,'fork separation')
    return pairs
def physics():
    timers=[span(k)for k in (0.16,0.20,0.25)]
    need(timers[0]<=10 and timers[1]<=13 and timers[2]<=16,'timers')
    need(dt==Fr(4473933,268435456) and F32(900*dt)>14 and
        290-(20-16)*14<=240 and 10*F32(dt)>0.16,'decay')
    v=clock11.calendar();speed=v['64']['speed']
    need(speed[:4]==[0,8,18,29] and 160+29>=185 and
        3+2*(189*dt+Fr(1,2**18)-3)<Fr(34,10),'cold primary')
    need(cliff.altitude(v)==cert('lock12')['ceiling'],'old prices')
    return dict(timers=timers,speed=speed,dt=str(dt))
def step(h,d,east):
    if h==0:return 0
    # Single-plate awards are inclusive over-grants. Even the pre-read
    # of a new cast may collect the full snap award.
    z=h
    for s in ((2944,2976,2984,2992)if east else(2976,2984)):
        y=1000*s
        if h>=y-19000:z=max(z,min(h+1000,y+1000))
        if h>=y-6000:z=max(z,min(h+7000,y+1000))
    if not east and h>=2925000:z=max(z,min(h+1000,2931000))
    return z+d
def back(y,d,east):
    # Derive the threshold by preimage, independent of the forward loop.
    if y<=d:return 1
    x=y-d;ans=[x]
    if not east and x<=2931000:ans.append(max(2925000,x-1000))
    for s in ((2944,2976,2984,2992)if east else(2976,2984)):
        a=s*1000
        if x<=a+1000:ans.extend((max(a-19000,x-1000),max(a-6000,x-7000)))
    return max(1,min(ans))
def courses(p,u):
    if p==3:
        # Up to ten ongoing fast movements. A fresh dash costs the F0 read.
        yield 'old',[4001]*10+[3400]*4+[4001]*50
        for j in range(14):yield 'cast'+str(j),[4001]*j+[1]+[4001]*52
    elif u<=4001 or p>=15:
        yield 'free',[u]*55
    else:
        # The final boost can be on this read, or at most ten later.
        # Either one hot launch (incl. carry-in), or a fresh cast.
        for j in range(11):
            yield 'burst'+str(j),[4001]*j+[u]*20+[4001]*50
        for j in range(11):
            yield 'renew'+str(j),[u]*j+[1]+[u]*(29-j)+[4001]*50
        # Prior strong variable jump -> pure up -> carry the resumed
        # variable jump under the still live attack -> another WB.
        # The paid F0 may precede the window. First burst >=16 after k,
        # that F0 >=17. Up through k+27, a residual >240 cannot resume;
        # these rows start their last-credit window by k+21.
        yield 'cross',[4001]*6+[u]*24+[4001]*50
def sequence(h,ds):
    e=w=h;l=0;out=[[e,w,l]]
    for d in ds:
        e,w,l=step(e,d,True),step(w,d,False),step(max(l,2979000 if e>=2992000 else 0),d,False)
        out.append([e,w,l])
        if max(w,l)>=3019000:break
    need(max(out[-1][1:])>=3019000,'complete')
    return out
def audit(t,h,ds,r):
    # For each possible switch after read i and each step alone,
    # also compute the least sufficient source by reversing the chain.
    need(len(r)>51-t and r[0]==[h,h,0] and max(r[50-t][1:])<3019000,'height bill')
    fee=len(r)-1
    for z in (fee-1,fee):
        w=3019000;e=10**9
        for i in range(z-1,-1,-1):
            x=back(w,ds[i],False)
            need(step(x,ds[i],False)>=w>step(x-1,ds[i],False),'west inverse')
            if e<10**9:
                y=back(e,ds[i],True)
                need(step(y,ds[i],True)>=e>step(y-1,ds[i],True),'east inverse')
                e=y
            if x<=2979000:e=min(e,2992000)
            w=x
        # The high path begins with an unrestricted climb and may
        # re-start the restricted ledger one or more reads later.
        need((min(e,w)<=h)==(z==fee),'reverse threshold')
def check():
    geo=cliff.geom()
    need(geo==cert('lock12')['lateRoom'],'map')
    _,r,_,F=atlas()
    beams=portals(F,geo)
    profile=physics();result=[];shots=[];wide=[];worst=[]
    for p,t,h,u,*_ in cert('lock12')['ceiling']['rows']:
        paths=[]
        wide.append([p,t,t+len(cliff.climb(2809000 if not p else h,5000)[0])-1])
        for name,ds in courses(p,u):
            a=sequence(h,ds)
            audit(t,h,ds,a)
            paths.append([t+len(a)-1,name,*a[50-t],*a[-1][1:]])
            # Store the complete forward stream in a compact digest.
            shots.append([p,name,sha(json.dumps(a,separators=(',',':')))])
            worst.append([max(a[50-t][1:]),p,name])
        result.append(dict(p=p,paid=t,start=h,d=u,cheapest=min(paths),jobs=paths))
    price=min(k['cheapest'][0]for k in result)
    need(price==51 and min(v[2]for v in wide)==39,'12a')
    return dict(portals=beams,physics=profile,wide=wide,price=price,worst=max(worst),
        checked=len(shots),digest=sha(json.dumps(shots)),groups=result)
if __name__=='__main__':
    v=check();print(v['checked'],v['worst'],[k['cheapest'][0]for k in v['groups']])
~~~~~~

<a id="src-base12-py"></a>
## base12.py

[回到本节](README.md)

~~~~~~python
"""Sluice: pressure-free grid for the western step and first opening of room 12."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'cleft11'))
from window11 import *
from ledge11 import static11
Z12=Path(__file__).resolve().parent
L12=P/'lock12'
def source(k):return (Z12/k).read_text(encoding='utf8')
def western():
    _,r,a,F=atlas()
    w=r['12']
    need([w[k]for k in ('x','y','width','height')]==[3408,-2912,416,232]
         and not w['triggers']and a['12']['windPattern']=='None'and not a['12'].get('space',False),'12')
    stones=[];slats=[]
    for e in w['entities']:
        k=e['type']
        if k.startswith(('wire','spikes','strawberry','fakeWall')):continue
        if k=='fallingBlock':
            b=[e[n] for n in ('x','y','width','height')];stones.append(b)
            F=F|box(*b)
        elif k=='jumpThru':
            slats.append([e['x']-3408,e['y']+2912,e['width'],5])
        else:raise ValueError(k)
    need(stones==[[3520,-2888,24,40],[3592,-2848,24,32],[3496,-2784,16,24]]and
         slats==[[24,216,24,5],[104,104,8,5],[320,200,16,5]],'room')
    h=['1 3408 -2912 28 44 6 32 247 -1000 -1000',
       '3 '+' '.join(str(k) for b in slats for k in b),'0','0','0']
    for j in range(-3,36):
        h.append(''.join('1' if (426+i,j-364)in F else'0'for i in range(-3,55)))
    return '\n'.join(h)+'\n'
def cold():
    s=static11()
    for a,b in [('W=360, Y=328, LO=4, HI=356','W=416, Y=264, LO=4, HI=413'),
                ('array<string,47>','array<string,39>'),('s.size()==51','s.size()==58'),
                ('y<316','y<248')]:
        s=change(s,a,b)
    return s
def runone(name,tag,settings,triple,write):
    with tempfile.TemporaryDirectory(dir=Z12)as t:
        start=time.monotonic()
        b,r,s=build(Path(t),*triple)
        try:txt=wsl(b,r,*settings,timeout=545)
        except subprocess.CalledProcessError as e:print(e.stderr[:320]);raise
        z=[list(map(int,k.split()))for k in txt.splitlines()]
        v=dict(src=s,kind=tag,args=settings,rows=z)
        dest=Z12/(name+'-'+tag+'.json')
        if write or dest.exists():record(dest,v,write)
        print(name,tag,len(z),z[-1],round(time.monotonic()-start,1),flush=True)
        return v
def west(tag,write=False):
    lane,n=tag.split('-')
    return runone('west',tag,[lane,n],(cold(),western(),source('west.cpp')),write)
def still():
    return change(source('west.cpp'),'make_unique<Game>(w,n,32)','make_unique<Game>(w,n,32|131072|8388608)')
def stone(tag,write=False):
    lane,n=tag.split('-')
    return runone('stone',tag,[lane,n],(cold(),western(),still()),write)
if __name__=='__main__':
    for k in sys.argv[1:]:
        if k=='--write':continue
        if k.startswith('pilot:'):west(k[6:],'--write'in sys.argv)
        else:stone(k,'--write'in sys.argv)
~~~~~~

<a id="src-bill12-py"></a>
## bill12.py

[回到本节](README.md)

~~~~~~python
"""Independent layer reader, seam prices and inherited all-route bill."""
from wake import *
from pass11 import prior,old,short_words,orbit
from grant11 import accounts
from door12 import shaft,barrier,sensor,sleeve
import arc12
def ancestral():
    p=cert('cleft11')
    pin=sh(C11/'certificate.json')
    need(pin=='7cbad009bc37aadff7f5ab5cad6281ac51f09c1f8217411c5f936b4405ca16e6','Cleft anchor')
    need(prior()==p['parents'] and all(sh(C11/u)==v for u,v in p['files'].items()),'Cleft sources')
    for name,v in accounts().items():need(p[name]==v,'Cleft '+name)
    k=cert('lock12')
    need(all(sh(L12/n)==v for n,v in k['files'].items()),'Lock records')
    need(shaft()==k['shaft']and barrier()==k['bands'],'tables')
    need(p['bill']['lower']==2036 and p['bill']['first9']==1344 and p['bill']['after12']==183,'base')
    return dict(**p['parents'],cleft11=pin)
def physical12():
    kb=old.parent.hem.terms3.aq.spill.portals.rails.KB
    req=[
     ('Actor',['float LiftSpeedGraceTime = 0.16f','liftSpeedTimer = LiftSpeedGraceTime;',
               'public override void Update()','base.Update();','LiftSpeed = Vector2.Zero;',
               'liftSpeedTimer -= Engine.DeltaTime','lastLiftSpeed = Vector2.Zero;']),
     ('Player',['if (forceMoveXTimer > 0f)','forceMoveXTimer -= Engine.DeltaTime;',
                'moveX = forceMoveX;', 'moveX = Input.MoveX.Value;', 'climbHopSolid = null;',
                'climbHopSolid.Position - climbHopSolidPosition','MoveVExact((int)vector.Y);']),
     ('Player',['private void WallJump(int dir)','else if (moveX != 0)','forceMoveX = dir;',
               'private void SuperWallJump','varJumpTimer = 0.25f','dashAttackTimer = 0f;',
               'Speed.X = 170f','Speed.Y = -160f;', 'Speed += LiftBoost;', 'varJumpSpeed = Speed.Y;']),
     ('Player',['private int NormalUpdate()', 'Speed.Y = Calc.Approach(Speed.Y, target, 900f * num7 * Engine.DeltaTime);',
               'if (varJumpTimer > 0f)','Speed.Y = Math.Min(Speed.Y, varJumpSpeed);']),
     ('Player',['private void ClimbBegin()', 'Speed.X = 0f;', 'private void ClimbEnd()', 'wallSpeedRetentionTimer = 0f;']),
     ('Player',['private void ClimbHop()', 'climbHopSolid = CollideFirst<Solid>', 'hopWaitXSpeed = (float)Facing * 100f;',
               'forceMoveX = 0;', 'forceMoveXTimer = 0.2f;', 'private bool SlipCheck']),
     ('Player',['private void DashBegin()', 'Speed = Vector2.Zero;', 'private int DashUpdate()']),
     ('FallingBlock',['private IEnumerator Sequence()', 'yield return 0.2f;', 'speed = Calc.Approach(speed, maxSpeed, 500f * Engine.DeltaTime);'])]
    ans=[]
    for k,w in req:
        f=kb/(k+'.cs')
        ans.append([k,sh(f),old.parent.hem.terms3.pl.order(f.read_text(encoding='utf-8-sig'),w)])
    return ans
tags=['A-64','S-64','R-42']
def table(k):return read(Z12/('stone-'+k+'.json'))
def hotTable():return read(Z12/'wake-full.json')
def base(v,k):
    a,t=k.split('-')
    need(v['src']==[sha(cold()),sha(western()),sha(still())]and v['kind']==k and v['args']==[a,t],'still program')
    z=v['rows']
    need([r[0]for r in z]==list(range(6 if a=='S'else 1,int(t)+1)),'dates')
    need(all(len(u)==23 and u[4]==0 and u[17]<3815 and u[-1]>0 and
             (u[18]<=2400 or u[18]==32767) for u in z),'outside')
    for j in range(1,10):
        end=z[-1][j]
        need(all(r[j]==(0 if r[0]<end else end) for r in z),'sensor')
    reach=[r[0]for r in z if r[10]]
    need(z[-1][9]==min(reach,default=0) and all(bool(u[10])==bool(max(u[11:13]))for u in z),'arrival')
    need(all(not r[1]and not r[2]for r in z if r[0]<23) and not any(r[2]for r in z if r[0]<38),'premature')
    need(not any(r[5]for r in z if r[0]<33),'climb hop')
    need(not any(r[10]for r in z if r[0]<=37),'early exit')
    need(all(r[18]<=first() for r in z if r[0]==37),'speed')
    return dict(start=z[0],end=z[-1],sensor=z[-1][1:10],r37=next(r[18]for r in z if r[0]==37),
             gates=[[r[0],r[11],r[12]]for r in z if r[10]])
def exposure(c):
    b,corr=radii()
    need(b==[3528,3534,3540,3548,3554,3560,3566,3572,3580,3588,3596,3602,3608,3614],'radius')
    need(23+15==38 and 38+15==53 and 49-38+1==12 and arc12.span(.2)<=13,'age')
    cap=first()
    need(c==pilot(cap)and len(c)==12,'pressure calendar')
    for i,(t,v,x,y)in enumerate(c):
        # Scale at the last step, even over all interim additions.
        raw=cap+i*49
        need(1000*v>=1201*raw and v>=cap+49*(i+1) and cap<=2400 and v<4000,'multiplier')
        need(1000*(x-3523-7)>=((1000*v+59)//60+2) and 3524<=x<3625,'radius')
        need(y==b[min(t-34,13)]<3625,'forced')
    need(325*arc12.dt+arc12.Fr(1,2**18)<6 and 130*1.201<325 and 170*1.201<325,'pacing')
    return dict(ledge=corr,extent=b,rows=c)
def heat(v):
    q=v['calendar'];f=''.join(' '.join(map(str,x))+'\n'for x in q)
    need(v['src']==[sha(cold()),sha(western()),sh(Z12/'wake.cpp'),sha(f)]and v['kind']=='full','exposed program')
    c=exposure(q)
    h=v['rows']
    need([r[0]for r in h]==list(range(38,65))and all(len(r)==18 and r[1]==0 and r[10]<3815 for r in h),'pressure dates')
    for j in range(2,7):
        end=h[-1][j]
        need(all(r[j]==(0 if r[0]<end else end)for r in h),'pressure gate')
    need(h[-1][6]==min(r[0]for r in h if r[7]) and all(bool(r[7])==bool(max(r[8:10]))for r in h),'trips')
    _,_,_,F=atlas()
    F=F|box(3520,-2888,24,40)|box(3592,-2848,24,32)
    slots=[0]
    for x in range(3524,3625):
        extra=sum(not(box(x-4,f-6,8,6)&F)for f in range(-2900,-2664))
        slots.append(slots[-1]+extra*(79-6+20))
    units=[slots[x-3523]+slots[y-3523] for d,s,x,y in q]+[0]*15
    need([r[14]for r in h]==units,'source counts')
    return dict(start=h[0],end=h[-1],units=units,coverage=c,gates=[[r[0],r[8],r[9]]for r in h if r[7]])
def joint(sync):
    s=sensor()
    need(len(s)==113 and s[0]==15 and s[-1]==1,'sensor span')
    def settle(t,h):
        return min([sleeve(t,h,f)+k,f,k]for f,k in enumerate(s,2680))
    detail={}
    for k,v in sync.items():
        if k.startswith('R'):continue
        terms=[]
        for t,pre,post in v['gates']:
            # Keep the phase's potential, with an additional half-pixel
            # of slack in both cases, not a drop of fractional credit.
            h=max(pre+4001,post)+500
            val,f,sense=settle(t,h)
            terms.append([t,pre,post,h,val,f,sense])
        need(terms,'unobserved')
        detail[k]=dict(minimum=min([u[4]for u in terms]+[65+min(s)]),charges=terms)
    later=settle(50,2735001)
    need(later[0]==65 and 49+15==64,'deadline')
    # A later crossing of the low barrier costs another active read.
    entry=min([50]+[item['charges'][0][0] for item in detail.values()])
    need(entry==48,'earliest 12')
    return dict(early=detail,late=later,low49=settle(49,2735001),sensors=s,first=entry,
         price=min([later[0]]+[v['minimum']for v in detail.values()]))
def loops():
    g=cert('bubblegate')['cut']['adj']
    w=short_words(g,'12','end',5,['11z'])
    need(w==[['12a','end'],['11:E','12','12a','end'],['12a','12','12a','end'],
             ['12z','12','12a','end'],['10a','11:E','12','12a','end'],['12z','11:E','12','12a','end']],'doors')
    early=short_words(g,'10a','11z',5,['11:E'],[('10a','10')])
    need(early==[['9b','10','11:W','11z'],['9c','9b','10','11:W','11z']],'short tape')
    a=cert('lock12')
    need(a['carve']==dict(doors=[1,3,5,2,7],bounds=[400,370],minimum=370) and
        a['bill']['tape']==135 and a['back']['body']==31,'detour')
    late=min(8*37+104,126+9*37)
    price=min(2*37+135,3*37+135,6*37)+4*37+225
    return dict(orders=w,early=early,late=late,before=price)
def pricing(j,h):
    C=cert('cleft11');b=C['bill'].copy()
    need(b['prices11']==[86,99] and b['through11']==[336,336] and b['segment']==[158,159],'segments')
    v=loops();main=j['price'];paid=h['price']
    # First 12 only; rebuild starts at the lower western spawn.
    bills=[main+paid,37+26+15+paid,26+38+1+paid,26+38+26+15+paid]
    wide=min(u[2]for u in h['wide'])
    short=min(4*40+37,4*40+min(26+26,wide-2),5*37+26,6*37)
    common=min(min(bills)+80,short)
    room=[j['first'],37+26,26+38,26+38+26]
    span=[bills[0]-1-charge for charge in room]
    need(bills[0]==common-80 and max(span)<=65 and common<=197,'chamber scope')
    gate=86+40+common
    retreat=min(6+80,3*37)+31+40+common
    a=min(gate,retreat)
    east=[336+a+47,336+v['late'],158+v['before']]
    west=[121+min(174+a+47,174+370,521),135+148+345]
    through=[min(east),159+min(west)]
    E,W=[b['first9']+p for p in through]
    b.update(ordinary=gate,detour=retreat,after12=common,east=east,westWays=west,
             after9=through,lower=min(E,W),west=W,ms=17*min(E,W),westMs=17*W,gap=2887-min(E,W))
    return dict(graph=v,bill=b,seams=bills,other=short,span=span,security=old.security(b))
def all12():
    r={k:base(table(k),k)for k in tags};r['pressure']=heat(hotTable())
    j=joint(r);h=arc12.check()
    return dict(grids=r,link=j,vertical=h,**pricing(j,h))
if __name__=='__main__':
    a=all12();print(a['bill'],a['seams'])
    print({k:v['minimum']for k,v in a['link']['early'].items()},a['link']['late'])
~~~~~~

<a id="src-field-inc"></a>
## field.inc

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
            require(x>=LO&&x<=HI&&y>0&&y<248,"sample outside lattice");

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

<a id="src-head-lean"></a>
## Head.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192
namespace Sluice

-- The motion interpretation, turn timers and map gates are external premises.
-- This part checks transfer of inequalities and evaluates the finite calendars.
theorem exposure {v n : Nat} (m : v ≤ 1454) :
    1201*(v+49*n) ≤ 1000*(1747+60*n) ∧ v+49*(n+1) ≤ 1747+60*n := by omega
theorem follow {p d : Nat} (acquire : 34 ≤ p) (lifetime : d ≤ p+13) :
    d-p ≤ min 13 (d-34) := by omega
theorem lastHot {s i : Nat} (born : s ≤ 11) (run : i ≤ s+19) : i ≤ 30 := by omega
theorem crossWindow {old cast last ret : Nat} (go : 16 ≤ old) (f : old < cast)
    (past : last ≤ 21) (wait : cast+11 ≤ ret) : last+6 < ret := by omega
theorem bright {r : Nat} (v : r ≤ 290) : r ≤ 240+14*4 := by omega
theorem slowBand {a k : Nat} (t : 48 ≤ a) (u : 15 ≤ k) : 62 ≤ a+k := by omega

abbrev Gate := Nat × Nat
def line (g : Gate) := decide (48 ≤ g.1 ∧ g.2 + 4001*48 ≤ 2743500 + 4001*g.1)
theorem gateBound {t h l f : Nat} (p : line (t,h) = true) (d : t ≤ l)
    (x : 1000*f ≤ max 2731000 h + 4001*(l-t)) :
    48 ≤ l ∧ 1000*f + 4001*48 ≤ 2743500 + 4001*l := by
  have q := of_decide_eq_true p
  dsimp only at q; omega
theorem joint {l f k r : Nat} (time : 48 ≤ l)
    (paid : 1000*f + 4001*48 ≤ 2743500 + 4001*l)
    (sensor : 2797000 ≤ max 2744000 (1000*f+1000) + r)
    (price : k ≤ 14 → r ≤ 4001*k ∧ r ≤ 52690) :
    62 ≤ l+k := by
  by_cases a : k ≤ 14
  · have := price a; omega
  · omega

def board (x s : Nat) : Nat :=
  if s ≤ x+6000 then min (s+1000) (x+7000)
  else if s ≤ x+19000 then min (s+1000) (x+1000) else 0
def ledge (x : Nat) := if 2925000 ≤ x then min 2931000 (x+1000) else 0
def core (x : Nat) := max x (max (board x 2976000) (board x 2984000))
def wide (x d : Nat) := max (core x) (max (board x 2944000) (board x 2992000)) + d
def narrow (x d : Nat) := if x = 0 then 0 else max (core x) (ledge x) + d
def refund (x : Nat) := if 2992000 ≤ x then 2979000 else 0
theorem bmono {x y : Nat} (h : x ≤ y) (s : Nat) : board x s ≤ board y s := by
  unfold board; repeat' first | split | omega
theorem cmono {x y : Nat} (h : x ≤ y) : core x ≤ core y := by
  unfold core
  have a := bmono h 2976000; have b := bmono h 2984000; omega
theorem wmono {x y : Nat} (h : x ≤ y) (d : Nat) : wide x d ≤ wide y d := by
  unfold wide
  have a := bmono h 2944000; have b := bmono h 2992000
  have := cmono h; omega
theorem nmono {x y : Nat} (h : x ≤ y) (d : Nat) : narrow x d ≤ narrow y d := by
  have := cmono h
  unfold narrow ledge; repeat' first | split | omega
theorem every {x d : Nat} : x ≤ narrow x d := by
  unfold narrow core; split <;> omega

-- E = unrestricted climb; W = no visit to high portal on the right.
-- L follows the last high portal and the crossing of the lower beam.
abbrev Layer := Nat × Nat × Nat
def tick (x : Layer) (d : Nat) : Layer :=
 (wide x.1 d,narrow x.2.1 d,narrow (max x.2.2 (refund x.1)) d)
def le (x y : Layer) : Prop := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2
theorem stronger {x y : Layer} (m : le x y) (d : Nat) : le (tick x d) (tick y d) := by
  unfold tick le
  have u : max x.2.2 (refund x.1) ≤ max y.2.2 (refund y.1) := by
    unfold le at m; unfold refund; repeat' first | split | omega
  exact ⟨wmono m.1 d,nmono m.2.1 d,nmono u d⟩

def run (x : Layer) : List Nat → Layer
 | [] => x
 | d::ds => run (tick x d) ds
def win (x : Layer) := max x.2.1 x.2.2
theorem waitLonger {x : Layer} (d : Nat) : win x ≤ win (tick x d) := by
  unfold win tick
  have a := every (x:=x.2.1) (d:=d)
  have b := every (x:=max x.2.2 (refund x.1)) (d:=d)
  dsimp only; omega
theorem resting (x : Layer) (ds : List Nat) : win x ≤ win (run x ds) := by
  induction ds generalizing x with
  | nil => exact Nat.le_refl _
  | cons d ds ih => exact Nat.le_trans (waitLonger d) (ih (tick x d))
inductive History : Layer → List Nat → Layer → Prop where
 | finish {x ds} : History x ds x
 | next {x y z d ds} : le y (tick x d) → History y ds z → History x (d::ds) z
theorem envelope {x y z : Layer} {ds : List Nat} (p : History x ds z) (m : le x y) :
    win z ≤ win (run y ds) := by
  induction p generalizing y with
  | finish =>
    apply Nat.le_trans _ (resting y _)
    unfold win; unfold le at m; omega
  | @next x b z d ds a _ ih =>
    have w := stronger m d
    apply ih
    exact ⟨Nat.le_trans a.1 w.1,Nat.le_trans a.2.1 w.2.1,Nat.le_trans a.2.2 w.2.2⟩

abbrev Offer := Nat × List Nat
def within (u : Offer) : Bool := decide (win (run (u.1,u.1,0) u.2) < 3019000)
theorem reject {x z : Layer} {h : Nat} {ds : List Nat}
    (p : History x ds z) (m : le x (h,h,0)) (good : within (h,ds) = true) :
    win z < 3019000 := by
  have t := of_decide_eq_true good
  exact Nat.lt_of_le_of_lt (envelope p m) t

-- Reset/re-entry, camera and route billing.
theorem twoRooms {l k r : Nat} (a : 62 ≤ l+k) (b : k+51 ≤ r) : 113 ≤ l+r := by omega
theorem resets : min (37+26+15+51) (min (26+38+1+51) (26+38+26+15+51)) = 116 := by decide
theorem detours : min (4*40+37) (min (5*37+26) (6*37)) = 197 := by decide
theorem late : min (8*37+104) (126+9*37) = 400 := by decide
theorem early : min (2*37+135) (min (3*37+135) (6*37))+4*37+225 = 582 := by decide
theorem tail : min (126+193) (86+71+193) = 319 := by decide
theorem allRoutes {m : Nat}
    (price : 1344+min (336+319+47) (min (336+400) (158+582)) ≤ m ∨
             1344+159+min 642 628 ≤ m) : 2046 ≤ m := by omega
theorem remain : 2046*17 = 34782 ∧ 2887-2046 = 841 := by decide
~~~~~~

<a id="src-proof12-py"></a>
## proof12.py

[回到本节](README.md)

~~~~~~python
"""Emit and check all admissible residual schedules in Lean's kernel."""
from bill12 import *
import re
def law(a,write=False):
    v=a['link']
    ab=[(x[0],x[3])for w in v['early'].values()for x in w['charges']]+[(50,2735001)]
    lines=[source('Head.lean'),f'def crossings : List Gate := {ab}',
        'theorem lineCheck : crossings.all line = true := by decide']
    jobs=0
    for w in a['vertical']['groups']:
        p,t,h,d=[w[k] for k in ('p','paid','start','d')]
        z=50-t
        cases=list(arc12.courses(p,d))
        ds=[(h,r[:z])for kind,r in cases]
        need([kind for kind,r in cases]==[q[1]for q in w['jobs']]and
             all(len(x)==z for _,x in ds),'schedule count')
        jobs+=len(ds)
        lines+=[f'def steps{p} : List Offer := {ds}',
                f'theorem phase{p}Check : steps{p}.all within = true := by decide']
    names=re.findall(r'^theorem (\w+)','\n'.join(lines),re.M)
    lines.extend(['#print axioms '+n for n in names]+['end Sluice',''])
    f=Z12/'Sluice.lean'
    data='\n'.join(lines).encode()
    if write:f.write_bytes(data)
    need(f.read_bytes()==data,'lean input')
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    t=subprocess.run([exe,'-DwarningAsError=true',f],
        capture_output=True,text=True,encoding='utf8',timeout=160)
    u=t.stdout.splitlines()
    if t.returncode or t.stderr:print(t.stdout[:1300],t.stderr[:500])
    need(not t.returncode and not t.stderr and len(u)==len(names) and
         all(l.startswith("'Sluice."+n+"'")for n,l in zip(names,u,strict=True))and
         'sorryAx'not in t.stdout and 'ofReduceBool'not in t.stdout,'Lean')
    need(all('does not depend on any axioms'in u[i]for i,k in enumerate(names)if k.endswith('Check')),'axioms')
    return dict(log=u,count=len(u),offers=jobs,points=len(ab),lean=sh(exe))
if __name__=='__main__':
    v=law(all12(),'--write'in sys.argv)
    print(v['count'],v['offers'],v['points'])
~~~~~~

<a id="src-spot12-py"></a>
## spot12.py

[回到本节](README.md)

~~~~~~python
"""Native simulator control films. All generated from our 2887 chapter."""
from base12 import *
from touch11 import dk,film
def films12():
    T,y,hashes=dk.sl.root()
    path=film.D/'12.state'
    start=read(path)
    init=start['frame'];off=init-read(film.START)['frame']
    need(init==3590 and y['times'][off-1]==2484*170000 and [init,'entered','12']in y['events'],'start')
    p=next(a for a in start['entities']if a['type']=='Celeste.Player')
    idle,=[b['f']['state']for b in p['c']if b['type']=='Monocle.StateMachine']
    p0={**p['f'],'StateMachine.State':idle}
    body=T[17];need(body==read(film.D/'12.plan')['inputs'],'tape')
    raw=film.sim.expand(body)
    moves=[body]
    for j in (1,4,5,9,12,17,22,29,33,39,44,50,56,60,67,73,78,90,102,113,124,136):
        moves.extend(film.sim.compress(raw[:j]+film.sim.expand(pulse))for pulse in dk.sl.pulses)
    mark=len(moves)
    for n in (26,30,32,34,36,38):
        moves.append(film.sim.compress(raw[:27])+['5,U,X',f'{n},L,G,U','1,L,G,K','55,R'])
    idx={};films=[]
    for w in moves:
        tape=film.sim.expand(w)
        films.append([idx.setdefault(tuple(film.sim.compress(tape[:j+1])),len(idx))for j in range(len(tape))])
    req=[dict(inputs=list(t),player=True,time=True,rows='last',track=['FallingBlock'])for t in idx]
    groups=[dict(batch=req[i:i+64])for i in range(0,len(req),64)]
    ans=film.runs([dict(state=dk.LF.wslpath(path))]+groups)[1:]
    reps=[v for group in ans for v in group['results']]
    need(len(reps)==len(idx)and all(v['ok']and not v.get('warnings')for v in reps),'films')
    cold={};wake={};marks=[];tip=[];elapsed=0
    for ii,js in enumerate(films):
        prior=dk.sl.extended(p0,0,None);count=0;motion=0;cut=0
        for n,j in enumerate(js):
            r=reps[j];t=r['time']//170000
            if not ii:
                need(y['frames'][off+n]==r['frames'][-1]and y['times'][off+n]==(2484+t)*170000,'original')
            if r['stop']!='done':
                if not ii:need(t==135 and r['stop']=='room','12 exit')
                break
            if t==count:continue
            need(t==count+1 and t*170000==r['time'],'clock')
            b=r['player'];row=dk.sl.extended(b,t,prior)
            car={z[-1][1]:-z[-1][2]for z in r['tracked'].values()if z}
            need(car[3520]==2888 and car[3592]==2848,'no other motion')
            if car[3496]!=2784 and not motion:motion=t
            if not ii and row[1]>=3625 and not tip:tip=[t,*row[1:3]]
            before=[0]+prior[1:];after=row.copy()
            if not motion:cold[tuple(before+after)]=(before,after)
            elif min(before[1],after[1])>=3524 and not b.get('climbHopSolid'):
                if not cut:cut=t
                wake[tuple(before+after)]=(before,after)
            prior=row;count=t
        if ii>=mark:marks.append([ii,motion,cut,count])
        if not ii:elapsed=count
    return dict(files=hashes+[sh(path)],films=len(films),inputs=len(reps),marks=marks,passage=tip,last=elapsed),list(cold.values()),list(wake.values())
def probe(work,rows,old):
    trace=work/'set'
    dk.sl.emit(trace,[z for a in rows for z in a])
    src=source('west.cpp') if old else still()
    b,r,s=build(work,cold(),western(),src)
    try:x=wsl(b,r,'A','64',trace,timeout=75)
    except subprocess.CalledProcessError as e:
        if old:
            lines=e.stderr.strip().splitlines()
            need(e.returncode==5 and lines[0]=='sample 1 t=21 prev 28 195 41 now 30 193 35 after 740','pilot split')
            u,v=rows[740]
            need(u[1:8]==[3436,-2717,41,0,0,0,297]and v[:8]==[21,3438,-2719,35,130,0,0,297]and
                 list(map(int,lines[-1].split()))[:4]==[205,0,0,205],'old reduction')
            return dict(hash=sh(trace),failure=lines,pair=rows[740],impl=s)
        print(e.stderr[:490],flush=True)
        if 'after 'in e.stderr:
            i=int(e.stderr.split('after ')[1].split()[0]);print('pair',rows[i],flush=True)
        raise
    need(not old and x.split()==['1','tested',str(len(rows))],'sample count')
    return dict(hash=sh(trace),witness=x.strip(),impl=s)
def sample():
    p,c,w=films12()
    with tempfile.TemporaryDirectory(dir=Z12)as t:
        p['cold']=len(c);p['changed']=len(w)
        p['first']=probe(Path(t),c+w,True)
        p['check']=probe(Path(t),c+w,False)
        need(p['first']['hash']==p['check']['hash'],'identical samples')
    return p
if __name__=='__main__':
    p=sample();print({k:v for k,v in p.items()if k not in ('first','check','files')},p['check']['witness'])
~~~~~~

<a id="src-still-cpp"></a>
## still.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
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
    ifstream f(argv[1]);Map w;w.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32|131072|8388608);auto& e=*a;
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
        require(l=='A'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<endl;
    }
}
~~~~~~

<a id="src-verify-sluice-py"></a>
## verify_sluice.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. Expensive raw replay is separate (TESTS.md)."""
from proof12 import *
import copy
import spot12
def bad(z):
    out={}
    def no(name,mark,fn):
        try:fn()
        except ValueError as e:
            need(mark in str(e),(name,'wrong exception',str(e)))
            out[name]=str(e);return
        raise ValueError('negative not detected: '+name)
    key=tags[0]
    def fail(n,c,v,e):
        a=table(key)
        a['rows'][n-1][c]=v
        no('stone '+str([n,c]),e,lambda:base(a,key))
    fail(1,0,3,'dates');fail(55,4,55,'outside');fail(12,1,12,'sensor')
    fail(37,18,1455,'speed');fail(55,10,0,'arrival')
    a=table(key);a['src'][2]=sh(Z12/'west.cpp')
    no('obsolete wall shortcut','still program',lambda:base(a,key))
    def churn(t,j,v,m):
        a=hotTable()
        a['rows'][t-38][j]=v
        no('pressure '+str([t,j]),m,lambda:heat(a))
    churn(38,0,42,'dates');churn(40,1,4,'dates');churn(44,3,0,'pressure gate')
    churn(48,7,0,'trips');churn(49,14,0,'source counts')
    a=hotTable();a['calendar'][-1][1]-=1
    no('stale ledger','exposed program',lambda:heat(a))
    no('previous credit','pressure calendar',lambda:exposure(pilot(967)))
    no('short monitor','pressure calendar',lambda:exposure(pilot(first())[:-1]))
    # Same valid horizon and number of readings. A larger eastern allowance
    # can in fact lose an update at the current bottleneck.
    b=copy.deepcopy(z['grids'])
    w=next(i for i in b['pressure']['gates']if i[0]==50)
    w[1]+=1000
    reduced=joint(b)['price']
    need(reduced==61,'non-vacuous sensitivity')
    cols=cert('lock12')['lateRoom']
    _,r,_,F=atlas()
    for x,y in ((4072,2960),(4040,2992)):
        need((x//8,-y//8)in F,'real wall')
        no('missing beam '+str(x),'beam',lambda:arc12.portals(F-{(x//8,-y//8)},cols))
    no('missing board','higher slats',lambda:arc12.portals(F,cols[:-1]))
    # Check a real numerical prediction made with the wrong, permanent,
    # top speed. It is not a witness of an actual input or hazard skip.
    a=arc12.sequence(2854000,[5000]*50)
    need(18+len(a)-1==49 and a[-1][1]==3020000,'permanent boost')
    no('no decay','height bill',lambda:arc12.audit(18,2854000,[5000]*50,a))
    b=copy.deepcopy(z['link']);b['first']=46
    no('unpriced reversal','chamber scope',lambda:pricing(b,z['vertical']))
    b=copy.deepcopy(z['vertical']);b['price']=56
    no('renewed chamber','chamber scope',lambda:pricing(z['link'],b))
    return dict(failures=out,higherExit=reduced,permanent=a[-1])
def verify(write=False):
    p=ancestral()
    w=all12()
    b=w['bill'];z=w['vertical']
    f=ROOT/'fork1/race_resume/result.json';u=read(f)
    need(sh(f)==w['security']['official']and u['valid']and u['recorded_from_start']and u['completed']and
         u['side']=='A'and u['slot']==14 and u['native_ticks_100ns']==2887*170000,'native')
    need(b['lower']==2046 and b['west']==2131 and not b['optimal']and b['gap']==841 and b['upper']==2887,'ledger')
    need([w['link']['early'][k]['minimum']for k in (*tags[:2],'pressure')]==[64,65,62]and
         b['east']==[702,736,740] and w['span']==[64,49,48,22]and w['seams']==[113,129,116,156],'main and reloads')
    need(first()==1454 and sum(w['grids']['pressure']['units'])==19292106 and
         z['worst']==[3018002,12,'renew9'] and z['checked']==175,'repeated bounds')
    print('price',b['east'],b['after12'],w['span'],flush=True)
    src=physical12();n=bad(w)
    print('negative',len(n['failures']),flush=True)
    h=law(w,write)
    need(h['count']==56 and h['offers']==175 and h['points']==38,'logic bundle')
    print('Lean',h['count'],h['offers'],flush=True)
    a=spot12.sample()
    need([a[t] for t in ('films','inputs','cold','changed','last')]==[337,5853,2818,154,134]and
         a['passage']==[62,3626,-2719] and a['marks'][0]==[331,62,63,86] and
         a['check']['witness']=='1 tested 2972','control films')
    names=['base12.py','west.cpp','spot12.py','wake.cpp','wake.py','arc12.py','bill12.py',
        'proof12.py','verify_sluice.py','Head.lean','Sluice.lean','wake-full.json']
    for name,txt in [('field.inc',cold()),('board.txt',western()),('still.cpp',still())]:
        to=Z12/name
        if write:to.write_bytes(txt.encode())
        need(to.read_bytes()==txt.encode(),'display '+name)
        names.append(name)
    names+=['stone-'+v+'.json'for v in tags]
    return dict(parents=p,files={k:sh(Z12/k) for k in names},sources=src,**w,controls=a,tests=n,logic=h,liveGameAdvanced=False)
if __name__=='__main__':
    save='--write'in sys.argv
    z=verify(save)
    raw=(json.dumps(z,indent=1,ensure_ascii=False)+'\n').encode()
    f=Z12/'certificate.json'
    if save:f.write_bytes(raw)
    need(raw==f.read_bytes(),'sealed Sluice')
    print('verified',z['bill']['ms'],z['bill']['westMs'],len(z['tests']['failures']),z['controls']['check']['witness'],sh(f))
~~~~~~

<a id="src-wake-cpp"></a>
## wake.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Data{
    int t=37,exit=0,low=0,ridge=0,guard=0,corner=0,ledge=0;
    int lane=0,peak=0,n=0,east=0,west=0,peakX=0,slots=0,speed=0,mode=0;
    void note(int&v){if(!v)v=t;}
    bool observe(int st,int k,A b){
        int x=3408+k%W,h=2912-k/W%Y;
        if(x<3524)return true; // take final return
        if(x>=3815){
            int H=1000*h+max(0,2*int(b.cred)-1000);
            note(exit);n++;
            if(st)east=max(east,H);else west=max(west,H);
            return true;
        }
        if(h>=2900)note(guard);
        if(x>=3565&&h>=2752)note(ridge);
        if(x>=3625&&h<=2730)note(low);
        if(x>=3669)note(corner);
        if(x>=3741)note(ledge);
        if(!st){
            if(t>=49&&(x<3625||(h>=2760&&x<=3668)))return true;
            peak=max(peak,h);lane=max(lane,x);speed=max(speed,max(int(b.r),int(b.sr)));
            if(x>=3625&&h<=2730)peakX=max(peakX,x);
        }
        return false;
    }
}o;
static bool hit(int st,int key,A p){return o.observe(st,key,p);}
static bool margin(int,int){return false;}
static void eastern(int,int,int,int){}
static void bump(int){o.note(o.guard);}
static void source(Game&g,int a,int b,int r){
    for(int x=a;x<=b;x++)for(int f=12;f<=247;f++){
        int i=x-3408;
        if(g.at(i,f).inside)continue;
        for(int q=0;q<=78;q++){
            if(q>=53&&q<59)continue;
            A p{};p.r=r;p.l=INF;p.saveR(r);p.saveL(INF);
            p.rx=p.lx=p.cred=p.down=1000;
            p.clk=normal(q)?12:17+age(q);p.attack=p.hot=p.late=22;p.lease=12;p.grace=5;
            if(q<2)p.fall=240;
            if(q==2||up(q)||(stuck(q)&&q<69))p.clearWall();
            if(up(q)||(stuck(q)&&q<69))p.r=p.l=0;
            auto put=[&](){g.start.add(adr(i,f,q),p);o.slots++;};put();
            if(flat(q)){
                p.leg=1;p.fall=170;put();
                p.leg=2;p.r=p.l=0;p.clearWall();p.fall=240;put();
            }
        }
    }
}
int main(int argc,char**argv){
    require(argc==4,"map calendar horizon");
    ifstream f(argv[1]);Map w;w.read(f);ifstream cal(argv[2]);int n=atoi(argv[3]);
    auto a=make_unique<Game>(w,n,32|131072|8388608);auto&e=*a;
    e.prepared.stage=1;e.swept.stage=2;e.tick=37;
    e.start.exact=e.prepared.exact=e.swept.exact=true;
    while(o.t<n){
        o.t++;o.lane=o.peak=o.n=o.east=o.west=o.peakX=o.slots=o.speed=0;
        e.advance();
        if(o.t<=49){
            int d,u,x,h;cal>>d>>u>>x>>h;require(d==o.t&&cal.good(),"ledger");
            if(u)source(e,3524,x,u);
            source(e,3524,h,391);
        }
        cout<<o.t<<' '<<o.guard<<' '<<o.ridge<<' '<<o.low<<' '<<o.corner<<' '<<o.ledge<<' '<<o.exit<<' '
            <<o.n<<' '<<o.east<<' '<<o.west<<' '<<o.lane<<' '<<o.peak<<' '<<o.peakX<<' '<<o.speed<<' '
            <<o.slots<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<endl;
    }
}
~~~~~~

<a id="src-wake-py"></a>
## wake.py

[回到本节](README.md)

~~~~~~python
"""Pressure after the low falling block first matters. No initial y restriction."""
from base12 import *
def radii():
    # Optional +5 extra corrections, both bodies, both vertical directions.
    _,r,a,F=atlas()
    F=F|box(3520,-2888,24,40)|box(3592,-2848,24,32)
    corr=set()
    for x in range(3524,3631):
        for y in range(-2900,-2660):
            for h in (6,11):
                if box(x-4,y-h,8,h)&F:continue
                for d in (-1,1):
                    if box(x-4,y-h+d,8,h)&F:
                        for i in range(1,6):
                            if not box(x+i-4,y-h+d,8,h)&F:
                                corr.add((x,x+i));break
    lim=[3528]
    for t in range(13):
        c=lim[-1]+6
        lim.append(max([c]+[z for k,z in corr if k<=c]))
    need(lim[-1]<3625,'pointer hits gate')
    return lim,sorted(map(list,corr))
def pilot(cap=967):
    lim,_=radii()
    result=[]
    for t in range(38,50):
        u=lim[min(13,t-34)]
        v=(1201*cap+999)//1000+(t-38)*60
        end=3523+(v+59)//60+8
        result.append([t,v,end,u])
    return result
def current(n,tag,cal,write):
    with tempfile.TemporaryDirectory(dir=Z12)as t:
        d=Path(t)
        b,r,s=build(d,cold(),western(),source('wake.cpp'))
        f=d/'ledger';f.write_bytes((''.join(' '.join(map(str,x))+'\n' for x in cal)).encode())
        start=time.monotonic()
        try:txt=wsl(b,r,f,str(n),timeout=531)
        except subprocess.CalledProcessError as e:print(e.stderr[:320]);raise
        rows=[list(map(int,k.split()))for k in txt.splitlines()]
        v=dict(src=s+[sh(f)],kind=tag,calendar=cal,rows=rows)
        dest=Z12/('wake-'+tag+'.json')
        if write or dest.exists():record(dest,v,write)
        print(tag,len(rows),rows[-1],round(time.monotonic()-start,1),flush=True)
        print([(u[0],*u[8:11])for u in rows if u[7]or u[0]<49],flush=True)
        return v
def first():
    return max(next(r[18]for r in read(Z12/('stone-'+lane+'-64.json'))['rows']if r[0]==37) for lane in ('A','S'))
if __name__=='__main__':
    tag=sys.argv[2]
    current(int(sys.argv[1]),tag,pilot(first())if tag=='full'else pilot(),'--write'in sys.argv)
~~~~~~

<a id="src-west-cpp"></a>
## west.cpp

[回到本节](README.md)

~~~~~~cpp
#include "t.inc"
struct Info{
    int t=0,arm=0,high=0,guard=0,lip=0,stone=0,low=0,corner=0,broad=0,exit=0;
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
    ifstream f(argv[1]);Map w;w.read(f);char l=*argv[2];int n=atoi(argv[3]);
    require(w.room==1&&w.bx==3408&&w.by==-2912&&n<=90,"region");
    auto a=make_unique<Game>(w,n,32);auto& e=*a;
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
        require(l=='A'||l=='I',"lane");b.attack=18;
        if(l=='I'){b.saveR(INF);b.saveL(INF);}
        for(int x=w.left;x<=w.right;x++)e.start.add(adr(x,227,36),b);
    }
    while(o.t<n){
        o.t++;o.n=o.east=o.west=o.peak=o.side=o.hold=o.opening=o.lane=o.speed=o.maxH=0;
        e.advance();
        cout<<o.t<<' '<<o.arm<<' '<<o.high<<' '<<o.broad<<' '<<o.guard<<' '<<o.lip<<' '
            <<o.stone<<' '<<o.low<<' '<<o.corner<<' '<<o.exit<<' '<<o.n<<' '<<o.east<<' '
            <<o.west<<' '<<o.peak<<' '<<o.side<<' '<<o.hold<<' '<<o.opening<<' '<<o.lane<<' '
            <<o.speed<<' '<<o.maxH<<' '<<e.rows<<' '<<e.start.arc<<' '<<e.start.list.size()<<endl;
    }
}
~~~~~~
