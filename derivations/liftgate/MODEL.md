# liftgate · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

- [lift.py](#src-lift-py)

<a id="src-lift-py"></a>
## lift.py

[回到本节](README.md)

~~~~~~python
"""Inverse resource audit at the actual 12a -> end socket. No live game.
We do NOT add the best car displacement to its separately highest position."""
import functools,json,math,subprocess,sys
from fractions import Fraction as Q
from pathlib import Path
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'optimality/gateway'))
from mapaudit import KB,atlas,read,sh,need
from gategeom import f32,cells
from graph import Arena
G=ROOT/'optimality/gateway'
def side_cut(rs,F):
    a,b=rs['12z'],rs['12a'];data=[a[k] for k in ('x','y','width','height')]
    need(data==[3088,-3008,320,200] and b['x']==3824,'different upper west exit')
    need(not any(e['type'] in ('fallingBlock','zipMover','spring','cassetteBlock','cassette') for e in a['entities']),
         'unpriced west pusher')
    # whole source body must be vertically inside when it takes a side exit.
    # In the upper component at most 5 body + 6 slat snap +1 slat drift up;
    # at most 5 integration + 4 side-corner + 3 floor snap down. At any point
    # of that same update foot >= -3002 - 12 and < -2808 + 12.
    ys=range(-3015,-2795)
    need(all(cells(x,y) in F for x in range(3816,3824) for y in ys),'missing separating wall')
    # floor X just west of the wall <=3812, while right lookup needs X>=3816.
    raw=Arena(rs,{'11'});incoming=sorted(n for n in rs if n!='end' and
        any(nn=='12a' for nn,k,v in raw.portals(n,raw.lo(n))))
    need(incoming==['12','12z'],'audit incoming modes again')
    return dict(fromRoom='12z',wall=[3816,ys[0],8,len(ys)],largestPossibleWestFloorX=3812,
                requiredCenterAtLeast=3816,rawCandidates=incoming,firstEndLast12aSource='12',
                otherRecovery='same-room spawn',entryFootAtLeast=rs['12']['y'])
def stroke():
    # Same verified sampling as gateway/zipmotion: interval of integer Y for
    # every actual at, not an unconstrained maximum acceleration extrapolation.
    cp=subprocess.run(['pwsh','-NoProfile','-File',str(G/'zipaudit.ps1')],capture_output=True,text=True,
                      check=True,timeout=20)
    phase=[];dims=[]
    for rate,a,b in ((2.,-2840,-2904),(.5,-2904,-2840)):
        rows=[r for r in json.loads(cp.stdout) if r['s']==rate];qs=[]
        for r in rows:
            y=Q(a)+Q(r['e'])*(b-a);drift=Q(1,64)
            qs.append(list(range(math.ceil(y-Q(1,2)-drift),math.floor(y+Q(1,2)+drift)+1)))
        dims.append(len(qs));phase+=qs+[qs[-1]]*28
    need(dims==[31,121],'different unit-rate zip phases')
    # At most 11 distinct player updates for the short-clock hypothesis;
    # include 14 normal scene updates. Each value can be held for longer.
    # A skip of tracked reads cannot collect more than total upward variation.
    L=len(phase);ext=phase+phase[:16];bound=-999;carry=0;warp=0
    for i in range(L):
        for ys in phase[i]:
            hold={ys:0}
            for k in range(15):
                for y,v in hold.items():
                    # Total possible upward travel minus start-to-highest.
                    bound=max(bound,v-(ys+2904));warp=max(warp,v)
                    if k<=2:carry=max(carry,abs(ys-y))
                hold={z:max(v+max(y-z,0) for y,v in hold.items()) for z in ext[i+k+1]}
    need(bound<=0 and carry<=7 and warp<=64,('stroke allowance changed',bound,carry,warp))
    return dict(samples=dims,sceneHorizon=14,lowerBoundRestTicks=28,worstExcessBeyondRemainingStroke=bound,
                staleReadMax=carry,maxShortUpwardVariation=warp)
def merged_snap_bands(rs):
    r=rs['12a'];ys=sorted(set(e['y'] for e in r['entities'] if e['type']=='jumpThru'))
    spans=[]
    for y in ys:
        a,b=y-1,y+6
        if spans and a<=spans[-1][1]:spans[-1][1]=max(b,spans[-1][1])
        else:spans.append([a,b])
    return spans
def H(y,spans):return y-sum(max(0,min(y,b)-a) for a,b in spans)
def proof(rs,F):
    side=side_cut(rs,F);car=stroke();spans=merged_snap_bands(rs)
    # Last eligible touch may be a moving carrier (including a WJ lift read
    # or a ClimbHop pointer acquisition), a push/spring, or loading the room.
    # Every actual new nonzero lift is covered. Count even ineligible contacts.
    parents={'side/reset':-2912,'horizontal zip':-2816-12-64-7,'spring':-2736-64-12-64-7}
    low=min(H(y,spans) for y in parents.values());carcase=[]
    for t in range(-2904,-2839):
        # q(t-12) minus all UP displacement still available to the remembered
        # zip, plus one stale read. The two terms must use the SAME car height.
        h=H(t-12,spans)-(t+2904)-7
        carcase.append(h)
    low=min(low,min(carcase))
    target=Q(-6037,2) # strict F< -3018.5 is necessary even standing
    gap=low-H(target,spans);n=11
    need(gap>6*n,'a live old lift is not yet excluded')
    ttl=f32(.16);trace=[ttl]
    while ttl>0:
        ttl=f32(ttl-f32(.0166667));trace.append(ttl)
    need(len(trace)-1==10,'unexpected lift lifetime')
    return dict(side=side,stroke=car,freeSnapBands=spans,otherSeedLower=parents,
                worstVirtualCarFoot=-2923,afterReservingCarH=low,entryLimitTwice=int(2*target),
                mandatoryHGainStrictlyGreaterTwice=int(2*gap),elevenLooseGain=6*n,
                minTouchedPlayerUpdates=n+1,completeLeaseDecrementsBeforeEntryAtLeast=n-1,
                nativeFloatCountdown=trace)

def terminal():
    prices={}
    for early,cap in (('arbitraryOldAttack',3),('noOldWallbounce',2)):
        ys=[-3033]
        while ys[-1]>-3080:
            k=len(ys);y=ys[-1]
            if k<=11:
                # No fresh dash yet, old WBs either allowed or excluded.
                y=min(y,max(-3049,y-1))-cap
            else:
                # Permit horizontal slat align + drift, even without dash
                # inventory, but these cannot end above the actual board.
                y=min(y,max(-3050,y-7))-5
            ys.append(y)
        prices[early]=dict(optimisticMinimumFoot=ys,lower=len(ys)-1)
    return prices
~~~~~~
