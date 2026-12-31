"""Cantor: geometric checks, time translations and the final seven-pixel obstruction."""
from __future__ import annotations

from collections import Counter
import re

from . import cantor, cantor_code as code, dove, weir
from .flight_motion import hi, lo as body_lift
from .store import require


def wiggles(x, y, target, open_at):
    for base in (y,target):
        for dx in range(4):
            for dy in range(6):
                if dx or dy:
                    for sx in (1,-1):
                        for sy in (1,-1):
                            p = (x+sx*dx, base+sy*dy)
                            if open_at(*p):
                                return p
    return None


def clear(grid, x, y, height):
    return not any(grid[i][j]=="1" for i in range((y-height+24)//8,(y+23)//8+1)
                   for j in range((x+20)//8,(x+27)//8+1))


def motor():
    # Any outcome in either of the two possible post-crush body sizes.
    # This is NOT an assertion that every short try follows the same branch.
    grid = code.board("wall").decode("ascii").splitlines()[9:]
    trip = re.findall(r"\{120, (\d+), 0, \d+\}",code.motion("wall"))
    # The upper envelope rounds phase 27 up, but the actual 67.485...
    # (Cistern, MOVE) rounds DOWN. Never use the relaxed envelope as geometry.
    require([(i,u,v) for i,(u,v) in enumerate(zip(body_lift,hi)) if u!=v]==
            [(27,67,68)], "Cantor phase distinction")
    heights = [280-x for x in body_lift]
    require([int(t) for t in trip]==heights and len(heights)==31, "Cantor car dates")
    count = Counter()
    pushed = 0
    for day,(old,new) in enumerate(zip(heights,heights[1:]),9):
        for x in range(117,156):
            for y in range(new+1,old+1):
                for h in (6,11):
                    if not clear(grid,x,y,h):
                        continue
                    top = y
                    while top>new and clear(grid,x,top-1,h):
                        top -= 1
                    if top==new:
                        continue
                    pushed += 1
                    for size in range(6,h+1,5):
                        def legal(i,j):
                            on_car = 117<=i<=155 and new<j<new+16+size
                            return not on_car and clear(grid,i,j,size)
                        if legal(x,top):
                            p = (x,top)
                        elif legal(x,new):
                            p = (x,new)
                        else:
                            p = wiggles(x,top,new,legal)
                        require(p is None or new<=p[1]<=top+5 and abs(x-p[0])<=3,
                                "Cantor overshoot")
                        count[day,p[1]-new if p else None] += 1
    require(pushed==70 and count=={(28,0):40,(28,3):12,(28,None):4,
                                   (29,0):18,(29,2):18,(29,None):6}, "Cantor jam")
    return pushed,sum(count.values()),count[28,None]+count[29,None]


def late():
    # Verify the two originally priced limits and translate the unpowered
    # envelope by four; ride ages still use the actual start of motion.
    old = dove.calendar(dove.certificate("dovetail5"))
    grade = list(map(int,dove.fees().split()))
    moves = [0]*12
    for time in range(121):
        total = max(3000*(time-j)+1001*min(time-j,10*j+10) for j in range(time+1))
        require(max(moves)<=total, "Cantor cold budget")
        moves = [moves[11]]+[moves[i]+(4001 if i<10 else 3000) for i in range(11)]
        moves[11] = max(moves[11],moves[0]+3000)
    # First low pass after a late stand on the west side.
    tariff = dove.shelf(240,8,36)
    for t in range(65,101):
        for k,u in enumerate(tariff["inc"],t):
            v = max(160,290-14*(k-61),185-14*max(0,k-t-10))
            require(u>=(v*1000+59)//60+1,"Cantor cooled speed")
    require(100-66<36 and 100<101,"Cantor away before return")
    for n,limit,gap,day,volume in old:
        horizon,first = n+4,limit+4
        require(horizon-first==74 and (horizon,first) in ((120,46),(94,20)),
                "Cantor translated bounds")
        cost,minimum = min((grade[horizon-t+1]-1000*(760+hi[min(30,t-first-7)]),t)
                           for t in range(first+8,horizon+1))
        require((cost,minimum)==(gap,day+4) and gap==12940,"Cantor late clearance")
        count = 0
        for t in range(first,horizon+1):
            shift = t-13
            require(horizon-shift<=87,"Cantor Stair extension")
            for j in range(t+8,horizon+1):
                for i in range(1,min(30,j-t-7)+1):
                    require(j-shift>=20+i and horizon-j==horizon-shift-(j-shift),
                            "Cantor final direct contact")
                    count += 1
        require(count==volume, "Cantor phase range")
    # The accelerated history is rejected at the very same relative dates.
    return min(x[2] for x in old),tariff["cost"]


def hot(b):
    def decode(u):
        return (u%512,1040-((u>>9)&511),(u>>18)&127,u>>25)
    return {t:[decode(u) for u in row[1:]]
            for t,row in enumerate(cantor.pages(b,100,16000000),1)}


def origin(tables):
    # Normal room 5 cold grid uses y=960-g. Day 0 is NOT in any stamp file.
    p = cantor.pages(tables["root2"],19,8000000)
    for i,lo in enumerate((64,62,63,65,68)):
        a = [(x%512,960-(x>>9&255),x>>17) for x in p[i][1:]]
        require(a and min(x for x,y,c in a)==lo and max(x for x,y,c in a)<=68
                and all(c in (0,73) and 741<y<754 for x,y,c in a),"Cantor first five")
    require(130*166667<21670000 and 100*166667+5000000<25000000,"Cantor short exit")
    return 20


def focus(tables):
    # All possible cheap solutions have to appear in each such projection.
    car = hot(tables["car"])
    for i in range(39,46):
        require(car[i] and all(h==848+4*(i-39) and k==0 and c==1
                               for x,h,k,c in car[i]),"Cantor flight")
    require(car[39]==[(180,848,0,1)] and car[45]==[(204,872,0,1)], "Cantor pillars")
    pin = hot(tables["needle"])
    require(pin[25]==[(116,793,0,1)], "Cantor western contact")
    require(pin[27] and all(122<=x<=123 and 796<=g<=797 and k==2 and c==0
                            for x,g,k,c in pin[27]),"Cantor launch")
    for i,lo,hi_x in ((28,126,134),(29,133,141),(30,140,148),(31,147,148),(32,148,148)):
        require(pin[i] and all(k==23+i-28 and c==0 and lo<=x<=hi_x
                               and g==760+hi[i-8] for x,g,k,c in pin[i]),
                "Cantor horizontal dates")
    require({i:set(pin[i]) for i in (33,34,35)}=={
        33:{(148,g,0,1) for g in range(819,822)},
        34:{(148,g,0,1) for g in range(823,828)},
        35:{(155,g,0,1) for g in range(828,832)}}, "Cantor interruption")
    require(not any(pin[t] for t in range(36,101)) and
            [760+body_lift[t-8] for t in range(30,37)]==[807,811,815,819,823,827,832],
            "Cantor witness prefix")
    return len(pin[25]),len(pin[35])


def lip():
    grid = code.board("wall").decode("ascii").splitlines()[9:]
    for g in range(804,815):
        for x in range(133,149):
            require(clear(grid,x,1040-g,11),"Cantor rider follow")
    for g in range(815,824):
        for h in (6,11):
            require(clear(grid,148,1040-g,h) and not clear(grid,149,1040-g,h),
                    "Cantor right face")
    for g in range(824,837):
        for x in range(148,165):
            require(clear(grid,x,1040-g,11),"Cantor straight exit")
    for x in range(150,161):
        require(clear(grid,x,1040-832,11),"Cantor wall jump")
    # dt is greater than 1/60 by enough to survive rounding the product.
    require(450*4473933>7.5*2**28+2**9 and
            450000-4333<448000,"Cantor last horizontal")
    return 448


def pair(tables):
    t = origin(tables)
    require(lip()==448,"Cantor passage")
    require(cantor.STATIC["east"][1]+35==120 and cantor.STATIC["spare"][1]+35==94,
            "Cantor cold timetable")
    # Head (A): fresh crossing still needs the attack. Other (W): discount four.
    early_lo,_,early_n = cantor.COHORTS["early"][:3]
    n = t+early_n-early_lo
    require(n==120 and t==20,"Cantor active width")
    # Discount 5 on a 100-read horizon and the same alert for A on the last five.
    early_a,early_w = n+1,n-5+1
    first = 120-38
    static_a,static_w = first+10+29,first+35
    require([static_a,static_w]==[121,117],"Cantor cold exit")
    bypass = (118+4+39,118+19+24,118+28+14,146+14,5*37-2)
    require(min(bypass)==160 and 903+13*5<1019,"Cantor detour")
    base = min(120,26+94)
    a = min(early_a+40,static_a+40,base+1+40,*bypass)
    w = min(early_w+40,static_w+40,base-3+40,*bypass)
    require((a,w)==(160,156),"Cantor handoff")
    return a,w


def socket(fees):
    a,w = fees
    dates = weir.DATES
    require(weir.price(dates)==[320,320,323],"Cantor later handoff")
    costs = [a+dates["A"]+1+40,w+dates["W"]+1+40,min(a,w)+170]
    require(costs==[323,323,326],"Cantor total")
    return min(costs)


def bill(old,amount):
    require([old[k] for k in ("first5","firstK","first9","lower","west","upper")]==
            [638,958,1735,2700,2748,2887] and amount==323,"Cantor prior")
    updated = dict(old)
    for k in ("firstK","first9","lower","west"):
        updated[k] += amount-(old["firstK"]-old["first5"])
    return dict(updated,ms=17*updated["lower"],westMs=17*updated["west"],
                gap=old["upper"]-updated["lower"])
