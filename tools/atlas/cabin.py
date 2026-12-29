"""Clock and geometry prerequisites for the ordinary first 11 East visit."""
from __future__ import annotations

from fractions import Fraction
from . import bell11
from .store import require
from .receiver import ease, f


def neck(packages):
    fits = bell11.clear(bell11.stage(packages))
    def air(x,y,h):
        return fits(x+3408,2696-y,h)
    # Two walls, even after a five-pixel correction. Positive y points down.
    walls = [(x,y,h) for lo in (271,317) for x in range(lo,lo+5)
             for y in range(250,281) for h in (6,11)]
    require(not any(air(*p) for p in walls),"Vault wall gap")
    all_in = [(x,y,h) for x in range(300,317) for y in range(250,281) for h in (6,11)]
    # Do not use the tempting but false statement that this whole tube is free.
    b = [p for p in all_in if not air(*p)]
    require(b==[(x,250,11) for x in range(309,317)],"Vault high corner")
    pos = [(x,y,h) for y in range(265,276) for x in range(276,317)
           for h in (6,11) if air(x,y,h)]
    require(len(pos)==17*11*2 and min(x for x,y,h in pos)==300,"Vault ascent")
    require(275-2*5>264 and 275-5*5==250 and 264+2*6<280,
            "Vault initial reads")
    return [len(walls),len(b),len(pos)]


def words(adj):
    # Last free reset is allowed immediately: don't debit the initial
    # six actions to that case. From 1 there is no short walk to 12.
    from collections import deque
    q = deque([(("11:E",),0)])
    short = []
    while q:
        path,n = q.popleft()
        for k in adj[path[-1]]:
            if k=="12":
                short.append((path,n))
            elif k=="1":
                if path[-1]!="1":
                    q.append((path+(k,),n))
            elif n<3:
                q.append((path+(k,),n+1))
    require(sorted(short)==[(("11:E",),0),(("11:E","10a","11:E"),2),
                            (("11:E","9b","10a","11:E"),3)],"Vault short returns")
    return short


def visit(packages):
    # Keep the fully enlarged graph, including the free return to 1.
    shapes = neck(packages)
    adj = bell11.doc("data/doors.json")["chambers"]
    words(adj)
    old = bell11.back(adj,bell11.motor())
    require(old==[139,139,142] and 34<41,"Vault cold visit")
    # Old: 28+80+31, 80+59, 3*37+31. Move the split to 34,
    # and do not discard the first six body updates in the other cases.
    return shapes,[34+80+31,6+80+59,6+3*37+31,4*37]


def delay():
    # The parking wait already allowed the return as early as d=68.
    # A possible subpixel motion is not a one-pixel push.
    dt = Fraction(bell11.DT)
    step = dt/2
    require(0<step<Fraction(834,100000),"Vault step")
    # Bracket the first six arguments of 1 - cos(theta), in radians.
    # The 0.001 px output tolerance covers binary32 interpolation as
    # well as reduction, trigonometry and arithmetic. See the source notes.
    price = []
    at = 0.
    for i in range(7):
        lo,hi = Fraction(1308*i,100000),Fraction(1310*i,100000)
        angle,amount = ease(at)
        require(lo<=Fraction(angle)<=hi,"Vault return angle")
        a,b = lo*lo/2-lo**4/24,hi*hi/2
        # Thousandths, outward rounded with an additional unit.
        r = [int(64000*a)-1,int(64000*b)+2]
        require(r[1]<500 and (not price or r[0]>price[-1][1]),"Vault early motion")
        actual = (f(-2624+f(64*amount)), f(f(-2624*f(1-amount))+f(-2560*amount)))
        require(all(r[0] <= 1000*(Fraction(x)+2624) <= r[1] for x in actual),
                "Vault return position")
        price.append(r)
        at = f(at+f(.5*bell11.DT))
    return price


def late(cost,cut):
    # cut is the precise cap used by the concrete check; an overshoot raises
    # an alarm. The same-day comparison comes after the last safe movement.
    d = max(0,cost-73-10)
    require(d<=10 and 1950<=cut<30000,"Vault late range")
    for k in range(1,d+1):
        require(148*k*(2*cut+246*(k+1)) < (302-44-8*k)*72000,
                "Vault late clearance")
    return d
