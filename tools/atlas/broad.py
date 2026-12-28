"""Broad clocks for the paths that cannot claim the ordinary late prices.

This is the pre-1st-12 and fractional-position argument, not the integer
controller that issues 179/305/47. Distances in 0.001 px. Positive is UP.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import ceil

from . import bell11, crest, needle, return12
from .chain import certificate, doc
from .stone12 import calY
from .store import manifests, require
from .timebase import DT, count, camera


class Board:
    def __init__(self, pack):
        self.data = bell11.stage(pack)
        self.overlap = []

        def add(cells):
            seen = 0
            for pos, value in cells.items():
                if pos in self.data:
                    require(self.data[pos] == value, "inconsistent foreground")
                    seen += 1
                else:
                    self.data[pos] = value
            self.overlap.append(seen)

        def expand(x, y, width, lines):
            require(all(0 <= t < 1 << width for t in lines), "mask width")
            add({(x+i, y+j): (word >> i) & 1 for j, word in enumerate(lines)
                 for i in range(width)})

        w = certificate("forkcut")["room11"]
        expand(*w["tileOrigin"], w["width"],
               [(1 << w["width"])-1-a for a in w["airRows"]])
        expand(422, -370, 62, return12.board())
        add(needle.atlas())
        end = doc("data/crest.json")["obstacles"]
        expand(*end["start"], end["width"], end["rows"])
        require(len(self.data) == 10119, "incomplete broad chart")

    def body(self, x, y, h=6):
        return self.rect(x-4, y-h, 8, h)

    def rect(self, x, y, w, h):
        cells = [(i, j) for i in range(x//8, (x+w-1)//8+1)
                 for j in range(y//8, (y+h-1)//8+1)]
        require(cells and all(k in self.data for k in cells), "unknown tile")
        return {k for k in cells if self.data[k]}

    def filled(self, x, y, w, h):
        return len(self.rect(x,y,w,h)) == ((x+w-1)//8-x//8+1)*((y+h-1)//8-y//8+1)


def passages(g):
    seams = [
        (3629,3651,-2583,-2396), (3549,3651,-2583,-2563),
        (3549,3571,-2615,-2563), (3453,3467,-2685,-2619), (3453,3756,-2674,-2674),
        (3565,3579,-2751,-2664), (3625,3668,-2759,-2747),
        (3625,3635,-2759,-2731), (3669,3675,-2930,-2747), (3813,3835,-2930,-2787)]
    data = certificate("ridge")["terrain"]
    require(data["sealed"] == [list(a) for a in seams], "seams")
    checked = 0
    for a,b,c,d in seams:
        require(b-a+1>5 and all(g.body(x,y) for x in range(a,b+1) for y in range(c,d+1)),
                f"bypass {a} {c}")
        checked += (b-a+1)*(d-c+1)
    require(g.filled(3456,-2688,368,16) and g.filled(3488,-2928,344,16), "roof or floor")
    require(data["shafts"] == [[3726,-2637,26,117],[3728,-2520,24,5],
                              [4094,-2917,34,109],[3840,-2830,94,54]] and
            all(not g.rect(*area) for area in data["shafts"]) and
            g.rect(3726,-2637,26,122) == {(465,-315)} and
            data["corner"] == [3720,-2520] and g.filled(3752,-2637,8,122)
            and g.filled(4128,-2917,8,109), "extra push or grip blockage")
    ledges = set()
    for x in range(3565,3669):
        for y in range(-2755,-2730):
            for h in (6,11):
                if g.body(x,y,h):
                    continue
                for d in range(1,4):
                    if g.body(x,y+d,h):
                        ledges.add(y+d-1)
                        break
    require(data["floors"] == sorted(ledges) == [-2752,-2744], "unexpected downward snap")
    require(-2792-1-11 > -2808 and 3592+24+4+3 < 3625, "drop separation")
    return checked


def fixtures():
    z = certificate("ridge")["terrain"]["moving"]
    require(z["zipMover"][:2] == certificate("spout")["geometry"]["vehicles"] and
            z["zipMover"][2:] == certificate("lock12")["lateRoom"][:2] and
            z["zipMover"] == [[3360,-2504,24,24,[3416,-2504]],
            [3736,-2560,16,32,[3736,-2624]],[3840,-2816,16,24,[3896,-2816]],
            [4104,-2840,24,32,[4104,-2904]]], "rail bodies")
    require(z["spring"] == [[3672,-2456,0,0],[3872,-2736,0,0]] and
            z["crumbleBlock"] == [[3656,-2616,40,0]] and z["fallingBlock"] ==
            [[3496,-2784,16,24],[3520,-2888,24,40],[3592,-2848,24,32]], "fixed helpers")
    require([p[:3] for p in z["jumpThru"]] == [[3392,-2432,24],[3432,-2696,24],
            [3512,-2808,8],[3704,-2432,24],[3728,-2712,16]] + doc("data/crest.json")["boards"]
            and set(-p[1] for p in z["jumpThru"] if -p[1]>=2900) == set(TOPS), "slat list")
    return12.bodies()


def clocks():
    timers = [len(count(d,down=True))-1 for d in (Q(1,10),Q(4,25),Q(1,5),Q(1,2))]
    require(timers == [6,10,12,30], "wait order")
    for speed, limit in [(240,4001),(160,3000),(185,3170),(290,5000),(40,1000)]:
        u = speed*DT+Q(1,2**18)
        v = int(u)
        require((v+min(1,2*(u-v)))*1000 <= limit, "rise rounding")
    # Worst retained pointer across one room only, not a chapter velocity cap.
    x = 325*Q(1201,1000)**2
    main = ceil(x*DT+Q(1,1000))
    reach = 3730-(timers[2]+1)*(main+10)
    carrier = calY(64)
    rail = carrier["high"]
    require(rail == carrier["low"] and [[p] for p in rail] ==
            certificate("shaftgate")["winch"]["firstCarReads"], "rounded vertical rail")
    require(dict(dt=float(DT),waits=timers,rail=rail,trackerXMin=reach,
                 trackerSpeedCeil=ceil(x),trackerMain=main) == certificate("ridge")["clock"]
            and reach>3467 and rail == bell11.motor()["high"], "pointer bound")
    return tuple(rail)


TOPS = (2944,2976,2984,2992)


def boards(h):
    z = h
    for s in TOPS:
        v = 1000*s
        if h >= v-19000:
            z = max(z, min(h+1000,v+2000))
        if h >= v-7000:
            z = max(z, min(h+7000,v+2000))
    return z


def rebound(h):
    return max(h,2464000) if h>=2445000 else h


def after_move(east, h, t, moving):
    if east:
        return rebound(rebound(h)+(5000 if moving else 3170 if t<=11 else 4001))
    return boards(h)+(5000 if moving else 4001)


def lift(east, rail, h, t, i, j):
    dist = 1000*(rail[j]-rail[i])
    top = ((2560 if east else 2840)+rail[j]+2)*1000
    # Second supply can be the delayed movement of the same solid. It
    # cannot receive a different or future phase's displacement.
    z = max(h,min(h+dist,top)) + dist
    return after_move(east,z,t,j>0)


def options(day,k):
    return range(1+min(30,max(0,day-k-3)))


@lru_cache(maxsize=128)
def ascent(east, start, rail):
    goal = 2616000 if east else 3018000
    threshold = (2517 if east else 2797)*1000
    h,k = start,0
    while h < threshold:
        k += 1
        require(k<30,"trigger missed")
        h = after_move(east,h,k,False)
    states = {0:start}
    log = []
    for t in range(1,55):
        nxt = {}
        for j in options(t,k):
            by = [lift(east,rail,u,t,i,j) for i,u in states.items() if i<=j<=i+2]
            nxt[j] = max(by)
        states = nxt
        highest = max(states.values())
        log.append([t,max(states),-highest])
        if highest >= goal:
            require(t>1 and t+3<58, "return phase needed")
            return k,t,log
    raise ValueError("no early envelope")


def price_before(east, rail, t, i, j, target):
    """Algebraic inverse of one monotone edge; no call to forward search."""
    if east:
        def release(h):
            return min(h,2445000) if h<=2464000 else h
        need = release(release(target) - (5000 if j else 3170 if t<=11 else 4001))
    else:
        x = target - (5000 if j else 4001)
        pred = [x]
        for v in TOPS:
            if x <= v*1000+2000:
                pred.extend([max(x-1000,v*1000-19000),max(x-7000,v*1000-7000)])
        need = min(pred)
    diff = 1000*(rail[j]-rail[i])
    first = need-diff
    if first <= ((2560 if east else 2840)+rail[j]+2)*1000:
        first -= diff
    require(lift(east,rail,first-1,t,i,j)<target<=lift(east,rail,first,t,i,j),
            "inverse misses adjacent millipixel")
    return first


@lru_cache(maxsize=192)
def reverse(east, rail, k, n):
    goal = 2616000 if east else 3018000
    d = {j:goal for j in options(n,k)}
    checked = 0
    for t in range(n,0,-1):
        earlier = {}
        for i in options(t-1,k):
            arms = [price_before(east,rail,t,i,j,d[j]) for j in range(i,i+3) if j in d]
            earlier[i] = min(goal,min(arms))
            checked += len(arms)
        d = earlier
    return d[0], checked


def static_cut():
    # Ceiling over the first rise; then a separate downward potential.
    growth = [2698000]
    while growth[-1]<2752000:
        t = len(growth)
        growth.append(2698000+max(3000*t,33000+(t-12)*4001 if t>=12 else 0))
    trigger = next(t for t,x in enumerate(growth) if x >= 2749000)
    fall = [-2751000]
    while fall[-1] < -2730000:
        z = fall[-1]
        gains = [min(z+3000,(p+1)*1000) for p in (-2752,-2744) if z >= (p-3)*1000]
        fall.append(max([z,*gains])+4001)
    a,b = len(growth)-1,len(fall)-1
    # Give one whole read to both pieces. The earliest falling block
    # activation cannot move the column in this proof window.
    low = a+b-1
    require(low+3<trigger+12 and dict(firstRise=[-v for v in growth],earliestTrigger=trigger,
            up=a,descent=fall,drop=b,low=low)==certificate("ridge")["split"],"early dive")
    return low


def bands(rows):
    out = []
    for x,*z in rows:
        if out and out[-1][2:]==z:
            require(x==out[-1][1]+1,"noncontiguous foot")
            out[-1][1] = x
        else:
            out.append([x,x,*z])
    return out


def paired(rail):
    ledger = certificate("ridge")
    low = static_cut()
    trials = []
    prices = []
    sample = []
    for y in (0,*range(-2792,-2679)):
        east = y == 0
        start = 2434000 if east else max(2744,1-y)*1000
        k,n,h = ascent(east,start,rail)
        r, _ = reverse(east,rail,k,n-1)
        s, _ = reverse(east,rail,k,n)
        require(s<=start<r,"inverse height bracket")
        trials.append([y,k,n,-r,-start,-s])
        if east:
            require(2619000+10*5000 < 2674000 <= 2619000+11*5000, "upper lip")
            height11 = n + 11 - 1
            require(ledger["early"] == dict(sensor=k,body=n,before=h[-2][-1],at=h[-1][-1],
                     layers=h,whole=height11), "11 east allowance")
            continue
        # Use the SAME f both to sell the final rise and to initiate the
        # next rail. Never sum minima attained at two different heights.
        steps = max(0,((-y-2731)*1000+4000)//4001)
        sold = low + max(0,steps-1)
        require(start+4001*(k-1)<2797000<=start+4001*k, "sensor time")
        sample.append([y,h[-2][-1],h[-1][-1]])
        prices.append([y,sold,n,n+sold,k])
    best = min(p[3] for p in prices)
    l,r = [[v[i] for v in prices] for i in (1,2)]
    record = dict(priceBands=bands(prices),certificateBands=bands(sample),optimum=best,
                  argmin=[p[0] for p in prices if p[3]==best],independent=min(l)+min(r),
                  cheapest12=min(l),cheapest12a=min(r),most12=max(l),most12a=max(r))
    gap = min(y-x for _,_,_,x,y,_ in trials)
    require(ledger["side"] == record and len(prices)==113 and
            ledger["dual"]==dict(bounds=trials,tests=len(trials),worstMiss=gap),
            "shared-foot ledger")
    return height11, best, record, gap


def ending(g):
    # A fractional X can trigger once X>4076. Never require rounded
    # 4077 here. The integer-only 47 result is NOT used.
    d = doc("data/crest.json")
    crest.geometry(d)
    hold = crest.lift(d)
    require(hold[-1]>=10, "old mover still active")
    require(all(g.filled(*p) for p in ((3976,-3080,48,64),(3856,-3048,32,32),
                                       (3912,-3048,32,32))), "broken hill")
    for x in range(3844,4078):
        blocked = False
        for y in range(-3120,-3015):
            if g.body(x,y):
                blocked = True
                continue
            require(not blocked and not (any(g.body(x-d,y) for d in range(1,6)) and
                    any(g.body(x+d,y) for d in range(1,6))), "ceiling or squeeze")
    h = [3033000]
    for t in range(1,17):
        a = h[-1]
        drift = min(3049200,a+667) if t<12 else 3049200
        h.append(max(a,drift)+(2001 if t<12 else 2668 if t==12 else 4001))
    require(h[-1]+500<3080000, "summit reached before last sweep")
    require(4*(2668+667)+667+500<15000 and 5*(1751+667)+667+500<15000,
            "earlier emergence")
    rows = []
    for wb in range(1,12):
        x,start = (3908,5) if wb<=7 else (3972,7)
        chart = []
        for t in range(max(start+1,wb),18):
            u = 170+40*(t-wb)
            if t>=13:
                u = (1201*max(u,325+40*(t-13))+999)//1000
            x += (u*1667)//100000 + 1 + (5 if t>=13 else 0)
            chart.append([t,u,x])
        require(x<4076,"fractional finish")
        rows.append(dict(wb=wb,upper=chart))
    edge = max(z["upper"][-1][2] for z in rows)
    require(dict(noEarlyWB=[-z for z in h],afterWB=rows,maxWestColumn=edge,
                 paid=18)==certificate("returngate")["terminal"], "fractional end claim")
    return 18


def returns(rail, c):
    """A much wider release for FIRST A followed by a second visit pre-B."""
    # On the paid last unbroken stay in 11:E allow rider contact at
    # time zero, ignore the spring condition and always grant 6.
    shoulder = 2464000+18*6000+2*1000*rail[18+3-6]
    require(shoulder<2616000,"revisited 11 reaches ridge")
    east = min(19-2+c["camera"],2*c["broad"])
    # 12: even 6 pixels every read do not allow the first pillar by 8.
    require(2698+8*6<2752 and 2698+8*6<2749,"instant fall")
    # In 12a ignore the startup timer and top cap. Allow any monotone
    # phase sequence, two full copies of each displacement, and 6 per read.
    # The projected upper bound is monotone in initial and final heights.
    heights = {0:2793000}
    for t in range(1,19):
        new = {}
        for j in range(t+4):
            peak = max(h+2000*(rail[j]-rail[i]) for i,h in heights.items() if i<=j)
            new[j] = boards(peak)+6000
        heights = new
        require(max(new.values())<3018000, "unpaid warm re-entry")
    require(c["mask"]>=19, "cheap reset")
    via = min(9+19-4+2*c["camera"],3*c["broad"])
    older = certificate("returngate")["bill"]
    require(east==older["east11"] and via==older["from12ToEnd"], "return prices")
    return east,via,max(new.values())


def prices(g, c):
    poses = passages(g)
    fixtures()
    rail = clocks()
    left,both,record,delta = paired(rail)
    # The reset alternative starts the room's mechanisms again. Allow
    # arbitrary entrance height in each range even after local respawn.
    # 11:E needs 19 from its last spawn, 12 needs 9 and 12a needs 19.
    loose,broad,last = returns(rail,c)
    require(c["mask"]+19>=left and c["mask"]+9>=record["most12"]
            and c["mask"]+19>=record["most12a"], "mask insufficient")
    first = left-2+c["camera"]
    second = both-4+2*c["camera"]
    repeated = 2*c["broad"]+loose+broad
    direct = first+min(second,4*c["broad"])
    total = min(repeated,direct)
    end = ending(g)
    old = certificate("ridge")["bill"]
    require([first,second,total,end] == [old[x] for x in
            ("first11East","first12","throughEnd","end")],"broad A to D")
    return dict(overlap=g.overlap,seals=poses,margin=delta,rows=len(record["priceBands"]),
                shared=both,separate=record["independent"],revisitPeak=last,
                viaRepeat=repeated,through=total,finish=end)


def check():
    return prices(Board(manifests()),camera())


if __name__=="__main__":
    print(check())
