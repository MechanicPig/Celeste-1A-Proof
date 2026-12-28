"""Replay the non-ordinary arms and price each of the 54 histories separately.

Keep door cuts local. In particular, a missing lateral route before a
flight says nothing about a history that already launched the player.
"""
from itertools import product

from .. import doors
from . import broad, crystal10, key10, ports, west9
from .chain import certificate, chamber, doc, heights, hill
from .stone12 import calY
from .store import location, manifests, require, sha
from .timebase import camera, cassette

A,B,D,Z,E,W,U = "11:E","12","end","11z","10a","10","11:W"


def entries():
    name = "data/late-spawns.json"
    x = doc(name)
    g = certificate("gateway")["geometry"]
    require(sha(location(name).read_bytes()) ==
            "58b33da6a350099dd951c068386dd4c6422df83a121f69f15f0feb42a7696ea7" and
            (g["packSHA"],g["mapSHA"]) == (x["map"],x["anchor"]), "map version")
    h = x["rooms"]
    for k in ("11",B,"12a"):
        require(sorted(h[k]["types"]+h[k]["triggers"]) ==
                doc("data/crest.json")["predecessors"][k], "missing helper")
    require(h["12a"]["spawns"] == [[3832,-2720]] and h[D]["spawns"]==[[3896,-3048]]
            and h[Z]["spawns"]==[[3344,-2480]] and
            h[Z]["launch"]==[[3264,-2608,[[3112,-2560],[3328,-2504]]]], "late spawns")
    require(h[E]["types"] == ["jumpThru","refill","spikesRight","spikesUp"] and
            h[W]["types"] == ["crumbleBlock","jumpThru","spikesLeft","spikesRight","wire",
                              "zipMover"] and not h[W]["triggers"], "10/10a walls")
    require(h[W]["platforms"] == [["jumpThru",3576,-2208,24,0,[]],
            ["zipMover",3480,-2216,48,16,[[3480,-2264]]],
            ["crumbleBlock",3576,-2352,24,0,[]],["jumpThru",3488,-2360,32,0,[]]],
            "western supports")
    # Each difference of squared distances is affine in the query
    # point. A strict certificate at four corners covers the real box.
    for k,xx,yy,chosen in [("11",(3707,3725),(-2426,-2420),[3720,-2432]),
                           (B,(3435,3453),(-2692,-2683),[3440,-2696])]:
        require(chosen in h[k]["spawns"],"spawn not on map")
        for x,y in product(xx,yy):
            def sq(p):
                return (x-p[0])**2+(y-p[1])**2
            require(all(sq(chosen)<sq(p) for p in h[k]["spawns"] if p!=chosen), "spawn ambiguity")
    return h


def partition(g, h):
    # The east component of 11 is closed under all four one-cell moves.
    # Used ONLY before first B or Z. Keep A->Z on the general graph.
    x = certificate("forkcut")["room11"]
    left,top = x["tileOrigin"]
    e,w = x["eastRows"],x["westRows"]
    require(x["width"]==51 and len(e)==len(w)==39, "11 dimensions")
    air = [sum(1<<i for i in range(51) if not g.data[left+i,top+j]) for j in range(39)]
    require(air==x["airRows"] and sum(n.bit_count() for n in w)==454, "11 overlap")
    for group in (e,w):
        for j,v in enumerate(group):
            require(v & ~air[j] == 0 and (air[j] & (v<<1|v>>1) & ~v)==0, "lateral leak")
            for k in (j-1,j+1):
                require(not 0<=k<39 or not (v & air[k] & ~group[k]), "vertical leak")
    require(not any(a&b for a,b in zip(e,w)) and
            x["restart"]["east"]==[[3720,-2432]] and
            sorted(h["11"]["spawns"])==sorted(x["restart"]["east"]+x["restart"]["west"]),
            "incompatible components")
    columns = [8*(i+left) for row in e for i in range(51) if row>>i&1]
    east = dict(westmost=min(columns),tiles=len(columns),rows=len(e))
    require(east==certificate("lock12")["chamber"] and min(columns)>3352,"east bypass")
    # Actual source strip and restart are in the certified east component.
    require(all(e[y//8-top] >> (x//8-left) & 1 for x in range(3708,3725)
                for y in range(-2433,-2421)), "uncovered high spawn")
    return east


def curtain(g):
    # The low edge must return to 9b. Right-hand motion which was
    # already sold to a different later history does not pay this fee.
    checks = 0
    for y in range(-2416,-2183):
        for x in (*range(3670,3692), *range(3981,3996)):
            require(g.body(x,y), "side exit before Z")
            checks += 1
    require(checks==certificate("thimble")["geometry"]["walls"], "curtain size")
    for h,y in product((6,11),range(-2191,-2183)):
        openings = [x for x in range(3670,3996) if not g.body(x,y,h)]
        require(openings==list(range(3812,3829)) and
                all(not g.body(x,y+4,h) for x in openings), "bottom of 10a")
    return checks


def west_gate(g, phase):
    require(0<=phase<=56,"unknown car phase")
    for x,y in product(range(3382,3388), range(2467,2585)):
        moving = (x+4>3360+phase and x-4<3384+phase and y+6>2480 and y<2504)
        if not (moving or g.body(x,-y)):
            return x,y
    return None


def short_west(g,c):
    q = certificate("forkcut")["room11"]
    require(q["westHighestPossibleAir"]==-2584 and
            q["restart"]["west"]==[[3400,-2432],[3568,-2432]], "wrong west component")
    require(q["sourceRanges"][0]["floorX"] == [[3396,3412],[3580,3596]], "wrong inlet")
    aperture = min(x for x in range(3356,3669) for y in range(-2425,-2410)
                   if not g.body(x,y))
    require(aperture==3396,"entrance into left slot")
    # First motor date (10). Two additional reads and the larger
    # travel of a 64px car replace the actual 48px stroke.
    key10.delay()
    first = certificate("keystone")["barrier"]["earliestMotion"]
    rail = broad.clocks()
    days = 22
    step = days+2-first+1
    give = rail[step]+2
    cap = 2216+16+2*give+days*6+21
    old = certificate("thimble")["bill"]["westWall"]
    require(first==14 and 0<step<30 and (step,cap,aperture) ==
            (old["phase"],old["cap"],old["left"]) and cap<2411,"early western crest")
    # Second motor date (11:W). It is not enough for the car to have
    # moved: its current box must actually open the high passage.
    x = calY(56)
    require(x==certificate("spout")["motors"]["56"], "horizontal car")
    start = min(i for i in range(20) if 2434+6*i>=2470)
    wait = len(broad.count(broad.Q(1,10),down=True))-1
    index = 31-(start+wait+2)+1
    right = x["high"][index]
    for offset in range(right+1):
        require(west_gate(g,offset) is None, "west side open before 32")
    require(west_gate(g,x["high"][index+1]) == (3382,2480), "unresponsive positive probe")
    lip = sum(bool(g.body(x,-y)) for x in range(3356,3388) for y in range(2467,2480))
    _,fixed = ports.projection_input(doc("data/port-slices.json"))
    require(all((419,j) in fixed for j in range(-309,-299)) and 3388-3382>5 and
            2480-2466>5 and lip==416, "low escape")
    floor = min(c["rebuild"]+start,32)
    proof = dict(start=start,phase=index,ceiling=right,moving=(right+1)*6*118,
                 lip=lip,price=floor)
    require(proof==certificate("lock12")["westWall"], "car barrier")
    return min(c["mask"],days+1)+floor+2*c["camera"]


def cheap(g, start, end, horizon):
    # A free return must be accounted for first. Here a new trip
    # from 1 has a larger lower bound than the enumeration window.
    require(west9.distance(g, "1", (end,)) > horizon, "short zero-price reset")
    todo = [(start,)]
    out = []
    for word in todo:
        if word[-1]==end:
            out.append(word)
        elif len(word)<=horizon:
            todo.extend(word+(dest,) for dest in g[word[-1]] if dest!="1")
    return sorted(out,key=lambda v:(len(v),v))


def proper(g, start, end, penultimate):
    region = doors.reach(g,start,omit={end})
    require({p for p in region if end in g[p]}=={penultimate},
            f"out-of-order last visit {start}->{end}")


def cuts(g):
    # From a Z, even if B or A was visited earlier, the suffix to D
    # still has to pass E, A and B in that order.
    for u,v,k in [(Z,A,E),(Z,B,A),(A,B,A),(Z,D,"12a"),(B,D,"12a")]:
        proper(g,u,v,k)
    for k in (A,B):
        require(k not in g[k],"unpriced one-door repeat")
    require(cheap(g,A,B,2)==[(A,B)] and cheap(g,B,D,3)==[(B,"12a",D)],
            "early arrival after a revisit")
    ancestor = certificate("ridge")["order"]
    extended = certificate("bubblegate")["cut"]["adj"]
    require({k:v for k,v in extended.items() if k!=D} ==
            {k:v for k,v in g.items() if k!=D} and not g[D], "nonterminal difference")
    require(all(sorted(u for u in extended if k in extended[u])==pre
                for k,pre in ancestor["predecessors"].items()), "upper route graph")
    # All first-Z paths before initial A. Specialize both endpoint
    # restrictions locally; do NOT change g for post-flight paths.
    before = {p:[q for q in row if q!=A] for p,row in g.items()}
    require(west9.distance(before,E,(Z,))==3,"missing loose three-door path")
    before[E].remove(W)
    require(cheap(before,W,Z,3)==[(W,U,Z)] and
            cheap(before,E,Z,4)==[(E,"9b",W,U,Z)], "new early cassette route")
    interior = {p:list(row) for p,row in g.items()}
    interior[A].remove(Z)
    lengths = [west9.distance(graph,a,(b,)) for graph,a,b in (
        (g,A,Z),(interior,A,Z),(g,Z,B),(g,B,Z),(g,Z,D))]
    require(lengths==certificate("lock12")["carve"]["doors"]==[1,3,5,2,7]
            and west9.distance(g,Z,(E,))==3 and west9.distance(g,A,(D,))==3,
            "cassette incidence")
    return lengths


def back_charge(graph,c):
    late = certificate("lock12")["back"]
    rise = broad.clocks()[4]
    cap = 2464+20*6+2*rise
    require(2464+8*6<2517 and cap<2616 and 2619+10*5<2674 and
            dict(motion=rise,cap=cap,high=21,body=21+11-1)==late, "underpass back")
    require(cheap(graph,A,B,2)==[(A,B)], "return via B")
    return min(2*c["broad"],min(c["rebuild"]+5,late["body"])+c["camera"])


def legs(pack,c):
    h = entries()
    g = broad.Board(pack)
    east = partition(g,h)
    sheets = curtain(g)
    west = short_west(g,c)
    graph = doc("data/doors.json")["chambers"]
    marks = cuts(graph)
    a = broad.prices(g,c)
    return dict(east=east,curtain=sheets,doors=marks,short=west,
                narrow=back_charge(graph,c),late=a)


def histories(graph, arm, c, expanded, pack):
    """Issue invoices BEFORE merging histories. Compare every one.

    The E-before-A-and-Z prefix is intentionally undercharged at the
    inherited 203. We leave the published conditional minimum unchanged.
    """
    z = doc("data/ledger.json")
    ten = crystal10.check(pack)
    d = c["broad"]
    loop = 3*d+ten["recut"]
    wait = cassette()[1]
    broad_end = arm["late"]["finish"]
    f = min(arm["short"],4*d)
    left = min(5*d,2*d+arm["short"])
    gate = min(z["payments"]["walks"])
    old_west = z["bill"]["segment"][1]
    require(203<=gate and f==135 and left==185 and loop==213, "past Z prices")
    chamber_fee = chamber()
    h12 = heights()
    final = hill()
    joint = h12+final
    require((chamber_fee,h12,final)==(179,305,47), "ordinary tail linkage")
    labels = doors.stage_history(graph)[-1]
    require(set(labels)==set(product((1,2),product(range(3),repeat=3))) and len(labels)==54,
            "history completeness")
    runs = []
    for raised in (False,True):
        w = expanded if raised else old_west
        # Both first-fork events precede the first Z; the same west
        # entry fee applies regardless of whether the player later flies.
        dry = [gate+ten["price"], w+ten["detour"][1]+ten["viaWest"]]
        wet = [203+left+loop, w+min(f,ten["detour"][1]+left)+loop]
        allocations = {i:[[] for _ in range(7)] for i in (1,2)}
        for side, flags in labels:
            a,b,k = flags
            head = (wet if a else dry)[side-1]
            if a == 2:
                # F inside Z; no clean post-A assumptions.
                tail = [wait,arm["late"]["through"],broad_end]
            elif b:
                tail = [d if a else 3*d,loop]
                if b==2 or k==2:
                    tail.extend([wait,3*d])
                elif k:
                    tail.extend([d,2*d,7*d,broad_end])
                else:
                    tail.extend([d,joint])
            elif k:
                tail = [chamber_fee,2*d]
                if k==2:
                    tail.extend([wait,7*d])
                else:
                    tail.extend([loop,arm["narrow"],2*d,final])
            else:
                tail = [chamber_fee,joint]
            amount = head+sum(tail)
            extra = (w-old_west) if side==2 else 0
            require(amount==doors.individual(side,flags)+extra, "overlap or missing fee")
            allocations[side][doors.category(flags)].append(amount)
        rows = [[min(v) for v in allocations[side]] for side in (1,2)]
        runs.append(rows)
    require(runs[0]==z["payments"]["knot"] and
            list(map(min,runs[1]))==[950,1005] and expanded-old_west==16,
            "branch mismatch")
    return dict(launch=wait,beforeA=[left,f],returnA=loop,
                classes=len(labels),frozen=runs[0],west=runs[1][1])


def check():
    pack,c = manifests(),camera()
    invoice = legs(pack,c)
    west = west9.check()
    return invoice,histories(doc("data/doors.json")["chambers"],invoice,c,west["gate"],pack)


if __name__=="__main__":
    print(check())
