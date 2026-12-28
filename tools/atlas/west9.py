"""Re-price FIRST WEST without using a film or the old Room 9 follow filter.

The 22-state release is from Gantry's room 9b only. Unit: 0.001 pixel.
We separately enlarge the terrain to include a ledge every FOUR pixels.
"""
from functools import lru_cache
from itertools import product

from .chain import certificate, doc
from .key10 import free_cells
from .shaft import barriers, boundary, days
from .store import manifests, raw, require
from .timebase import camera

GO = 2187000
HEIGHT = 2063000
BARS = (2040, 2088, 2104, 2128, 2160)
EDGES = (2040, 2048, 2072, 2088, 2104, 2112, 2120, 2128, 2136, 2144, 2176)
DENSE = tuple(range(2000, 2197, 4))


def geometry(cam, override=None):
    """The actual 9b capture grid. Fail, rather than grant air, off its domain."""
    cells = free_cells(cam) if override is None else override

    def solid(x, y, w=8, h=6):
        a, b = (x-4)//8, (x-4+w-1)//8
        c, d = (y-h)//8, (y-1)//8
        tiles = [cells.get((u,v)) for u in range(a,b+1) for v in range(c,d+1)]
        require(None not in tiles, "incomplete west grid")
        return any(tiles)

    require(all(cells.get((i,j)) == 1 for i in (484,485) for j in range(-266,-248)),
            "9 cannot rely on a missing 9c curtain")
    require(all(solid(x, -g) for x in range(3613,3620) for g in range(2123,2208)),
            "missing west pillar")
    for x in range(3552,3562):
        for body in (6,11):
            openings = [y for y in range(-2088,-1991) if not solid(x,y,h=body)]
            require(openings == list(range(-2064+body,-2039)), "intake ceiling")
    require(2064-6+5 == HEIGHT//1000, "last vertical sweep")
    right = [g for g in range(2012,2197) if not solid(3877, -g)]
    require(right == list(range(2128,2139)), "9c entry height")
    for g in range(2187,2197):
        top = [x for x in range(3564,3672) if not solid(x,-g)]
        require(top == list(range(3580,3613)), "west exit")
    # The side cut tests center+8. The old car cannot supply a
    # teleport beyond the far wall; the vertical check comes after clamp.
    facts = certificate("spindle")["sections"]["facts"]
    require(facts["9"] == [["jumpThru",3272,-1928,32,None,[]],
                            ["jumpThru",3424,-2048,24,None,[]],
                            ["zipMover",3312,-2016,24,40,[[3448,-2016]]]], "old motor")
    require([f for f in facts["9b"] if f[0] != "jumpThru"] ==
            [["crumbleBlock",3600,-2136,8,None,[]],
             ["zipMover",3576,-2120,24,32,[[3640,-2120]]]], "new motor")
    board = sorted((x, -y, w) for tag,x,y,w,_,_ in facts["9b"] if tag == "jumpThru")
    header = raw(cam["max35"]["inputs"]["g"]).splitlines()
    n, *flat = map(int, header[1].split())
    plates = [(3544+x, 2192-y, w) for x,y,w,h in zip(*[iter(flat)]*4, strict=True) if h == 5]
    require(len(board) == n == 6 and board == sorted(plates) and
            sorted({h for x,h,w in board}) == list(BARS), "board census")
    require(all(h <= 2124 or x-3 > 3612 for x,h,w in board), "high western alignment")
    for x,g,w in board:
        for u,y,r in board:
            if g != y and x+w+8 > u and u+r+8 > x:
                require(abs(g-y)>=16, "stacked alignment")
    # Cover optional crumble and fixed tiles; a wall check occurs at the
    # last valid column, not after passing into the first blocked one.
    def blocked(c,x,y,h):
        return solid(x,y,h=h) or bool(c and x+4>3600 and x-4<3608 and y>-2136 and y-h<-2128)
    denied = []
    cases = 0
    for c,x,h in product(range(2),range(3564,3669),(6,11)):
        for y in range(-2119, -2088+h):
            if not blocked(c,x,y,h):
                cases += 1
                if blocked(c,x+1,y,h):
                    require(y<=-2118 and not blocked(c,x,-2120,h), "jam escapes above car")
                    denied.append([c,x,y,h])
    g = certificate("gantry")["physical"]
    require({"pairs":cases,"stops":denied} == g["jam"] and len(denied)==6, "car push")
    require(sorted(set(g["surfaces"])|{2120000,2136000}) ==
            [1000*t for t in EDGES], "historical shelf list")
    return cases, len(denied)


def transitions(k):
    if k == 0:
        return ((1,3),(12,3))
    if k <= 10:
        return ((k+1,2),)
    if k == 11:
        return ((11,0),(0,1))
    return ((k+1 if k < 21 else 11,4),)


def jam(h):
    return max(h,2121000) if h >= 2118000 else h


def plate(h, west, snap):
    u = v = jam(h)
    for s in BARS:
        if u >= 1000*s-19000:
            v = max(v, min(1000*s+1000, u+1000))
        if snap and u >= 1000*s-6000:
            v = max(v, min(1000*s+1000, u+7000))
    return max(u, min(v, 2126000)) if west else v


@lru_cache(None)
def rise(west, dense, move, h):
    u = plate(h, west, move >= 3)
    if move != 4:
        return jam(u + (3000,0,4001,4001)[move])
    # Corner correction and main rise are alternatives.
    a = u+3000
    for s in DENSE if dense else EDGES:
        if u >= 1000*s-4000:
            a = max(a, min(1000*s+1000,u+4001))
    return jam(a)


def inverse(west, move, target):
    lo, hi = 0, target
    while hi-lo > 1:
        mid = (lo+hi)//2
        if rise(west,False,move,mid) >= target:
            hi = mid
        else:
            lo = mid
    require(rise(west,False,move,lo)<target<=rise(west,False,move,hi), "threshold")
    return hi


def forward(west, starts, dense, horizon):
    charge = [list(starts)]
    for _ in range(horizon):
        row = [0]*22
        for i, h in enumerate(charge[-1]):
            if h:
                for j,m in transitions(i):
                    row[j] = max(row[j], rise(west,dense,m,h))
        charge.append(row)
    return charge


def cutoff(rows):
    return next((i for i,row in enumerate(rows) if max(row) >= GO), len(rows))


def calendar(west):
    history = certificate("gantry")["calendars"][int(west)]
    demand = [[GO]*22]
    count = 0
    for _ in range(33):
        prev = demand[-1]
        new = []
        for k in range(22):
            arms = [inverse(west,m,prev[j]) for j,m in transitions(k)]
            new.append(min(arms))
            count += len(arms)
        require(all(x<=y for x,y in zip(new,prev)), "shorter horizon cannot help")
        demand.append(new)
    require(demand == history["need"] and history["tests"] == count, "reverse mismatch")
    bands = []
    for v in range(2012,2064):
        profile = []
        for k in range(22):
            time = next((t for t,a in enumerate(demand) if a[k] <= v*1000),34)
            start = [0]*22
            start[k] = 1000*v
            require(cutoff(forward(west,start,False,33)) == time, "dual iteration")
            profile.append(min(time,33))  # historical display only
        if bands and profile == bands[-1][2]:
            bands[-1][1] = v
        else:
            bands.append([v,v,profile])
    require(bands == history["intervals"] and profile == history["peak"], "interval mismatch")
    return min(profile), min(demand[29]), len(bands), count


def coarse():
    # Allow all alignments at all times, even after an extended pure U.
    a = [HEIGHT]
    while a[-1] < GO:
        a.append(jam(plate(a[-1],False,True)+5000))
    require(a[:16] == certificate("hem")["paths"]["caps"], "ungated fallback")
    return len(a)-1


def dense_height():
    return forward(True,[HEIGHT]*22,True,30)


def restart(mask):
    data = certificate("switch9")["terrain"]
    r = data["respawns"]
    require(r == [[3608,-2040],[3608,-2176],[3824,-2160],[3872,-2128]], "9b spawn set")
    # Squared horizontal distance cancels for every x. Even the most
    # favorable first entry into 9b is strictly below the bisector.
    require(2*HEIGHT//1000 < -r[0][1]-r[1][1], "cold spawn wins a tie")
    def nearest(p):
        pairs = sorted(((a-p[0])**2+(b-p[1])**2,[a,b]) for a,b in r)
        require(pairs[0][0] < pairs[1][0], "trigger tie")
        return pairs[0][1]
    choices = [nearest(p) for f in data["changes"] for p in f["nodes"]]
    require(choices == certificate("cam9")["reset"]["changes"] and r[1] not in choices,
            "high point available")
    # Last spawn only. Give 2160+2, even allow a fast rise immediately.
    start = max(-p[1] for p in r if p != r[1]) + 2
    require(start > max(BARS)+1 and start > 2121, "new height source")
    visits = (GO-start*1000 + 4000)//4001
    require(start == 2162 and visits == 7, "reset fallback")
    return mask + visits


def short_words(adj, horizon=5):
    """Cost zero on returns to 1. Keep the full word on paid edges."""
    todo = [("9",)]
    seen = set(todo)
    ends = []
    for path in todo:
        k = path[-1]
        if k in ("10", "10a"):
            ends.append(path)
            continue
        if len(path)-1 == horizon:
            continue
        for dest in adj[k]:
            if k == "9" and dest == "9c":
                continue  # sealed in geometry() before any branching
            # Project out only the free return; any later paid edge
            # is appended, including one entering an earlier room.
            nxt = path[:-1]+("1",) if dest == "1" else path+(dest,)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    require(all("1" not in p for p in ends), "unhandled short full return")
    return sorted(ends,key=lambda p:(len(p),p))


def distance(adj, source, targets):
    # Generic lower bound on the number of paid doors. No early exit
    # on a first queue discovery; full Bellman inequalities are checked.
    dist = {source: 0}
    todo = [source]
    for k in todo:
        for dest in adj[k]:
            new = dist[k]+int(dest!="1")
            if dest not in dist or new < dist[dest]:
                dist[dest] = new
                todo.append(dest)
    require(all(dist[y] <= v+int(y!="1") for k,v in dist.items() for y in adj[k]),
            "unpriced edge")
    return min(dist[k] for k in targets if k in dist)


def excursions(packages, first, fresh, clock):
    """Producers for the five non-straight east-side entries in the ledger."""
    adj = doc("data/doors.json")["chambers"]
    words = short_words(adj)
    through = [tuple(p) for p in certificate("balcony9")["word"]["words"]]
    require(through == [p for p in words if p[-1] == "10a"]
            and [p[:-1]+("10",) for p in through] == [p for p in words if p[-1] == "10"],
            "unhandled early exit")
    c, b = clock["camera"], clock["broad"]
    reboot = clock["rebuild"]
    full = distance(adj,"1",("10","10a"))
    require(full >= 7 and full*b >= 6*b+10, "free restart too short")
    down = packages["balcony9"]["tasks"]["down"]
    require(down["role"]=="closed" and down["days"]==len(days(down))==11 and
            all(r[5]==0 for r in days(down)), "early descent")
    before = min(down["days"]+1,reboot) - 2
    # Second room 9: no room-8b vertical lift. Start above the low
    # board for free. The only jam is still out of range after 19 steps.
    require(1814+50+33 < 1899 and 1930000+19*4001 < 2014000 < 2019000
            and fresh == 12, "second climb and last shaft")
    top = 20 + fresh - 2
    height_need = barriers()
    require(height_need[29] == 2066 and height_need[29]*1000 > HEIGHT+1000,
            "east unrestricted 29-step barrier")
    reset9b = min(reboot, 30-2)
    right = packages["harbor9"]["tasks"]["born"]
    records = days(right)
    require(right["days"] == len(records) == 13 and right["role"]=="closed"
            and max(r[7] for r in records[:11]) < 2102 and 2102+12 < 2128
            and 92 > first+12, "9c approach")
    sideways = min(reboot, 12)-2
    # The price in either of the two previous lines (reset9b,sideways)
    # is used only on the corresponding EAST word, never on a 9c reentry.
    first_leg = c + first - 2
    # A free return to 1 takes at least full new doors. Otherwise every
    # long word out of 9 begins by going back to 8b or across to 9b.
    require(set(adj["9"]) == {"1","8b","9b","9c"} and first>=before+2, "first exit")
    require(coarse()>=16 and reboot>=16, "post-loop height")
    east = [4*b+before+top+reset9b, first_leg+3*b+16-2, first_leg+3*b+sideways,
            first_leg+4*b, min(6*b+before, full*b)]
    require(east == doc("data/ledger.json")["payments"]["walks"][1:], "eastern word bills")
    # Leave the whole final stay in 9b free on the west detours.
    west = [4*b+before+top, first_leg+3*b, 5*b, full*b]
    return east, west, len(words)


def check():
    from .crystal10 import check as crystal
    from ..prices import read_ledger, summarize, suffix
    z = read_ledger()
    packages = manifests()
    jam_info = geometry(packages["cam9"]["tasks"])
    first, _, fresh, _ = boundary(packages)
    c = camera()
    new = restart(c["rebuild"])
    old = coarse()
    raw_west, entry, bands, count = calendar(True)
    raw_full, _, other, count2 = calendar(False)
    dense = dense_height()
    reach = cutoff(dense)
    require((reach,raw_west,raw_full,new,old)==(30,30,28,33,20) and
            max(dense[reach-1])==2186022 and entry==2063993, "west threshold")
    east, western, n = excursions(packages, first, fresh, c)
    common = 2*c["camera"]+first
    weaker = min(common+min(old,new), *western)
    floor = min(common+min(reach,new), *western)
    require(weaker >= z["bill"]["segment"][1] and first==69 and floor==179,
            "first-west projection")
    # Leave the frozen ledger unchanged. Every one of the seven
    # west-first arms pays to enter W exactly once, before any Z.
    recut = crystal(packages)
    prefix = floor + recut["detour"][1] + recut["viaWest"]
    early = floor + min(135,recut["detour"][1]+185) + 3*c["broad"] + recut["recut"]
    branch = suffix(prefix, early)
    require(prefix==474 and early==527, "gate split")
    frozen = z["payments"]["knot"][1]
    require(branch == [p+16 for p in frozen]
            and min(branch)==1005, "early Z overcharge")
    base = summarize(z)
    west = base["first9"] + min(branch)
    require(west==2726 and base["lower"]==2671 and base["west"]==2710, "common prefix")
    require(cutoff(forward(True,[entry-1]*22,True,29)) == 30 and
            cutoff(forward(True,[entry]*22,True,29)) == 29, "threshold sensitivity")
    require(cutoff(forward(False,[HEIGHT]*22,True,29)) < 30, "west-only treatment")
    return dict(push=jam_info,tests=count+count2,bands=[bands,other],words=n,
                wide=weaker,gate=floor,west=west,west_ms=west*17,whole=base["lower"])


if __name__ == "__main__":
    print(check())
