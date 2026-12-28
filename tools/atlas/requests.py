"""Purchase a fixed number of *new* requests, not necessarily their effects.

No NumPy, no per-room input movies. The first-origin flag refers to the
first visit in the high-speed suffix, not the player's first visit ever.
See book/range.md and derivations/flintlock/BURST.md.
"""
from bisect import bisect_right
from functools import cache
from hashlib import sha256
from itertools import chain
from struct import pack

from .chain import certificate
from .store import require

N = 69
WAIT = 12
D = range(WAIT)
PERIOD = 219
HEAD = 18
TAIL = 16
INF = 90000
QUOTA = {"X": 4, "Y": 5, "J": 16}
A = ((0, 43), (69, 119), (129, 163), (169, 180))
B = ((0, 43), (84, 106), (145, 155), (165, 175))
C = ((0, 43), (88, 182))
V = ((10, 28), (113, 195))
S = ((((70, 141),), V), (((1, 21),), V))
BANDS = {"A": A, "B": B, "C": C}


def offered_days(activations, *, late_limit=10):
    """Shift effect days back to request days. One early or ten late reads."""
    return {f-r+1+order
            for kind, bands in activations.items()
            for lo, hi in bands for f in range(lo, hi+1)
            for r in range(1, (late_limit if kind == "late" else 1)+1)
            for order in (0,1)}


def check_masks():
    """Join two of the calendar interfaces to the archived geometry records."""
    both = certificate("surge")["rates"]
    for room, bands in (("5", A), ("5a", B)):
        src = both[room]
        act = offered_days(src["activations"])
        offered = {d for lo, hi in bands for d in range(lo, hi + 1)}
        require(offered == act, "motor day cover " + room)
        require(len(offered) == src["count"] and src["mask"] == list(map(list, bands)),
                "visit mask " + room)
    rides = certificate("flintlock")["rides"]
    require({int(x) for x in rides} == {1780, 1804}, "both horizontal directions")
    for x, (h, v) in zip((1780, 1804), S):
        raw = rides[str(x)]
        require(v == V and raw[-1] == [list(pair) for pair in h]
                and all(any(a <= lo <= hi <= b for a, b in h)
                        for group in raw for lo, hi in group), "ride direction")
    for intervals in (A, B, C, V, *(a[0] for a in S)):
        require(all(0 <= a <= b < PERIOD for a, b in intervals)
                and PERIOD - intervals[-1][1] + intervals[0][0] >= WAIT,
                "period cut")


def offsets(initial):
    return range(1 - PERIOD if initial else 0, HEAD + WAIT + 1)


def greedy(intervals, initial, carry, split=False):
    """Earliest lower dates; split=True excludes the head for each s0 motor."""
    require(0 <= carry < WAIT and not (carry and (split or initial)), "carry domain")
    marks = [r for l, h in intervals for r in range(l, h+1)]
    after = [min((m-i) % PERIOD for m in marks) for i in range(PERIOD)]
    g = [-1 if split else carry - WAIT] + [INF]*N
    for origin in offsets(initial):
        x = HEAD if split else carry
        for j in range(1, N+1):
            if x >= HEAD:
                x = max(x, origin)
                x += after[(x-origin) % PERIOD]
            if x < g[j]:
                g[j] = x
            x += WAIT
    require(g[-1] < INF, "unfinished schedule")
    return tuple(g)


@cache
def phases(intervals, initial):
    """A bit per origin. Both complete cycles and the first, partial cycle."""
    start = offsets(initial)
    occupied = {r for l, h in intervals for r in range(l, h+1)}
    return tuple(sum(1 << i for i, o in enumerate(start)
                     if t >= o and (t-o) % PERIOD in occupied)
                 for t in range(start.stop + PERIOD))


def sweep(intervals, initial, carry, split=False):
    """Independent DP: bits in row[j] are phases allowing >=j by this day.

    The same origin must be retained for all events in this pass. Using
    only bool(row[j]) in the recurrence would silently reset the phase.
    """
    all_bits = (1 << len(offsets(initial))) - 1
    ring = [[all_bits] + [0]*N for _ in D]
    masks = phases(intervals, initial)
    start = len(masks) - PERIOD
    dates = [-1 if split else carry - WAIT]
    day = HEAD if split else carry
    while day < (N+2)*PERIOD:
        valid = (all_bits if day < HEAD else
                 masks[day] if day < start else masks[start + (day-start) % PERIOD])
        yesterday = ring[(day-1) % WAIT]
        row = ring[day % WAIT]
        size = len(dates)
        for j in range(size, 0, -1):
            row[j] = yesterday[j] | (row[j-1] & valid)
        if row[size]:
            dates.append(day)
            if size == N:
                return tuple(dates)
        day += 1
    raise ValueError("phase DP did not fill")


@cache
def schedule(intervals, initial, carry, split=False):
    a = greedy(intervals, initial, carry, split)
    b = sweep(intervals, initial, carry, split)
    require(a == b, "per-origin DP disagrees")
    return a


@cache
def tandem(initial):
    """For each direction separately, split j requests over two clocks."""
    options = []
    for hm, vm in S:
        h, v = (schedule(m, initial, 0, True) for m in (hm, vm))
        options.append([min(max(h[i], v[j-i]) for i in range(j+1))
                        for j in range(N+1)])
    return tuple(map(min, zip(*options)))


def two_dates(initial, carry):
    free = (HEAD + WAIT-1 - carry)//WAIT
    g = [carry - WAIT]
    m = tandem(initial)
    for j in range(1, N+1):
        g.append(max(g[-1]+WAIT, m[max(0, j-free)]))
    return tuple(g)


@cache
def joint_capacity(initial):
    """Inverse check: maximum total capacity at each cutoff, not job split."""
    options = [(schedule(a, initial, 0, True)[1:], schedule(b, initial, 0, True)[1:])
               for a, b in S]
    z = []
    for day in range(PERIOD*(N+2)):
        z.append(max(bisect_right(x, day) + bisect_right(y, day) for x, y in options))
        if z[-1] >= N:
            break
    return tuple(z)


def two_inverse(initial, carry):
    free = len(range(carry, HEAD, WAIT))
    g = [carry - WAIT]
    lanes = [0]*WAIT
    public = joint_capacity(initial)
    for d in range(carry, PERIOD*(N+2)):
        i = d % WAIT
        lanes[i] = min(lanes[i]+1, free + public[min(d, len(public)-1)])
        if lanes[i] >= len(g):
            g.append(d)
            if len(g) > N:
                return tuple(g)
    raise ValueError("joint DP did not fill")


def days(tag, initial, c):
    if tag in QUOTA:
        return tuple(c + (j-1)*WAIT for j in range(N+1))
    if tag in BANDS:
        return schedule(BANDS[tag], initial, c)
    require(tag == "S", "unrecognised calendar")
    g = two_dates(initial, c)
    require(g == two_inverse(initial, c), "independent two-car cap")
    return g


def demand(g, quota, j, s):
    """Lower cost for j new requests with at most s reads still blocked."""
    if j > quota:
        return INF
    r = min(j, (TAIL+s)//WAIT)
    return max(0, g[j-r] + (r+1)*WAIT - s)


def room_capacity(g, quota, n, s):
    """Upper capacity in n reads. -1 means c is too large even for j=0."""
    last = n-WAIT+s
    if g[0] > last:
        return -1
    before = bisect_right(g, min(last, n-TAIL-1), lo=1) - 1
    first_tail = max(n-TAIL, g[before]+WAIT)
    return min(quota, before + max(0, 1 + (last-first_tail)//WAIT))


def tensor(tag, initial):
    h = []
    quota = QUOTA.get(tag, N)
    for c in range(1 if initial else WAIT):
        g = days(tag, initial, c)
        require(g[0] == c-WAIT and all(y-x >= WAIT for x,y in zip(g,g[1:])),
                "calendar spacing")
        a = [[demand(g, quota, j, s) for s in D] for j in range(N+1)]
        for s in D:
            # Check the inverse at *all* lengths, not just at the minima.
            j = -1
            for n in range(g[quota] + 2*WAIT + 1):
                count = room_capacity(g, quota, n, s)
                if count > j:
                    require(count == j+1 and a[count][s] == n, "terminal threshold")
                    j = count
                else:
                    require(count == j, "capacity decreased")
            require(j == quota and all(r[s] == INF for r in a[j+1:]), "unbounded requests")
        h.append(a)
    return h


def digest(matrix):
    digest = sha256()
    for row in matrix:
        digest.update(pack("<12i", *row))
    return digest.hexdigest()


def tables():
    check_masks()
    out = {(k,i): tensor(k, i) for k in "XYJABCS" for i in (False, True)}
    saved = certificate("flintlock")["capacity"]["tensors"]
    sums = {k+str(int(i)): digest(chain.from_iterable(m)) for (k,i),m in out.items()}
    require(sums == saved, "76440 request lengths")
    return out


def merge(tables):
    return [[min(col) for col in zip(*rows)] for rows in zip(*tables)]


def charge(table, days):
    return [[min(INF, d + days) for d in row] for row in table]


def first(matrix, total=N):
    return matrix[0][:total+1]


def compress(matrix, upto):
    """Exact translation classes across s for positive demand.

    Store (c, cost at s=0, cost at s=8 plus 8) per admissible carry.
    No such identification for j=0 or across the break at 8.
    """
    require(len(matrix) == WAIT, "cannot reuse first visit")
    b = []
    for j in range(1, upto+1):
        profile = []
        for c, m in enumerate(matrix):
            q = m[j]
            if q[0] == INF:
                require(q == [INF]*WAIT, "partial sentinel")
                continue
            lo, hi = q[0], q[8]+8
            require(min(lo, hi) >= WAIT and
                    all(v == (lo if s < 8 else hi)-s for s,v in enumerate(q)),
                    "cost class changed")
            profile.append((c, lo, hi))
        if profile:
            b.append((j, profile))
    return b


def forward(prev, matrix):
    """Add one visit by carry convolution. prev[already][bound on carry]."""
    total = len(prev)-1
    prof = compress(matrix, total)
    out = []
    for n, a in enumerate(prev):
        value = [min(a[c] + matrix[c][0][s] for c in D) for s in D]
        lo = hi = INF+WAIT
        for j, options in prof:
            if j > n:
                break
            cost = prev[n-j]
            for c, x, y in options:
                if cost[c]+x < lo:
                    lo = cost[c]+x
                if cost[c]+y < hi:
                    hi = cost[c]+y
        out.append([min(INF, v, (lo if s < 8 else hi) - s) for s,v in enumerate(value)])
    return out


def backward(matrix, after):
    """Literal reverse recurrence, without translation classes.

    Compute V[required][actual incoming] by scanning the ENTIRE set of
    valid carry-out bounds and event counts. No initial label is required.
    """
    ans = [[INF]*len(matrix) for _ in after]
    for c, tab in enumerate(matrix):
        for j, leave in enumerate(tab[:len(after)]):
            if min(leave) >= INF:
                continue
            for k, rest in enumerate(after[:len(after)-j], j):
                v = ans[k][c]
                for s in D:
                    if leave[s] + rest[s] < v:
                        v = leave[s] + rest[s]
                ans[k][c] = v
    return ans


def start(matrix, after, total):
    return min(INF, min(matrix[0][i][c]+after[total-i][c]
                        for i in range(total+1) for c in D))


def finish(total, fee=0):
    return [[fee]*WAIT] + [[INF]*WAIT for _ in range(total)]


def surge(m):
    dp = certificate("surge")["DP"]
    goal = 66
    masks = {label: [list(days(k, f, c)[:goal+1]) for c in range(1 if f else WAIT)]
             for label, k, f in (("A","A",True), ("B","B",True),
                                 ("C","A",False), ("D","B",False))}
    require(masks == dp["first"], "Surge head schedules")
    # The archived counter is incremented only if the scan continued:
    # its successful terminal step is checked but not tallied.
    ticks = sum(len(offsets(k in "AB")) * (dates[-1]-c) for k in "ABCD"
                for c, dates in enumerate(masks[k]))
    require(ticks == dp["checks"], "Surge origin days")
    # Quotient of all walks: 5 cannot immediately visit 5. All other
    # visits allowed the 5a calendar even if they have no such motor.
    a, b = (first(m[k,True], goal) for k in "AB")
    layers, rows = [], []
    for h in range(1, 7):
        layers.append([a,b])
        u, v = min(a[goal]), min(b[goal])
        rows.append([h, u, v, min(u,v)+40*h])
        if h < 6:
            a, b = forward(b, m["A",False]), forward(merge((a,b)), m["B",False])
    require(layers == dp["layers"] and rows == dp["bounds"], "Surge every carry")
    guard = certificate("surge")["guard"]
    price = min([r[-1] for r in rows] + [1+(goal-1)*WAIT+7*40])
    require(price == guard["price"] and goal == guard["mult"] and rows == guard["receipt"],
            "Surge price")
    return price


def distances(graph):
    vertices = [*graph, "G"]
    d = {x: {y: 0 if x == y else INF for y in vertices} for x in vertices}
    for k, arcs in graph.items():
        for v, fee in arcs:
            d[k][v] = min(d[k][v], fee)
    for u in vertices:
        for row in d.values():
            for v in vertices:
                row[v] = min(row[v], row[u]+d[u][v])
    return d


def prep(graph, cold=223, warm=156, reset=279, live=170):
    """Earliest high-speed suffix start + remaining cameras.

    Repeated visits can warm up earlier than a shortest visit, hence
    take the MIN of the independent cold and warm lower bounds.
    """
    d = distances(graph)
    p, q, labels = {}, {}, {}
    for k in graph:
        a, b = d["6"][k], d["1"][k]
        hot = 37 if k == "5a" else 74
        p[k] = min(cold+a, warm+max(a, hot), reset+b-20, live+max(b, 111)-20)
        q[k] = min(d[k]["G"], d["1"]["G"])
        labels[k] = {"5": "A", "5a": "B", "4": "Y", "6zb": "J"}.get(k, "X")
    return p, q, labels


def before(graph, m):
    """Buy 68 new requests between first 6 and first 6b. All visits."""
    lead, rest, labels = prep(graph)
    needed = 68
    front, back = {}, {}
    rows, sums = [], []
    for h in range(1, 11):
        f, b, low = {}, {}, INF
        for k, key in labels.items():
            head = m[key, True]
            if h == 1:
                f[k] = charge(first(head), lead[k])
                after = finish(needed, rest[k])
            else:
                prev = [charge(front[x], days) for x in graph for v,days in graph[x] if v == k]
                f[k] = forward(merge(prev), m[key,False])
                after = merge([charge(back[v], days) for v,days in graph[k] if v in back])
            if h < 10:
                b[k] = backward(m[key, False], after)
            low = min(low, lead[k]+start(head, after, needed))
        t, end = min((min(table[needed])+rest[k],k) for k,table in f.items())
        require(t == low, "6 corridor directions disagree")
        rows.append([t, end])
        sums.append(digest(chain.from_iterable(f[k] for k in sorted(f))))
        front, back = f, b
    long = min(lead.values()) + 10*37 + 40 + (needed-1)*WAIT + 1
    return dict(initial=lead, trailing=rest, tag=labels, byVisits=rows, long=long, data=sums)


def beyond(words, m):
    """Buy enough new requests from every possible cut in every short word."""
    @cache
    def body(word):
        if len(word) == 1:
            return first(m[word[0],True])
        return forward(body(word[:-1]), m[word[-1],False])

    @cache
    def continuation(word):
        if not word:
            return finish(N)
        return backward(m[word[0],False], continuation(word[1:]))

    seen = {}
    rows = []
    for w, _, _, budget in words:
        key = "".join({"6b":"C","s0":"S","7":""}.get(k,"X") for k in w.split())
        req = 69 if "S" in key else 68
        v = []
        for i in range(len(key)):
            suffix = key[i:]
            u = body(suffix)
            rev = start(m[suffix[0],True], continuation(suffix[1:]), req)
            require(rev == min(u[req]), "Z corridor directions disagree")
            v.append(rev + (174 if i else 192))
            for n in range(1, len(suffix)+1):
                short = suffix[:n]
                if short not in seen:
                    seen[short] = digest(body(short))
        rows.append([w, key, req, budget, v])
    return dict(rows=rows, maps=seen)


def ghost(graph, m):
    """A false relaxed counterexample if a west gate is added to room 6."""
    old = {k:list(v) for k,v in graph.items()}
    old["6"].append(["5a",37])
    p, q, labels = prep(old)
    route = "5a 5 6 6zb 6 6zb 6 6a".split()
    fees = [5,15,4,16,4,16,4,4]
    cash = [m[labels[k],i == 0][0][j][11 if i == 7 else 0]
            for i,(k,j) in enumerate(zip(route,fees))]
    require(all([v,37] in old[k] for k,v in zip(route,route[1:]))
            and ["G",40] in old[route[-1]] and sum(fees) == 68, "ghost itinerary")
    return cash, p[route[0]] + 37*(len(route)-1) + sum(cash) + q[route[-1]]
