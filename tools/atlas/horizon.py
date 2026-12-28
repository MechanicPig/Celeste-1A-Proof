"""Chronological proof obligations for primary horizontal movement.

Numbers are lower bounds on costs or upper bounds on *available* reads.
In particular 2886 in this module never means an elapsed-time lower bound.
"""
from collections import Counter

from . import monitor
from .chain import certificate, doc
from .store import require

LIMIT = 2886
RESET = "1"
BEFORE_R = {("6b", "7z"), ("s0", "6c"), ("s0", "7z")}
UPSTREAM = {("6zb", "6a"), ("6zb", "6b"), ("7zb", "s0"), ("7zb", "6b")}
MOTORS = {"4", "5a", "6b", "s0", "9", "9z"}


def distance(graph, u, v):
    numbered = {u: 0}
    todo = [u]
    for x in todo:
        if x == v:
            return numbered[x]
        for y in graph[x]:
            if y not in numbered:
                numbered[y] = numbered[x]+1
                todo.append(y)
    raise ValueError("unreachable door")


def reserve():
    """No signed movement prices from the portion still to be protected."""
    g = doc("data/doors.json")["chambers"]
    pairs = (("9","10a"), ("10a","11:E"), ("11:E","11z"), ("11z","end"),
             ("9","11z"), ("11z","11:E"), ("11:E","end"), ("9","11:E"))
    require([distance(g,u,v) for u,v in pairs] == [2,1,1,7,4,4,3,3], "extra-door counts")
    walks = [("9",)]
    for _ in range(3):
        walks = [w+(v,) for w in walks for v in g[w[-1]] if v != RESET]
    require([w for w in walks if w[-1]=="11:E"] == [("9","9b","10a","11:E")],
            "unique short chamber sequence")
    port = certificate("portico")["fees"]["from9"]
    wide = certificate("returngate")["bill"]["wide"]
    isthmus = certificate("isthmus")
    chamber = isthmus["bill"]["post11"]
    side = certificate("ridge")["bill"]["throughEnd"]
    require((port, wide, chamber, side) == (142, 20+12+32-2+40, min(85+148,74+57+104), 84+141),
            "unsigned reservations")
    tail = [port+wide+chamber, port+(2+1+7)*37, 2*4*37+side]
    require(tail == certificate("tumbler")["inputs"]["tail"] == [477,512,521],
            "ordinary/late/early first cassette room")
    late = isthmus["late"]["table"]
    require([r[0] for r in late]==list(range(1097,1211)) and all(len(r)==8 for r in late),
            "cover 114 heights")
    tower = min(min(r[2::2]) for r in late)
    require(tower == 48 and isthmus["paths"]["cap"] == 31+40+231, "6b into 6c")
    fork = min(40+tower+40+231, 3*37+259)
    six = isthmus["bill"]["to9"]
    five = certificate("passgraph")["prefix"]["parts"][-1]
    require((five,six,fork) == (66,513,359), "independent segment costs")
    return min(tail), six, five, fork


def closure(adj, first, blocked, stop):
    reach = [first]
    for u in reach:
        for v in adj[u]:
            if (u,v) not in blocked and v not in stop and v not in reach:
                reach.append(v)
    return sorted(reach)


def graphs():
    plain = doc("data/doors.json")["projection"]
    require(plain == certificate("landmarks")["projection"], "door projection")
    g = {u:{v:(0 if v == RESET else 40 if u in monitor.ORDINARY else 37)
            for v in sorted(set(plain[u])|{RESET}) if (u,v) not in monitor.NO_PORT}
         for u in closure(plain,"6",monitor.NO_PORT,{"9"})}
    g["9"] = {}
    t = certificate("torch")["geometry"]
    require(g == t["main"]["adj"], "pre-9 cameras")
    prior = closure(g,"6",BEFORE_R,{"7","8z"})
    out = [[u,v] for u in prior for v in g[u] if v not in prior]
    require(prior == t["arrows"]["pre"] and out == [["6c","7"],["7z","8z"]]
            and out == t["arrows"]["exit"], "first R")
    before = closure(g,"6",UPSTREAM,{"6b"})
    require(before == certificate("isthmus")["closures"]["pre"], "pre-6b closure")
    small = {}
    for u in before:
        small[u] = []
        for v in g[u]:
            if (u,v) in UPSTREAM or (v=="1" and u!="2"):
                continue
            if v == "6b":
                require(u=="6a", "first 6b")
                small[u].append(["G",40])
            else:
                require(v in before, "missing room before 6b")
                small[u].append([v,37])
    require(distance(g,"1","9") >= 13 and distance(g,"1","6b") >= 5, "reload cameras")
    return g, small


def prefix_prices():
    """What may be invoiced *after* the corresponding short prefix is safe."""
    base = certificate("escapement5")["bill"]
    five = sum(base["items"][:4])
    six = five + min(base["five"])
    k = certificate("wash6b")["bill"]["toK"]
    require((five,six,k)==(604,738,157), "old verified prefix")
    dfa = certificate("chicane6c")["dfa"]
    rules = dfa["rules"]
    model = monitor.expand(rules,doc("data/doors.json")["projection"])
    active = set(range(len(rules)))
    _, costs = monitor.distances(rules,model,active)
    saved = dfa["proof"]
    require(model[0]==saved["states"] and costs==saved["pay"] and model[2]==saved["term"]
            and [monitor.tariff(rules,e,active) for e in model[1]]==saved["edges"],
            "Torch product")
    current = doc("data/ledger.json")
    now = {tuple(word):price for word,_,price in current["monitor"]["orders"]}
    require(len(rules)==46 and all(now[tuple(w)] >= price for w,_,price in rules),
            "newer middle prices cover these discounts")
    early = {}
    for room in ("7","7z","9"):
        add = min(v for s,v in zip(model[0],costs,strict=True) if s[0]==room)
        early[room] = six+k+add
    require(early == certificate("torch")["ledger"]["cuts"]["cuts"]
            == {"7":1219, "7z":1191, "9":1549}, "post-R start")
    return five, six, k, early


def toward9(g):
    """R is either the 7 rise (with 5 extra reads) or breaking the 7z block."""
    groups = {}
    for origin in ("7","7z"):
        walks = [(origin,)]
        result = {}
        for i in range(1,7):
            walks = [w+(v,) for w in walks for v in g[w[-1]] if v != RESET]
            for w in walks:
                if w[-1] != "9":
                    continue
                fee = sum(g[x][y] for x,y in zip(w,w[1:]))
                require(w[-3:]==("8","8b","9") and
                        (i==3 and w==("7","8","8b","9") and fee==120 or
                         i>=5 and fee>=200), "post reserve")
                result.setdefault(str(i),[]).append([" ".join(w),fee,not set(w[:-1]) & MOTORS])
        groups[origin] = result
    ref = certificate("torch")["ledger"]["cuts"]["terms"]
    weak = {}
    for u, terms in groups.items():
        require(terms==ref[u]["words"], "post-R histories")
        cool, hot = [min(f for a in terms.values() for w,f,c in a if c==flag)
                     for flag in (True,False)]
        require([cool,hot]==[ref[u]["cold"],ref[u]["warm"]], "post-R motors")
        weak[u] = [cool,hot,7*37]
    return groups, weak


def enumerate_z(g):
    """Only 7 and 8z stop expansion; a visit to 7z needn't break its block."""
    walks = [("cut","6b")]
    raw, selected, seven = [], [], []
    for length in range(2,8):
        ex = [w+(v,) for w in walks for v in g[w[-1]]
              if v != RESET and (w[-1],v) not in BEFORE_R]
        walks = [w for w in ex if w[-1] not in ("7","8z")]
        for w in ex:
            if w[-1] not in ("7","7z"):
                continue
            fee = sum(37 if x in ("s1","6zb") else 40 for x in w[:-1])
            # A short repeat into 6c may have lost the direct-well premise.
            remain = 200+23
            if w[-1]=="7" and w[-3] != "6b":
                remain = min(remain,120+36+28+23)
            else:
                require(120+55+28+28 >= remain, "direct well")
            cell = [" ".join(w),fee,remain,1298-fee-(remain-200)]
            (seven if length==7 else raw).append(cell)
            if length < 7 and "7zb" not in w:
                require(all(w[j-1]=="6b" for j,k in enumerate(w) if k=="s0"),
                        "s0 predecessor")
                selected.append(cell)
    require(Counter(len(x.split())-1 for x,*_ in raw) == {3:2,5:10,6:10}
            and len(seven)==74 and len(selected)==14, "itinerary lengths")
    return raw, seven, selected


def itineraries():
    g, west = graphs()
    endings, fees = toward9(g)
    raw, seven, selected = enumerate_z(g)
    # This removal is necessary for one historical model. A separate proof
    # with stronger time reserves below keeps this arrow throughout.
    west["6"].remove(["5a",37])
    end = {k:[item[:2] for row in v.values() for item in row] for k,v in endings.items()}
    payload = dict(selected=selected, seven=seven, allshort=raw, first=west, term=end)
    require(payload == certificate("flintlock")["prices"], "all itineraries")
    return west, selected, seven, fees


def post_windows(cuts, fees):
    """After R, protect 9 only through its eight clearing reads. Then restart."""
    bound = []
    for room, seed in (("7",1500), ("7z",900)):
        for branch, charge, extra in zip(("pure","ordinary","long"),fees[room],(28,8,28)):
            bound.append((room+"-"+branch, cuts[room], seed, charge, 477, extra,
                          52 if branch=="pure" else 360))
    after9 = certificate("gantry12a")["first"]
    require(after9 == [376,458], "post-9 discount")
    p = cuts["9"]
    bound.extend([("9-short",p,7000,120,225,0,360),
                  ("9-long",p,7000,4*37,225,20,360),
                  ("9-flight",p,7000,4*37,225+4*37,20,360),
                  ("11",p+min(after9),7000,3*37,0,20,360)])
    return bound
