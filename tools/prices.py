"""Independent integer verifier of the cross-room inequalities."""
from __future__ import annotations

import heapq
import json

from .towpath import ROOT, certificate, require


def graph_value(graph, start=0):
    labels = graph["pay"]
    terms = [i for i, _ in graph["term"]]
    require(len(labels) == len(graph["states"]) == 92 and len(graph["edges"]) == 470,
            "monitor size")
    require(set(terms) == {56, 86} and labels[start] == 0, "monitor terminals")
    out = [[] for _ in labels]
    for i, j, price in graph["edges"]:
        require(0 <= i < len(labels) and 0 <= j < len(labels) and price >= 0,
                "unknown endpoint or negative cost")
        require(labels[j] <= labels[i] + price, f"invalid potential at {i}->{j}")
        out[i].append((j, price))
    # The edge inequalities alone are enough for a lower bound. We also
    # ask whether they are sharp for this finite *model*, not the game.
    dist = [None] * len(out)
    todo = [(0, start)]
    while todo:
        n, i = heapq.heappop(todo)
        if dist[i] is not None:
            continue
        dist[i] = n
        for j, cost in out[i]:
            if dist[j] is None:
                heapq.heappush(todo, (n + cost, j))
    require(dist == labels, "potentials do not equal model distances")
    arrivals = [labels[i] for i in terms]
    require([min(arrivals), *arrivals] == graph["result"], "accepting values")
    return min(arrivals)


def suffix(first, early, chamber=179, ordinary=352, wait=278):
    """Knot history classes. Overlapping obligations are never added."""
    reach = 3*37 + 102
    later = min(wait+3*37, 37+2*37+7*37+18, 37+ordinary)
    b = chamber + ordinary
    via = 3*37 + reach + later
    repeat = 37 + reach + later
    late = chamber + 2*37 + min(wait+7*37, reach+71+2*37+47)
    fly = wait + 225 + 18
    return [first+b, first+via, first+late, early+b, early+repeat, early+late, early+fly]


def prefix(pairs):
    """The two prices must come from the same issuer."""
    require(pairs == [[157,162], [153,166], [153,170]], "entrance family")
    return 627 + min(a+b for a,b in pairs)


def summarize(z):
    early = prefix(z["joint"])
    every = graph_value(z["monitor"]["proof"])
    prices = z["payments"]
    six = [80+129, 4*37+(12-2)+(20+12-2)+26, 232, 228, 255, 232]
    require(prices["walks"] == six, "east gate split")
    first = [min(six) + min(170+40,80+178,111+102), 163+121+174]
    require(first == [prices["cascade"], 458], "entrance fees")
    past = [388+3*37+102, 298+3*37+102]
    require(prices["upstream"]["second"] == past, "past cassette visits")
    arms = [suffix(x,y) for x,y in zip(first, past)]
    weaker = z["arms"]
    require(arms == prices["knot"] and len(weaker) == 2, "14 recomputed fees")
    for row, old in zip(arms, weaker):
        require(len(old) == 7 and all(0 <= v <= w for w,v in zip(row,old)),
                "reported fee is not conservative")
        require(min(row) == min(old), "weakening changes minimum")
    west = early + every + min(arms[1])
    price = early + every + min(min(v) for v in arms)
    upper = 2887
    require([sum(s[i] for s in z["official"]) for i in (2,3,4)]
            == [price,upper,upper-price], "comparison totals")
    require(all(v-u == gap for _,_,u,v,gap in z["official"]), "row gaps")
    conclusions = dict(firstK=early, K9=every, first9=early+every, lower=price,
                       west=west, ms=price*17, westMs=west*17, upper=upper,
                       after9=list(map(min, arms)), optimal=False, gap=upper-price)
    require(all(z["bill"][k] == v for k,v in conclusions.items()), "published arithmetic")
    return conclusions


def read_ledger():
    d = json.loads((ROOT / "data/ledger.json").read_bytes())
    parent = certificate()
    require(d == {k: parent[k] for k in ["bill","arms","joint","official","recorded",
             "payments","monitor","parents"]}, "detached bill")
    return d


def recorded_summary():
    """Internal consistency only. A summary cannot authenticate the raw run."""
    u = json.loads((ROOT/"data/native-summary.json").read_bytes())
    require(u["map"] == "Celeste/1-ForsakenCity" and u["side"] == "A", "level")
    require(all(u[k] is True for k in ("valid","completed","recorded_from_start")), "record flags")
    require(certificate()["recorded"] == u["source_sha256"] and
            2887 == u["paid_game_ticks"] and u["native_seconds"] == 49.079 and
            2887 * 170000 == u["native_ticks_100ns"], "recorded time")
    return u
