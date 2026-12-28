"""Short alternative proof of the numerical horizon, via local potentials.

In particular no two-motor (s0) calendar and no deletion of the optimistic
6 -> 5a transition are needed in this proof. It uses the improved prefix
prices only when the corresponding earlier horizon is already established.
"""
from ..towpath import Invalid
from . import horizon, pressure
from .chain import certificate, doc
from .requests import A, B, C, PERIOD, WAIT
from .store import require
from .timebase import DT

# name: (unit, licensed clock intervals, maximum nonnegative phase credit)
SPECS = {"a15":(15,A,25), "b15":(15,B,12), "a16":(16,A,34),
         "b16":(16,B,16), "c16":(16,C,32)}


def phase_profile(cost, bands):
    """Least subsidy at each phase. A charge includes its 12 busy reads."""
    ok = {i for a,b in bands for i in range(a,b+1)}
    require(ok and min(ok)>=0 and max(ok)<PERIOD and
            PERIOD-max(ok)+min(ok)>=WAIT, "short gap at calendar restart")
    h = [0]*PERIOD
    for _ in range(PERIOD+1):
        p = [max(0,h[(d+1)%PERIOD]-1,
                 (cost-WAIT+h[(d+WAIT)%PERIOD]) if d in ok else 0)
             for d in range(PERIOD)]
        if h == p:
            return h
        h = p
    raise Invalid("no phase potential")


def inspect_profile(h, cost, bands, ceiling):
    require(len(h)==PERIOD and all(type(v) is int and 0<=v<=ceiling for v in h),
            "credit domain")
    for d in range(PERIOD):
        require(h[d]+1>=h[(d+1)%PERIOD], "wait potential")
        if any(a<=d<=b for a,b in bands):
            require(h[d]+WAIT>=cost+h[(d+WAIT)%PERIOD], "request potential")
    return ceiling + 4*(cost-WAIT)


def profiles():
    ans = {}
    for name,(cost,bands,cap) in SPECS.items():
        h = phase_profile(cost,bands)
        require(max(h)==cap,"phase maxima")
        ans[name] = inspect_profile(h,cost,bands,cap)
    require(list(ans.values())==[37,24,50,32,48], "room credits")
    return ans


def fees():
    """Read prefix prices. Invocation order must follow book/range.md."""
    now = doc("data/ledger.json")
    price = now["bill"]
    a, b = price["first5"], now["joint"]
    six = a + min(u for u,_ in b)
    k = a + min(u+v for u,v in b)
    require((a,six,k)==(627,780,946) and price["first6"]==six and price["firstK"]==k,
            "prefix prices")
    return a,six,k


def finish_without_x():
    """First 13 reads; the horizontal path may face either direction."""
    from . import crest
    data = doc("data/crest.json")
    opening = crest.geometry(data)
    require(crest.passage()==(5952,408) and crest.lift(data)[-2:]==[135,10]
            and opening["plate"]==-3048 and opening["trigger"]==4077,
            "end opening and lost lift")
    # Before F4, no uphill horizontal correction, upward main move <=160.
    # Two separated MoveVs share the same remainder. On entry to Climb
    # the 2px snap is from non-upward speed, not added to an upward main move.
    require(DT*160 < 3 and DT*200 < 4 and DT*240 < 5 and DT*280 < 5,
            "integer height rates")
    tops = [3033]
    for t in range(1,14):
        if t <= 12:
            high = max(min(3048,tops[-1])+4,tops[-1]+3)
        else:
            high = max(min(3048,tops[-1])+6,tops[-1]+5)
        tops.append(high)
    require(tops[-2:] == [3073,3078] and max(tops)<3080,
            "could sweep across the crest")
    return len(tops)


def stage5(cap, per):
    a, b = per["a16"], per["b16"]
    # 42 intense reads at 325 then ordinary 125 (see Surge).
    lead = [pressure.crossing(1500, seq)[0] for seq in
            ([52]*272, [325]*42+[125]*154, [360]*170)]
    t = max([cap-40*i-v for i,v in enumerate(lead)] + [cap+20-lead[0],cap+20-120-lead[2]])
    require(lead == [271,195,169] and t==1020, "first visits horizon")
    # Include long words without bounding the number of visits.
    bounds = [16*66-11+40*h-(a*((h+1)//2)+b*(h//2)) for h in range(1,7)]
    bounds.append(65*12+1+7*40)
    require(min(bounds)==1031>t, "5 calendar cut")
    return bounds


def dual_input():
    _, graph = horizon.graphs()   # includes the ghost door!
    require(["5a",37] in graph["6"], "do not delete 6->5a")
    keys = sorted(graph)
    lead = [223 if k=="6" else 193 if k=="5a" else 230 for k in keys]
    subsidies = [{"5":37,"5a":24,"6zb":48}.get(k,15) for k in keys]
    # After the burst ends, the shortest walk may continue or restart.
    # A free return to 1 does not transfer a bank. Allow either suffix.
    from .requests import distances
    d = distances(graph)
    cost = [min(d[k]["G"], d["1"]["G"]) for k in keys]
    require(all(lo<=min(279+d["1"][k]-20,170+max(111,d["1"][k])-20,
                        223+d["6"][k],156+max(d["6"][k],37 if k=="5a" else 74))
                for k,lo in zip(keys,lead)), "entry cost")
    arcs = [(keys.index(u),keys.index(v),w) for u in keys for v,w in graph[u] if v!="G"]
    return keys,lead,subsidies,cost,arcs


def potentials(data):
    keys,_,subsidy,stop,arcs = data
    h = [price-credit for price,credit in zip(stop,subsidy)]
    for _ in range(len(keys)):
        for u,v,d in arcs:
            h[u] = min(h[u],d-subsidy[u]+h[v])
    return h


def inspect_dual(data, h):
    keys, lead, b, fees, arcs = data
    require(len(h)==len(keys) and all(type(x) is int and x>=0 for x in h), "room domain")
    require(all(h[u]+b[u] <= fees[u] for u in range(len(h))), "finishing potential")
    require(all(h[u]+b[u] <= d+h[v] for u,v,d in arcs), "room potential")
    # Arrival potential has the same sense as physical cost, not value.
    return min(a+x for a,x in zip(lead,h)) + 15*68 - 11


def stage6(available,per):
    data = dual_input()
    keys, lead, subsidies, stop, arcs = data
    require(all(b=={"5":per["a15"],"5a":per["b15"],"6zb":3*16}.get(k,3*5)
                for k,b in zip(keys,subsidies)), "unit accounting")
    price = inspect_dual(data,potentials(data))
    require(price == 1262 > available and available-min(lead)-min(stop)<=1100,
            "pre-6b short proof")
    return price


def stage_z(k, tail, per):
    g, _ = horizon.graphs()
    raw, _, _ = horizon.enumerate_z(g)
    # Use the full 23, not 21, from K to Z. Account for 5 more reads in 7.
    start = k + 8 - 1 + 7 + 9
    budget = horizon.LIMIT - start - tail + 5
    first = certificate("tunnel6a")["cuts"]["arrival"]
    require(first-(start-k)>=72 and start==969, "Z calendar")
    long = budget - (40+5*37) - 200
    gold = budget+20-10*37-200
    no_phase, one_car = [], []
    # Try every three- and five-door word BEFORE deleting 7zb.
    for w,cam,end,_ in raw:
        v = w.split()
        if len(v)>6:
            continue
        left = budget-cam-end
        if len(v)==6 and end==223:
            no_phase.append(left)
        else:
            non_c = [u for u in v if u not in ("6b","7")]
            require(v.count("6b")==1 and set(non_c)<= {"cut","6c","7z"}
                    and len(non_c)<=4, "lost a short suffix")
            one_car.append(left)
    limit = max(*no_phase, long, gold)
    require(len(no_phase)==9 and len(one_car)==3 and limit==1008, "itinerary classes")
    require(budget==1431 and max(one_car)==1088, "Z totals")
    danger = pressure.worst(14000,limit,72)
    require(pressure.room(danger)>0 and pressure.room(pressure.worst(14000,limit+1,72))<0,
            "stronger time budget")
    # For the three remaining itineraries no cold allowance is used.
    pre = pressure.crossing(14000,[360]*200)[0]
    due = 16*68 - 11 - per["c16"] - 4*(16-12)*5
    require(max(one_car)-pre<=1100 and pre+due==1093>max(one_car),
            "last single-car cut")
    return limit,danger,due+pre


def check():
    prices = profiles()
    tail, six_nine, _, hold = horizon.reserve()
    wider = min(tail+finish_without_x(),512,521)
    five,six,k = fees()
    a = stage5(horizon.LIMIT-five-six_nine-wider,prices)
    b = stage6(horizon.LIMIT-six-hold-wider,prices)
    c = stage_z(k,wider,prices)
    return dict(tail=wider,first=min(a),second=b,Z=c)


def source():
    """Export the small certificates, not the tables used in the archived DP."""
    import re
    from .store import location
    text = location("lean/Shadow.txt").read_bytes().decode()
    data = dual_input()
    _, lead, subsidies, stop, arcs = data
    for k,v in (("LEAD",lead),("SUB",subsidies),("STOP",stop),
                ("EDGES",arcs),("POT",potentials(data))):
        text = text.replace("%%"+k+"%%",str(v))
    for name,(unit,bands,_) in SPECS.items():
        text = text.replace("%%"+name+"%%",str(phase_profile(unit,bands)))
    lines = ["#print axioms "+k for k in re.findall(r"^theorem (\w+)",text,re.M)]
    text = text.replace("%%PRINT%%","\n".join(lines))
    require("%%" not in text, "unresolved certificate")
    return text.encode()


if __name__ == "__main__":
    print(check())
