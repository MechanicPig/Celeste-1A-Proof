"""Independent checks of dates, support chains, frozen inputs and alarms."""
from __future__ import annotations

from collections import defaultdict

from .towpath import (CONTROLS, certificate, docket, geometry, lens, lens_shape,
                       names, opening, parse_layers, program, received, require,
                       row_key, rows, sections, sha, sorted_digest, trace)


def price(r, d):
    """Which run covers this first genuine activation date and elapsed time?"""
    require(25 <= r <= 81 and d >= 1 and 69 <= r+d <= 86, "activation domain")
    if r >= 40:
        index = 0 if r <= 47 else 1 if r <= 56 else 2
        return "ft"+"EFG"[index], max(69, (40,48,57)[index] + d)
    index = 0 if r <= 27 else 1 if r <= 30 else 2 if r <= 34 else 3
    b = (25,28,31,35)[index]
    p = max(69,b+d)
    if p >= 78:
        return "bt"+"ABCD"[index], p
    if index == 2 and d <= 44:
        return ("ss31",p) if r <= 32 else ("ss33",max(69,33+d))
    if index == 3:
        return "tierD",p
    return "focus"+"ABC"[index],p


def check_openings():
    coverage = certificate()["coverage"]
    offers = defaultdict(set)
    dates = defaultdict(set)
    count = 0
    for r in range(25,82):
        for t in range(max(69,r+1),87):
            d = t-r
            key, day = price(r,d)
            lo, hi, n, *_ = coverage["issuer"][key]
            require(lo <= r <= hi and d <= n and day <= t, "unpaid history")
            require(day == max(69,lo+d) and n == docket(key)["days"], "age")
            offers[key].add(day)
            count += 1
    offers["pfI"] = set(range(69,87))
    for k, v in offers.items():
        require(v <= set(coverage["windows"][k]), "missing offer: " + k)
    for g, (recipe, dates_seen, n, size, terms, items, bounds, chain) in coverage["buyers"].items():
        entry = "post" + g
        bill = sections()[g]
        paid = [row_key(b)[0] for _, b in bill]
        require([min(paid), max(paid)] == dates_seen and len(bill) == size, "dates "+g)
        require(n + min(paid) == 128, "length "+g)
        require(docket(entry)["parameters"][-1] == terms, "static alarm")
        for a, b in bill:
            dates[a].add(row_key(b)[0])
        intake = []
        for record in rows(received(entry)):
            t, code = row_key(record)
            require(((code >> 40) & 3) == 1 and 23 <= t <= 31, "early interaction")
            intake.append(t)
        require(len(intake) == items and [min(intake),max(intake)] == bounds, "late motion")
        if len(chain) == 1:
            require(chain == [entry] and terms == 0, "no secondary coverage")
        else:
            require(chain == [g+str(i) for i in range(len(chain))], "stage order")
            require(docket(chain[0])["parameters"][-1] == terms, "no head loss")
        check_chain(chain)
    for k, span in offers.items():
        emitted = {row_key(b)[0] for b in rows(received(k))}
        require(emitted & span <= dates[k], "buyer calendar: "+k)
    return count


def check_chain(path):
    mask = None
    for j, v in enumerate(path):
        p = docket(v)
        require(p["previous"] == mask, "unproved pruning: " + v)
        mask = p["proposed"]
        require(bool(mask) == (j+1 < len(path)), "unpaid suffix: " + v)
    require(docket(path[-1])["parameters"][-1] == 0, "live alarm: " + path[-1])


def check_cuts():
    for names0 in (["bond0","bond1","bond2"], ["fund0","fund1","fund2"]):
        check_chain(names0)
    for k in ("ss31","ss33"):
        require(docket(k)["days"] == 44 and
                docket(k)["previous"] == docket("bond0")["proposed"], "44-day reuse")
    for k in ("free19","reservehigh","reservelow","reservewide","dryR","ride1"):
        p = docket(k)
        require(p["alarms"][0] == p["parameters"][-1] == 0, "future")
        if k.startswith("reserve"):
            require(p["alarms"][1] == 0, "reset has moving cases")
    require(docket("dryR")["packets"] == 0, "static reset")
    require(docket("ride1")["count"] == 19024, "missing rider")
    for k, target in (("dockA",25),("pulseR",18)):
        require(docket(k)["alarms"][0] == target, "first contact")
    for k, idx in (("clzero",[23,26]),("clsigned",[23,28]),("clonce",[23,26]),("clplus",[25,28])):
        bodies = [row_key(b) for b in rows(received(k))]
        require(idx == [min(t for t, key in bodies if key&511 == x) for x in (84,116)],
                "paired pressure")
    for k,g in CONTROLS.items():
        x, y = docket(k), docket(g+"3")
        require(x["terms"] == (1129 if k == "ceiling" else 182) and
                x["previous"][0] == y["previous"][0], "mismatched control")
        if k == "ceiling":
            require(x["opening"] == y["opening"], "ceiling supplies")
        else:
            require(x["code"] == y["code"], "different discharge programs")
    for g, threshold in [("d",3953),("j",3593)]:
        _, _, entries = certificate()["coverage"]["receipt"][g]
        for t,x,height,phase,clk,_,left,*_ in entries:
            ok = (x == 36 and t <= 75 and clk == 1 and height in (2054,2055)) if g == "d" else (
                36 <= x <= 41 and t == 76 and clk in (1,2) and 2049 <= height <= 2055)
            require(ok and phase == 4 and -left >= threshold, "cross-gate predicate")


def check_run(k):
    r = docket(k)
    program(k)
    geometry(k)
    raw = trace(k)
    heading, tab, digits = parse_layers(raw,r["days"])
    payload = opening(k)
    if "raw" in r:
        data = received(k)
        if r.get("multiset"):
            require(sorted_digest(data) == r["multiset"], "row multiset " + k)
    if r["phase"] == "control":
        require(digits[-1] == r["terms"], "contrast " + k)
        return 0
    require(heading == r["receipt"] and digits == r["parameters"], "contract " + k)
    if payload:
        require(int(heading.split()[1]) == r["count"], "packet count")
    if "alarms" in r:
        hit = [next((row[0] for row in tab if row[i]), 0) for i in range(5,15)]
        require(hit == r["alarms"], "probe mismatch")
    for step in ("previous","proposed"):
        q = r[step]
        if not q:
            continue
        mask = lens(q[0])
        counts = lens_shape(mask,r["days"])
        require([len(counts),sum(counts),sha(mask)] == q[1:], "bad cut")
        if step == "proposed":
            require(sum(counts[:-1]) == digits[3] > 0 and digits[1] > 0, "missing colours")
    if not r["proposed"]:
        require(not any(digits[1:4]), "unasked colour")
        if r["phase"] != "buyer":
            require(digits[-1] == 0, "unpaid alarm: "+k)
    return digits[0]


def validate():
    data = certificate()
    require(len(set(names())) == 71 and set(names()) == set(data["replay"]),
            "all paid checks")
    total = sum(check_run(k) for k in names())
    require(total == sum(x["checks"] for x in data["checks"].values()), "work count")
    check_cuts()
    cases = check_openings()
    return {"jobs": len(data["jobs"]), "controls":len(data["paired"]),
            "activation_pairs": cases, "tallies": total}
