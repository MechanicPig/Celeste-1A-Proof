"""Cut tests on two intentionally different overestimates of connectivity.

This does not derive collision geometry. A deleted room or edge that
disconnects an *overestimate* must be used by every real completion.
"""
from collections import deque
import json

from .towpath import ROOT, certificate, require, sha


def graphs():
    data = (ROOT/"data/doors.json").read_bytes()
    require(sha(data) == "45663f70bcd62b8e1ddfb522131bfe60473dd01a25dcb17aeefbf254eb38e789",
            "room snapshot")
    z = json.loads(data)
    require(z["chambers_source"] == certificate()["parents"]["bubblegate"], "door provenance")
    return z


def reach(adj, start="1", omit=(), skip=()):
    """Unweighted. Used for disconnection, not dynamic costs."""
    if start in omit:
        return {}
    seen = {start:0}
    q = deque([start])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in omit and (x,y) not in skip and y not in seen:
                seen[y] = seen[x] + 1
                q.append(y)
    return seen


def mandatory(adj):
    return {k for k in adj if "end" not in reach(adj, omit={k})}


def first_edges(adj, goals):
    before = reach(adj, omit=goals)
    return {(x,y) for x in before for y in adj[x] if y in goals}


def stage_history(adj):
    """Order first choice, east chamber, B, end. In each phase:
    0 absent, 1 entered Z, 2 initiated flight after entering Z.
    Even impossible repetitions are allowed. No acyclicity assumption.
    """
    root = ("9",0,0,(0,0,0))
    seen = {root}
    q = deque([root])
    count = 0
    ends = []
    while q:
        node, side, stage, past = q.popleft()
        if node == "end":
            require(side and stage == 2, "missing branch")
            ends.append((side,past))
            continue
        for new in adj[node]:
            p, t = side, stage
            if not p and new in ("10","10a"):
                require(node == "9b", "branch source")
                p = 1 if new == "10a" else 2
            if new in ("11:E","11z","12","end"):
                require(p != 0, "bypassed both doors")
            if new == "11:E" and not t:
                require(node == "10a", "first east chamber entered elsewhere")
                t = 1
            if new == "12" and t != 2:
                require(node == "11:E" and t == 1, "entered B before A")
                t = 2
            if new == "end":
                require(node == "12a" and t == 2, "unexpected final door")
            for fly in range(2 if node == "11z" else 1):
                b = list(past)
                if fly:
                    require(b[stage] > 0, "flight without entering Z")
                    b[stage] = 2
                if new == "11z":
                    b[t] = max(b[t],1)
                target = (new,p,t,tuple(b))
                count += 1
                if target not in seen:
                    seen.add(target)
                    q.append(target)
    return len(seen), count, ends


def category(z):
    a,b,c = z
    return 6 if a == 2 else (3 if a else 0) + (1 if b else (2 if c else 0))


def individual(side, z):
    """Price the 54 terminal labels before grouping them into the 14 cases."""
    a,b,c = z
    basic = (601,511) if a else (419,458)
    if a == 2:
        rest = 278+225+18
    elif b:
        rest = (37 if a else 111) + 213
        if max(b,c) == 2:
            rest += 278+111
        elif c:
            rest += 37+74+259+18
        else:
            rest += 37+305+47
    elif c:
        rest = 179+74 + (278+259 if c == 2 else 213+71+74+47)
    else:
        rest = 179+305+47
    return basic[side-1] + rest


def check():
    z = graphs()
    coarse, fine = z["projection"], z["chambers"]
    order = z["mustInOrder"]
    require(len(order) == 14 and mandatory(coarse) == set(order), "room cuts")
    require(reach(coarse)["end"] == z["minimumDoorCount"] == 19, "door count")
    for i, r in enumerate(order):
        require(not set(order[i+1:]) & reach(coarse,omit={r}).keys(), "order " + r)
    tight = sorted([u,v] for u in coarse for v in coarse[u]
                   if "end" not in reach(coarse, skip={(u,v)}))
    require(tight == z["singleMandatoryEdges"], "edge cuts")
    for duo in (("6b","s0"), ("6c","7z"), ("10","10a")):
        require("end" not in reach(coarse, omit=set(duo)), "pair")
        require(all("end" in reach(coarse, omit={r}) for r in duo), "not minimal in this graph")
    fork = {("9b","10"),("9b","10a")}
    require(first_edges(coarse,{"10","10a"}) == fork, "first fork")
    require("end" in reach(coarse, skip={("9b","10a")}), "counterexample missing")
    require("end" not in reach(fine, skip={("9b","10a")}), "E not mandatory")
    require("end" in reach(fine,"10"), "discarded W first")
    states, count, ends = stage_history(fine)
    require((states,count,len(ends)) == (2942,16512,54), "branch automaton")
    fees = certificate()["payments"]["knot"]
    for side in (1,2):
        for group in range(7):
            values = [individual(p,h) for p,h in ends if p==side and category(h)==group]
            require(values and min(values)==fees[side-1][group], "undercharged history")
    return {"cuts":len(order),"states":states,"edges":count,"terminal_labels":len(ends)}
