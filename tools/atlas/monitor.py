"""Rebuild every vertex and every price from the qualified suffix rules.

In the reduced proof the monitor may recognize many more words than are
actually charged. Matching history is free; matching two rules never adds
two physical costs for one passage.
"""
from __future__ import annotations

from heapq import heappush, heappop
from ..prices import read_ledger
from ..doors import graphs
from .store import require

ORDINARY = {"8b","7","8","8zb","6c","9z","7z","6b","8z","7a"}
NO_PORT = {("7","8z"),("8z","7"),("9z","8b"),("8zb","8b"),
           ("7a","8b"),("7","8zb"),("7","7a")}
PATH = ("7", "8", "8b", "9")


def expand(rules, adj, excluded=NO_PORT):
    starts = {}
    for j, (token, _, cost) in enumerate(rules):
        require(len(token)>=2 and cost>=0, "word format")
        starts.setdefault(token[0],[]).append([j,1])
    state = [["@",starts.get("@",[]),0]]
    index = {repr(state[0]):0}
    arcs = []
    ends = []
    for i,(x,history,m) in enumerate(state):
        if x=="9":
            ends.append([i,m])
            continue
        u = "6c" if x=="@" else x
        for v in sorted(set(adj[u]) | {"1"}):
            if (u,v) in excluded:
                continue
            follow, charges = list(starts.get(v,[])), []
            for j,l in history:
                word = rules[j][0]
                if v != word[l]:
                    continue
                if l+1 == len(word):
                    charges.append(j)
                else:
                    follow.append([j,l+1])
            t = m+1 if 0 <= m < 4 and v==PATH[m] else -1
            label = [v,sorted(follow),t]
            ident = repr(label)
            if ident not in index:
                index[ident]=len(state)
                state.append(label)
            cam = 0 if v=="1" else 40 if u in ORDINARY else 37
            arcs.append((i,index[ident],cam,int(cam==40),charges))
    return state, arcs, ends


def tariff(rules, arc, active):
    u,v,cam,floor,ids = arc
    return [u,v,cam+max([floor]+[rules[i][2] for i in ids if i in active])]


def distances(rules, model, active):
    state,arcs,ends=model
    graph=[[] for _ in state]
    for edge in arcs:
        u,v,w=tariff(rules,edge,active)
        graph[u].append((v,w))
    queue=[(0,0)]
    dist=[None]*len(state)
    while queue:
        p,u=heappop(queue)
        if dist[u] is not None:
            continue
        dist[u]=p
        for v,w in graph[u]:
            if dist[v] is None:
                heappush(queue,(p+w,v))
    require(all(d is not None for d in dist), "disconnected")
    return min(dist[i] for i,_ in ends),dist


def check_graph():
    z=read_ledger()["monitor"]
    rules=z["orders"]
    model=expand(rules,graphs()["projection"])
    state,arcs,ends=model
    complete=set(range(len(rules)))
    quote,labels=distances(rules,model,complete)
    ref=z["proof"]
    require(state==ref["states"] and ends==ref["term"],"wrong monitor")
    require([tariff(rules,e,complete) for e in arcs]==ref["edges"],"wrong tariffs")
    require(labels==ref["pay"] and quote==775,"middle price")
    return rules,model


# The following labels are zero-based. Floors 0/1, camera charges and absent
# ports belong to the model; they are NOT among the 97 optional surcharges.
FOUR = (5,31,65,72)
PAIRS = ((16,74),(48,75),(61,95),(62,88))
EXTRA = {5,16,31,48,72,88,95}


def witness(rules, model, erased):
    """An explicit cheaper *abstract* word when some rules are absent."""
    states, arcs, ends = model
    avail = set(range(len(rules))) - set(erased)
    adj = [[] for _ in states]
    for serial, arc in enumerate(arcs):
        u, v, w = tariff(rules,arc,avail)
        adj[u].append((v,w,serial))
    done = set()
    queue = [(0,0,[])]
    while queue:
        price,u,path=heappop(queue)
        if u in done:
            continue
        done.add(u)
        if any(v==u for v,_ in ends):
            return price, path
        for v,w,num in adj[u]:
            if v not in done:
                heappush(queue, (price+w,v,path+[num]))
    raise ValueError("no terminal in monitor")


def verify_word(rules,model,clause):
    """The omitted rules in this clause cannot all be omitted at once."""
    erased = set(clause["drop"])
    steps = clause["edges"]
    permitted = set(range(len(rules))) - erased
    account = current = 0
    for i in steps:
        require(0<=i<len(model[1]),"edge index")
        x,y,w=tariff(rules,model[1][i],permitted)
        require(current==x,"broken walk")
        current,account=y,account+w
    require(current in {p for p,_ in model[2]} and
            account == clause["price"] < 775, "not a witness")
    return erased


def weakened(rules, tariff_list):
    require(len(tariff_list)==len(rules)==97,"tariff count")
    out=[]
    for i,(key,desc,value) in enumerate(rules):
        charge=tariff_list[i]
        require(type(charge) is int and 0 <= charge <= value,"unproved surcharge")
        out.append([key,desc,charge])
    return out


def material():
    from itertools import combinations
    rules, model = check_graph()
    all_tags=set(range(97))
    singles = {i for i in all_tags if distances(rules,model,all_tags-{i})[0] < 775}
    keep = singles | EXTRA
    charges = [row[2] if i in keep else 0 for i,row in enumerate(rules)]
    for i in sorted(keep):
        # Only a certificate generator. Verification below uses no search.
        lo,hi=-1,charges[i]
        while hi>lo+1:
            charges[i]=(hi+lo)//2
            val,_=distances(weakened(rules,charges),model,keep)
            if val<775:
                lo=charges[i]
            else:
                hi=charges[i]
        charges[i]=hi
    reduced=weakened(rules,charges)
    toll,pot=distances(reduced,model,keep)
    words=[]
    for block in ([(v,) for v in sorted(singles)] + list(combinations(FOUR,2)) + list(PAIRS)):
        n,walk=witness(rules,model,block)
        words.append({"drop": list(block),"edges":walk,"price":n})
    return {"price":toll,"single":sorted(singles),"four":list(FOUR),
            "pairs":[list(p) for p in PAIRS],"witnesses":words,
            "sufficient":charges,"potential":pot}


def minimal_support(proof):
    """Validate independently: no Dijkstra path or greedy result is trusted."""
    from itertools import combinations
    rules,(states,arcs,ends)=check_graph()
    labels=set(range(97))
    single=set(proof["single"])
    four=proof["four"]
    pairs=proof["pairs"]
    groups = [single,set(four)] + [set(t) for t in pairs]
    used=set()
    for block,n in zip(groups,[41,4,2,2,2,2],strict=True):
        require(len(block)==n and block <= labels and not used & block, "groups overlap")
        used.update(block)
    must = {frozenset([x]) for x in single}
    must.update(frozenset(p) for p in combinations(four,2))
    must.update(frozenset(p) for p in pairs)
    for word in proof["witnesses"]:
        part=frozenset(verify_word(rules,(states,arcs,ends),word))
        require(part in must, "spurious deletion witness")
        must.remove(part)
    require(not must,"unjustified necessity")
    lower=len(single)+len(four)-1+len(pairs)
    charges=proof["sufficient"]
    table=weakened(rules,charges)
    require(sum(bool(v) for v in charges)==lower==48,"size of sufficient set")
    pot=proof["potential"]
    require(len(pot)==len(states) and pot[0]==0 and all(type(t) is int and t>=0 for t in pot),
            "potential domain")
    for a in arcs:
        x,y,c=tariff(table,a,labels)
        require(pot[y]<=pot[x]+c,"unpaid reduced edge")
    require(min(pot[i] for i,_ in ends)==proof["price"]==775,"reduced price")
    return lower
