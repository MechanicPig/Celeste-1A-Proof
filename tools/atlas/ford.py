"""A funded two-obligation cut between the low entrance to 6a and first 9."""
from __future__ import annotations

from . import monitor as m
from . import support8 as s
from .store import require, ROOT, sha, raw
from .chain import doc
import json

CUT = ROOT/"cases"/"ford"/"cut.json"
INDEX = "51276415dbc06453d186cad140939ff7e7eaff13e4034e839154fd7fa39d443e"
# Numbers of PRICING CLAUSES, not numbers of arcs.
RESERVE = {1:304,4:5,41:45,67:28,80:47}
ARCS = {3:4,28:3,48:4,197:4,456:4}


def original():
    return doc("data/minimum.json")["sufficient"]


def terms(rules,base):
    expected = {1:("@ 7z",300),4:("6b 6c 7",0),41:("@ 6b s0 6c",41),
                67:("@ 6b 6c 7",25),68:("@ 7 8",90),69:("@ 6b 6c 7 8",90),
                80:("7z 8z 8zb 8 8b 9",43)}
    require(all(rules[i][0]==w.split() and base[i]==n for i,(w,n) in expected.items()),
            "Ford source terms")
    return m.weakened(rules,base)


def paid(base,delta=0,detour=0):
    require(type(delta) is int and type(detour) is int and
            0<=delta<=4 and 0<=detour<=1,"Ford budget")
    new = list(base)
    for i,v in RESERVE.items():
        new[i]=v
    new[68]+=delta
    new[69]+=detour
    return new


def table(rules,proposal):
    # This uses a freshly computed cap on 80. The increments on 68/69
    # are separate hypotheses, not a conclusion of this module.
    caps = [[k,d,{68:94,69:91,80:72}.get(i,v)]for i,(k,d,v) in enumerate(rules)]
    return m.weakened(caps,proposal)


def charges(rules,model):
    return [m.tariff(rules,e,range(97)) for e in model[1]]


def savings(rules,model,base,gross):
    old = charges(terms(rules,base),model)
    fresh = charges(table(rules,gross),model)
    changed = {i:b-a for i,((x,y,a),(v,u,b)) in enumerate(zip(old,fresh)) if b!=a}
    require(gross==paid(base) and len(old)==len(fresh)==470 and changed==ARCS,
            "Ford spare prices")
    require(all((x,y)==(v,u) for (x,y,_),(v,u,_) in zip(old,fresh)),"Ford arc")
    return old,fresh


def release(rules,model,base):
    state,arcs,ends=model
    require(len(state)==92 and ends==[[56,4],[86,-1]],"Ford targets")
    gross = paid(base)
    old,fresh = savings(rules,model,base,gross)
    _,origin = m.distances(terms(rules,base),model,range(97))
    # This hypothetical bill only selects a partition. All subsequent
    # inequalities are checked on the funded graph, with no price forecast.
    test = table(rules,paid(base,4,1))
    _,finish = m.distances(test,model,range(97))
    high = [i for i,(a,b) in enumerate(zip(origin,finish)) if b==a+4]
    return origin,high,old,fresh


def anchors(arcs,index,trail):
    v = arcs[index][0]
    for k in reversed(trail):
        require([i for i,e in enumerate(arcs) if e[1]==v]==[k],"Ford ambiguous prefix")
        v=arcs[k][0]
    return v


def receipts(arcs,prices):
    # 97 consumes the same 28 awarded on 28 only via the label of
    # state 20. The other matching 6c clause is NOT added.
    require(anchors(arcs,14,[2])==0 and anchors(arcs,97,[1,8,28])==0 and
            [prices[i][2]for i in (1,8,28,97)]==[301,41,68,130] and
            prices[2][2]==396 and prices[14][2]==130 and
            [i for i,a in enumerate(arcs) if 67 in a[4]]==[28],"Ford direct entrances")
    require(anchors(arcs,456,[230,350])==46 and 52 in arcs[230][4] and
            prices[230][2]==87 and prices[350][2]==49 and prices[456][2]==87,
            "Ford previous cold crossing")
    require(anchors(arcs,408,[2,14,61,193,298])==0 and prices[61][2]==103 and
            prices[193][2]==prices[298][2]==41 and
            prices[408][2]==64,"Ford previous north visits")
    require(anchors(arcs,197,[64])==13 and [i for i,a in enumerate(arcs)
            if 4 in a[4]]==[28,197],"Ford extra 6c")


def label(origin,high):
    start = list(origin)
    require(start[0]==0 and start[20]==407 and start[56]==start[86]==775 and
            len(set(high))==len(high)==56 and all(0<=v<92 for v in high)
            and not {0,20,3}.intersection(high) and {12,43,56,86}.issubset(high),
            "Ford partition")
    start[20]+=3
    return start


def front(p,high,edges):
    require(len(p)==92 and len(edges)==470,"Ford dimensions")
    boundary = []
    for i,(u,v,c) in enumerate(edges):
        require(0<=u<92 and 0<=v<92 and 0<=c and p[v]<=p[u]+c,"Ford potential")
        if u not in high and v in high:
            boundary.append([i,p[u]+c-p[v]])
    return boundary


def sweep(origin,high,old,fresh):
    fixed=label(origin,high)
    first=front(origin,high,old)
    second=front(fixed,high,fresh)
    short = [[i,c] for i,c in first if c<9]
    require(len(first)==len(second)==41 and short==[[i,0]for i in [3,14,48,97,197,456]]
            and min(c for i,c in first if c>=9)==9,"Ford initial crossing")
    require([(i,c)for i,c in second if c<4]==[(14,0),(97,3)]
            and [(i,e)for i,e in enumerate(fresh) if e[:2] in ([3,12],[20,43])]==
                [(14,[3,12,130]),(97,[20,43,130])],"Ford unpaid crossing")
    return dict(origin=origin,labels=fixed,high=high,
                cut=[[i,c,d]for (i,c),(j,d)in zip(first,second) if i==j],edges=fresh)


def build():
    rules,model=m.check_graph()
    proof=sweep(*release(rules,model,original()))
    receipts(model[1],proof["edges"])
    return proof

# Only to rule out alternative *complete* words. This second table does
# not assume any improvement at 7. It is never added to the first one.
EXITS = {9:23,17:16,48:14,50:2,57:28,74:4,75:4,86:69,88:67,91:70}


def holes(groups):
    # The two outgoing checks are ruled out only with a known approach.
    cells = s.turn8.patch(groups)
    boxes = doc("data/port-slices.json")["boxes"]
    require([boxes[k] for k in ("8zb","7","9z")]==
            [[2376,-1888,320,216],[2536,-1672,320,216],[2696,-2048,320,192]],
            "Ford room edges")
    def clear(x,g):
        return not any(cells[i,j] for i in range((x-4)//8,(x+3)//8+1)
                       for j in range((-g-6)//8,(-g-1)//8+1))
    # A standing body contains this smaller one.
    lower = [(x,g) for x in range(2525,2693) for g in range(1648,1672)]
    upper = [(x,g) for x in range(2380,2693) for g in range(1875,1912)]
    require(not any(clear(*a)for a in lower+upper) and
            2524<2536 and 1657-9>=1648 and 2*1874+11<2*1888,"Ford sealed caps")
    lane = [g for x in range(2677,2697) for g in range(1648,1918) if clear(x,g)]
    require(lane==list(range(1768,1787))*20 and
            not any(clear(2717,g) for g in range(1759,1793)) and
            1768-9>=1759 and 2*(1786+5)+11<2*1856,"Ford east lane")
    return [len(lower),len(upper),len(lane)]


def north(groups):
    # Assigned on arc 408 only, after two single units. A visit to 9z of
    # five actions or less cannot renew the upward lift.
    from .receiver import cycles
    require(cycles(.1)==6 and cycles(.16)==10 and cycles(.2)==12,"Ford lift clock")
    facts=s.certificate("spindle")["sections"]["facts"]
    require(facts["9z"]==[["jumpThru",2840,-1888,24,None,[]],
              ["zipMover",2896,-1992,16,24,[[2800,-1992]]],
              ["zipMover",2960,-1920,24,24,[[2960,-1968]]]]
            and not any(x[0]=="zipMover" for x in facts["8"]),"Ford north rooms")
    require(s.turn8.last_drop()==23 and
            max(s.certificate("spindle")["lateCar"])==1898<1899,"Ford actuators")
    # Last rebuild in 8b, not the birth point in 8.
    code=raw(groups["gondola8"]["jobs"]["reset"]["programs"]["source"]["kernel"])
    require(b'src->put(address(24,128,N,a,0),a,0);' in code and
            1936-128==1808 and 1808+5<1899,"Ford station")
    up=(104000+4001-1)//4001
    cold=min(3+up-1,28,26+2)
    require(up==26 and cold==28 and 1+1+28==min(6+1+23,1+1+cold),
            "Ford north split")
    return cold


def deposits(bridge,lower):
    from .network import networks
    groups = networks()
    walls = holes(groups)
    fee = north(groups)
    lower_charge = s.broad()
    r = s.narrow()
    a = s.collected(groups,bridge)
    from . import tide6
    reserve,_ = tide6.check()
    require(lower["both"]==290 and lower["charge"]==396 and
            lower["needs"]=={i:original()[i]for i in s.LEFT} and
            reserve==[260,344,261,304],
            "Ford initial cut")
    require(1379+4*5<1451 and 1337+4*5<1451 and 26>4 and
            lower_charge[5]==8 and a[80]==72 and a[52]==47 and
            r[17]==21 and r[48]==24,"Ford reserves")
    # Clause 50 is the same south exit price as 17 on the OTHER
    # qualified approach. Both are washed by the prior price of 7.
    cap = {**r,**a,1:304,4:5,41:700,50:r[17],57:fee,67:290-261-1,74:700,75:700}
    require(all(cap[i]>=x for i,x in {**RESERVE,**EXITS}.items()),"Ford reserve short")
    return walls,fee


def enhanced(base):
    proposal=paid(base)
    for i,x in EXITS.items():
        proposal[i]=x
    return proposal


def careful(rules,model,proposal):
    adjusted = table(rules,proposal)
    require(s.settlements(adjusted,model,proposal)==5,"Ford shared expenses")
    return charges(adjusted,model)


def strengthen(rules,model,base):
    proposal=enhanced(base)
    for a in (paid(base),proposal):
        require(all(x>=y for x,y in zip(a,base)),"Ford retroactive reduction")
        careful(rules,model,a)
    prices=charges(table(rules,proposal),model)
    quote,levels=m.distances(table(rules,proposal),model,range(97))
    require([prices[k][2] for k in (61,193,298,408)]==[103,41,41,68],"Ford north bill")
    require(levels[56]==quote==775 and levels[86]==779 and levels[0]==0,
            "Ford separation")
    front(levels,[],prices)
    require(anchors(model[1],182,[2,14,59])==0 and
            prices[182]==[36,56,120] and
            [i for i,e in enumerate(prices)if e[1]==56]==[182] and
            [i for i,e in enumerate(prices)if e[1]==0]==[] and
            not any(e[0] in (56,86) for e in prices),"Ford only fast word")
    return dict(higher=prices,potential=levels)


def pack():
    rules,model=m.check_graph()
    return dict(build(),**strengthen(rules,model,original()))


def rendered(data):
    def nums(xs):
        return "["+", ".join(map(str,xs))+"]"
    def items(xs):
        return "[\n  "+",\n  ".join("("+", ".join(map(str,x))+")"for x in xs)+"\n]"
    return "\n".join([
        "def labels : List Nat := "+nums(data["labels"]),
        "def side : List Nat := "+nums(data["high"]),
        "def first : List Edge := "+items(data["edges"]),
        "def nextLabels : List Nat := "+nums(data["potential"]),
        "def second : List Edge := "+items(data["higher"])])

def compare(data,lean):
    require(data==pack(),"Ford replay")
    require(lean.count(rendered(data))==1,"Ford theorem table")
    return len(data["higher"])


def path(edges,ids):
    v=paid_total=0
    for i in ids:
        a,b,c=edges[i]
        require(a==v,"Ford broken path")
        paid_total+=c
        v=b
    require(v in (56,86),"Ford terminal")
    return paid_total


def margins(rules,model,data):
    # Raising a real price takes physics. The following evaluations are
    # conditional sensitivities of the finite graph only.
    base=original()
    direct=[2,14,59,182]
    rewind=[1,8,28,97,216,333]
    west=[3,18,76,210,315,420]
    plain=data["edges"]
    require([path(plain,ids)for ids in (direct,rewind,west)]==[775,778,779],
            "Ford witnesses")
    cases=[]
    for j in range(5):
        tariff=paid(base,j,max(0,j-3))
        prices=careful(rules,model,tariff)
        d=[p+(j if i in data["high"] else 0)for i,p in enumerate(data["labels"])]
        front(d,[],prices)
        require(d[56]==d[86]==path(prices,direct)==775+j,
                "Ford variable toll")
        cases.append(d[56])
    require(path(data["higher"],direct)==775 and path(data["higher"],west)==779,
            "Ford sharpness")
    return cases


def check(joined):
    b=CUT.read_bytes()
    require(sha(b)==INDEX,"Ford index")
    data=json.loads(b)
    size=compare(data,(ROOT/"lean"/"Ford.lean").read_text(encoding="utf8"))
    walls,credit=deposits(joined["7-9"],joined["K6-7"])
    rules,model=m.check_graph()
    quotes=margins(rules,model,data)
    return dict(edges=size,cut=len(data["cut"]),walls=walls,north=credit,
                endpoints=[data["potential"][k] for k in (56,86)],curve=quotes)
