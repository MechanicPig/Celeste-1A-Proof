"""Sundial: longer first crossings, gate-specific resets and dated receipts."""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
import json
import re
import struct

from . import crossbar as cb, crosskern as ck, network
from . import sun_seed as op, sun_dates
from .store import require, raw, sha, ROOT

HERE = ROOT/"cases"/"sundial"
SPARE = (*op.ABOVE,*op.PRESS,*ck.BASE)
ALL = (*SPARE,*ck.STEPS)
ENDS = dict(west=64,low=106,again=3,A=128,W=132,
            **dict.fromkeys(op.PRESS,133))
SCALE = 8
HASH = "0e7b00e688ff3ee73415fcd41d563be3bbb6c9dbfb90337e601cb0c2f7ffb7be"


@lru_cache(maxsize=1)
def index():
    b = (HERE/"index.json").read_bytes()
    require(sha(b)==HASH,"Sundial catalogue changed")
    r = json.loads(b)
    require(tuple(r)==ALL,"Sundial inventory")
    return r


def text(k,rec):
    b = (HERE/(k+".out")).read_bytes()
    require(sha(b)==rec["out"],"Sundial ledger "+k)
    return b.decode("ascii").splitlines()


def calendar(k,rec,expand):
    p = rec["calendar"]
    require(k in op.PRESS and p["file"]=="cases/sundial/"+k+".xz","unknown calendar")
    b = (HERE/(k+".xz")).read_bytes()
    require(sha(b)==p["compressed"],"compressed dates")
    if expand:
        mask = sun_dates.unpack(b,p["id"])
        require(len(mask)==p["size"],"size of date filter")
        return mask
    return None


def prior(net,k,rec):
    depth = rec["end"]
    if k not in cb.SPECIAL:
        require(not ("patch" in rec or "parent" in rec),"extraneous material")
        b = cb.lens(net,k,rec)
    else:
        require(cb.parent(net,k)["id"]==rec["parent"],"parent mismatch")
        old = cb.index()[k]
        original = cb.packed(net,k,old)
        require(("patch" in rec)==(depth>old["end"]),"wrong number of pages")
        if depth>old["end"]:
            p = rec["patch"]
            require(p["file"]=="cases/sundial/"+k+".xz","unknown extension")
            original += raw(p)
        b = cb.prefix(original,depth,32 if k in ck.RICH else 4)
        require(depth<=old["end"] or len(b)==len(original),"trailing page")
    require(sha(b)==rec["guide"],"different ordered guidance "+k)
    return b


def inputs(net,k,rec):
    if k in ck.STEPS:
        grid = raw(ck.node(net,"b")["inputs"]["cells"])
        spec = ck.node(net,k)
        geo, = [v for key,v in spec["inputs"].items() if key in ("ground","city","cells","grid")]
        require(sha(grid)==geo["id"],"unequal sequel boards")
        data = {"cells":grid}
        if k in ck.EDGE:
            data["guide"] = prior(net,k,rec)
        return data,["cells",str(rec["end"]),"guide" if "guide" in data else "-",
                     "seed" if "guide" in data else "first"]
    if k=="again":
        return {"cells":raw(ck.node(net,"b")["inputs"]["cells"])},["cells","160","64","0"]
    n = str(ENDS[k])
    tables = op.book()
    g = tables["tind"]["inputs"]["g"]
    a = tables["sead"]["inputs"]["test"]
    require(a["lens"]==129 and all(g["id"]==tables[i]["inputs"]["g"]["id"]
            for i in ("sead","west","tinl","waved")) and
            all(g["id"]==ck.node(net,i)["inputs"]["cells"]["id"] for i in ck.BASE),
            "unequal entry board or deadline")
    if k in ck.BASE:
        v = raw(a) if k=="A" else calendar("landward",index()["landward"],True)
        return {"cells":raw(g),"prior":v},["cells",n,"320","0","-","prior","1",n,"-","-"]
    data = {"g":raw(g)}
    if k in op.PRESS:
        data["test"] = calendar(k,rec,True)
        i = op.PRESS.index(k)
        if i:
            p = op.PRESS[i-1]
            data["keep"] = calendar(p,index()[p],True)
    return data,["g",n,"320","0","test" if "test" in data else "-",
                 "keep" if "keep" in data else "-","1",n,"-","-"]


def entry(k,rec,lines):
    p = re.fullmatch(r"Cleared (\d+) red (\d+) tainted (\d+) support (\d+) terminal (\d+)",lines[-1])
    require(p is not None,"entry clearance "+k)
    checked,red,bad,kept,hits = map(int,p.groups())
    require(checked>=hits and 0<=red<=checked,"bad clearance count")
    n = ENDS[k]
    if k in ck.BASE:
        require(lines[-3:-1]==["Price 0 absent 0","Unique "+str(sum(c for _,c in rec["dates"]))],
                "entry fee")
        log = lines[:-3]
    else:
        log = lines[:-1]
    rows = []
    dates = Counter()
    raw_count = 0
    before = {"again":1,"A":17,"low":2}.get(k,34)
    for l in log:
        if l.startswith("alarm "):
            d,s,m = map(int,l.split()[1:])
            require(k in ck.BASE and d==len(rows)+1 and cb.LAST[k]<d<=n
                    and s>=m>0 and d not in dates,"unordered alarm")
            raw_count+=s
            dates[d]=m
            continue
        vals = [int(v) for v in l.split()]
        require(len(vals)==20 and min(vals)>=0 and vals[:2]==[len(rows)+1,before],
                "lost prefix "+k)
        before = vals[4]
        rows.append(vals)
    require(len(rows)==n and (k in ("west","again") or not before),"unclosed sweep")
    volume = sum(v[1] for v in rows)
    require(checked>=volume and bad<=volume,"reach cost")
    if k in op.ABOVE:
        require(red==bad==kept==hits==0,"early broad passage")
    elif k in op.PRESS:
        require(0<hits<checked and 0<red<checked and 0<bad<volume and
                kept>0 and 4*(kept+n)==rec["calendar"]["size"],"stamp propagation")
    else:
        require(checked==red and bad==volume and not kept and hits>=raw_count>0
                and [list(q) for q in sorted(dates.items())]==rec["dates"] and
                list(dates)==list(range(cb.LAST[k]+1,n+1)),"alarm accounting")
    return dates,checked


def strikes(net,k,rec,lines,incoming):
    """No inference from the number of distinct hash keys alone.

    A packet is accounted for on its actual date. A fork does not discharge
    the residuals. That requires their own east-door proof.
    """
    parent = ck.EDGE.get(k)
    job = ck.node(net,k)
    src = job["programs"]["source"]
    first = 0 if parent else -SCALE
    last = rec["end"]
    require(0<last<int(src["args"][1]) and last<=(53 if k in ("dive","north","k7") else 48)
            and len(lines)==last-first+2 and rec["supply"]==(parent or "first"),
            "window or supply "+k)
    previous = {}
    for l in raw(src["ledger"]).decode().splitlines():
        if re.match(r'^\d+ ',l):
            row = l.split()
            previous[int(row[0])] = int(row[4])
    read = put = lost = split = size = 0
    dates = Counter()
    for i,line in enumerate(lines[:-1],first):
        row = list(map(int,line.split()))
        require(len(row)==11 and row[0]==i and min(row[1:])>=0,"malformed transfer")
        _,p,seen,total,pending,miss,released,x,direct,pieces,wide = row
        n = direct+pieces
        require(p==(18375 if i<=0 else previous[i]),"source mismatch")
        require(total==pending+miss+n and wide<=total and
                ((20<=x<240) if pending else not x),"balance")
        read += incoming[i]
        require(read==seen and put+n==released,"packet count")
        require((i>=0 or not n) and (i>0 and parent or not miss),"early removal")
        if k in ck.RICH:
            step = cb.dock.books()[k]["cfg"][3]
            require(not miss or i%step==0,"off-calendar clip")
        if n:
            dates[i]=n
        put+=n
        split+=pieces
        lost+=miss
        size+=total
    require(put and read==sum(incoming.values()),"unused packets")
    if k in ("north","k7"):
        require(last==53 and pending>0 and re.fullmatch(r"[0-9a-f]{64}",rec["last"])
                and lines[-1]==f"Fork {read} {put} {lost} 53 {pending}","missing remainder")
    else:
        require(not pending and "last" not in rec and
                lines[-1]==f"Caught {read} {put} {lost} {last}","still moving")
    return dates,dict(end=last,admitted=read,issued=put,rejected=lost,examined=size,
                      split=split,pending=pending)


def fetch(net,k):
    from . import sun_pair
    return op.source(net,k) if k in SPARE else sun_pair.build(net,k)


def shift(book):
    require(0<=book<=SCALE,"window displacement")
    return cb.late(network.networks(),{k:cb.text(k,cb.index()[k]) for k in ck.TAIL},book)


def prelude(tables=False):
    net = network.networks()
    ix = index()
    dates = Counter()
    mass = 0
    for k in SPARE:
        r = ix[k]
        require(sha(fetch(net,k))==r["code"],"different entry law")
        if k in op.PRESS:
            calendar(k,r,False)
        if tables:
            inputs(net,k,r)
        late,n = entry(k,r,text(k,r))
        if k in ck.BASE:
            l = cb.index()[k]
            require(sha(ck.build(net,k))==l["code"] and
                    re.fullmatch(r"[0-9a-f]{64}",r["targets"]),"start law")
            early = cb.starts(net,k,l,cb.text(k,l))
            zero = ENDS[k]+1
            require(zero==cb.LAST[k]+1+3 and max(early)==-1 and
                    min(late)==cb.LAST[k]+1,"coverage gap")
            dates.update({t-3:n for t,n in early.items()})
            dates.update({t-zero:n for t,n in late.items()})
        mass+=n
    require(set(dates)==set(range(-8,0)) and sum(dates.values())==3755889,"alarm dates")
    return dates,mass


def transfer(tables=False):
    dates,count = prelude(tables)
    net = network.networks()
    ix = index()
    sent = {}
    stats = {}
    for k in ck.STEPS:
        rec = ix[k]
        require(sha(fetch(net,k))==rec["code"] and re.fullmatch(r"[0-9a-f]{64}",rec["targets"]),
                "law or stream "+k)
        if tables:
            inputs(net,k,rec)
        elif k in cb.SPECIAL:
            prior(net,k,rec)
        a = dates
        if k in ck.EDGE:
            parent = ck.EDGE[k]
            require(rec["incoming"]==ix[parent]["targets"],"parent receipt")
            a = sent[parent]
        sent[k],stats[k] = strikes(net,k,rec,text(k,rec),a)
    last = {k:v["pending"] for k,v in stats.items() if v["pending"]}
    require(last=={"north":234,"k7":200},"check the residual population")
    return dict(moves=count,days=dict(sorted(dates.items())),
                spent=sum(v["examined"] for v in stats.values()),
                split=sum(v["split"] for v in stats.values()),fork=last,
                virtual=[ENDS[k]+1 for k in ck.BASE],limit=shift(SCALE))


def stride():
    # At most one pending and ceil(j/12) later multipliers per term.
    from fractions import Fraction as F
    rate=F(1201,1000)
    factor=lambda j:rate**(1+(j+11)//12)
    v=462*factor(61)+41*sum(factor(j) for j in range(1,62))
    require(v<7105 and 239+7+1+7105*F(4473933,1<<28)<405,"unseen east crossing")
    return 7105


def counters():
    """Verify the float bounds actually used in the short movable prefix."""
    single = lambda a:struct.unpack("<f",struct.pack("<f",a))[0]
    dt = single(0.0166667)
    require(dt*(1<<28)==4473933,"game delta")
    step = single(300*dt)
    # Each count f=0..16 gives maxFall <= 160+5*f plus a small guard.
    # Calc.Approach is monotone for a fixed target. Take the upper float
    # in every bin and allow both targets independently, also a fresh 160.
    limits = {0:160.,16:240.}
    for _ in range(256):
        out = {0:160.}
        for f,v in limits.items():
            down = max(0,f-1)
            up = min(16,f+1)
            for g,u in ((down,max(160.,single(v-step))),(up,min(240.,single(v+step)))):
                out[g]=max(u,out.get(g,160.))
        require(all((u-160.-5*g)*60<=1 for g,u in out.items()),"fall clock")
        limits = out
    timer = single(0.1)
    for _ in range(6):
        require(timer>0,"refill eligible before the seventh check")
        timer=single(timer-dt)
    require(timer<=0,"refill clock")
    return 256


def detours():
    """Return the W-only prices. Direct A has a different preceding floor."""
    from fractions import Fraction as F
    dt = F(4473933,1<<28)
    require(800*dt+F(1,1000)<14 and 1300-2-5-8-15>976,"western transit")
    require(F(1201,1000)**3*dt+F(1,10**6)<F(179,6000),"western coefficient")
    reach = [1292+16+7*n+F(179,6000)*sum(327+41*i for i in range(1,n+1))
             for n in range(13)]
    require(max(reach)<1644,"too fast on return")
    require((148*(327+41*9)+99)//100==1031 and
            1304-9*7-8-F(1031*9*1001,60000)>976,"very far after high reset")
    prices = dict(low=26+107+40, high=min(28,26+2)+26+79+40, second=104+40+26+4,
                  back=118+min(74,104), west=118+42+13, highWest=118+28+26+1,
                  lowWest=109+26+40, newWest=118+42+26, skip=109+64, highSkip=109+28+26+10,
                  four=146+min(38,74), more=5*37-2)
    require(min(prices.values())==173,"reset charge")
    return prices


def bill(summary,starts5,front,middle,after,upper):
    require(starts5==(160,156) and front==638 and middle==777 and
            after==(965,1013) and upper==2887,"Sundial factors")
    require(summary["fork"]=={"north":234,"k7":200} and summary["discharged"]==434 and
            summary["virtual"]==[129,133] and summary["limit"][0]>136+8,
            "undischarged short horizon")
    a,w = summary["virtual"]
    options = (starts5[0]+40+a, starts5[1]+40+w, starts5[0]+170,
               starts5[1]+min(detours().values()))
    require(options==(329,329,330,329),"coupled fee")
    span = min(options)+middle
    last = front+span
    low,west = (last+n for n in after)
    return dict(first5=front,span=span,first9=last,lower=low,west=west,ms=low*17,
                westMs=west*17,gap=upper-low,upper=upper)


def check(tables=False):
    from . import sun_end
    seen=transfer(tables)
    answered=sun_end.check()
    require(sum(seen["fork"].values())==answered["discharged"],"short tail")
    return {**seen,**answered,"clocks":counters(),"speed":stride()}
