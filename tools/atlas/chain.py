"""Recompute the bill from archived local claims, no copied global total.

The physical cover lemmas are explicit hypotheses, NOT established by a
checksum. In particular a rejected controller only prices its own roots.
"""
from __future__ import annotations

from functools import lru_cache
import json

from .store import location, require, sha
from .monitor import minimal_support
from ..prices import read_ledger


def doc(path):
    return json.loads(location(path).read_bytes())


@lru_cache(None)
def certificate(k):
    return doc("derivations/"+k+"/certificate.json")


def catalogue(ledger):
    studies=doc("data/studies.json")
    articles=0
    for k,study in studies.items():
        for path,fingerprint in study["documents"].items():
            require(path.startswith("derivations/"+k+"/") and
                    sha(location(path).read_bytes())==fingerprint, path)
            articles+=1
    for k,v in ledger["parents"].items():
        require(studies[k]["original"]==v, "study parent "+k)
    return len(studies),articles


def rates(ledger, refs, proof):
    orders=ledger["monitor"]["orders"]
    for i, ((name,key,cites),row) in enumerate(zip(refs,orders,strict=True)):
        d=certificate(name)
        for path in key.split("."):
            d=d[path]
        require(d[i]==row and cites and all(location("derivations/"+x+".md")
                                            for x in cites), "tariff link "+str(i))
    return minimal_support(proof)


def early():
    # Iris: the last refusal is the envelope *before* the lip argument.
    s=certificate("iris1")["passes"]
    require(s["active"][-1]==79 and len(s["stages"])==len(s["active"]), "first ceiling")
    one=s["active"][-1]+1+40
    l=certificate("lamina")
    table=l["tables"]
    def lower(name):
        r=table[name]
        require(not r["daysFound"] and r["tally"][1:]==[0]*4,"open "+name)
        return r["days"]+1
    # A late handoff may retain an unused multiplier. No extrapolation.
    first=min(lower("roof2")+40,150,149)
    narrow=lower("pass2")-1+40
    levels=[[first,narrow,min(lower("signed3")+40,138,148)],
            [narrow+1,None,min(lower("atrium3")+40,138,148)]]
    require(levels==l["levels"],"2/3 interface")
    four=one+min(lo+next_cost for lo,_,next_cost in levels)
    g=certificate("gable4")
    v=certificate("vane3b")
    arms=[]
    for name in ("t80x","t75x"):
        packet=v["successor"][name]
        require(packet["levels"][1:]==[0]*4, "3b overestimate")
        arms.append(packet["days"]+1)
    # Cold domain for a later entry, and reset/return branches are
    # independent cover lemmas in Vane/Transfer and Gable/Moving.
    a=min(g["four"])-40
    bands=[[a,76,arms[0]],[77,80,arms[1]],[81,None,73]]
    costs=[lo+pay+80 for lo,_,pay in bands]+[235,236]
    require(bands==v["tiers"] and costs==v["branches"],"4/3b interface")
    return [one,one+first,four,four+min(g["four"]),four+min(costs)]


def socket():
    five=certificate("dovetail5")
    six=certificate("casement6")
    wide=certificate("linchpin6")["other"]
    a=min(five["alternatives"])
    w=five["joint"][1][0]
    require(w==five["joint"][2][0] and five["joint"][0][0]==a, "incoming arms")
    prices=[]
    for r,suffix in zip(six["prices"],["A","W"],strict=True):
        n=r["plate"]["n"]
        q=r["quotes"]
        require([q[k+suffix]["t"] for k in ("rate","hot","spec")]==[51,69,42] and
                q["spec"+suffix]["n"]==n and
                q["spec"+suffix]["counter"][1].endswith(" terminal 34"),"open plate")
        # The final 34 claims require the local gravity argument in CUT.md.
        prices.append(n+1+40)
    joint=[[a,prices[0]],[w,prices[1]],[w,min(wide)]]
    require(joint==six["joint"],"incompatible 5/6 payment")
    return joint


def middle(ledger):
    ws=certificate("watershed6")
    allowances=[min(ws["costs"]["cases"])+80]
    allowances.extend(min(r) for r in ws["returns"]["prices"].values())
    nominal=ledger["monitor"]["orders"]
    key=[nominal[i][2] for i in [0,68,85,84]]
    require(min(allowances)==key[0] and certificate("gondola8")["invoice"]==key[3],
            "direct trunk")
    edges=[w+40 for w in key]
    p=doc("data/minimum.json")
    size=rates(ledger,doc("data/rate-links.json"),p)
    require(sum(edges)==p["price"], "not tight in abstract graph")
    return edges,size


def eastern():
    t=certificate("archway10")
    p=t["jobs"]
    require(p["dew"]["summary"]["terminal"]==p["startR"]["summary"]["terminal"]==0,
            "10a exit")
    pair=[p[k]["n"]+1 for k in ("dew","startR")]
    require(pair==t["rates"],"10a allowance")
    out=min(40+min(pair[0],26+pair[1]),80+178,111+102)
    require(out==t["schedule"]["price"],"10a price")
    return out


def chamber():
    v=certificate("vernier11")
    jobs=v["runs"]["cases"]
    # First sensor date and suffix horizon from two different tables;
    # rebate is a reconstruction, not a new fresh start.
    quote={"early":53,"rare":58,"last":61,"late":68,"again":53+26,
           "newborn":min(110,84+26),"attic":0,"rebate":26}
    require(all(jobs[name]["summary"]["terminal"]==0 for name in quote),
            "a colour hint is not a refusal")
    direct=min(d+jobs[name]["n"]+1 for name,d in quote.items())
    # Reuse only 59 of the earlier 86. See bell11.back: this no longer
    # needs any of the 86-day moving tables of Cleft.
    turns=[28+80+31,80+59,3*37+31]
    require(min(turns)==direct and v["rewind"]==[139,166,142],
            "11:E projection")
    return min([direct,*turns])+40


def heights():
    t=certificate("slalom12")
    needle=certificate("needle12a")
    # Contradiction at combined physical cost <=224:
    # r<=104 and r-k<=89 and, if a passenger, r-a<=81.
    refused=[104,89,81]
    sums=[x+y+1 for x,y in zip(t["conditions"],refused,strict=True)]
    require(len(needle["clocks"]["active"])==4*28, "missing passenger dates")
    direct=min(sums)+80
    reset=t["conditions"][0]+131+80
    longer=t["longer"]
    require([min(sums),direct]==t["direct"] and reset==t["rebuild"] and
            min(direct,reset,longer)==t["offer"], "12/12a")
    return min(direct,reset,longer)


def hill():
    history=certificate("mull")
    hot=doc("derivations/arch/terminal.json")["hot"]
    require(hot["records"][-1].split()[2]=="0","active uphill")
    lower=[hot["args"][0]+1]
    for mode in ("pure15","pure23","gap6"):
        t=history["profiles"][mode]
        require(t["passes"][-1]["first"]==0 and t["passes"][-1]["keep"]==0,
                "unpaid end")
        lower.append(t["args"][0]+1)
    # Link the save/re-entry proof to its actual normal root and
    # terminal layer, not to a bare 59 or a clean gameplay sample.
    from .crest import extras, refunds
    from .network import networks
    from .store import manifests
    _,spawn=extras(networks()["passage"],manifests()["mull"]["tasks"])
    due=min(*lower,*refunds(spawn))
    require(due==history["tube"]["ordinary"],"end price")
    return due


def check():
    ledger=read_ledger()
    count=catalogue(ledger)
    first=early()
    combined=socket()
    require(combined==ledger["joint"], "5/6 classification")
    left=min(map(sum,combined))
    edges,retained=middle(ledger)
    bill=ledger["bill"]
    require(first==[120]+[bill[k] for k in ("first3","first4","first3b","first5")]
            and left==bill["fiveK"] and sum(edges)==bill["K9"],"first half")
    # Towpath.check and the 54 histories are verified separately.
    cuts=[first[-1],left,edges[0],sum(edges[1:]),bill["segment"][0],
          eastern(),chamber(),heights(),hill()]
    require(sum(cuts)==bill["lower"] and sum(cuts[4:])==bill["after9"][0],
            "cheapest east arm")
    return {"studies/files":count,"fees":cuts,"support":retained}
