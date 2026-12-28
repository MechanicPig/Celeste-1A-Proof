"""K6 to the first 6c handover and its eastern exit: validate the two-stage tariffs."""
from .store import require,raw
from .network import records
from .chain import certificate
from .layers import summary


def stream(j,tag,data):
    p=j["programs"]["source"]
    rows,daily=records(j,"source")
    n,m=data["n"],data["m"]
    active=bool(j["outputs"])
    require([t[0]for t in daily]==list(range(1,n+1)) and
            len(rows)==n+1+int(active) and all(len(s)==20 for s in daily) and
            all(a[4]==b[1] for a,b in zip(daily,daily[1:])), "missing depth "+tag)
    require(p["kernel"]["id"]==data["code"] and p["ledger"]["id"]==
            data.get("log",data.get("report")) and j["inputs"]["city"]["id"]==
            data.get("world",data.get("grid")),"changed program")
    args=["city",str(n),str(m),"0"]+[k if k in j["inputs"] else "-" for k in ("test","keep")]
    require(p["args"]==args and m==67,"wrong inputs")
    if active:
        require(rows[-2].startswith("Invoice "),"missing stock")
        issued,retained=map(int,rows[-2].split()[1:])
        require(issued>=retained>0 and j["outputs"]["city.arm"]["size"]==64*retained,
                "packet count")
    else:
        issued=retained=0
    cost=summary(rows[-1])
    require(cost["Cleared"]>0 and (cost["terminal"]>0)==("test" in j["inputs"]) and
            all(cost[k]==0 for k in ("red","tainted","support","terminal"))
            ==("test" not in j["inputs"]),"status "+tag)
    return daily,issued,retained,cost


def arbor(nodes):
    paid=handed=0
    claims=certificate("arbor6")["runs"]
    required={**claims["cases"],"wiP":claims["expanded"]}
    require(list(nodes)==list(required),"arm set")
    for key,r in required.items():
        job=nodes[key]
        days,as_seen,count,cost=stream(job,key,r)
        require(r["peak"]==max(max(day[1:5])for day in days) and
                r["summary"]==cost,"capacity")
        if key!="wiP":
            handed+=count
            paid+=cost["Cleared"]
        for owner,(_,fingerprint,n) in r["masks"].items():
            t="test" if owner==key else "keep"
            cell=job["inputs"][t]
            require(cell["id"]==fingerprint and n==cell["stamps"] and cell["lens"]>=r["n"],
                    "wrong filter")
            if t=="keep":
                require(r["prior"]==owner and cell==nodes[owner]["inputs"]["test"],
                        "undeclared predecessor")
            else:
                require(cost["support"]==n,"missing offers")
        v=r.get("extra",{})
        if count:
            require(as_seen==v["delivered"] and count==v["stock"][0] and
                    job["outputs"]["city.arm"]["id"]==v["stock"][2] and
                    v["last"]==r["n"]+v["T"],"origin dates")
        if "sold" in v:
            require(v["units"]==sum(n for _,n,_ in v["sold"]) and
                    list(job["parents"])==[b for b,_,_ in v["sold"]],"receiver ledger")
            for b,_,digest in v["sold"]:
                require(job["parents"][b]["id"]==digest,"shifted origin")
            _,cut,_,*flags=v["order"].split("/")
            require(v["last"]==int(cut)-(9 if flags and int(flags[0])<0 else 30),
                    "terminal day")
    require(handed==claims["relations"] and paid==claims["arcs"],"previous steps")
    return paid,handed


def stock(sources,flows,ancestors,seals):
    counts=[0,0,0]
    prior=certificate("arbor6")["runs"]["cases"]
    overlaps=set()
    for tag,v in sources.items():
        j=flows[tag]
        rows,other,n,t=stream(j,tag,v)
        prefix=v["condition"]
        root=prior[prefix]
        require(v["T"]==root["extra"]["T"] and v["n"]+v["T"]==v["last"] and
                v["T"]<v["first"]<=v["last"] and v["origin"]==root["code"] and
                v["items"]==n and v["issued"]==other and t==summary(v["verification"])
                and j["outputs"]["city.arm"]["id"]==v["stock"] and
                j["inputs"]["ranks"]["size"]==4*n,"calendar mismatch "+tag)
        if v.get("matchedThrough") is not None:
            until=v["matchedThrough"]
            origin=ancestors[prefix]
            before=records(origin,"source")[1]
            require(rows[:len(before)]==before and
                origin["inputs"]["city"]==j["inputs"]["city"] and
                seals[prefix][:2]==[tag,until] and root["extra"]["last"]==until and
                v["last"]==227,"broken historical extension")
            overlaps.add(prefix)
        for i,x in enumerate([t["Cleared"],other,n]):
            counts[i]+=x
    require(overlaps==set(seals) and len(seals)==12,"missing overlaps")
    return counts


def charge(g,claims,prices):
    specs=g["logic"]
    sources=claims["sources"]
    doors=claims["doors"]
    tasks=g["jobs"]
    full={x["condition"]:key for key,x in sources.items() if x["matchedThrough"]}
    total=received=0
    tariffs={}
    for k,z in doors.items():
        j=tasks[k]
        _,_,_,amount=stream(j,k,z)
        require(amount==summary(z["last"]) and sum(amount.values())==amount["Cleared"]
                and z["n"]+z["first"]+1==z["cut"],"door clock")
        total+=amount["Cleared"]
        received+=z["items"]
        if k in ("station","east"):
            require(not z["plan"] and (z["cut"],list(j["parents"]))==
                    ((70,[]) if k=="station" else (46,["homeB"])),"station")
            continue
        names,toll,roots=specs["conditions"][k]
        stop=specs["cap"][k]-toll-30
        base="R" if k.startswith("v") else k
        hot=specs["origins"][base][2]
        require(z["cut"]==specs["cap"][k] and (not hot or stop+1>=189),"late subset")
        legs=[]
        if k=="M":
            for tag,charge0 in [("coolL",0),("coolH",2),("mistX",2)]:
                legs.append(["glowM",tag,charge0,178])
            legs += [["glowM","prM",0,190],["glowM","allM",0,stop]]
        else:
            for seller,n in zip(names.split(),roots.split(),strict=True):
                legs+=[[seller,n,0,sources[n]["last"]],[seller,full[seller],0,stop]]
        due=[]
        for owner,stage,d,expiry in legs:
            x=sources[stage]
            require(x["condition"]==owner and x["last"]>=expiry and expiry+d<=stop and
                    j["parents"][stage]==tasks[stage]["outputs"]["city.arm"],"unpaid time")
            due.append([stage,x["T"]+toll+d])
        require(list(j["parents"])==[t[1] for t in legs],"temporal union")
        tariffs[k]=dict(bought=toll,until=hot,issued=legs,covered=stop,arms=due)
        plan=z["plan"]
        require(len(plan)==len(legs),"misrouted transfer")
        # Preserve the two complementary early strata (the repeated
        # suffix uses the original clock again on day 179).
        prev={}
        for (owner,stage,extra,expiry),row in zip(legs,plan):
            if k=="M" and stage in ("coolL","coolH","mistX"):
                require(row==[stage,0,180-extra,extra,sources[stage]["items"]],"hot schedule")
            else:
                require(row[:4]==[owner,stage,prev.get(owner,0)+1,expiry],"skipped delivery")
                prev[owner]=expiry
        require(set(prev.values())=={stop},"early ending")
    require(tariffs==prices["tariff"],"joint arms")
    fallback=[min(q["cut"] for k,q in doors.items() if k not in ("station","east")),
              193-150+233,188-136+235,188-147+236,200-147+223]
    require(fallback==prices["cases"] and min(fallback)==276,"missed family")
    return min(fallback)+80,total,received


def returns(d):
    rows=certificate("arcade6")["walk"]["other"]["rows"]
    arms=[a for a,_,v in rows if v is not None]
    previous=certificate("arbor6")["returns"]
    require(arms==d["words"] and [" ".join(s) for s in arms if len(s)<=4]==
            previous["doors"]["first"] and all(s[-2:]==["6b","6c"]for s in arms if len(s)>=4)
            and all("s1" not in s for s in arms if s[0]=="6a"),"other route")
    require(previous["station"]["margin"]>0 and previous["station"]["X"]<=2104,
            "station flag")
    lows=[8+219-135,220-119,19+223-147,19+223-150]
    bills={
        "four":[151+40+4*37+21],
        "five":[151+40+5*37,106+3*40+3*37+21],
        "six":[105+40+6*37],
        "late":[225+80+22+29,225+80+33+21,225+80+26+29],
        "restart":[260+26+70],
        "backWest":[151+157+27+21,151+157+19+29,169+157+9+21,
                    177+157+1+21,151+157+26+1+21],
        "backLow":[106+157+1+v for v in lows],
        "secondSpawn":[127+157+26+46,106+157+1+26+min(lows),106+157+1+22+26+70],
        "afterV":[158+157+1+40,146+157+1+31+21,146+157+1+17+1+9+29,
                  146+157+1+26+29,146+157+1+6+26+21]}
    require(bills==d["prices"] and lows==d["low"],"return price")
    return min(map(min,bills.values()))


def check(groups):
    from .leases import check as leases
    z=certificate("watershed6")
    f=groups["watershed6"]
    earlier=groups["arbor6"]
    prior=arbor(earlier["jobs"])
    pairs=f["logic"]["paired"]
    require(pairs==earlier["logic"]["paired"],"route pairing")
    a,b,c=stock(z["physics"]["sources"],f["jobs"],earlier["jobs"],pairs)
    outbound,checked,items=charge(f,z["physics"],z["costs"])
    require(dict(post=checked,first=a,issued=b,carried=c,delivered=items)==z["verification"],
            "verification counts")
    late=returns(z["returns"])
    price=min(outbound,late)
    require(price==356 and z["monitor"]["orders"][0]==[["@","7"],"upper",price],
            "upper fee")
    return dict(previous=prior,verification=a+checked,pressure=leases(),direct=outbound,bypass=late)
