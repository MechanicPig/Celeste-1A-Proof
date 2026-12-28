"""Purchase the late-controller transfers from their actual daily receipts.

A proposed mask is NOT a set of legal states. Any failure of the proposal
taints its predecessor, and this bit is ORed even on equal-key merges.
Accept only a complete pass of the instrumented forward controller.
"""
from .chain import certificate
from .network import records
from .layers import parse
from .store import raw, require


def validated(job,r,slalom):
    key="cut" if slalom else "mask"
    c=job["programs"]["source"]
    text=raw(c["kernel"]).decode()
    require([c["kernel"]["id"],c["ledger"]["id"],job["inputs"]["cells"]["id"]]
            ==[r["code"],r["report"],r["world"]],"law origin")
    require(all(x in text for x in ("b.prev|=prev;b.a.join(a);",
            "if(support.empty()||parent)","exit(5);")) and "runReverse" not in text,
            "cannot use a proposal as a proof")
    lines,daily=records(job,"source")
    pulses=[l for l in lines if l.startswith(("Home ","All "))]
    b="\n".join(l for l in lines if not l.startswith(("Home ","All "))).encode("ascii")
    n=r.get("n",r.get("limit"))
    stride=r["first"] if "limit" in r else 1
    stop=r.get("last",n)
    rows,t=parse(b,stop+1-stride,first=stride)
    require(rows==daily and max(max(d[1:5]) for d in daily)==r["peak"] and
            t["Cleared"]>0,"layer volume")
    require(all(0<=min(x[1:5]) and max(x[1:5])<1<<26 for x in rows),"key space")
    args=["cells",str(n),str(r.get("mode",64)),"0"]
    if "limit" in r:
        require(not pulses and not any(t[i] for i in ("support","tainted","red","terminal"))
                and t["Cleared"]==r["hits"] and
                rows[-1][4]==r["size"],"split alarm")
        args+=["-","-",str(stride),str(stop),"old" if r["prior"] else "-","next"]
    else:
        require(t==r["census" if slalom else "stats"],"paid report")
        for token,mask in (("test",r[key]),("keep",r["basis"])):
            args.append(token if mask else "-")
            if mask:
                ref=job["inputs"][token]
                require(ref["id"]==mask["wire" if slalom else "hash"] and
                        ref["lens"]==mask["days"]>=n and
                        ref["stamps"]==mask["marks" if slalom else "count"],"unfunded mask")
            else:
                require(token not in job["inputs"],"hidden mask")
        own=job["inputs"].get("test",{})
        require(t["support"]==own.get("stamps",0) and
                all(bool(t[u])==bool(own) for u in ("terminal","red","tainted")),"unresolved leaf")
    require(c["args"]==args,"wrong arguments")
    return text,pulses,rows,t


def SL_demand(s,r):
    n=r.get("n",r.get("limit"))
    base=int(r["plan"].split(".")[1])
    lag=base+20-n
    laws=[f"int l=day+{lag};",f"bool left=l<{base};",
          f"bool neck=head({base+15}-1-l)>=2797000;",
          f"bool lift=u>=required[clamp({base+23}-1-l,0,25)]&&head({base+23}-1-l)>=2798000;",
          "omp_set_lock(&commit)","if(sending<0)to.strip.put","if(v.size()==128)","if(!permitted("]
    require(lag>=0 and base>=120 and all(sig in s for sig in laws),"three tests")
    return [base,lag,n]


def slalom(jobs):
    d=certificate("slalom12")
    a=d["layers"]
    runs=a["runs"]
    leaves=[]
    demand={}
    cleared=alarms=0
    detached=[]
    plate=[]
    require(list(runs)==list(jobs),"missing path")
    for key,j in jobs.items():
        r=runs[key]
        source,events,daily,c=validated(j,r,True)
        demand[key]=SL_demand(source,r)
        cleared+=c["Cleared"]
        alarms+=c["terminal"]
        if "limit" in r:
            detached.append((key,r,daily))
            continue
        parent=runs[r["prev"]]["cut"] if r["prev"] else None
        require(parent==r["basis"],"plate ancestry")
        if not r["cut"]:
            leaves.append(key)
        ballots=[list(map(int,l.split()[1:])) for l in events if l.startswith("Home ")]
        require(len(events)==len(ballots) and ballots==r["home"] and
                len(ballots)==int(r["plan"].startswith("S")),"unexpected ballot")
        if ballots:
            day,n,red,speed=ballots[0]
            skip=bool(parent and not parent["plate"])
            dropped=r["cut"] and not r["cut"]["plate"]
            require(day==12 and not speed and bool(n)!=skip and
                    red==(n if dropped else 0),"false plate token")
            plate.append((key,n,red))
    require(plate[-2:]==[("s10",6,6),("dwon",0,0)],"discharge")
    (k,b,x),(l,f,y)=detached
    hand=jobs[k]["outputs"]["next"]
    require([k,l]==["left1","left2"] and b["last"]+1==f["first"]==49 and
            b["first"]==1 and f["last"]==f["limit"]==b["limit"]==76 and
            b["code"]==f["code"] and b["outgoing"]==f["incoming"]==hand["id"]
            and hand==jobs[l]["parents"]["old"] and not jobs[l]["outputs"]
            and x[0][1]==0 and x[-1][4]==y[0][1]==b["size"]==19027364
            and hand["size"]==4*513+64*b["size"],"unsupported restart")
    require(leaves+[l]==a["leaves"] and demand==a["tariffs"] and
            {r["prev"] for r in runs.values() if r.get("prev")}==
            {k for k,r in runs.items() if r.get("cut")},"cover branches")
    require((cleared,alarms)==(a["checked"],a["alarms"]),"SL total")
    return cleared,min(v[0] for v in demand.values())


def VT_demand(s,r):
    phase,_,a,*_=r["plan"].split(".")
    point=int(a)
    kind="S" if phase[0]=="s" else phase[-1]
    lag={"A":0,"W":0,"N":26,"S":57}[kind]
    west=point-lag-21
    require(point>=dict(A=89,W=89,N=94,S=98)[kind] and west+20==r["n"],"price epoch")
    probes=[f"constexpr int westEnd={west};","if(day>=westEnd&&x<220)return;",
            "if(!n||h<threshold[n-1])return;","if(x>=341){early(x,y,q,a);return;}",
            "if(!permitted(x,y,q,a))return;","tally(parent);exits++;",
            "if(!support.empty()&&day>=2&&support[stamp("]
    if kind=="S":
        probes+=["a.vy(185*YS);a.kick=12;","a.wl[i]=HI;"]
    require(("const bool target=x>=261" in s)==(phase[0]=="r"),"spring support")
    if phase[0]=="r":
        probes+=[f"if(day<={west-5}&&target)"]
    require(all(p in s for p in probes),"west sensor")
    return [kind,lag,point,west]


def viaduct(jobs):
    d=certificate("viaduct8")
    a=d["layers"]
    runs=a["runs"]
    require(list(jobs)==list(runs),"missing check")
    roots=[]
    leaves=[]
    fee={}
    first={}
    cleared=alarms=0
    for key,j in jobs.items():
        r=runs[key]
        s,signals,_,counts=validated(j,r,False)
        cleared+=counts["Cleared"]
        alarms+=counts["terminal"]
        fee[key]=VT_demand(s,r)
        if r["prev"]:
            parent=runs[r["prev"]]
            require(parent["mask"]==r["basis"] and fee[r["prev"]][0]==fee[key][0] and
                    (r["plan"][0]=="c" or r["plan"][0]==parent["plan"][0]),"VT ancestry")
        else:
            require(not r["basis"],"artificial root")
            roots.append(key)
        if not r["mask"]:
            leaves.append(key)
        if "first" in r:
            stream=[list(map(int,t.split()[1:])) for t in signals if t.startswith("All ")]
            require(len(stream)==len(signals)==r["n"] and
                    [v[0] for v in stream]==list(range(1,r["n"]+1)) and
                    all(0<=x[1]<=y[1] for x,y in zip(stream,stream[1:])) and
                    stream[-1][1]==counts["terminal"],"gate clock")
            early=next((t for t,v in stream if v),r["n"]+1)
            require(early==r["first"],"missed activation")
            first[key]=early
        else:
            require(not signals,"unpriced counter")
        if key.startswith("neck"):
            require(all(t in s for t in ("key|=K(a.grace)<<57;","key|=K(a.refund==12)<<60;",
                    "events+=r.terminalCount;")),"lost timing")
    require(roots==["pond98","wayNb","foldA","foldW"] and leaves==["pond98","earnN"]
            and fee==a["thresholds"],"incorrect cover")
    prices={fee[k][0]:fee[k][1]+runs[k]["n"]+1 for k in leaves}
    prices.update({x:first["neck"+x] for x in ("A","W")})
    require(prices==a["prices"] and (cleared,alarms)==(a["checked"],a["alarms"]),
            "VT sum")
    return cleared,prices
