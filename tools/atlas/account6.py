"""Strake, first appointments and a fresh upper motion response.

Only the actual queried obligations are credited. 'First' and 'last'
are player updates: day e at the door does not give a second movement
to the buyer until e+1. This module also checks the two negative controls.
"""
from __future__ import annotations

from collections import Counter
import os
import subprocess
from .chain import certificate
from .store import require, raw, sha
from .layers import summary
from .network import records
from .dock import EARLY, BODY, SIZE, books, actual, price_window, encode, collect


def release_year(data):
    c=certificate("foundry6")["contracts"]["year"]
    tags=Counter()
    last=0
    for row in BODY.iter_unpack(data):
        day,x,g,q,right,left,up,down=row[:8]
        require(0<day<=178 and 2012<=x<=2023 and 1128<=g<=1210 and
                right<=1131*6 and left<=0 and max(row[12:20])==0 and
                row[26]==0 and row[27]<12,"unsupported global arc")
        require((q!=0 or up<=7200) and (q!=4 or down<=-10182) and
                (q!=6 or up<=-10182),"unsafe door speed")
        tags[str(q)]+=1
        last=max(last,day)
    require(last==178 and tags==c["q"] and tags.total()==633678,"entry modes")


def pages6(label,work):
    d=certificate("strake6a")["passage"]["prices"][label]
    word=d["task"].split("_")
    lo,hi,limit=map(int,word[2:5])
    delay=3 if word[0]=="H" else 1
    demand=(work/"grid.demand").read_bytes()
    receipt=(work/"grid.price").read_bytes()
    maximum=limit-105+1
    require(1<=min(receipt)<=max(receipt)<=maximum and len(receipt)==d["paid"]
            and len(receipt)-receipt.count(maximum)==d["late"]==len(demand)//64,
            "offer count")
    all_rows=set(collect(demand,lo,hi,delay))
    open_by_day=Counter(row[0] for row in all_rows)
    require([[t,sum(n for a,n in open_by_day.items() if a>=t)] for t in range(lo,hi+1)]
            ==d["open"] and sha(encode(all_rows))==d["load"],"bill crop")


def issue(key,label,work):
    # Always on actual bytes just emitted, before the downstream simulation.
    if key=="year":
        release_year((work/label).read_bytes())
    elif label=="grid.demand":
        pages6(key,work)
    elif label=="grid.riders":
        v=certificate("strake6a")["motion"]["h"][key]
        riders=Counter(str(row[0]) for row in BODY.iter_unpack((work/label).read_bytes()))
        require(riders==v["arrivals"],"undated ride")


def poison(key,data):
    if key=="oar":
        count,=SIZE.unpack_from(data)
        bad=bytes(4)+data[4+32*count:]
        slot=2
    else:
        least=min(data)
        count=data.count(least)
        bad=data.replace(bytes([least]),bytes([least+1]))
        slot=1
    expected=certificate("strake6a")["tests"]["controls"][slot]
    require(key==expected["k"] and count==expected["amount"] and
            sha(bad)==expected["sha"],"bad challenge")
    return bad,expected["error"]


def reject(key,work,exe,args):
    if key not in ("oar","H_67_111_114_127_48_3"):
        return
    target=work/("warrant" if key=="oar" else "grid.price")
    fault,reason=poison(key,target.read_bytes())
    target.rename(work/"valid")
    with target.open("xb") as f:
        f.write(fault)
    run=subprocess.run(["prlimit","--as=14800000000","--",str(exe),*args],cwd=work,
                       input=b"",capture_output=True,timeout=2400,
                       env={**os.environ,"MALLOC_ARENA_MAX":"6"})
    line=run.stderr.decode("ascii").strip().split()
    require(run.returncode==5 and line[:2]==["failed","clearance"] and
            [key,*map(int,line[2:])]==reason and
            run.stdout.splitlines()[-1].split()[0]==str(reason[1]-1).encode(),"wrong rejection")
    print("Rejected control",*reason,flush=True)


def dates(rows,n,columns=20):
    require(len(rows)==n and all(len(v)==columns and v[0]==i and min(v[1:5])>=0
            for i,v in enumerate(rows,1)),"coverage duration")
    require(all(l[4]==r[1] for l,r in zip(rows,rows[1:])),"dropped layer")


def year(j):
    spec=certificate("foundry6")["contracts"]["year"]
    prog=j["programs"]["source"]
    log,rows=records(j,"source")
    require(prog["kernel"]["id"]==spec["scalar"] and prog["ledger"]["id"]==spec["log"] and
            j["inputs"]["grid"]["id"]==spec["map"] and not j["parents"] and
            prog["args"]==["grid","178","64","0","-","-"] and
            j["outputs"]["grid.arm"]["id"]==spec["raw"] and
            j["outputs"]["grid.arm"]["size"]==spec["entries"]*64,"annual source")
    require(len(log)==180 and len(rows)==178 and log[-2:]==[spec["counts"],"excluded 178"] and
            rows[-1][15:18]==spec["tallies"] and rows[0][1]==49*5*75==spec["root"],"cards")
    # The first table of the next day is after the register has suppressed
    # covered rows. Do *not* equate these two sizes without the debit.
    earlier=[0]*32
    raw_count=18375
    for t,r in enumerate(rows,1):
        require(t==r[0] and len(r)==32,"year sequence")
        for i in range(3):
            p=20+4*i
            change=[r[q]-earlier[q] for q in range(p,p+4)]
            new,total,skipped,expanded=change
            require(min(change)>=0 and total==new+skipped+expanded and
                    r[1+i]==new+expanded and (i or total==raw_count),"first-visit register")
        earlier=r
        raw_count=r[4]
    return spec["entries"]


def windows(inv):
    certified={"panel6b":[0,115,6,[54,66],116,"*"]}
    for t in [48,54,66,90]:
        certified["union"+str(t)]=[0,-1,0,[t],144,"*"]
    for k,spec in inv.items():
        z,n,prev,stride,step,_,_,ask,end,sup,flags=spec["cfg"]
        require(0<=z<n<=end and step>0 and stride>0 and (not z)==(not sup),"budget")
        if not ask or ask.startswith(("w.","v.")):
            require(end==n,"unpaid suffix")
            who=ask or "*"
        else:
            require(ask in certified and n<105 and n==certified[ask][0],"buyer day")
            who=certified[ask][5]
        for name in (prev,sup,ask if not ask.startswith(("w.","v.")) else ""):
            if name:
                require(name in certified,"unsold ancestor")
                a,b,r,starts,last,domain=certified[name]
                require(end<=last and (domain in ("*",who) or
                       (domain,who)==("w.115.120.3","v.115.120.137")),
                        "scope "+k+" "+name)
        if sup:
            require(z in certified[sup][3],"unknown start")
        if flags&64:
            require(prev,"no first stripe")
        if prev:
            a,b,r=certified[prev][:3]
            require(all(a<=i<=b and r and (i-a)%r==0 for i in
                        range(z if flags&64 else z+stride,n,stride)),"unpublished supply")
        certified[k]=[z,n-1,step,[n] if flags&16 else [],end,who]
        if k=="beamt":
            certified["beam"]=certified[k]
    return {k:v for k,v in certified.items() if k not in ("dawn","cusp","bar")}


def warranted(j,k,d,panel=False):
    p=j["programs"]
    claimed,v=records(j,"source")
    check,w=records(j,"audit")
    if panel:
        first,stop,_,step,gap,*_=d["rule"]
        tally=[d[name] for name in ("arcs","red","tainted","support","terminal")]
    else:
        first,stop,_,step,gap,*_=d["cfg"]
        tally=d["fields"]
    n=stop-first
    dates(w,n,23)
    require(w==v and len(check)==n+1+bool(first) and
            list(summary(check[-1]).values())==tally and tally[4]>0,"sweep disagreement")
    require(p["audit"]["kernel"]["id"]==d["compiler" if panel else "compile"] and
            p["audit"]["ledger"]["id"]==d["result" if panel else "report"] and
            j["inputs"]["ground"]["id"]==d["grid"],"K program")
    tags=[list(map(int,t.split()[1:])) for t in claimed if t.startswith("V ")][::-1]
    live,initial=map(int,claimed[-1].split()[1:])
    require(initial==v[0][1] and 0<live==tags[0][3]<=initial and
            [t[0] for t in tags]==list(range(0,n,gap)) and
            all(len(t)==6 and t[1]==v[t[0]][1] and 0<=t[2]<=t[3]<=t[1] for t in tags),
            "viable layer")
    count=sum(t[2] for t in tags[int(panel):])
    require(count==tally[3] and j["outputs"]["warrant"]["size"]==4*(n+1-int(panel))+32*count
            and j["outputs"]["warrant"]["id"]==d["warrant" if panel else "table"],"scope stamp")
    if first:
        require(check[0]==claimed[0]=="Initial "+str(first)+" "+str(d["admissions"]) and
                j["parents"]["ground.origin"]["size"]==56*d["admissions"] and
                j["parents"]["ground.origin"]["id"]==d["origin"],"initial scope")
    else:
        require(initial==18375,"missing K roots")
    if panel:
        require(not j["parents"] and all(j["outputs"]["ground.cut."+t]["id"]==
                d["outputs"]["panel6b-cut-"+t] for t in ["54","66"]),"early contacts")
    else:
        for tag,fp in d["ports"].items():
            record=j["outputs"]["ground."+tag]
            require(record["id"]==fp and record["size"]==tally[4]*(56 if tag=="outgoing" else 64)
                    and record.get("after")=="audit","delivery mismatch")
    return tally[0]


def root_order(jobs,details):
    panel=certificate("parapet6a")["pre"]["panel"]
    count=warranted(jobs["panel6b"],"panel6b",panel,True)
    claim=details["unrestricted"]
    j=jobs["union90"]
    p=j["programs"]["source"]
    a,b=records(j,"source")
    dates(b,90,23)
    require(not j["parents"] and len(a)==91 and a[-1]==claim["result"] and
            p["args"]==["grid","90","64","0","-","-"] and
            p["kernel"]["id"]==claim["s"] and p["ledger"]["id"]==claim["trace"] and
            j["inputs"]["grid"]["id"]==claim["grid"] and b[0][1]==18375 and
            list(summary(a[-1]).values())[1:]==[0,0,0,0],"unrestricted cut")
    for t in ("66","90"):
        entries,fp=claim["counts"][t]
        sent=j["outputs"]["grid"+t]
        require(entries==b[int(t)-1][4] and sent["size"]==56*entries and
                sent["id"]==fp,"unrestricted size")
    return count+summary(a[-1])["Cleared"]


def trades(jobs,d):
    claims=books()
    require(windows(claims)==d["domains"],"scope set")
    count=0
    for key,x in claims.items():
        j=jobs[key]
        start,stop,prior,step,rate,style,b,ask,until,origin,bits=x["cfg"]
        expected={}
        if prior:
            expected["previous"]=actual(prior)
        if origin:
            expected["ground.origin"]="union90" if origin.startswith("union") else actual(origin)
        if ask.startswith(("w.","v.")):
            for name,*_ in price_window(ask,d["prices"]):
                expected[name]=name
        elif ask:
            expected["buyer"]=actual(ask)
        require(expected=={name:a["key"] for name,a in j["parents"].items()},"which purchaser")
        for op in j["programs"].values():
            require(op["args"]==["ground",str(stop-start),"64","0","warrant","-",
                    "prior" if prior else "-","init"],"window arguments")
            body=raw(op["kernel"])
            require((origin=="panel6b")== (b"a.hop=a.hop?2:1;" in body),"hop/refund encoding")
        count+=warranted(j,key,x)
    for k,(all_rows,unique,dates0,fp) in d["stats"].items():
        port=jobs[k]["outputs"]
        require(all_rows==claims[k]["fields"][4]>=unique==sum(c for day,c in dates0) and
                port["west"]["id"]==fp and port["west"]["size"]==unique*64,"transfer sizes")
    require(d["stats"]["frost"][2]==[[115,431],[116,1370],[117,1776]],"late window")
    return count


def prices(jobs,d):
    count=0
    for key,q in d.items():
        job=jobs[key]
        p=job["programs"]["audit"]
        lines,b=records(job,"audit")
        n=int(key.split("_")[4])-105
        dates(b,n)
        require(job["inputs"]["grid"]["id"]==q["grid"] and p["kernel"]["id"]==q["s"] and
                p["ledger"]["id"]==q["result"] and p["args"]==["grid",str(n),"67","0","-","-"]
                and job["parents"]["grid.arm"]["key"]=="year","buyer identity")
        require(len(lines)==n+2 and lines[-1]==q["last"] and
                records(job,"source")[1]==b and b[0][1]==1,"price closure")
        paid,late,hit=map(int,lines[-2].split()[1:])
        z=summary(lines[-1])
        require(lines[-2].startswith("Bills ") and paid==q["paid"] and late==q["late"] and
                paid>late>0 and hit==z["terminal"] and
                job["outputs"]["grid.price"]["id"]==q["book"] and
                job["outputs"]["grid.price"]["size"]==paid and
                job["outputs"]["grid.demand"]["id"]==q["orders"] and
                job["outputs"]["grid.demand"]["size"]==64*late and
                q["cutoff"]==n+105-(3 if key[0]=="H" else 1),"demand price")
        count+=z["Cleared"]
    return count


def pay(jobs,d):
    count=root_order(jobs,d)
    count+=trades(jobs,d)
    count+=prices(jobs,d["prices"])
    return count


def seller(t):
    if t<=110:
        return "sea"
    if t<=114:
        return "watch"
    return "frost" if t<=120 else "year"


def base_read(j,k,n,d):
    old="spec" in d
    a=j["programs"]["source"]
    lines,rows=records(j,"source")
    dates(rows,n)
    require(a["args"]==["grid",str(n),"67","0","-","-"] and
            a["kernel"]["id"]==d["s"] and j["inputs"]["grid"]["id"]==d["grid" if old else "board"]
            and a["ledger"]["id"]==d["report" if old else "log"] and
            lines[-1]==d["last" if old else "summary"],"upper transfer "+k)
    score=summary(lines[-1])
    require(score["red"]==score["tainted"]==score["support"]==0,"unresolved motion")
    return lines,rows,score


def fixed(jobs,stats,prices0):
    hits={}
    cost=0
    for name,d in stats["arms"].items():
        j=jobs[name]
        subject,profile,source=d["spec"].split(":")
        kind,_,low,high,until,*_=profile.split("_")
        low,high,until=map(int,(low,high,until))
        wire=j["parents"]["grid.arm"]
        require(name==subject and d["n"]==until-105 and d["origin"]==source==wire["key"] and
                wire["id"]==d["cargo"] and d["inputs"]*64==wire["size"],"static calendar")
        lines,rates,s=base_read(j,name,until-105,d)
        require(len(lines)==len(rates)+1 and not s["terminal"],"static admission")
        cost+=s["Cleared"]
        for t in range(low,high+1):
            hits.setdefault((kind,t),[]).append((source,until,name))
    plan={}
    covered=0
    for kind,end in [("A",166),("B",150),("E",151),("Z",150),("V",137),("H",124)]:
        used=Counter()
        # Through 121 for H we have the actual paid first-rider clocks.
        for t in range(122 if kind=="H" else 105,end):
            eligible=[(side,k) for side,limit,k in hits.get((kind,t),[])
                      if side in ("year",seller(t)) and limit>=end]
            require(eligible,"no seller for "+kind+" day "+str(t))
            side,key=eligible[0]
            if side in ("watch","frost"):
                require(any(n[0]==kind and w["cutoff"]>=end and dict(w["open"]).get(t,0)>0
                            for n,w in prices0.items()),"unaffordable sale")
            used[key]+=1
            covered+=1
        plan[kind]=[list(x) for x in sorted(used.items())]
    require(plan==stats["charges"],"static claims")
    return cost,covered


def motion(jobs,stats,priced):
    covers={}
    active={}
    changed={}
    arrivals={}
    checks=0
    for k,d in stats["h"].items():
        name,mode,source,l,r,through,flag,step=d["form"].split(":")
        l,r,through=map(int,(l,r,through))
        j=jobs[k]
        require(name==k and mode in ("d","w") and l<=r,"motor mode")
        parent=j["parents"]["grid.arm" if mode=="d" else "grid.riders"]
        require(parent["key"]==source and d["raw"]==parent["id"],"rider source")
        n=through-(105 if mode=="d" else l)
        body,rows,s=base_read(j,k,n,d)
        if mode=="d":
            timing={int(t):v for t,v in d["arrivals"].items()}
            count=sum(timing.values())
            sent=j["outputs"]["grid.riders"]
            require(len(body)==n+1 and count==s["terminal"] and max(timing)<=through and
                    sent["id"]==d["tape"] and sent["size"]==64*count,"ride count")
            arrivals[k]=timing
            checks+=s["Cleared"]
            if k=="whole":
                require(source=="year" and (l,r,through)==(105,126,127) and
                        count==243766,"independent broad support")
                continue
            require(min(timing)>=121 and through>=124,"early H")
            for t in range(l,r+1):
                require(source in ("year",seller(t)) and t not in covers,"early coverage")
                if source=="watch":
                    require(any(n.startswith("H_") and q["cutoff"]>=124 and
                                dict(q["open"]).get(t,0)>0 for n,q in priced.items()),"unpaid H")
                covers[t]=k
        else:
            # A possible V on an unaffected branch must not suppress later
            # actions. Keep the former response as a counterfactual only.
            e=stats["wet"][k]
            take=jobs["float"+k]
            require(through==137 and e["form"]=="float"+d["form"] and take["parents"]==j["parents"]
                    and e["raw"]==d["raw"] and rows and not s["terminal"],"old response")
            log,release,v=base_read(take,"float"+k,n,e)
            count=sum(a for t,a in arrivals[source].items() if (source=="whole" or l<=t) and t<=r)
            require(len(body)==len(log)==n+2 and count>0 and
                    log[0]==body[0]=="supply "+str(count) and v["terminal"]==0,"live query")
            delta=[b[4]-a[4] for a,b in zip(rows,release,strict=True)]
            require(delta==e["extra"] and min(delta)>=0,"unmarked action loss")
            if max(delta):
                changed[k]=sum(delta)
            active[k]=[source,l,r]
            checks+=v["Cleared"]
    require(set(covers)==set(range(105,122)) and set(changed)=={"quay","aft"} and
            len(active)==6,"first H range")
    response={}
    for h in range(121,128):
        day=[]
        sources=sorted(set(covers.values())) if h<=124 else ["whole"]
        for source in sources:
            if h not in arrivals[source]:
                continue
            matches=[key for key,(actor,lo,hi) in active.items() if actor==source and lo<=h<=hi]
            require(matches,"unanswered ride")
            day.append([source,matches])
        require(day,"missing rider day")
        response[str(h)]=day
    require(response==stats["tags"],"unsettled day")
    return checks,changed


def account(jobs):
    label=certificate("strake6a")
    d=label["passage"]
    a=year(jobs["year"])
    k=pay(jobs,d)
    b,c=fixed(jobs,label["motion"],d["prices"])
    e,h=motion(jobs,label["motion"],d["prices"])
    expect={"year","panel6b","union90",*books(),*d["prices"],*label["motion"]["arms"],
            *label["motion"]["h"],*("float"+s for s in label["motion"]["wet"])}
    require(set(jobs)==expect,"buyer inventory")
    return dict(register=a,checks=k+b+e,dates=c,changed=h)
