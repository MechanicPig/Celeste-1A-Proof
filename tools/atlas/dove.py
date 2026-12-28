"""First rider, cold to hot handoff, and separate vertical-dash invoices."""
from __future__ import annotations

import os
import struct
import subprocess
from collections import Counter

from .chain import certificate
from .network import records
from .layers import summary
from .packets import unpack
from .store import raw, require, sha

RIDER=struct.Struct("<iiii48x")


def prefix(work,dst,bill):
    rows=certificate("dovetail5")["stock"]["launchD"]["receipts"]
    cap=bill["through"]
    require(cap==34 and bill["size"]==sum(rows[:cap+1])*64,"early purchase")
    with (work/"riders").open("rb") as archive, dst.open("xb") as f:
        f.write(archive.read(bill["size"]))
        d,=struct.unpack("<i",archive.read(4))
        require(d>cap,"short day")


def riders(work,key):
    record=certificate("dovetail5")["stock"][key]
    def edges(p):
        with p.open("rb") as fp:
            counts=Counter()
            last=0
            for t,x,y,phase in unpack(fp,RIDER):
                require(t>=last and 117<=x<=155 and y==200 and 0<=phase<=9,"rider cover")
                counts[t]+=1
                last=t
            require(min(counts)==record["first"] and last==record["days"] and
                    [counts[t]for t in range(last+1)]==record["receipts"],"rider dates")
        data=p.read_bytes()
        return sorted(data[i:i+64] for i in range(0,len(data),64))
    require(edges(work/"riders")==edges(work/"shadow"),"different rider streams")


def puncture(b):
    pos=len(b)-4*53
    n,key=struct.unpack_from("<II",b,pos)
    require(n==51 and key==12076 and b[-4:]==bytes(4),"unexpected cut")
    return b[:pos]+struct.pack("<I",n-1)+b[pos+8:]


def negative(exe,work,args):
    doc=certificate("dovetail5")["broken"]
    expected,reason,old=doc["rejected"]
    new=puncture((work/"test").read_bytes())
    require(sha(new)==doc["adverse"],"probe mutation")
    sink=work/"weakened"
    with sink.open("xb") as f:
        f.write(new)
    require(args[-2:]==["test","keep"],"probe register")
    cmd=["prlimit","--as=14800000000","--",str(exe),*args[:-2],"weakened","keep"]
    run=subprocess.run(cmd,input=b"",stdout=subprocess.PIPE,stderr=subprocess.PIPE,cwd=work,
                       env={**os.environ,"MALLOC_ARENA_MAX":"6"},timeout=2400)
    require(run.returncode==expected==7 and sha(run.stdout)==old and
            run.stderr.decode().strip()==reason,"unreproduced damaged-mask rejection")


def fees():
    def earned(n):
        return max((n-q)*3000+1001*min(n-q,10*q+10) for q in range(n+1))
    bounds=[min(1019000-earned(t),886000-earned(t-37) if t>=37 else 1019000)
            for t in range(200)]
    return (" ".join(map(str,bounds))+"\n").encode("ascii")


def check_grid(a,b):
    cold,hot=(x.decode("ascii").splitlines() for x in (a,b))
    require(cold[0]==hot[0]=="8" and len(cold)==47 and len(hot)==57,"static map")
    for i in range(1,9):
        x,y,w,h=map(int,cold[i].split())
        require(list(map(int,hot[i].split()))==[x,y+80,w,h],"lift coordinates")
    require(all(len(x)==46 for x in cold[9:]) and all(len(x)==52 for x in hot[9:]),
            "grid extent")
    down={(i,j,u,v) for i,row in enumerate(cold[9:]) for j,(u,v)
          in enumerate(zip(row,hot[19+i][:46],strict=True)) if u!=v}
    require(down=={(i,j,"1","0") for i in (28,29) for j in range(18,22)},"lift silhouette")


def static(j,key,r):
    offered="raw" in r
    horizon=int(r["order"].split(":")[1].split("_")[0])
    expected_days=horizon if offered else horizon-35
    right=["cells",str(expected_days),"320","0","-","-","-"]
    require(j["inputs"]["cells"]["id"]==r["terrain"] and expected_days==r["days"],
            "motion budget")
    results=[]
    for i,side in enumerate(("source","audit")):
        x=j["programs"][side]
        target=right+([["riders","shadow"][i]] if offered else [])
        require(x["kernel"]["id"]==r["code"][i] and x["ledger"]["id"]==r["files"][i] and
                x["args"]==target,"static command")
        z,rows=records(j,side)
        require(len(z)==len(rows)+1+offered and
                all(len(v)==23 for v in rows),"static certificate")
        if offered:
            require(z[-1]=="riders "+str(r["total"]) and
                    j["outputs"]["riders"]["id"]==r["raw"] and
                    j["outputs"]["riders"]["size"]==64*r["total"],"invalid handoff")
        results.append((z[len(rows)],rows))
    (reject,forward),(final,audit)=results
    root=1 if key in ("smallD","rebuild") else 75
    require(reject=="excluded "+str(expected_days) and final==r["summary"] and
            len(audit)==expected_days and len(forward)<=expected_days and
            forward==audit[:len(forward)] and audit[0][1]==root and
            max(max(x[1:5]) for x in audit)==r["peak"],"audit coverage")
    required=root
    for date,row in enumerate(audit,1):
        require(row[0]==date and required==row[1] and
                (date<=len(forward) or not any(row[1:5])),"static ledger broken")
        required=row[4]
    count=summary(final)
    require(count["Cleared"]==r["arcs"]>0 and sum(count.values())==r["arcs"],"cold alert")
    if offered:
        require(sum(r["receipts"])==r["total"] and
                len(r["receipts"])==expected_days+1 and
                next(i for i,n in enumerate(r["receipts"]) if n)==r["first"],"calendar")
    return horizon,r["arcs"]


def heat(j,key,r,profile):
    a=j["programs"]["source"]
    s=raw(a["kernel"]).decode()
    require(a["kernel"]["id"]==r["code"] and a["ledger"]["id"]==r["trace"] and
            "b.prev|=prev" in s and "scarlet+=prev;" in s and "unwindDV" not in s and
            "if(rem>=discount||a.attack||a.charged||q==F)hitDV" in s and
            "constexpr int discount=4;" in s,"hot controller")
    lo,hi,horizon,days,full,selected=r["cost"]
    cap=34 if r["origin"]=="actual5.rider" else len(profile)-1
    require(days==horizon-lo and sum(profile[lo:hi+1])==selected and
            selected>0 and hi<=cap and sum(profile[:cap+1])==full,
            "cohort time or volume")
    require(j["parents"]["feed"]["id"]==r["raw"] and
            j["parents"]["feed"]["size"]==full*64,"rider source")
    require(j["inputs"]["cells"]["id"]==r["grid"] and j["inputs"]["due"]["id"]==r["bounds"]
            and raw(j["inputs"]["due"])==fees(),"grade not reproduced")
    args=["cells","due","feed",str(lo),str(hi),str(horizon),"0","0","1"]
    mass=[]
    for param,selector in (("test","upper"),("keep","base")):
        name=r[selector]
        args.append(param if name else "-")
        if name:
            v=r["masks"][name]
            paid=j["inputs"][param]
            require(paid["id"]==v["hash"] and paid["stamps"]==v["cells"]==sum(v["pages"])
                    and paid["lens"]==len(v["pages"])==days and v["pages"][-1]==0,
                    "wrong proof hint")
            mass.append(v["cells"])
        else:
            mass.append(0)
    require(a["args"]==args,"changed invoice")
    lines,rows=records(j,"source")
    require([z[0] for z in rows]==list(range(1,days+1)) and rows[0][1]>0 and
            all(len(u)==18 and u[15]==selected for u in rows) and
            all(u[4]==v[1] for u,v in zip(rows,rows[1:])) and
            sum(u[1]for u in rows)==r["source"] and
            max(max(u[1:5])for u in rows)==r["peak"],"rows missing")
    require(len(lines)==days+2 and lines[-1].startswith("OK ") and
            lines[-2].startswith("Charges "),"unsettled")
    total,picked,entered,stored,hits,_=map(int,lines[-1].split()[1:])
    over,first,red,taint,prior,proposed=map(int,lines[-2].split()[1:])
    require([over,first,red,taint,prior,proposed]==r["summary"] and
            [proposed,prior]==mass and total==full and picked==entered==stored==selected
            and hits==r["arcs"]==rows[-1][16],"charged cells")
    if proposed:
        require(min(red,taint,over)>0 and first<=days,"no contaminated alarm")
    elif key=="counter":
        require(first<=days and over>0,"missing contrast")
    else:
        require(first==999 and not (over or red or taint),"hot alert")
    return hits


def shelf(v,age,budget):
    from .flight_steps import matrix
    import json
    ascent=[(max(160,v-max(0,i-age+1)*14)*1000+59)//60+1 for i in range(budget-1)]
    table=matrix(tuple(ascent))
    hi,lo=table["front"],table["back"]
    # Forward and backward entries are checked inside matrix(), including
    # both sides of each claimed integer threshold.
    return dict(V=v,length=age,cost=budget,inc=ascent,max=max(hi[-1]),min=min(lo[0]),
                data=sha(json.dumps([hi,lo]).encode()))


def purchase(name,v):
    base=940501
    move=[(max(120,v-14*i,160-14*max(0,i-3))*1000+59)//60+1 for i in range(28)]
    def flight(t,pay):
        x=base
        for i,d in enumerate(move):
            fee=max(4001,d) if t<i<=t+10 else d
            x+=0 if pay and i==t else fee
            x=max(x,966000 if x>=965500 else 0,971000 if x>=970500 else 0)
        return x
    counts=[flight(t,False) for t in range(28)]
    paid=[flight(t,True) for t in range(28)]
    require(max(paid)<1018500<=max(counts),"nonseparating height")
    return dict(name=name,day=0,p=base,initial=v,wb=1,fees=move,final=paid,peak=max(paid),
                unpaid=max(counts),args=counts.count(max(counts)))


def calendar(d):
    from .flight_motion import hi
    import json
    hours=d["clock"]
    tariffs=[shelf(*x) for x in ((240,8,36),(240,10,35),(240,12,34),
                                 (290,14,28),(290,10,30),(290,7,32))]
    require(tariffs==certificate("cistern5")["tables"],"compulsory ascent")
    slots=[]
    for c in range(48,67):
        invoice=next(x for x in tariffs[3:][::-1] if x["length"]>=62-c)
        require(all(a>=((max(160,290-14*max(0,t-61))*1000+59)//60+1)
                    for t,a in enumerate(invoice["inc"],c)),"speed schedule")
        slots.append(invoice["cost"])
    require(slots==hours["clock"]["schedules"],"cold schedule")
    delayed=[]
    for g in range(761,900):
        until=max(0,((899-g)*1000-1)//4001)
        first=max(1,(1000*(886-g)+4000)//4001)
        require((not until or g*1000+until*4001<899000) and
                (first<=1 or g*1000+(first-1)*4001<886000),"timing")
        for days in range(1,13):
            z=next(x for x in tariffs[:3] if x["length"]>=days-until)
            require(all(a>=((max(160,240-14*max(0,t-days))*1000+59)//60+1)
                        for t,a in enumerate(z["inc"],until+1)),"cold startup")
            delayed.append([g,first,until,days,until+z["cost"]])
    require([len(delayed),sha(json.dumps(delayed).encode())]==hours["clock"]["delays"],
            "delay record")
    require([purchase("cold",160),purchase("sprung",185)]==hours["maxP"],"last plate")
    grade=list(map(int,fees().split()))
    z=[0]*12
    earnings=[]
    for t in range(117):
        earnings.append(max(z))
        require(max(z)<=max((t-u)*3000+1001*min(t-u,10*u+10) for u in range(t+1)),
                "dash spacing")
        z=[z[11]]+[z[j]+(4001 if j<10 else 3000) for j in range(11)]
        z[11]=max(z[11],z[0]+3000)
    require(earnings==hours["up"],"free profile")
    late=[]
    for horizon,limit in ((116,42),(90,16)):
        gap,day=min((grade[horizon-d+1]-1000*(760+hi[min(30,d-limit-7)]),d)
                    for d in range(limit+8,horizon+1))
        require(gap>=12000 and day>=limit+8,"cold gap")
        shifts=0
        for t in range(limit,horizon+1):
            shift=t-13
            require(horizon-shift<=87,"cannot apply Stair")
            for j in range(t+8,horizon+1):
                for i in range(1,min(30,j-t-7)+1):
                    require(j-shift>=20+i and horizon-j==horizon-shift-(j-shift),"phase")
                    shifts+=1
        late.append([horizon,limit,gap,day,shifts])
    require(late==hours["shift"],"late release")
    return late


def check(groups,ordinary):
    from .pigment import history
    from .flight_steps import check as staircase
    from .quotes import check as finish
    dates,evidence=history(groups["escapement5"]["jobs"],"escapement5",certificate("escapement5"))
    warm=max(dates[i] for i in (0,2,3,4))
    rehab=dates[1]
    require((warm,rehab)==(19,15),"false ignition")
    z=certificate("dovetail5")
    jobs=groups["dovetail5"]["jobs"]
    periods={}
    require(set(jobs)==set(z["stock"])|set(z["runs"]),"case inventory")
    for k,r in z["stock"].items():
        periods[k],count=static(jobs[k],k,r)
        evidence+=count
    check_grid(raw(jobs["guard"]["inputs"]["cells"]),raw(jobs["wall"]["inputs"]["cells"]))
    labels=z["runs"]
    for k,r in labels.items():
        j=jobs[k]
        owner=j["parents"]["feed"]["key"]
        profile=z["stock"][owner]["receipts"]
        evidence+=heat(j,k,r,profile)
    require(jobs["hot0"]["inputs"]["test"]==jobs["hot1"]["inputs"]["keep"]
            and jobs["hot1"]["inputs"]["test"]==jobs["wall"]["inputs"]["keep"]==
            jobs["counter"]["inputs"]["keep"],"broken projection")
    damaged=puncture(raw(jobs["hot1"]["inputs"]["test"]))
    require(sha(damaged)==z["broken"]["adverse"] and z["broken"]["code"]==labels["hot1"]["code"]
            and z["broken"]["rejected"][0]==7,"damaged test")
    sale=calendar(z)
    profile=staircase()
    require(profile[:3]==(4535,101,3514),"unsettled late cohorts")
    original=periods["guard"]
    rebuilt=periods["rebuild"]
    require(all(labels[k]["cost"][:3]==[warm,25,original] for k in ("hot0","hot1","wall"))
            and labels["tail"]["cost"][:3]==[26,periods["launchD"],original] and
            labels["infant"]["cost"][:3]==[rehab,16,rebuilt] and
            periods["launchD"]>=sale[0][1]-1 and 16>=sale[1][1]-1,
            "gap in first rider times")
    # These are the alternative word prices explained in the motion proof.
    bypass=[118+39,118+19+24,118+28+11,146+11,5*37-2]
    require(bypass==z["alternatives"],"detour prices")
    arrive=[min(original+1+40-shift,26+rebuilt+1+40-shift,*bypass) for shift in (0,4)]
    outgoing,other=finish(groups["casement6"],ordinary["casement6"]["tasks"])
    alt=certificate("linchpin6")["other"]
    require(alt==[170]*4 and min(26+104+40,25+26+79+40,104+40+26)==min(alt),
            "rebuild fee")
    bills=[[arrive[0],outgoing[0]],[arrive[1],outgoing[1]],[min(arrive),min(alt)]]
    require(bills==certificate("casement6")["joint"],"unpaired trip")
    return dict(legs=bills,minimum=min(map(sum,bills)),checks=evidence+other,
                late=profile,clearance=min(x[2]for x in sale))
