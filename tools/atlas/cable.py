"""Regenerate the 8 to 8b handoff and the two contacts from real frontier files."""
from collections import Counter
from itertools import accumulate
from pathlib import Path
from struct import Struct

from .chain import certificate
from .network import records
from .layers import summary
from .store import raw,require,sha


CELL=Struct("<4i16h16B")
READER=Struct("<iiii")
KEY=Struct("<Q")


def blocks(buf):
    require(len(buf)%64==0,"broken packet")
    return (buf[i:i+64] for i in range(0,len(buf),64))


def canonical(data):
    # The historical structured sort uses signed words, not memcmp.
    return b"".join(sorted(blocks(data),key=CELL.unpack))


def dates():
    return [(89,"neck"),(90,"press"),(91,"high"),(92,"high"),(93,"high"),(94,"any")]


def check_door(buf,d):
    require(len(buf)==64*sum(d["hist"]),"lost transfer")
    ages=Counter()
    prices={}
    for box in blocks(buf):
        t,x,y,q,r,*_=CELL.unpack(box)
        require(341<=x<=352 and 54<=y<=80 and 0<=q<=9 and 0<=r<=3029,
                "unknown crossing")
        require(not any(box[32:48]) and box[60]==0,"lingering resources")
        ages[t]+=1
        if t>=87:
            v=prices.setdefault(t,[t,0,r,y,y,x,0])
            v[1]+=1
            v[2],v[3],v[4],v[5]=max(r,v[2]),min(y,v[3]),max(y,v[4]),max(x,v[5])
    require([ages[t]for t in range(len(d["hist"]))]==d["hist"]
            and [prices[t] for t in sorted(prices)]==d["prices"][1],"gate ages")


def frame(work):
    d=certificate("gondola8")["layers"]["core"]
    parts=[]
    for (t,k),old in zip(dates(),d["pack"],strict=True):
        if k=="any":
            chunk=(work/"late").read_bytes()
        else:
            buf=bytearray()
            for kind in "AW":
                for cell in blocks((work/(k+kind)).read_bytes()):
                    day,x,y,q=READER.unpack_from(cell)
                    if day==t:
                        # Tuple and resources come from the same ticket.
                        # The old fastfall axis is not a dash attack timer.
                        buf+=KEY.pack(x-168+(y<<9)+(q<<17))
                        buf+=cell[16:-1]+bytes([18])
            chunk=bytes(buf)
        require(len(chunk)%56==0 and [t,k,len(chunk)//56,sha(chunk)]==old,"invalid feeder")
        parts.append(chunk)
    bundle=b"".join(parts)
    require(sha(bundle)==d["feed"],"door supply")
    (work/"inlet").write_bytes(bundle)


def reorder(buf,ranks):
    """Thread order is irrelevant. Apply the archived permutation to the
    sorted NEW multiset. Check each destination occurs exactly once; no
    tuple bytes can be supplied by the permutation itself.
    """
    n=len(ranks)//4
    require(n*4==len(ranks) and 64*n==len(buf),"rank length")
    visited=bytearray(n)
    out=bytearray(64*n)
    for offset,packet in zip(memoryview(ranks).cast("I"),sorted(blocks(buf)),strict=True):
        require(offset<n and not visited[offset],"duplicate or unknown packet")
        visited[offset]=1
        out[offset*64:(offset+1)*64]=packet
    require(all(visited),"missing index")
    return out


def platform_histogram(buf):
    hist=[[0]*40 for _ in range(2)]
    bounds=[[],[]]
    for t,x,y,q,r,l,u,d,ax,bx,ay,by,wr,er,fr,gr,wl,el,fl,gl,*flags in CELL.iter_unpack(buf):
        first=148<=x<=188 and 176<=y<=202
        second=236<=x<=292 and 184<=y<=210
        require(1<=t<=39 and 0<=q<=9 and flags[12]==0 and first!=second,
                "motor sensor")
        j=int(second)
        hist[j][t]+=1
        if not bounds[j]:
            bounds[j]=[t,t,0,r,wr]
        a,b,k,s,w=bounds[j]
        bounds[j]=[min(t,a),max(t,b),k+1,max(s,r),max(w,wr)]
    return hist,bounds


def load(work,d):
    k,r,b,*_=map(int,d["key"].split("_"))
    packet=bytearray()
    buf=(work/"riders").read_bytes()
    for i in range(0,len(buf),64):
        t,x,_,_=READER.unpack_from(buf,i)
        if 79-r<=t<=79-b and (x>211)==bool(k):
            packet+=int(61-(79-t)).to_bytes(4,"little")
            packet+=buf[i+4:i+64]
    require(len(packet)==64*d["size"] and sha(packet)==d["stream"],"unpaid sale")
    (work/"load").write_bytes(packet)


def prepare(work,k):
    if k=="core":
        frame(work)
    elif k not in ("arc","reset") and k not in certificate("gondola8")["layers"]["doors"]:
        load(work,certificate("gondola8")["layers"]["calendar"]["parts"][k])


def issue(work,k,label):
    d=certificate("gondola8")["layers"]
    if k in d["doors"] and label=="emit":
        f=work/label
        data=canonical(f.read_bytes())
        check_door(data,d["doors"][k])
        f.write_bytes(data)
    if k=="core" and label=="riders":
        f=work/label
        z=reorder(f.read_bytes(),(work/"ranks").read_bytes())
        c=d["core"]
        require(platform_histogram(z)==(c["hist"],c["records"]),"rider payments")
        f.write_bytes(z)


def replay_clock():
    from .flight_steps import f32
    import math
    clock=[0]*12
    table=[]
    for _ in range(81):
        table.append(max(clock))
        clock=[clock[11],*(x+4001 for x in clock[:10]),max(clock[10],clock[11])+3170]
    require(table==certificate("arcade6")["movement"]["clock"],"apex clock")
    cars=certificate("anchor8")["transit"]["cars"]
    for car,extent in zip(cars,(48,56),strict=True):
        time=prev=0.
        require(car["stroke"]==extent,"wrong motor")
        for index in range(31):
            pos=f32(1-f32(math.cos(f32(f32(math.pi/2)*time))))
            cap=min(130,math.ceil(60*extent*(pos-prev)+.35)) if index else 0
            require(car["low"][index]<=round(pos*extent)<=car["high"][index] and
                    car["rate"][index]>=cap,"position/velocity cover")
            prev=pos
            time=min(1.,f32(time+f32(2*f32(.0166667))))
    return cars,table


def growth(day,last,car,wait):
    start=wait+8
    phase=max(0,min(day-start,30))
    cap=max(0,min(last-start,day+12-start,30))
    top=1808-car["stroke"]+car["high"][phase]
    carry=max(car["high"][min(k+13,cap)]-car["low"][k] for k in range(phase+1))
    return [phase,top,carry,max(car["rate"][:phase+1])]


def calendar(n,t):
    cars,dry=replay_clock()
    def exposure(day,last):
        shots=[growth(day,last,z,t) for z in cars]
        _,top,carry,speed=map(max,zip(*shots))
        height=top+1+carry+5*int(top>1797)
        u=min(291,161+speed)
        m=last+1-day
        step=max(4001,min(5000,(2000*u+59)//60-4000+2))
        rise=dry[m] if u<=185 else m*step
        return [day,shots,height,u,m,step,rise,1000*height+rise]
    costs=[exposure(day,n) for day in range(t+5,n+1)]
    gap=[]
    for day in range(t+11,n+1):
        top=max(growth(day,n,z,t)[1]for z in cars)
        gap.append([day,top,1000*(top+11)+dry[n+1-day]])
    main=max(r[-1]for r in costs)
    after=max(r[-1]for r in gap)
    require(max(main,after,dry[26]+1803000)<1899000,"late permit")
    loose=max(exposure(d,n+1)[-1]for d in range(t+5,n+2))
    return dict(T=t,horizon=n,off=costs,gap=gap,cap=main,void=after,relaxed=loose)


def budget(job,n,stats,full=None):
    lines,rows=records(job,"source")
    header=[list(map(int,l.split()[1:])) for l in lines if l.startswith("F ")]
    last=list(map(int,lines[-1].split()[1:]))
    paid=[] if full is None else [full]*4
    require(lines[-1].startswith("OK ") and len(rows)==len(header) and
            len(lines)==2*len(rows)+1 and last==paid+[header[-1][1],0],"missing sales")
    require(1<=len(rows)<=n and (len(rows)==n or not rows[-1][4]) and
            all(i==t and k>0 and not reject for i,(t,k,reject) in enumerate(header,1))
            and all(header[i][1]>header[i-1][1] or not rows[i][4]
                    for i in range(1,len(rows))) and all(v[18]==0 for v in rows),
            "nonempty rejection")
    require(stats==dict(length=len(rows),states=sum(z[1] for z in rows),cleared=last[-2],
                        peak=max(max(z[1:5]) for z in rows),table=rows),"aggregate")
    if full is not None:
        require(all(a[4]==b[1] for a,b in zip(rows,rows[1:])),"transfer drift")
    return last[-2]


def partition(jobs,core,motors):
    h=core["hist"]
    universe={(k,t,j)for k,row in enumerate(h) for t,n in enumerate(row) if n
              for j in range(1,61)}
    require([[j for j,v in enumerate(row)if v] for row in h]==
            [list(range(24,40)),list(range(36,40))],"unsupported sensor")
    paid=0
    stock={}
    for label,r in motors["parts"].items():
        k,first,last,low,high,bits=map(int,r["key"].split("_"))
        n=sum(h[k][79-first:80-last])
        require(n==r["size"]>0,"missing launch")
        task=jobs[label]
        prog=task["programs"]["source"]
        require(prog["args"]==list(map(str,["cells","-","load",61-first,61-last,61,0,0,1])) and
                prog["kernel"]["id"]==r["motion"] and prog["ledger"]["id"]==r["response"] and
                task["inputs"]["cells"]["id"]==r["map"] and
                task["parents"]["riders"]["id"]==core["source"],"wrong motion")
        paid+=budget(task,first,r["report"],n)
        for t in range(79-first,80-last):
            for j in range(low,high+1):
                key=(k,t,j)
                require(key not in stock,"duplicate partition key")
                stock[key]=label
    require(set(stock)==universe and len(stock)==motors["domain"]==1200,"omitted sensor pair")
    require(sum(map(sum,h))==motors["possible"]==2463002 and
            paid==motors["writes"],"motor bill")
    return paid


def any_door(j):
    # For an 8 arrival priced 94 or more. This is a closure, not a
    # simulation from the incumbent or an assumption that all goals occur.
    measure=certificate("windlass8")["handoff"]["aperture"]["arcA"]
    lines,_=records(j,"source")
    ledger,_=records(j,"audit")
    k=lines.index("closed")
    widths=list(map(int,ledger[1].split()[1:]))
    probes=list(map(int,ledger[2].split()[1:]))
    require(len(lines)==k+12 and k>0 and lines[k-1].split()[2]=="0" and
            widths==list(map(int,lines[k-1].split()[3:6]))==measure["slots"] and
            probes==measure["arcs"] and probes[-1]==41316 and
            len(ledger)==13 and ledger[0]=="sources 72750","unfinished aperture")
    require([list(map(int,l.split()[1:])) for l in ledger[3:]]==measure["phase"],
            "unknown aperture phase")
    x=j["programs"]
    a,b=x["source"],x["audit"]
    v,w=j["outputs"]["table"],j["outputs"]["late"]
    require([a["kernel"]["id"],b["kernel"]["id"]]==measure["programs"]
            and j["inputs"]["cells"]["id"]==measure["grid"] and
            [a["ledger"]["id"],v["id"],b["ledger"]["id"],w["id"]]==measure["bytes"]
            and v["size"]==sum(widths)*72+12 and w["size"]==probes[-1]*56 and
            w["after"]=="audit","unclosed dependency")


def restart(j,v):
    p=j["programs"]["source"]
    lines,data=records(j,"source")
    n=v["cold"]
    require(n==53 and p["args"]==["cells","53","67","0"] and p["kernel"]["id"]==v["body"]
            and p["ledger"]["id"]==v["data"]
            and sha(raw(j["inputs"]["cells"]).split(b"\n",1)[1])==v["grid"],"cold restart")
    require(lines[-1]=="excluded 53" and len(lines)==len(data)+1 and
            len(data)==v["vacant"]>=22 and not data[-1][4] and
            all(not z[7]for z in data[:17]) and all(not z[8]for z in data[:22]),
            "uncovered early rider")
    require(v["restart"]==calendar(n,18) and v["late"]==calendar(79,40),"late uptake")
    return 26+n+1


def doors(jobs,from8,leaf):
    for k,d in leaf.items():
        port=jobs[k]
        a,l=records(port,"source")
        _,r=records(from8[k],"source")
        invoice=summary(a[-1])
        require(invoice==d["status"] and len(l)==len(r)==len(d["hist"])-1 and
                invoice["terminal"]==sum(d["hist"])>0 and
                all(u[4]==v[1] for u,v in zip(l,l[1:])),"delivery count")
        diff={i for x,y in zip(l,r) for i in range(20) if x[i]!=y[i]}
        require(diff=={3,16} and all(x[3]>=y[3] and x[16]>=y[16] for x,y in zip(l,r)),
                "collector changed reachability")
        old=certificate("viaduct8")["layers"]["runs"][k]
        require(port["inputs"]==from8[k]["inputs"] and d["parent"]==old["prev"]
                and d["world"]==old["world"] and
                all(invoice[n]==old["stats"][n]for n in ("red","tainted","support")),
                "alternate source")
        program=port["programs"]["source"]
        require(program["kernel"]["id"]==d["program"] and program["ledger"]["id"]==d["audit"]
                and port["outputs"]["emit"]["id"]==d["stream"]
                and program["args"]==from8[k]["programs"]["source"]["args"]+["emit"],
                "changed door")
        if "first" in old:
            calendar_rows=[list(map(int,v.split()[1:]))for v in a if v.startswith("All ")]
            require(calendar_rows==[[i,n]for i,n in enumerate(accumulate(d["hist"])) if i]
                    and not any(d["hist"][:old["first"]]),"missed door")


def check(groups,fees):
    d=certificate("gondola8")
    z=d["layers"]
    jobs=groups["gondola8"]["jobs"]
    require(set(jobs)=={"arc","core","reset",*z["doors"],*z["calendar"]["parts"]},
            "wrong motor list")
    any_door(jobs["arc"])
    start=min(fees.values())
    ordinary=restart(jobs["reset"],z["reserve"])
    doors(jobs,groups["viaduct8"]["jobs"],z["doors"])
    core=z["core"]
    j=jobs["core"]
    prog=j["programs"]["source"]
    require(prog["kernel"]["id"]==core["program"] and prog["ledger"]["id"]==core["digest"]
            and j["outputs"]["riders"]["id"]==core["source"] and
            sha(raw(j["inputs"]["cells"]).split(b"\n",1)[1])==core["sector"] and
            j["parents"]["late"]==jobs["arc"]["outputs"]["late"],"wrong vehicle")
    n,t=core["n"],core["cut"]
    require(n==79 and t==n-40 and len(core["pack"])==6 and
            (fees["A"],fees["W"],fees["N"],fees["S"])==(89,89,94,98),"sum calendar")
    for (day,label,count,stamp),(age,family) in zip(core["pack"],dates(),strict=True):
        require((day,label)==(age,family),"departure class")
        if day==94:
            require(stamp==j["parents"]["late"]["id"] and count==41316,"late coverage")
        else:
            pair=[z["doors"][family+arm]["hist"][day] for arm in "AW"]
            require(count==sum(pair)>0,"lost departure")
    charged=budget(j,n,core["report"])
    for day,row in enumerate(core["report"]["table"][:t],1):
        require(all(bool(row[7+h])==bool(core["hist"][h][day]) for h in range(2)),
                "wrong sensor")
    charged+=partition(jobs,core,z["calendar"])
    closed=min(ordinary,n+1)
    require(closed==d["invoice"] and start+closed==d["gross"],"residual cost")
    return charged,start+closed
