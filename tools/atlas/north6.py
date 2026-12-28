"""Proof obligations *before* Strake. A width observed on day 136
cannot be silently used to cap a later crossing.

The early mask cuts are about the first attempted east sweep. They
constrain the successful crossing only up to that attempt. Sent-back
branches keep a separate tag and survive to the next attempt.
"""
import json
import re

from .chain import certificate
from .store import require as need, raw, sha
from .network import records
from .pigment import accounts
from .layers import parse


def paired(j,params,entry):
    q=params["entry"]
    d=params["checked"]
    label,n,m=q["scenario"]
    source,audit=(j["programs"][k] for k in ("source","audit"))
    anchor=j["parents"].get("guide")
    need((anchor["id"] if anchor else None)==q["incoming"],"wrong prefix")
    args=["cells",str(n),str(m)]
    tail=["bank","guide" if anchor else "-","dye"]
    need(source["kernel"]["id"]==q["production"] and audit["kernel"]["id"]==q["review"]
         and source["ledger"]["id"]==q["producer"] and audit["ledger"]["id"]==d["hash"]
         and source["args"]==args+["0"]+tail and audit["args"]==args+tail,
         "unauthenticated projection")
    need(j["outputs"]["bank"]["id"]==q["projection"] and
         j["outputs"]["dye"]["id"]==q["plain"],"different output")
    info,checked=accounts(j,n,entry)
    need(info==q["data"] and checked==d["checks"],"changed cost")
    return label,n,m,info["first"],checked[0]


def projections(jobs,terrain):
    need(list(jobs)==list("bcdefg"),"first-contact projections")
    c=certificate("ridge6c")["closure"]
    total=0
    for i,(tag,j) in enumerate(jobs.items()):
        p=c["tests"][tag]
        label,n,m,start,amount=paired(j,p,18375)
        total+=amount
        need(n==[123,120,115,113,111,110][i] and label=="6a" and m==64 and
             j["inputs"]["cells"]["id"]==terrain and
             c["rows"][i]==[tag,n,start,p["entry"]["data"]["roots"][0],
                             p["entry"]["data"]["slots"]] and
             j["outputs"]["bank"]["id"]==c["stamps"][tag+".bin"],"cut cap")
        kernel=raw(j["programs"]["audit"]["kernel"]).decode("ascii")
        rule=kernel.split("void early(",1)[1].splitlines()[1].strip()
        if i:
            before=chr(ord(tag)-1)
            parent=jobs[before]["outputs"]["slice"]
            need(parent==j["parents"]["guide"] and parent["prefix"]==n and
                 parent["id"]==c["stamps"][before+"-"+str(n)+".bin"] and
                 rule==f"if(day>={n-5}&&y>37+5*({n+2}-day))return;",
                 "truncated old contact")
        else:
            need(rule=="terminal();" and not j["parents"],"root gate")
    return total


def scalar(j,record,roots,issue=False):
    """All forward layers, including ones with surviving candidates."""
    p=j["programs"]["source"]
    m,n=record["m"],record["n"]
    inp=j["inputs"]
    need(p["kernel"]["id"]==record["code"] and p["ledger"]["id"]==record["report"] and
         inp["city"]["id"]==record["world"] and p["args"]==["city",str(n),str(m),"0",
         "test" if "test" in inp else "-","keep" if "keep" in inp else "-"],"scalar law")
    q=record["q"]
    masks=record["masks"]
    prior=record["prior"]
    need(set(masks)==({q} if "test" in inp else set())|({prior} if prior else set())
         and bool(prior)==("keep" in inp),"unexpected secondary mask")
    for name,r in masks.items():
        k=inp["test" if name==q else "keep"]
        if name.startswith("@"):
            need(r==[k["id"],n],"upstream guide")
        else:
            need(r[1:]==[k["id"],k["stamps"]],"mask count")
        need(k["lens"]>=n,"short guide")
    receipt=raw(p["ledger"])
    extra=None
    if issue:
        b=receipt.splitlines(keepends=True)
        invoice=b.pop(-2).split()
        need(invoice[0]==b"Invoice" and len(invoice)==3,"receipt count")
        extra=list(map(int,invoice[1:]))
        receipt=b"".join(b)
    rows,z=parse(receipt,n)
    # trans[1] counts attempts before swept's regional guard. Cleared
    # counts actual insertions (including merges) and terminal reports.
    # In particular AL has more sweep attempts than insertions.
    need(rows[0][1]==roots and z==record["summary"] and
         max(max(r[1:5]) for r in rows)==record["peak"] and
         z["Cleared"]>=z["terminal"]+sum(sum(t[2:5]) for t in rows)>0,"day receipts")
    need(z["support"]==inp.get("test",{}).get("stamps",0) and
         (z["terminal"]>0)==("test" in inp),"false extinction")
    if "test" not in inp:
        need(z["red"]==z["tainted"]==z["terminal"]==0,"unresolved alarm")
    return z["Cleared"],extra


def extract(src):
    # The initializer is part of the emitted program, not a second
    # version of the ticket table created for the checker.
    ds=re.findall(rb"constexpr int (\w+)\[\]\[5\]=\{(.+?)\};",src,re.S)
    if not ds:
        return None,None
    need(len(ds)==1,"multiple ticket sets")
    name,body=ds[0]
    row=rb"\{(\d+,\d+,\d+,\d+,\d+)\}"
    items=re.findall(row,body)
    joined=b",".join(b"{"+i+b"}" for i in items)
    need(items and re.sub(rb"\s+",b"",body) in (joined,joined+b","),
         "malformed rates")
    return name.decode("ascii"),[list(map(int,x.split(b","))) for x in items]


def face(j):
    name,rows=extract(raw(j["programs"]["source"]["kernel"]))
    need(name=="rate","missing rate table")
    return rows


def first(ns):
    need({"portico6","vault6","ridge6c","strake6a"}<=ns.keys(),
         "incomplete first-contact graph")
    p=ns["portico6"]["jobs"]
    v=ns["vault6"]["jobs"]
    roots=ns["ridge6c"]["jobs"]
    trial=["early"+str(t) for t in range(6)]
    rise=["rise"+str(t) for t in range(6)]
    need(list(p)==trial+["late","AL"] and list(v)==rise,"legacy stages")
    terrain=ns["strake6a"]["jobs"]["year"]["inputs"]["grid"]["id"]
    port=certificate("portico6")["scans"]["rows"]
    vault=certificate("vault6")["ledger"]["items"]
    total=projections(roots,terrain)
    for jobs,old,schedule,deadline,origin in (
            (p,port,trial,109,"d"),(p,port,["late"],118,"b"),(v,vault,rise,104,"g")):
        anchor=roots[origin]["outputs"]["bank"]
        horizon=int(roots[origin]["programs"]["source"]["args"][1])
        need((origin=="b" and deadline<=horizon) or deadline<horizon-5,"first-contact gap")
        for i,k in enumerate(schedule):
            prev=anchor if not i else jobs[schedule[i-1]]["inputs"]["test"]
            z=old[k]
            need((z["n"],z["m"],z["q"])==(deadline,64,k) and
                 z["prior"]==(schedule[i-1] if i else "@"+origin) and
                 (i+1<len(schedule))==("test" in jobs[k]["inputs"]) and
                 jobs[k]["inputs"]["keep"]["id"]==prev["id"] and
                 jobs[k]["inputs"]["city"]["id"]==terrain,"unsold initial mask")
            total+=scalar(jobs[k],z,18375)[0]
    last=raw(v["rise5"]["programs"]["source"]["kernel"])
    need(b"void early(int x,int y,int q,Sky a){\n    terminal();" in last and
         b"if(y>=38)early(x,y,q,a);" in last,"wrong handoff")
    initial=1+vault["rise5"]["n"]
    need(initial==105 and port["AL"]["n"]==15 and port["AL"]["m"]==0,"last clamp")
    total+=scalar(p["AL"],port["AL"],43200)[0]
    lines=[r for r in face(p["early0"]) if r[0]<=109]
    for k in trial[1:5]:
        need([r for r in face(p[k]) if r[0]<=109]==lines,"changed early denial")
    final=face(p["early5"])
    need(final==lines+[[106,1136,1141,2013,509],[106,1188,1195,2012,371]],
         "first bill is narrower")
    second=face(p["late"])
    need(b"if(day<=109)return;" in raw(p["late"]["programs"]["source"]["kernel"]) and
         second[0][0]==110 and second[-1]==[119,1128,1210,2023,1124] and
         final+second==certificate("portico6")["margins"]["offers"],"late coverage")
    return initial,final+second[:-1],total

def full(j,days):
    p=j["programs"]["source"]
    need(p["args"]==["land",str(days),"spare"] and set(j["inputs"])=={"t.inc","land"}
         and not j["parents"] and not j["outputs"],"late source")
    body,log=records(j,"source")
    args=[j["inputs"][k]["id"] for k in ("t.inc","land")]+[p["kernel"]["id"]]
    initial,*rows=log
    need(initial==[days,20090,20090] and [v[0] for v in rows]==list(range(1,days+1))
         and all(len(v)==12 and max(v[5]-2023,v[6]-1210)<=0 for v in rows),
         "late time/position")
    if days==136:
        terms=[list(map(int,l.split()[1:])) for l in body if l.startswith("c ")]
        need(len(body)==1+days+len(terms) and
             [x[:2] for x in terms]==[[t,g] for t in range(123,137) for g in range(1128,1211)],
             "incomplete cumulative columns")
        data=dict(src=args,head=body[0],rows=rows,envelope=terms)
        reference=certificate("vault6")["rate"]["tall"]
    else:
        need(days==224 and len(body)==1+days,"restart lookup")
        data=dict(head=initial,rows=rows,src=args)
        reference=certificate("quarry6")["schedule"]["late"]
    rebuilt=(json.dumps(data,separators=(",",":"))+"\n").encode()
    need(sha(rebuilt)==reference,"late table differs")
    return data


def bands(tall):
    # Dates 119..122 get the whole later union for free. No daily reset
    # of the cap and no mixing a high ticket's x with a low ticket's w.
    rows=tall["envelope"]
    need(max(v[2] for v in rows)==2023 and max(max(v[3:]) for v in rows)==1123,
         "broad cap")
    out=[]
    for a,b in ((1128,1137),(1138,1157),(1158,1167),(1168,1177),
                (1178,1187),(1188,1197),(1198,1207),(1208,1210)):
        region=[v for v in rows if a<=v[1]<=b]
        need(len(region)==14*(b-a+1),"empty late day")
        x=max(v[2] for v in region)
        w=1+max(max(v[3:]) for v in region)
        out.append([119,a,b,x,w])
    return out


def rates(mother,outer,small,initial):
    need(mother["rows"]==outer["rows"][:136] and
         certificate("portico6")["margins"]["last"]==
         [outer["rows"][t-1] for t in (119,136,147,200)],"inconsistent continuations")
    ticket=small+bands(mother)
    need(ticket==certificate("vault6")["rate"]["rate"] and len(ticket)==44,
         "unamended cover")
    ticket=[[max(t,initial),*line]for t,*line in ticket]
    need(ticket==certificate("quarry6")["schedule"]["cheap"],"width/date mismatch")
    tail=outer["rows"][136:]
    terminal=[137,1128,max(r[6] for r in tail),max(r[5] for r in tail),
              1+max(r[8] for r in tail)]
    need(terminal==[137,1128,1210,2023,1132] and
         any(r[8]>1123 for r in tail),"late extension")
    return ticket,terminal


def compare_with_consumers(jobs,full44,late):
    # Every emitted 6a program using `bill`, and each static player
    # purchasing a `before` array. Other programs do not use this table.
    counts={"bill":0,"before":0,None:0}
    for j in jobs.values():
        for op in j["programs"].values():
            label,values=extract(raw(op["kernel"]))
            need(label in counts,"unexpected table name")
            counts[label]+=1
            if label is not None:
                target=full44 if label=="bill" else full44[:36]+[late]+full44[36:]
                need(values==target,"program buy-in")
    need(counts=={"bill":53,"before":31,None:15},"table usage")
    return counts["bill"]+counts["before"]


def check(ns):
    head,short,ops=first(ns)
    jobs=ns["quarry6"]["jobs"]
    q=full(jobs["bands"],136)
    t=full(jobs["total"],224)
    source,final=rates(q,t,short,head)
    calls=compare_with_consumers(ns["strake6a"]["jobs"],source,final)
    return dict(earliest=head,checks=ops,tickets=len(source),consumers=calls,
                by136=max(x[-1] for x in source),later=final[-1])
