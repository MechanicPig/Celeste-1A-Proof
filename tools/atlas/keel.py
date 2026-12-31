"""Time slack, multivalued buyers and return flow at the 9/9b gate."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import tempfile

from .. import towpath as t
from . import span, shoal as w, tide, dory, plumb as p
from .store import ROOT, require, sha

FOLDER=ROOT/"cases"/"keel"
INDEX="318e1e44d0d511b04bae94d3f4518b195fc48e3a4b7684c231a4f07443d62c82"
CLOCK={
    "list":("due",10193,"a.r/61,a.l/180,a.ay/601"),
    "line":("list",3321,"a.r/40,a.l/180,a.ax/901,a.ay/601"),
    "lift":("line",1189,"a.r/25,a.l/121,a.ax/601,a.ay/601,a.by/601")
}


@lru_cache(3)
def fees(k):
    return tide.release(json.loads((FOLDER/(k+".json")).read_bytes()),60,CLOCK[k][1])


@lru_cache(1)
def orders():
    price=tide.prices("due")
    indices=range(len(price))
    for key in CLOCK:
        indices=[slot for slot,q in zip(indices,price,strict=True) if q<=60]
        price=fees(key)
        require(len(price)==len(indices),"Keel shipment")
    return {i:q for i,q in zip(indices,price,strict=True) if q<=60}


def arrival(k):
    arm=tide.select(w.early(),tide.prices("due"),60)
    for name in CLOCK:
        if name==k:
            break
        arm=tide.select(arm,fees(name),60)
    require(len(arm)==t.SIZE*CLOCK[k][1],"Keel entry")
    return arm


def upper(k):
    s=dory.moderate(tide.receiver(60),CLOCK[k][2])
    if k!="list":
        s=tide.constrain(s,11)
    return {"offer":tide.make(p.survey(s),"offer"),"check":tide.make(p.audit(s),"check")}


def select(candidates):
    """The true pressure day is between b and b+60-F, inclusive."""
    index=orders()
    windows=t.certificate()["coverage"]["issuer"]
    requests=defaultdict(list)
    for i,source,b in candidates:
        if i not in index:
            continue
        tau,x,g,q,clk,r,l,u,v=t.row_fields(b)
        require(source in windows and 69<tau and q in (0,4),"Keel registered transfer")
        lo,hi,stop,*_=windows[source]
        require(0<tau-lo<=stop and 59<=index[i]<=60,"Keel pressure date")
        for day in range(lo,min(hi,lo+60-index[i])+1):
            requests[day].append((tau-lo,i,x,2088-g,q,clk,r,l,u,v))
    return requests


@lru_cache(1)
def obligations():
    lines=select((i,src,b)for i,letter,src,b in dory.observed())
    require(set(lines)=={25,26,28,29,31,32,33,34,35,36} and
            sum(map(len,lines.values()))==1102,"Keel unresolved dates")
    return lines

# For each slice: (activation range, permitted relative days).
SLICES={
    "a":(25,26,0,55),
    "b":(28,29,0,52),
    "c":(31,32,0,44),
    "d":(31,32,45,49),
    "e":(33,34,0,44),
    "f":(35,36,0,45),
    "spot":(35,35,42,42),
}


def requests(area):
    lo,hi,start,last=SLICES[area]
    # Take the union over the activation dates, retaining duplicates. No
    # license to spend the difference in dates in room 9b.
    return [x for n,group in obligations().items()if lo<=n<=hi for x in group
            if start<=x[0]<=last]


def supply(area):
    lo,hi,_,_=SLICES[area]
    require(25<=lo<=hi<=36 and (hi<=30 or lo>=31),"Keel first rider")
    arm=t.received("dockA" if hi<=30 else "pulseI")
    return b"".join(q for q in t.rows(arm) if lo<=t.U32.unpack_from(q)[0]<=hi)


def matcher(table,quiet):
    """Do not round a velocity a second time. Compare the two opposite bounds."""
    code="""struct Claim{
    int d,k,x,y,q,clk,r,l,u,v;
};
const Claim bids[]={
"""+',\n'.join('    {'+','.join(map(str,z))+'}'for z in table)+"""
};
bool matches(int x,int y,int q,Sky a){
    bool value=false;
    for(auto h:bids){
        if(h.d!=day||max(36,x-304)!=h.x||y!=h.y||q!=h.q)continue;
        if(q==B&&h.clk!=a.clk)continue;
        if(h.l+a.r<-3||h.r+a.l<-3||h.u+a.d<-30||h.v+a.u<-30)continue;
        if(!value)value=true;
        #pragma omp critical(pricehit)
        cout<<"Match "<<h.k<<" "<<day<<" "<<x<<" "<<a.r<<" "<<a.l<<" "<<a.u<<" "<<a.d<<'\\n';
    }
    return value;
}
"""
    if quiet:
        code=p.block(code,"        if(!value)value=true;","    }\n    return value;",
                     "        return true;\n")
    return code


def kernel(area,style,quiet):
    lo,hi,_,last=SLICES[area]
    cases=requests(area)
    require(max(q[0] for q in cases)==last,"Keel extent")
    s=dory.panel(lo,hi,"matches(x,y,q,a)",style!="parallel")
    s=w.replace(s,"void settle(",matcher(cases,quiet)+"void settle(")
    # A positive-receipt leaf is not allowed to hide a domain alarm.
    s=w.replace(s,"void early(int x,int y,int q,Sky a){",
                'void early(int x,int y,int q,Sky a){req(x<405,"Keel overrun");')
    if style=="coarse":
        s=p.block(s,"    if(1>=1&&y<=90){","    key|=K(a.kick>=128)",
                  "    key|=K(a.d>=0)<<47;\n")
        s=p.block(s,"    if(x>=165&&y<=78){","    key|=K(bool(a.hop))",'''    key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(x>=176&&y<=84){
        key|=K(min(15,max(0,int(a.r)+359)/360))<<42;
        key|=K(bool(a.wr[0]))<<32;
    }
''')
    elif style=="refine":
        s=w.replace(s,"if(1>=2){","if(2>=2){")
    else:
        require(style in ("base","parallel"),"Keel kernel")
    return s


def captures(data):
    # Parallel runs have a stable multiset but no ordering between calls.
    columns=[]
    counters=[]
    for row in data.splitlines(keepends=True):
        if row.startswith(b"Match "):
            record=list(map(int,row.split()[1:]))
            require(len(record)==7,"Keel width")
            columns.append(tuple(record))
        else:
            counters.append(row)
    return b"".join(counters),columns


def envelope(points):
    """Coordinatewise union per slot *before* the camera transform."""
    unions={}
    for i,d,x,r,l,u,v in points:
        c=(r,l,u,v)
        if i in unions:
            c=tuple(map(max,unions[i],c))
        unions[i]=c
    return [[i,*vals]for i,vals in sorted(unions.items())]


def clip(packet,cap):
    data=list(t.PACKET.unpack(packet))
    require(len(cap)==4 and t.row_fields(packet)[3]in (0,4),"Keel alternate charge")
    for i,(v,extra)in enumerate(zip(cap,(3,3,30,30)),2):
        data[i]=min(data[i],v+extra)
    if data[2]+data[3]<0 or data[4]+data[5]<0:
        return b""
    return t.PACKET.pack(*data)


def coupons(sections):
    full=w.early()
    clipped=set()
    for offers in sections:
        for i,*cap in offers:
            row=clip(full[i*t.SIZE:(i+1)*t.SIZE],cap)
            if row:
                clipped.add(row)
    return b"".join(sorted(clipped))

# area, style, output only the decision (rather than seller receipts),
# and the name of a previous verified pass, if any.
SELLERS={
    "a":("a","parallel",False,None),
    "b0":("b","coarse",True,None),
    "b1":("b","base",True,"b0"),
    "b":("b","refine",False,"b1"),
    "c0":("c","base",True,"mapC"),
    "c":("c","refine",False,"c0"),
    "d0":("d","coarse",True,None),
    "d1":("d","base",True,"d0"),
    "d":("d","refine",False,"d1"),
    "e0":("e","base",False,"mapC"),
    "e":("e","refine",True,"e0"),
    "f":("f","parallel",False,None),
    "f0":("f","coarse",True,None),
    "f1":("spot","base",True,"f0"),
    "spot":("spot","refine",True,"f1"),
}
INDEPENDENT={"a","f","e","spot","return"}
STAGES=(*CLOCK,*SELLERS,"return")


def previous(k):
    if k=="return":
        return "lift"
    if k in CLOCK:
        return CLOCK[k][0]
    return SELLERS[k][-1]


def roles(k):
    return ("close",)if k in INDEPENDENT else ("offer","check")


def pitch(k):
    if k=="return":
        g,a,n=t.geometry("posta"),send(),60
        s=dory.moderate(tide.receiver(60),CLOCK["lift"][2])
        apps={"close":tide.constrain(s,11)}
    elif k in CLOCK:
        apps=upper(k)
        g,a,n=t.geometry("posta"),arrival(k),60
    else:
        area,style,quiet,_=SELLERS[k]
        s=kernel(area,style,quiet)
        g,a,n=t.geometry("focusB"),supply(area),SLICES[area][-1]
        apps=({"close":s}if k in INDEPENDENT else
              {"offer":p.survey(s),"check":p.audit(s)})
    return {role:v.encode("ascii")for role,v in apps.items()},g,a,n


def path(cache,k,item):
    if k=="due":
        return tide.path(cache,k,item)
    return cache/("keel-"+k+"-"+item)


def describe(k,apps,g,a,n):
    info=w.build(k,apps,g,a,n)
    for v in info["apps"].values():
        if previous(k):
            v["args"][-1]="prev"
        if k in SELLERS and SELLERS[k][1]=="parallel":
            require(v["compiler"][-1]=="-DLANES=1","Keel builder")
            v["compiler"][-1]="-DLANES=5"
    if k in CLOCK:
        info["claims"]=sha(fees(k))
    return info


def trim(log):
    """Retain all counters, bind all match records even for parallel runs."""
    report,points=captures(log)
    data=report
    if points:
        stable=b"".join((" ".join(map(str,v))+"\n").encode("ascii") for v in sorted(points))
        data+=f"Matched {len(points)} {sha(stable)}\n".encode("ascii")
    return data,envelope(points)


def run_one(k,role,info,cache):
    rec=info["jobs"][k]
    print("Starting",k,role,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        srcs,g,a,n=pitch(k)
        step=describe(k,srcs,g,a,n)["apps"][role]
        require(sha(a)==rec["issuer"] and sha(g)==rec["grid"] and n==rec["n"],
                "Keel inputs")
        expected=(FOLDER/(k+"-"+role+".out")).read_bytes()
        require(dict(step,log=sha(expected))==rec["apps"][role],"Keel executable")
        prev=previous(k)
        if prev=="mapC":
            (root/"prev").write_bytes(dory.screen())
        elif prev is not None:
            source=tide.index() if prev=="due" else info
            span.material(root/"prev",path(cache,prev,"bid"),source["jobs"][prev]["bid"])
        if role=="check":
            for item in ("bid","claims"):
                if item in rec:
                    span.material(root/item,path(cache,k,item),rec[item])
        (root/"g").write_bytes(g)
        (root/"g.arm").write_bytes(a)
        src=root/"unit.cc"
        src.write_bytes(srcs[role])
        walk=root/"walk"
        subprocess.run(["g++",*step["compiler"],str(src),"-o",str(walk)],
                       cwd=root,check=True,timeout=240)
        log,cap=trim(p.process(walk,root,step["args"],limit=5400))
        require(log==expected and cap==rec.get("limits",[]),
                "Keel discrepancy "+k+":"+role)
        if role=="offer":
            if "claims"in rec:
                require((root/"claims").read_bytes()==fees(k),"Keel issued prices")
                span.keep(root/"claims",path(cache,k,"claims"),rec["claims"])
            span.keep(root/"bid",path(cache,k,"bid"),rec["bid"])
    print("Verified",k,role,sha(log),flush=True)

def inventory():
    """Pair an offer with every day still possible. Partition by the
    first pressure day, NOT by the ticket's discounted start."""
    portals=obligations()
    slots=orders()
    require(Counter(slots.values())=={59:83,60:936} and
            {i for i,q in slots.items() if q==59}==set(dory.final_slots()),
            "Keel exact predecessor")
    actual=Counter()
    for day,receipts in portals.items():
        for d,i,*record in receipts:
            copies=sum(lo<=day<=hi and a<=d<=z
                       for key,(lo,hi,a,z)in SLICES.items()if key!="spot")
            require(copies==1,"Keel missing partition")
            actual[i]+=1
    require(actual==Counter({k:61-v for k,v in slots.items()}),"Keel slack")
    require([len(requests(k))for k in "abcdef"]==[29,298,329,132,146,168],
            "Keel activation totals")
    spot=requests("spot")
    require(len(spot)==2 and all(q in requests("f") and q[4]==4
            and slots[q[1]]==60 for q in spot),"Keel small subset")
    require(spot==[q for q in requests("f")if q[0]==42],"Keel extra publisher")
    require(len({b[1]for b in spot})==2,"Keel repeated ticket")
    return len(slots),sum(actual.values())


def weigh(k,meta):
    """Allow weaker projections but never turn a nonzero decision alarm
    into an empty terminal. Validate all inputs and the paired counters."""
    apps,g,a,n=pitch(k)
    ref=describe(k,apps,g,a,n)
    require(set(meta["apps"])==set(roles(k))==set(apps)
            and all(meta[f]==ref[f] for f in ref if f!="apps"),"Keel generation")
    paired=None
    for role in roles(k):
        log=(FOLDER/(k+"-"+role+".out")).read_bytes()
        require(dict(ref["apps"][role],log=sha(log))==meta["apps"][role],"Keel digest")
        lines=log.splitlines()
        matches=0
        if lines[-1].startswith(b"Matched "):
            title,total,digest=lines.pop().split()
            matches=int(total)
            require(matches>0 and len(digest)==64 and k in SELLERS
                    and not SELLERS[k][2],"Keel observations")
        counts=lines.pop(0).split()
        require(counts[0]==b"Seeds" and len(counts)==3 and
                int(counts[1])==len(a)//t.SIZE,"Keel admission count")
        width=int(counts[2])
        if role=="offer":
            notes=lines.pop(-2).split()
            require(len(notes)==4 and notes[::2]==[b"First",b"Live"]
                    and int(notes[3])==meta["length"] and
                    1<=int(notes[1])<=n+1,"Keel quotation")
        require(all(not x.startswith(b"Post") for x in lines),"Keel out of domain")
        _,days,(mass,red,taint,size,hits)=t.parse_layers(b"\n".join(lines),n)
        require(days[0][1]==width and all(min(row)>=0 for row in days) and
                all(left[j]<=right[j]for left,right in zip(days,days[1:])
                    for j in range(15,20)),"Keel daily counters")
        if k in SELLERS:
            require(width>0 and all(x[4]==y[1]for x,y in zip(days,days[1:])),
                    "Keel absent input")
            if not SELLERS[k][2]:
                require((matches==0)==(hits==0) and
                        len(meta.get("limits",[]))<=matches and hits<=matches,
                        "Keel missing interval")
        else:
            window=Counter(t.U32.unpack_from(b)[0]-70 for b in t.rows(a))
            require(width<=window[1] and all(x[4]<=y[1]<=x[4]+window[y[0]]
                    for x,y in zip(days,days[1:])),"Keel delivery")
        require(sum(sum(row[2:5])for row in days)+width<=mass<=
                len(a)//t.SIZE+2*days[-1][15]+sum(days[-1][16:18])+hits,
                "Keel mass")
        if role=="check":
            require(paired==(days,mass,hits,matches) and 0<size==meta["length"]
                    and 0<=red<=mass*(n+1) and 0<=taint<=(n+1)*sum(x[1]for x in days),
                    "Keel changed traversal")
        else:
            require(red==taint==size==0,"Keel claim field")
            if role=="offer":
                paired=(days,mass,hits,matches)
    return hits

def limits(info):
    """Do not omit a candidate merely because another seller paid it
    less. One whole union per final seller and original ticket number."""
    sections=[]
    seen=set()
    spot={x[1]for x in requests("spot")}
    for k in ("a","b","c","d","f"):
        offers=info["jobs"][k]["limits"]
        allowed={x[1]for x in requests(k)}
        indices=[i for i,*_ in offers]
        require(indices==sorted(set(indices)) and set(indices)<=allowed and
                all(len(row)==5 for row in offers),"Keel source slots")
        require(not seen.intersection(indices),"Keel ambiguous cost")
        seen.update(indices)
        if k=="f":
            require(spot<=set(indices),"Keel spot check")
            offers=[record for record in offers if record[0]not in spot]
        sections.append(offers)
    require(list(map(len,sections))==[15,2,11,2,7],"Keel signed envelopes")
    return sections


def send():
    records=json.loads((FOLDER/"signed.json").read_bytes())
    return coupons(records)

def index():
    data=(FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Keel index")
    return json.loads(data)


def inspect(info):
    jobs=info["jobs"]
    require(set(jobs)==set(STAGES),"Keel schedule")
    counts=inventory()
    arms=sum(len(roles(k))for k in STAGES)
    results={k:weigh(k,jobs[k])for k in STAGES}
    require([k for k,v in results.items() if v==0]==["e","spot","return"],
            "Keel unresolved transfers")
    require(all(results[k]>0 for k in CLOCK)
            and [jobs[k]["length"] for k in CLOCK]==[43737,23901,22168],
            "Keel price lists")
    signed=limits(info)
    require(signed==json.loads((FOLDER/"signed.json").read_bytes()) and
            len(send())==31*t.SIZE,"Keel return order")
    return (arms,*counts,sum(map(len,signed)),len(send())//t.SIZE)


def check():
    dory.screen()
    tide.ticks(11)
    facts=inspect(index())
    require(tide.branches(132)[0]==[212,214,232,228,255,232],"Keel cost")
    return (*facts,132)


def choose(items):
    keys={k+":"+r:(k,r)for k in STAGES for r in roles(k)}
    require(len(items)==len(set(items))and all(v in keys for v in items),"Keel command")
    return [keys[v]for v in items]if items else list(keys.values())


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="rebuild C++ receipts")
    cli.add_argument("--cache",type=Path,help="directory including Tide prices")
    cli.add_argument("stages",nargs="*",help="name:offer, name:check or name:close")
    flags=cli.parse_args()
    todo=choose(flags.stages)
    require((not flags.stages or flags.cache)and flags.run==bool(flags.cache),
            "reruns require --run --cache PATH after Tide")
    print("Shoal:",w.check(),flush=True)
    print("Tide:",tide.check(),flush=True)
    print("Dory:",dory.check(),flush=True)
    print("Keel:",check(),flush=True)
    if flags.run:
        for k,role in todo:
            run_one(k,role,index(),flags.cache)


if __name__=="__main__":
    main()
