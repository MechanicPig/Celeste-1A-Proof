"""Dory: use the exact first pressure date forced by a tight delivery price."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from .. import towpath as t
from . import span, shoal as w, tide, plumb as p
from .store import ROOT, require, sha

FOLDER=ROOT/"cases"/"dory"
INDEX="51f8633e31d56be0da27dd9573a98682e0650e8792966f3fda1d6559bb83325d"

# q, minimum eastward sixths, inclusive x and f before the camera, dash ages.
# x>=333 holds at every possible delivery. Test no upper bound on speed.
SITES={
    "V":(0,4673,333,340,30,30,0,12),
    "A":(0,3593,333,340,35,39,0,12),
    "B":(0,3953,344,345,36,36,0,12),
    "C":(0,3953,333,340,32,33,0,12),
    "D":(4,3953,333,340,35,35,1,1),
    "E":(4,3953,333,340,33,34,1,1),
    "F":(4,3953,333,341,36,38,1,1),
    "G":(4,3953,333,345,36,38,1,2),
}
SAIL={
    25:{53:"V"},
    28:{43:"A",44:"B",50:"V"},
    31:{40:"A",41:"B",42:"C",44:"D",46:"G",47:"V"},
    33:{43:"E",44:"F"},
    35:{38:"C",43:"V"},
}
SOURCES={f"r{r}":r for r in SAIL}
STAGES=("arc","stern","scan",*SOURCES)


def predicate(site):
    q,v,x,z,y,b,l,h=site
    s=("q==N" if q==0 else "q==B")+f"&&swift>={v}&&"
    if x>333:
        s+=f"{x}<=x&&"
    s+=f"x<={z}&&"
    s+=f"y=={y}" if y==b else f"{y}<=y&&y<={b}"
    if q==4:
        s+=f"&&a.clk=={h}" if l==h else f"&&{l}<=a.clk&&a.clk<={h}"
    return s


def ask(r):
    return "||".join(f"(day=={d}&&{predicate(SITES[key])})" for d,key in SAIL[r].items())


def leaves(r):
    # R can only pay its first movement detector at 24+17 or later.
    require(r in SAIL and r<24+17,"Dory first use")
    src="dockA" if r<=30 else "pulseI"
    return b"".join(q for q in t.rows(t.received(src)) if t.U32.unpack_from(q)[0]==r)


def panel(lo,hi,conditions,serial):
    k='focusB'
    m=t.program(k).decode("ascii")
    m=w.replace(m,"origin=28,latest=30",f"origin={lo},latest={hi}")
    i=m.index('        if(a.high)census(7,swift);')
    j=m.index('        return;\n    }\n    if(!permitted',i)
    m=m[:m.index('\n',i)+1]+'''        if('''+conditions+'''){
            census(8,x);early(x,y,q,a);
        }
'''+m[j:]
    if not serial:
        return m
    s=w.stable("g10")[0]
    def graft(a,b):
        nonlocal s
        s=p.block(s,a,b,m[m.index(a):m.index(b,m.index(a))])
    graft('struct alignas(16) Sky','using K=')
    graft('K address(','int X(K')
    graft("constexpr int levelId=","Tank *src")
    s=p.block(s,"constexpr int roofB","void drive(){",
              m[m.index("inline bool sensor("):m.index("struct Slot{")]+m[m.index("void settle("):m.index("void drive(){")])
    s=p.block(s,"        auto b=z.a;bool has=","    for(size_t i=firstTab.",
              """        service(X(k),Y(k),phase(k),z.a);
    }
""")
    graft("void launch(","#ifndef PROFILE")
    s=w.replace(s,"src->size()<<endl","src->z.size()<<endl")
    s=w.replace(s,"    Tank u,v;src","    updateRail(0);Tank u,v;src")
    s=w.replace(s,"        drive();","        updateRail(day);\n        drive();")
    s=p.block(s,"        int rem=stopAt-day;","        swap(src,dst);","")
    s=w.replace(s,"    for(unsigned u:k)liveMask.at(u)=day;",p.SET_DAY)
    return s.replace("thread_local ","")

def moderate(s,fields):
    s=tide.details(s)
    body=("    unsigned h=0;\n    (void)k;\n"
          "    auto add=[&](int v){h=h*2654435761U+unsigned(v);};\n    ")
    body+="".join(f"add({name});"for name in fields.split(","))+"return int(h&0x7fffffffU);"
    return p.block(s,"    int r=clamp(","\n}\nstatic K bucket",body)


def buyer(k):
    s=tide.receiver(59)
    if k=="arc":
        return moderate(s,"a.r/40,a.l/180,a.ax/901,a.ay/601")
    require(k=="stern","Dory buyer")
    s=moderate(s,"a.r/25,a.l/121,a.ax/601,a.ay/601,a.by/601")
    return tide.constrain(s,11)


def price(k):
    data=json.loads((FOLDER/(k+".json")).read_bytes())
    return tide.release(data,59,3512 if k=="arc" else 694)


def receive(k):
    arm=tide.select(w.early(),tide.prices("due"),59)
    return arm if k=="arc" else tide.select(arm,price("arc"),59)


def pitch(k):
    require(k in STAGES,"Dory range")
    if k in ("arc","stern"):
        s=buyer(k)
        apps={"offer":tide.make(p.survey(s),"offer"),
              "check":tide.make(p.audit(s),"check")}
        g,a,n=t.geometry("posta"),receive(k),59
    else:
        r=33 if k=="scan" else SOURCES[k]
        g,a,n=t.geometry("focusB"),leaves(r),max(SAIL[r])
        s=panel(r,r,ask(r),r==33)
        if k=="scan":
            apps={"offer":p.survey(s),"check":p.audit(s)}
        elif k=="r33":
            apps={"close":w.replace(s,"if(1>=2){","if(2>=2){")}
        else:
            apps={"close":s}
    return {role:v.encode("ascii") for role,v in apps.items()},g,a,n


def chain(k):
    return {"arc":"due","stern":"arc","r33":"scan","scan":"mapC"}.get(k)


def descriptor(k):
    apps,g,arm,n=pitch(k)
    info=w.build(k,apps,g,arm,n)
    for v in info["apps"].values():
        if chain(k):
            v["args"][-1]="prev"
        else:
            require(v["compiler"][-1]=="-DLANES=1","Dory builder")
            v["compiler"][-1]="-DLANES=5"
    if k in ("arc","stern"):
        info["claims"]=sha(price(k))
    return info


def screen():
    old=t.lens("mapC")
    previous=t.docket("bond0")
    require(previous["days"]==44 and previous["previous"]is None and
            previous["proposed"]==["mapC",44,1050127,sha(old)],"Dory screen")
    counts=t.lens_shape(old,44)
    require(sum(counts)==1050127 and not counts[-1],"Dory dates")
    # No inferred cost: allow every stamp through the last day.
    z=bytearray(old)
    i=0
    for n in counts:
        i+=4
        z[i+3:i+4*n:4]=bytes([44])*n
        i+=4*n
    require(i==len(old),"Dory lens length")
    return bytes(z)


def path(cache,k,item):
    if k=="due":
        return tide.path(cache,k,item)
    return cache/("dory-"+k+"-"+item)


def index():
    data=(FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Dory index")
    return json.loads(data)


def run_one(k,role,info,cache):
    rec=info["jobs"][k]
    print("Starting",k,role,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        srcs,g,a,n=pitch(k)
        step=descriptor(k)["apps"][role]
        require(sha(a)==rec["issuer"] and sha(g)==rec["grid"] and n==rec["n"],
                "Dory inputs")
        expected=(FOLDER/(k+"-"+role+".out")).read_bytes()
        require(dict(step,log=sha(expected))==rec["apps"][role],"Dory executable")
        prev=chain(k)
        if prev=="mapC":
            (root/"prev").write_bytes(screen())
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
        log=p.process(walk,root,step["args"],limit=5400)
        require(log==expected,"Dory discrepancy "+k+":"+role)
        if role=="offer":
            if "claims"in rec:
                require((root/"claims").read_bytes()==price(k),"Dory issued prices")
                span.keep(root/"claims",path(cache,k,"claims"),rec["claims"])
            span.keep(root/"bid",path(cache,k,"bid"),rec["bid"])
    print("Verified",k,role,sha(log),flush=True)

def tags(k):
    return ("close",) if k in SOURCES else ("offer","check")


def observed():
    """Stable global slot numbers, not assigned in the order of activation."""
    i=0
    for letter in "abcdefghij":
        for src,record in t.sections()[letter]:
            if t.exclusion(letter,src,record):
                continue
            yield i,letter,src,record
            i+=1


def final_slots():
    result={}
    index=range(1040024)
    for data in (tide.prices("due"),price("arc"),price("stern")):
        require(len(data)==len(index),"Dory prices")
        result={slot:q for slot,q in zip(index,data)if q<=59}
        index=result.keys()
    require(len(result)==83 and set(result.values())=={59},"Dory exact date")
    return result


def requested(src,packet):
    """Pull a whole interval back under the (not one-to-one) gate map."""
    tau,x,g,q,clk,_,left,*_=t.row_fields(packet)
    first=t.certificate()["coverage"]["issuer"]
    require(src in first and tau>69 and x>=36,"Dory supplier")
    lo,hi,stop,*_=first[src]
    d=tau-lo
    require(lo in SAIL and d in SAIL[lo] and 0<d<=stop,"Dory phase")
    section=SAIL[lo][d]
    action,speed,x0,x1,f0,f1,start,end=SITES[section]
    west,east=(333,340)if x==36 else (x+304,x+304)
    require(q==action and 0<=clk<=12 and (q==0 or start<=clk<=end)
            and x0<=west<=east<=x1 and f0<=2088-g<=f1 and speed<=-left-3,
            "Dory condition too narrow")
    return lo,d,section


def invoice():
    """Include one row per live slot with the exact signed velocity interval."""
    out=[]
    chosen=final_slots()
    arm=receive("stern")
    surviving=tide.select(arm,price("stern"),59)
    ordinal=0
    for i,letter,src,b in observed():
        if i not in chosen:
            continue
        require(surviving[ordinal*t.SIZE:(ordinal+1)*t.SIZE]==b,"Dory origin order")
        out.append([i,letter,src,*t.row_fields(b),*requested(src,b)])
        ordinal+=1
    require(i==1040023 and ordinal==len(chosen),"Dory slot map")
    return out


def inspect(info):
    slots=info["jobs"]
    require(set(slots)==set(STAGES),"Dory scope")
    expect={"arc":(3512,58,16273,8876),"stern":(694,59,3633,4104),
            "scan":(8932,43,189984,175)}
    for k in STAGES:
        rec=slots[k]
        expected=descriptor(k)
        require(all(rec[key]==value for key,value in expected.items() if key!="apps")
                and set(rec["apps"])==set(tags(k)),"Dory parameters")
        if k in SOURCES:
            r=SOURCES[k]
            reference="dockA" if r<=30 else "pulseI"
            width=t.certificate()["coverage"]["onset"][reference]["byDay"][r]
            require(rec["n"]==max(SAIL[r]),"Dory last target")
            first=length=events=0
        else:
            width,first,length,events=expect[k]
        for role in tags(k):
            data=(FOLDER/(k+"-"+role+".out")).read_bytes()
            spec=dict(expected["apps"][role],log=sha(data))
            require(spec==rec["apps"][role],"Dory digest")
            label="bank" if k in ("arc","stern")else k
            view,extra=w.receipt(data,label,rec["n"],role)
            require(view[-1][0]==width and view[-2]==events and not view[1],
                    "Dory alarms")
            if role=="offer":
                prior=view
                require(extra==dict(first=first,length=length) and rec["length"]==length,
                        "Dory lens length")
            if role=="check":
                require(view==prior and extra==dict(length=length),"Dory different traces")
            if role=="close":
                require(not any(row[13]or row[14]for row in view[0]),"Dory unpaid exit")
    require(Counter(price("arc"))=={58:86,59:608,60:2818}
            and Counter(price("stern"))=={59:83,60:611},"Dory deposit counts")
    return sum(len(tags(k))for k in STAGES)


def bill(prior):
    """For the Chime ledger. Recompute rather than add to Shoal."""
    return tide.settlement(prior,131)


def check():
    stages=inspect(index())
    screen()
    tide.ticks(11)
    promised=invoice()
    reference=json.loads((FOLDER/"sites.json").read_bytes())
    require(promised==reference and
            {(a[-3],a[-2],a[-1]) for a in promised}==
            {(r,d,id_)for r,m in SAIL.items()for d,id_ in m.items()},"Dory full invoice")
    require(tide.branches(131)[0]==[211,214,232,228,255,232],"Dory branch")
    return stages,len(promised),sum(map(len,SAIL.values())),131


def choose(items):
    keys={k+":"+role:(k,role)for k in STAGES for role in tags(k)}
    require(len(items)==len(set(items)) and all(item in keys for item in items),"Dory command")
    return [keys[x]for x in items]if items else list(keys.values())


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and recompute")
    cli.add_argument("--cache",type=Path,help="same directory as Shoal and Tide")
    cli.add_argument("stages",nargs="*",help="name:offer, name:check or name:close")
    flags=cli.parse_args()
    todo=choose(flags.stages)
    require((not flags.stages or flags.cache)and flags.run==bool(flags.cache),
            "reruns require --run --cache PATH after Tide")
    print("Shoal:",w.check(),flush=True)
    print("Tide:",tide.check(),flush=True)
    print("Dory:",check(),flush=True)
    if flags.run:
        for k,role in todo:
            run_one(k,role,index(),flags.cache)


if __name__=="__main__":
    main()
