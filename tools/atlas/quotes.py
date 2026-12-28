"""Casement: rebuild the three quoted origins, never cross-join box marginals.

A hot quote is input only after the first checker has verified its predecessor.
The last pass reconstructs the entire band, including the open mask on day 42.
"""
from array import array
from collections import Counter
from fractions import Fraction
import hashlib
import os
import struct
import subprocess
import sys

from .chain import certificate
from .store import require, raw, sha
from .layers import COLUMNS, intervals, summary, parse, render
from .network import records
from .physical import process

U32=struct.Struct("<I")
PAIR=struct.Struct("<II")
BOX=struct.Struct("<QI36xBxB7xB5x")


def book(buffer,count,horizon,t):
    require(sys.byteorder=="little" and array("I").itemsize==4,"scalar ABI")
    p=memoryview(buffer)
    fee=p[:count]
    require(len(fee)==count and count>0 and min(fee)>t and max(fee)<=horizon+1,"bad fee")
    rows=[()]*(horizon+1)
    offset=count
    for day in range(t+1,horizon):
        size,=U32.unpack_from(p,offset)
        end=offset+4+4*size
        require(end<=len(p),"short bid")
        values=p[offset+4:end].cast("I")
        prev=-1
        for word in values:
            key=word&0xffffff
            require(key>prev and day<(word>>24)<=horizon,"bad tariff")
            prev=key
        rows[day]=values
        offset=end
    require(offset==len(p),"trailing bid")
    return fee,rows


def read_mask(b):
    data=memoryview(b).cast("I")
    out=[()]
    i=0
    while i<len(data):
        n=data[i]
        end=i+1+n
        require(end<=len(data),"short layer")
        out.append(data[i+1:end])
        i=end
    require(len(out)>1 and not out[-1],"missing end")
    return out


def stamp(k,c,mark):
    mode=(k>>17)&15
    if mode<=2:
        channel=mode+73*int(mode<2 and mark>0)
    else:
        channel=3+10*(mode-3)+c-1
    return (k&0x1ffff)+(channel<<17)


def body(raw,day,initial,renewed=None):
    at,n=PAIR.unpack_from(raw,0)
    require(at==day and 8+n*BOX.size==len(raw),"wrong snapshot")
    seen=bytearray(1<<24)
    for i in initial:
        seen[i]=1
    if renewed is not None:
        for i in renewed:
            seen[i]+=1
    cutoff=1 if renewed is None else 2
    b=memoryview(raw)[8:]
    for i,(k,red,c,m,loaded) in enumerate(BOX.iter_unpack(b)):
        if red:
            continue
        code=stamp(k,c,m)
        require(0<=code<1<<24,"unknown channel")
        if seen[code]==cutoff:
            yield code,b[i*64:i*64+64],(k>>17)&15,loaded


def filtered(prices,cap):
    return array("I",(i&0xffffff for i in prices if (i>>24)<=cap))


def encode(arr):
    b=bytearray()
    for layer in arr[1:]:
        b+=U32.pack(len(layer))
        if len(layer):
            b+=memoryview(layer).cast("B")
    return b


def select(priced,rows,deadline):
    tags=set()
    for fee,(key,_,_,_) in zip(priced,rows,strict=True):
        if fee<=deadline:
            tags.add(key)
    return array("I",sorted(tags))


def calculate(key,base,prior,files):
    """Apply only constraints common to the same date, original order intact."""
    phase=key[:-1]
    tab=base["quotes"][key]
    cutoff,day=tab["n"],tab["t"]
    paper=read_mask(prior)
    public=paper[:cutoff+1]
    public[cutoff]=()
    def current(t,filt=None):
        return body(files[str(t)],t,paper[t],filt)
    if phase!="rate":
        parent=base["quotes"]["rate"+key[-1]]
        volume=sum(c for _,c in parent["rates"])
        paid,tariff=book(files["rate"],volume,parent["n"],51)
        if phase=="hot":
            public[:52]=[()]*52
        else:
            public[51]=select(paid,current(51),cutoff)
        for t in range(52,cutoff):
            public[t]=filtered(tariff[t],cutoff)
    if phase=="spec":
        parent=base["quotes"]["hot"+key[-1]]
        volume=sum(c for _,c in parent["rates"])
        require(parent["n"]==cutoff,"hot cutoff")
        paid,tariff=book(files["hot"],volume,cutoff,69)
        public[69]=select(paid,current(69,public[69]),cutoff)
        for t in range(70,cutoff):
            public[t]=filtered(tariff[t],cutoff)
    token=encode(public)
    n=sum(c for _,c in tab["rates"])
    feed=bytearray(PAIR.pack(day,n))
    fees,_=book(files["price"],n,cutoff,day)
    for due,(_,v,mode,dash) in zip(fees,current(day,public[day] if phase=="hot" else None),
                                    strict=True):
        if phase=="hot" and due<=cutoff:
            require(mode==dash==0,"hot inlet not spent")
        feed+=v
    require(sha(token)==tab["prior"] and sha(feed)==tab["origin"],"restart image "+key)
    return feed,token


def rule(key):
    i="AW".index(key[-1])
    return certificate("casement6")["prices"][i]


def rerun(exe,work,key,j,args,proof):
    if "stages" in j:
        # Retain only exact checkpoint images at the three measured stages.
        want={42,51,69}
        expected=raw(proof)
        joined=[]
        tally=dict.fromkeys(COLUMNS,0)
        for b,section in intervals({"split":j["stages"],"days":int(args[1])},expected):
            i,t=b["lo"],b["hi"]
            before=work/str(i-1)
            after=work/str(t)
            cmd=args[:6]+[str(i),str(t),before.name,after.name]
            result=process(exe,work,cmd)
            require(result==section,"wrong day group "+key+" "+str(t))
            part,counts=parse(result,t+1-i,first=i)
            shift=joined[-1][15:] if joined else [0]*5
            joined.extend(row[:15]+[x+y for x,y in zip(row[15:],shift,strict=True)] for row in part)
            for field in COLUMNS:
                tally[field]+=counts[field]
            if b["to"]:
                with after.open("rb") as f:
                    require(hashlib.file_digest(f,"sha256").hexdigest()==b["to"],
                            "corrupted restart")
            if i>1 and i-1 not in want:
                before.unlink()
        return render(joined,tally)
    files={name:(work/name).read_bytes() for name in [*j["parents"],"price"]}
    seed,mask=calculate(key,rule(key),(work/"projection").read_bytes(),files)
    (work/"origin").write_bytes(seed)
    (work/"prior").write_bytes(mask)
    del seed,mask,files
    score=process(exe,work,args,limit=1800)
    if "invoice" in j["outputs"]:
        (work/"price").rename(work/"invoice")
    if key=="hotW":
        damage(exe,work,args)
    return score


def damage(exe,work,args):
    src=(work/"invoice").read_bytes()
    stamp=rule("hotW")["quotes"]["hotW"]
    n=stamp["n"]
    count=sum(c for _,c in stamp["rates"])
    require(src[:count].index(124)==32 and n==125,"fingerprint")
    bad=bytearray(src)
    bad[32]=n+1
    # Erase the final nonempty public page in a separate experiment.
    _,rows=book(src,count,n,stamp["t"])
    last=max(i for i,z in enumerate(rows) if len(z))
    cut=src[:count]+b"".join(U32.pack(len(rows[i]))+bytes(rows[i]) if i!=last else bytes(4)
                            for i in range(stamp["t"]+1,n))
    got=[]
    for changed in (bad,cut):
        (work/"price").write_bytes(changed)
        cmd=["prlimit","--as=14800000000","--",str(exe),*args]
        trial=subprocess.run(cmd,input=b"",stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                             cwd=work,env={**os.environ,"MALLOC_ARENA_MAX":"6"},timeout=1800)
        require(trial.returncode==5,"damaged offer admitted")
        got.append(trial.stderr.decode().strip())
    require(got==certificate("casement6")["faults"]["rejected"],"different failures")
    print("Two negative price controls rejected:",got,flush=True)


def platform(patch,home):
    # A bit is a solid 8x8 cell. The ordinate is measured UPWARDS.
    def rock(room,x,g):
        z=patch[room]
        left,bottom=z["origin"]
        i,j=(x-left)//8,(bottom-g)//8
        require(0<=i<z["columns"] and 0<=j<len(z["cells"]),"outside crop")
        return bool(z["cells"][j]&(1<<i))
    a,b=patch["6"],patch["6a"]
    for room,z in patch.items():
        require(z["hazards"]==home["labels"][room][1] and
                all(0<=x<1<<z["columns"] for x in z["cells"]),"spike coverage")
    require(all(x>=1376 for x,*_ in a["hazards"]) and
            all(any(rock("6",x,1120) for x in range(t-4,t+4)) for t in range(1300,1348))
            and not any(rock("6",x,g) for g in range(1121,1140) for x in range(1296,1351))
            and all(not(1296<=x<=1351 and 1104<=g<=1145) for x,_,g in a["boards"]),
            "shelf support")
    require(all(x>=1664 and (x>=1736 or y>=-1080) for x,y,_ in b["hazards"]) and
            b["boards"]==[[1640,24,1128],[1664,32,1080],[1816,40,1136]],"board cover")
    tile=[t for t in range(1620,1681) if any(rock("6a",x,1128) for x in range(t-4,t+4))]
    left,w,g=b["boards"][0]
    slat=[t for t in range(1620,1681) if t+4>left and t-4<left+w]
    require(tile==list(range(1620,1644)) and slat==list(range(1637,1668))
            and home["snap"]["6a"]==[tile[0],tile[-1],slat[0],slat[-1],g],"board lip")
    require(not any(rock("6a",x,y) for x in range(1616,1683) for y in range(1129,1144))
            and not any(rock("6a",x,y) for x in range(1640,1683) for y in range(1117,1129)),
            "unexpected obstruction")
    return slat


def envelope(data,latest,n):
    out=[]
    require(len(latest)==15,"window")
    for i,(l,r,low,high,forms) in enumerate(latest[1:],1):
        keys=data[n-i]
        require(keys and all((word>>24)==n for word in keys),"missing forced support")
        x=[1280+(k&511) for k in keys]
        h=[1240-((k>>9)&255) for k in keys]
        modes=sorted({(k>>17)&127 for k in keys})
        require(l<=min(x)<=max(x)<=r and low<=min(h)<=max(h)<=high and
                set(modes)<=set(forms),"outside measured band")
        out.append([i,len(x),min(x),max(x),min(h),max(h),modes])
    return out


def f32(u):
    return struct.unpack("<f",struct.pack("<f",u))[0]


def gravity(slat,bands):
    tick=Fraction(4473933,1<<28)
    require(Fraction(f32(.0166667))==tick and Fraction(1,60)<tick<Fraction(166668,10**7),
            "frame duration")
    a=f32(900*tick)
    require(abs(a-15)<.00004 and Fraction(4,100000)+Fraction(1,1<<15)<Fraction(1,1000),
            "acceleration bound")
    require(240*(tick-Fraction(1,60))+Fraction(2,1<<21)<Fraction(1,10000),"movement error")
    t=f32(.2)
    clock=[]
    for i in range(12):
        t=f32(t-float(tick))
        clock.append(int(t>0))
    require(clock==[1]*11+[0],"second direction")
    l,r,h,g,q=bands[3]
    require(h==g==1128 and q==[0] and all(x in slat for x in range(l,r+1))
            and all(bands[i][0]>slat[-1] for i in (1,2)),"departure ordering")
    require(bands[13][:2]==[1620,1620] and bands[12][4]==[2] and bands[13][4]==[0]
            and bands[11][4]==[0,23] and all(t[-1]==[0] for t in bands[1:11]),
            "late jump conditions")
    # Thousandths of a pixel/s. Nine vertical moves of the only faster case
    # cannot end on the same rounded line. On the last supporting read the
    # ground check comes before horizontal motion and charging full gravity.
    full=-52500*9+14999*sum(range(9))
    late=max(-105000+8*15001,-52500+7*15001,-52500+7*15001+7501)
    require(full-9*6>60000 and late<=60100,"late velocity")
    paid=3*60100+3*15001
    free=3*60100+6*15001
    require(paid+3*6<(h-1123-1)*60000<free,"not separated")
    return dict(step=[tick.numerator,tick.denominator],maxError=[1,10000],acc=a,
                rises=full,late=late,cap=paid,unpaid=free,clock=clock)


def posted(j,r,base):
    key=r["k"]
    kind=key[:-1]
    n,t,m=r["n"],r["t"],r["m"]
    limit=base["plate"]["n"]
    require(t==dict(rate=51,hot=69,spec=42)[kind] and m==320
            and n==limit+2*(kind=="rate"),"age window")
    p=j["programs"]["source"]
    require(p["args"]==list(map(str,["cells",n,m,0,"price","prior",t+1,n,"origin","none"]))
            and p["kernel"]["id"]==r["source"] and p["ledger"]["id"]==r["report"] and
            j["inputs"]["cells"]["id"]==r["world"] and
            j["inputs"]["price"]["id"]==r["costs"],"wrong priced model")
    size=sum(c for _,c in r["rates"])
    fees,traces=book(raw(j["inputs"]["price"]),size,n,t)
    hist=Counter(fees)
    require([[v,hist[v]] for v in sorted(hist)]==r["rates"] and min(fees)<=limit and
            sum(map(len,traces))==r["public"],"offer batches")
    lines,rows=records(j,"source")
    require(lines[-2:]==r["counter"] and lines[-2].startswith("Price "),"clock reading")
    point=summary(lines[-1])
    require(point["support"]==r["public"] and point["terminal"]>0 and
            len(lines)==n-t+2 and rows[0][1]==len(fees)
            and [x[0] for x in rows]==list(range(t+1,n+1))
            and all(len(x)==20 for x in rows) and
            all(a[4]==b[1] for a,b in zip(rows,rows[1:])),"missing offer")
    if kind=="spec":
        plate=base["plate"]
        require(point["terminal"]==34 and min(fees)==limit and size==plate["pre"] and
                hist[limit]==plate["compatible"] and
                envelope(traces,plate["envelope"],n)==plate["measured"],"missing terminal")
    return point["Cleared"]


def check(net,ordinary):
    d=certificate("casement6")
    g=net["jobs"]
    bands=d["prices"][0]["plate"]["envelope"]
    slat=platform(net["logic"],d["geometry"])
    require(gravity(slat,bands)==d["dynamics"],"physics residual")
    prices=[]
    total=0
    for k,x in zip(("awake","night"),d["prices"],strict=True):
        ref=ordinary[k]
        task=g[k]
        cmd=task["programs"]["source"]
        require(task["stages"]==ref["split"] and task["inputs"]==ref["inputs"] and
                all(cmd[n]==ref[n] for n in ("kernel","ledger","args","flags")),
                "different base run")
        stages={q["hi"]:q for q in x["origin"]["stages"]}
        require(all(not b["counts"]["terminal"] for t,b in stages.items() if t<=69),
                "earlier alarm")
        for t in (42,51,69):
            h=task["outputs"][str(t)]
            require(h["id"]==stages[t]["to"] and h["size"]==8+64*stages[t]["last"],
                    "unverified boundary")
        require(x["plate"]["envelope"]==bands and ref["days"]==x["plate"]["n"]+4,
                "changed time limit")
        for tag,tariff in x["quotes"].items():
            require(g[tag]["inputs"]["projection"]==ref["inputs"]["test"] and
                    tariff["world"]==d["geometry"]["grid"],"narrower root")
            total+=posted(g[tag],tariff,x)
        prices.append(40+1+x["plate"]["n"])
    require(prices==[162,166],"class price")
    return prices,total
