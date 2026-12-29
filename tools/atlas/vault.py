"""Calendar audit for the two branches of 11 East."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import argparse

from .store import ROOT, sha, require, raw, manifests
from .pier import replace
from . import plumb as p
from . import span, cabin, bell11

STAMP = """    req(18<=x&&x<=340&&12<=y&&y<=295&&a.charged<=1&&k>=0&&k<75,"ticket");
    return (x-18)+323*((y-12)+284*(2*k+a.charged));"""


def calendar(src):
    s = replace(src,"    for(unsigned u:k)liveMask.at(u)=day;",p.SET_DAY)
    s = replace(s,"    return x+(y<<9)+(k<<18);",STAMP)
    s = replace(s,"b.a.mark==a.mark&&","b.a.charged==a.charged&&b.a.mark==a.mark&&")
    if "cal(day);drive();" in s:
        s = replace(s,"        cal(day);drive();","        cal(day);\n        drive();")
    return s


def cold(case):
    return calendar(raw(case["kernel"]).decode("ascii"))


def flat(case):
    """No cache by earlier calendar. Never calls settled or emits cache diagnostics."""
    s = raw(case["kernel"]).decode("ascii")
    for line in ('        if(day>=39&&seen.settled(k,z.a))continue;',
                 '        if(day==stopAt)cerr<<"CACHE "<<seen.asks<<" "<<seen.left<<" "<<seen.v.size()<<endl;',
                 '        trans[4]=seen.left;'):
        s = replace(s,line+"\n","")
    return s

OLD = {"port":(58,67), "cam":(58,67), "rare":(58,60), "last":(61,67),
       "early":(53,57), "late":(68,109)}


def warm(cases,k,lo,hi):
    s = flat(cases[k]) if k in ("early","late") else raw(cases[k]["kernel"]).decode("ascii")
    first,final = OLD[k]
    s = replace(s,f"origin={first},latest={final}",f"origin={lo},latest={hi}")
    if k in ("early","late"):
        l,r = "bool permitted(","ifstream net;"
        u = raw(cases["port"]["kernel"]).decode("ascii")
        s = p.block(s,l,r,u[u.index(l):u.index(r)])
    require("seen.settled" not in s and "day>39" not in s,"Vault reused a different date")
    return calendar(s)

# The historical no-calendar jobs have no masks; the two families never
# borrow each other's relative dates, nor an earlier expiry bound.
FOLDER = ROOT/"cases"/"vault"
INDEX = "d10aea462e776eb07f4dc2493328bc5c6e5bf5cffbbf679cd515f6f3fbd3abc3"
UNMASKED = {
    "reset": ("unfolded",118,0,0,"-"),
    "again": ("again",65,53,83,"respawn"),
    "last": ("newborn",35,110,130,"-"),
    "poor": ("early",91,53,57,"original"),
    "aboard": ("cam",76,68,73,"long"),
}
PASSES = {
    "root": ("root",144,None,0,0,"pair"),
    "reach": ("reach",144,"root",0,0,"pair"),
    "slot": ("slot",144,"reach",0,0,"pair"),
    "tablet": ("tablet",144,"slot",0,0,"pair"),
    "joist": ("joist",144,"tablet",0,0,"pair"),
    "slope": ("slope",144,"joist",0,0,"pair"),
    "apex": ("apex",144,"slope",0,0,"pair"),
    "bound": ("bound",144,"apex",0,0,"pair"),
    "peg": ("peg",144,"bound",0,0,"pair"),
    "loft": ("attic",144,"peg",0,0,"pair"),
    "attic": ("attic",140,"loft",0,0,"pair"),
    "facet": ("attic",140,"attic",0,0,"pair"),
    "terrace": ("attic",140,"facet",0,0,"pair"),
    "west": ("attic",140,"terrace",0,0,"single"),
    "heated": ("port",86,None,58,73,"pair"),
    "shaft": ("cam",86,"heated",58,67,"pair"),
    "few": ("rare",82,"shaft",58,60,"single"),
    "many": ("last",79,"shaft",61,67,"single"),
}


def index():
    data = (FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Vault index")
    return json.loads(data)


def phases(k):
    if k=="ordered":
        return "ordered",73,None,0,0,"single"
    if k in UNMASKED:
        profile,horizon,start,stop,_ = UNMASKED[k]
        return profile,horizon,None,start,stop,"single"
    return PASSES[k]


def inputs(k,case,role):
    name,horizon,previous,start,stop,_ = phases(k)
    return ["g",str(horizon),case["args"][2],"0",
            "-" if role=="close" else "bid","prev" if previous else "-"]


def prepare(v,k):
    profile,horizon,previous,start,stop,kind = phases(k)
    m = v[profile]
    if k=="poor":
        s = flat(m)
    elif k=="aboard" or k in PASSES and start:
        s = warm(v,profile,start,stop)
    elif k in PASSES:
        s = cold(m)
    else:
        s = raw(m["kernel"]).decode("ascii")
    if k in ("facet","terrace","west"):
        s = {"facet":facet,"terrace":terrace,"west":traverse}[k](s)
    if kind=="pair":
        require("seen.settled" not in s and "day>39" not in s and
                "b.a.charged==a.charged" in s,"Vault color key")
        return {"offer":p.survey(s).encode("ascii"),"check":p.audit(s).encode("ascii")}
    require(kind=="single","Vault type")
    return {"close":s.encode("ascii")}


def intake(k):
    if k in UNMASKED:
        return UNMASKED[k][-1]
    if k=="ordered":
        return "-"
    return "long" if PASSES[k][3] else "-"


def readlog(data,key,role):
    d = data
    name,end,parent,lo,hi,kind = phases(key)
    pop = 68
    issued = 0
    if key=="ordered":
        return read_sensor(d,end)
    if key in UNMASKED:
        pop = {"reset":1,"last":38704}.get(key,0)
    if intake(key)!="-":
        intro,d = d.split(b"\n",1)
        header = intro.split()
        require(header[0]==b"Seeds" and len(header)==3,"Vault roots line")
        issued,pop = map(int,header[1:])
        require(0<pop<=issued,"Vault charge roots")
    require(pop>=1 and (role=="close")== (kind=="single"),"Vault horizon")
    if issued:
        return passengers(d,role,end,pop,issued),issued
    return p.measure(d,role,end,pop),0


def read_sensor(data,end):
    from .layers import parse
    from collections import Counter
    text = data.splitlines()
    days = [[int(i) for i in s.split()]for s in text[:-1]]
    freq = Counter({a[0]:a[18] for a in days})
    rows,c = parse(data,end,sensors=freq)
    require(end==73 and len(rows)==73 and rows[0][1]==68 and
            c=={"Cleared":340118315,"red":0,"tainted":0,"support":0,"terminal":0}
            and min(t for t in freq if freq[t])==53 and
            sum(freq.values())==50072,"Vault prolonged supply")
    return (rows,c["Cleared"],0,0),0


def calendar_lines(rows):
    from .bell11 import PACKET
    from collections import Counter
    keys = list(PACKET.iter_unpack(rows))
    require(keys and all(a[0]<=b[0] for a,b in zip(keys,keys[1:])),"Vault sensor order")
    by_day = Counter()
    for date,key,*v in keys:
        x = key&511
        y = (key>>9&255)+(key>>61&1)*256
        require(53<=date<=109 and v[17]==0 and v[26] in (0,1) and
                (x==324 and 137<=y<=178 or 325<=x<=340 and y==136),
                "Vault side or top")
        by_day[date,v[26]]+=1
    return [[d,by_day[d,0],by_day[d,1]]for d in sorted({d for d,k in by_day})]


def original(v):
    return raw(v["early"]["inputs"]["g.arm"])


def deliveries(v,source):
    # A longer horizon can change enumeration order even for the early days.
    from .bell11 import PACKET
    short = original(v)
    head = source[:len(short)]
    def records(b):
        require(len(b)%PACKET.size==0,"Vault truncated row")
        return [b[k:k+PACKET.size] for k in range(0,len(b),PACKET.size)]
    require(len(source)==50072*60 and len(short)==21571*60 and
            int.from_bytes(source[len(short):len(short)+4],"little")==68 and
            sorted(records(head))==sorted(records(short)),"Vault earlier records")
    return dict(arm=sha(source),shape=calendar_lines(source))


def plan(fixed,passes):
    return {name:list(row) for bank in (fixed,passes) for name,row in bank.items()}


def identity(v,k):
    who = intake(k)
    m = v[phases(k)[0]]
    seeds = None
    if who=="original":
        seeds = original(v)
    if who=="respawn":
        seeds = raw(m["inputs"]["g.arm"])
    return raw(m["inputs"]["g"]),who,seeds


def compilation(v,k):
    case = v[phases(k)[0]]
    grid,issuer,data = identity(v,k)
    return dict(grid=sha(grid),issuer=issuer,body=None if data is None else sha(data),
                apps={leg:dict(src=sha(code),args=inputs(k,case,leg))for leg,code in prepare(v,k).items()})


def cache_file(cache,digest):
    return cache/("vault-"+digest+".bin")


def run_one(v,job,role,ref,cache):
    name,end,parent,lo,hi,kind = phases(job)
    source = prepare(v,job)[role]
    task = ref["jobs"][job]["apps"][role]
    grid,arm,stream = identity(v,job)
    args = inputs(job,v[name],role)
    expected = (FOLDER/(job+"-"+role+".out")).read_bytes()
    require(task==dict(src=sha(source),args=args,log=sha(expected)),"Vault identity")
    print("Run",job,role,end,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work/"g").write_bytes(grid)
        def need(path,digest):
            entry = cache_file(cache,digest)
            require(entry.is_file(), "Vault missing input for "+job+":"+role+
                    " (run its producer first): "+digest)
            span.material(path,entry,digest)
        if arm=="long":
            need(work/"g.arm",ref["long"]["arm"])
        elif stream is not None:
            (work/"g.arm").write_bytes(stream)
        if parent:
            need(work/"prev",ref["jobs"][parent]["bid"])
        if role=="check":
            need(work/"bid",ref["jobs"][job]["bid"])
        exe = p.engine(source,work)
        data = p.process(exe,work,args,limit=5400)
        require(data==expected,"Vault inequality "+job+" "+role)
        if role=="offer":
            expected_bid = ref["jobs"][job]["bid"]
            span.keep(work/"bid",cache_file(cache,expected_bid),expected_bid)
        elif job=="ordered":
            supply = work/"g.arm"
            require(deliveries(v,supply.read_bytes())==ref["long"],"Vault wire")
            d = ref["long"]["arm"]
            span.keep(supply,cache_file(cache,d),d)
        print("Verified",job,role,sha(data),flush=True)


def itinerary(names):
    tasks = {}
    for k in names:
        _,h,parent,lo,hi,kind = phases(k)
        if parent:
            require(parent in tasks and tasks[parent][-1]=="pair","Vault parent not audited")
            lim,l,r,_ = tasks[parent]
            require(h<=lim and (not hi)==(not r) and l<=lo<=hi<=r,
                    "Vault parent cut")
        tasks[k]=(h,lo,hi,kind)
    return tasks


def calendars(v,ref):
    shape = ref["long"]["shape"]
    prefix = calendar_lines(original(v))
    require(shape[:len(prefix)]==prefix and list(range(53,74))==[s[0]for s in shape]
            and all(a>=0 and b>=0 and a+b>0 for _,a,b in shape)
            and sum(a+b for _,a,b in shape)==50072 and
            sum(a+b for _,a,b in prefix)==21571,"Vault arm census")
    xb = calendar_lines(identity(v,"again")[2])
    require([d for d,a,b in xb]==list(range(53,84)) and
            sum(a+b for _,a,b in xb)==127062,"Vault reset sensor")
    return {"long":shape,"original":prefix,"respawn":xb}


def activation(v,ref,ordered):
    wires = calendars(v,ref)
    days = ordered[0]
    require([d[18]for d in days]==[0]*52+[a+b for _,a,b in wires["long"]],
            "Vault sensor tally")
    return wires


def engine_checks(v,k,curve):
    if k=="ordered":
        return
    profile,h,_,lo,hi,_ = phases(k)
    if not lo:
        require(not hi and intake(k)=="-","Vault cold stamp")
        return
    s = prepare(v,k)
    code = s["check" if "check" in s else "close"].decode("ascii")
    miles = ",".join(map(str,curve["high"]))
    rates = ",".join(map(str,curve["speed"]))
    signature = f"origin={lo},latest={hi},miles[]={{{miles}}},rates[]={{{rates}}};"
    require(signature in code and "day+latest>=70" in code and
            "seen.settled(" not in code,"Vault motor scope")
    if h>=68:
        cut = {"cam":18480,"port":18480,"rare":18480,"last":29999,"early":4791}[profile]
        start = 39 if profile=="early" else 67
        require(f"x>=302&&day>={start}&&max(a.l,a.wl[0])>{cut}" in code,
                "Vault return gate")
        cabin.late(h,cut)


def inspect(v,ref,folder):
    names = ["ordered",*UNMASKED,*PASSES]
    require(len(names)==len(set(names)) and set(names)==set(ref["jobs"]) and
            ref["calendar"]==plan(UNMASKED,PASSES),"Vault plan")
    itinerary(names)
    curve = bell11.motor()
    issued = {}
    mass = terms = slots = 0
    pairs = peaks = 0
    for k in names:
        step = compilation(v,k)
        job = ref["jobs"][k]
        engine_checks(v,k,curve)
        for role,d in step["apps"].items():
            data = (folder/(k+"-"+role+".out")).read_bytes()
            d["log"]=sha(data)
            row,n = readlog(data,k,role)
            if role=="offer":
                step["first"]=int(data.splitlines()[-2].split()[1])
                step["bid"]=job["bid"]
                require(len(step["bid"])==64 and bytes.fromhex(step["bid"]).hex()==step["bid"],
                        "Vault price file")
                prior = row,n
            if role=="check":
                p.pair((row,n),prior)
                pairs+=1
            if k=="ordered":
                wires = activation(v,ref,row)
        require(step==job,"Vault ledger or input "+k)
        rows,paid,exits,count = row
        require(all(a[4]==b[1]for a,b in zip(rows,rows[1:])),"Vault consecutive")
        if intake(k)!="-":
            _,_,_,lo,hi,_ = phases(k)
            subset = [(d,a,b)for d,a,b in wires[intake(k)] if lo<=d<=hi]
            require([d for d,a,b in subset]==list(range(lo,hi+1)) and
                    n==sum(a+b for _,a,b in subset),"Vault received")
            issued[k]=[n,sum(b for _,a,b in subset)]
        mass+=paid
        terms+=exits
        slots+=count
        peaks=max(peaks,max(max(x[1:5]) for x in rows))
    return dict(stages=len(names),pairs=pairs,transfers=mass,terms=terms,slots=slots,
                peak=peaks,issued=issued)

def payment(old,dates,home):
    # A leaf may cover a longer window. Do not backdate an earlier class,
    # and do not grant any sensor before the checked first arrival.
    require(old["direct"]==[139,139] and old["charge"]==179 and
            old["aligned"][3]==[311437,69932],"Vault prior")
    cold,few,many = dates
    require(0<=cold<=144 and 0<=few<=86 and 0<=many<=83,"Vault window cap")
    require(all(day<=close(leaf) for day,leaf in zip(dates,("west","few","many"))),
            "Vault unverified deadline")
    ordinary = [cold+1,53+91+1,58+few+1,61+many+1,68+76+1,74+70+1,110+35+1]
    reset = [26+118+1,26+53+65+1,26+84+35+1]
    require(home==[145,145,148,148],"Vault return rates")
    return ordinary,reset,min(*ordinary,*reset,*home)


def tails(value):
    require(139<=value<=145,"Vault supported increment")
    east,west = span.tail(212)
    require(east==[955,1133,1079,1135,1239,1259,1122] and
            west==[1008,1186,1132,1061,1165,1185,1048],"Vault prior branches")
    # Do NOT apply this even to Z-before-A followed by an ordinary transfer.
    east[0]=209+212+value+40+308+47
    return [east,west]


def settlement(ledger,value):
    require(ledger["upper"]==2887 and ledger["ordinary"]==308 and ledger["gate10"]==212
            and ledger["first9"] in (1730,1731) and
            [ledger[k]-ledger["first9"] for k in ("lower","west")]==[955,1008],
            "Vault previous ledger")
    east,west = map(min,tails(value))
    n,w = ledger["first9"]+east,ledger["first9"]+west
    return dict(ledger, room11=value+40, lower=n, west=w, ms=17*n, westMs=17*w,
                gap=ledger["upper"]-n)


def legs():
    for k in ["ordered",*UNMASKED,*PASSES]:
        for role in (("offer","check") if phases(k)[-1]=="pair" else ("close",)):
            yield k,role


def choose(items):
    keys = {k+":"+role:(k,role) for k,role in legs()}
    require(len(set(items))==len(items) and all(a in keys for a in items),
            "Vault selection")
    return [keys[a] for a in items] if items else list(keys.values())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and recompute")
    cli.add_argument("--cache",type=Path,help="shared directory for prices and sensors")
    cli.add_argument("stages",nargs="*",help="name:offer, name:check or name:close")
    flags = cli.parse_args()
    require((not flags.stages or flags.cache) and (flags.run or not flags.cache),
            "run subsets using --run --cache PATH")
    todo = choose(flags.stages)
    print("Vault:",check(),flush=True)
    if flags.run:
        v = manifests()["vernier11"]["tasks"]
        ref = index()
        with tempfile.TemporaryDirectory() as d:
            cache = flags.cache or Path(d)
            cache.mkdir(exist_ok=True,parents=True)
            for k,role in todo:
                run_one(v,k,role,ref,cache)

FACET = """static int district(K key,const Sky &a){
    if(day<90||X(key)>216||Y(key)>124)return 0;
    int fast=clamp((int(a.l)+24)/48,0,127);
    int repaid=clamp((int(a.wl[0])+59)/120,0,63);
    int rise=a.ay/901,fall=a.by/901,west=a.ax/901;
    return fast+(repaid<<7)+(rise<<13)+(fall<<15)+(west<<17)
          +(min(int(a.jump),15)<<19)+(min(int(a.clk),12)<<23)+((a.d>0)<<27);
}
static K fiber(K k,int sector){
    return k^(K(sector)*0x9e3779b97f4a7c15ULL);
}"""


def facet(s):
    """The old unused score is now an additional lookup key fixed at insertion."""
    require("int score;" in s and ".score" not in s,"Vault lookup")
    for old,new in [
        ("struct Tank{",FACET+"\nstruct Tank{"),
        ("int i=mix(z[j].id)&mask;", "int i=mix(fiber(z[j].id,z[j].score))&mask;"),
        ("int i=mix(key)&mask;", "int sector=district(key,a); int i=mix(fiber(key,sector))&mask;"),
        ("if(b.id==key){","if(b.id==key&&b.score==sector){"),
        ("{key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a}","{key,prev,sector,a}")]:
        s = replace(s,old,new)
    return s

def traverse(s):
    # Separate the two sides of the approach even before the final pier.
    t = facet(s)
    body = """    if(day<79||Y(key)>127)return 0;
    int fast=clamp((int(a.l)+100)/24,0,255);
    int bank=clamp((int(a.wl[0])+60)/120,0,31);
    int rise=a.ay/451,fall=a.by/451,west=a.ax/601;
    return fast+(bank<<8)+(rise<<13)+(fall<<16)+(west<<19)
          +(min(int(a.jump),15)<<22)+(min(int(a.clk),12)<<26)+((a.d>0)<<30);"""
    return p.block(t,"    if(day<90||X(key)>216","\n}\nstatic K fiber",body)

def passengers(data,role,end,pop,issued):
    """The handoff counts all records, not the number of surviving keys.

    launch calls put and increments count once for EACH received row.
    In particular the initial union of equal keys still contributes to
    Cleared. Use the unmerged count for both limits on that counter,
    the merged one for the day-one population.
    """
    lines=data.splitlines()
    tags=0
    if role=="offer":
        require(len(lines)==end+2,"Vault offer size")
        tag=lines.pop(-2).split()
        require(tag[::2]==[b"First",b"Live"] and len(tag)==4,"Vault tags")
        first,tags=int(tag[1]),int(tag[3])
        require(1<=first<=end and tags>0,"Vault missing mask")
    days,total=p.parse(b"\n".join(lines),end)
    mass=total["Cleared"]
    require(1<=pop<=issued and days[0][1]==pop and all(min(d)>=0 for d in days)
            and sum(sum(d[2:5]) for d in days)+issued<=mass
            and mass<=issued+2*days[-1][15]+sum(days[-1][16:18])+total["terminal"],
            "Vault launch accounting")
    if role!="check":
        require(total["support"]==total["tainted"]==total["red"]==0,
                "Vault unmarked")
    else:
        tags=total["support"]
        require(tags>0 and total["red"]<=mass*(end+1) and
                total["tainted"]<=sum(d[1]for d in days)*(end+1),"Vault price counts")
    require((total["terminal"]==0)==(role=="close"),"Vault closure")
    return days,mass,total["terminal"],tags

def terrace(s):
    u = traverse(s)
    return replace(u,"    if(day<79||Y(key)>127)return 0;", """    if(day<80||Y(key)>127)return 0;
    if(day<90){
        int speed=clamp((int(a.l)+60)/144,0,31);
        int tall=a.ay/1801;
        return speed+(tall<<5)+(min(6,int(a.clk)/2)<<6)+((a.half>0)<<9);
    }""")

def close(k):
    _,n,_,_,_,kind=phases(k)
    require(kind=="single","Vault terminal has only a proposal")
    return n


def check():
    books=manifests()
    old=bell11.check(books)
    static,home=cabin.visit(books)
    arc=cabin.delay()
    ref=index()
    scores=inspect(books["vernier11"]["tasks"],ref,FOLDER)
    windows=(close("west"),close("few"),close("many"))
    require(windows==(140,82,79) and
            [close(k)for k in UNMASKED]==[118,65,35,91,76],
            "Vault terminal dates")
    full,rebuilt,value=payment(old,windows,home)
    require(full==[141,145,141,141,145,145,146] and rebuilt==[145,145,146]
            and value==141 and scores["stages"]==24 and scores["pairs"]==15,
            "Vault leaves")
    return dict(scores,windows=windows,neck=static,phase6=arc[-1],
                regular=full,reset=rebuilt,returns=home,body=value,tails=tails(value))


if __name__=="__main__":
    main()
