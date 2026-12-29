"""Price continuation through both falling-stone calendars of room 7."""
from __future__ import annotations

from . import crane7
from . import plumb as p
from .store import raw, require, manifests, sha, ROOT
from .pier import replace


def stages(tasks,k,cap):
    require(89<=cap<=92,"Chime span")
    src = raw(tasks[k]["kernel"]).decode("ascii")
    def demand(t):
        return "int demand[]={"+",".join(map(str,crane7.request7(t+1)))+"};"
    s = replace(src,demand(89),demand(cap))
    s = replace(s,"    for(unsigned u:k)liveMask.at(u)=day;",p.SET_DAY)
    s = replace(s,"b.a.mark==a.mark&&","b.a.charged==a.charged&&b.a.mark==a.mark&&")
    return replace(s,"    return x+(y<<9)+(k<<17);",
                   """    req(k>=0&&k<75&&a.charged<=1,"battery");
    return x+341*(y+248*(2*k+a.charged));""")

HOURS = """    if(y<=172&&day>=32){
        if(q<=C)key|=K(min(12,int(a.clk)))<<34;
        key|=K(a.d>=0)<<47;
        key|=K(a.by>=1800)<<55;
        key|=K(a.ay>1800)<<56;
        if(y<160){
            key|=K(a.half>0)<<42;
            key|=K(min(7,max(0,int(a.r))/195))<<43;
            key|=K(a.hop!=0)<<46;
        }
    }"""


def hours(s):
    point = "    key|=K(a.grace)<<59;"
    return replace(s,point,point+"\n"+HOURS)

def lag(s,n):
    require(45<=n and n+15<=73,"Chime date")
    # Cover every C-side or top after motion, and test every pre-slide
    # Normal that can write a transient side trigger. No need to follow
    # a pre-slide tap through walljump or dash preparation.
    s=replace(s,"    if(!permitted(x,y,q,a))return;",f"""    if(!permitted(x,y,q,a))return;
    if(day<={n}&&((q==C&&(x==204||x==228)&&y>=97&&y<=138)||
                 (x>204&&x<228&&y==96)))early(x,y,q,a);""")
    s=replace(s,"void bank(int x,int y,int q,Sky b){",f"""void bank(int x,int y,int q,Sky b){{
    if(day<={n}&&q==N&&b.d>=0&&y<=146&&(at(x,y).can1[0]||at(x,y).can1[1]))
        early(x,y,q,b);""")
    s=replace(s,"a<=costs[now]","a<=(lower||now>"+str(n+15)+"?costs[now]:0)")
    return s

def lock(s,n=52):
    s=lag(s,n)
    for end in ("(x>204&&x<228&&y==96)))early(x,y,q,a);",
                "(at(x,y).can1[0]||at(x,y).can1[1]))\n        early(x,y,q,b);"):
        s=replace(s,end,end[:end.index('early(')]+'req(false,"early activation");')
    return s


STRIDE = """static int belt(K key,const Sky &a){
    if(day<34||Y(key)>187)return 0;
    int speed=clamp((int(a.r)+900)/36,0,127);
    int wall=clamp((int(a.wr[0])+49)/81,0,31);
    int rise=a.ay/451,fall=a.by/451,west=a.ax/901;
    int sector=speed+(wall<<7)+(rise<<12)+(fall<<15)+(west<<18);
    return sector+(min(31,(int(a.u)+14400)/900)<<20)+(min(int(a.kick),15)<<25);
}
static K hashPiece(K k,int sector){
    return k^(K(sector)*0x9e3779b97f4a7c15ULL);
}"""


def stride(s):
    require("int score;" in s and ".score" not in s,"Chime score")
    for old,new in [
        ("struct Tank{",STRIDE+"\nstruct Tank{"),
        ("int i=mix(z[j].id)&mask;", "int i=mix(hashPiece(z[j].id,z[j].score))&mask;"),
        ("int i=mix(key)&mask;", "int sector=belt(key,a); int i=mix(hashPiece(key,sector))&mask;"),
        ("if(b.id==key){","if(b.id==key&&b.score==sector){"),
        ("{key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a}","{key,prev,sector,a}")]:
        s = replace(s,old,new)
    return s

def face(s):
    # The entry classification alone gives neither speed nor position
    # within an integer column. Split the first two contacts.
    return replace(stride(s),"    if(day<34||Y(key)>187)return 0;",
        """    if(day<34){
        int bank=clamp((int(a.wr[0])+19)/68,0,31);
        int speed=clamp((int(a.r)+210)/14,0,255);
        int rise=a.ay/601,east=a.bx/451,west=a.ax/901;
        return speed+(bank<<8)+(rise<<13)+(east<<16)+(west<<19)
              +(min(int(a.clk),12)<<21)+(min(int(a.jump),15)<<25)+(bool(a.half)<<29);
    }
    if(Y(key)>187)return 0;""")

FOLDER=ROOT/"cases"/"chime"
INDEX="c0ef0d42c649c9ded66b9487fc24c97a36f7ea30b4c671510154d993b8808b7a"

# Source, local horizon, starting key count, previous price, refinement.
# The two capture probes use the day-92 demands, not the old day-89 ones.
SINGLE={
    "ta":("touchA",43,34,None,0),
    "tw":("touchW",44,68,None,0),
    "cold":("fresh",66,1,None,0),
}
PASSES={
    "w0":("primeW",92,68,None,0),
    "w1":("phaseW",92,68,"w0",0),
    "w2":("pivotW",92,68,"w1",0),
    "w3":("shutter",92,68,"w2",0),
    "wp":("shutter",91,68,"w3",1),
    "wk":("shutter",91,68,"wp",2),
    "wq":("shutter",91,68,"wk",3),
    "wr":("shutter",91,68,"wq",4),
    "a0":("primeA",92,34,None,0),
    "a1":("phaseA",92,17,"a0",0),
    "a2":("pivotA",92,17,"a1",0),
    "ap":("pivotA",91,17,"a2",1),
    "ar":("pivotA",91,17,"ap",2),
    "aq":("pivotA",91,17,"ar",3),
    "as":("pivotA",91,17,"aq",4),
}


def plan():
    return {n:list(job) for n,job in (SINGLE|PASSES).items()}


def itinerary(jobs):
    parents={}
    for n,(k,h,start,prev,level) in jobs.items():
        require(0<=level<=4 and 0<h<=92,"Chime dates")
        if prev:
            require(prev in parents and prev[0]==n[0] and prev in PASSES
                    and h<=parents[prev][1],"Chime parent")
        elif n not in SINGLE:
            require((n,k)in (("w0","primeW"),("a0","primeA")),"Chime root")
        parents[n]=(k,h)
    require([parents[x][1] for x in ("ta","tw","cold","wr","as")]==[43,44,66,91,91],
            "Chime windows")


def prepare(tasks,n):
    k,h,count,prev,l=plan()[n]
    s=stages(tasks,k,92 if n in SINGLE else h)
    require("b.a.charged==a.charged" in s and "k>=0&&k<75" in s and
            341*248*2*75 < 1<<24,"Chime ticket")
    if n in SINGLE:
        return {"close":s.encode("ascii")}
    first=53 if k.startswith("prime") else 59 if n[0]=="a" else 60
    require("now>="+str(first)+"&&now<=73" in s,"Chime high ledge")
    if l>=1:
        s=hours(s)
    if l>=2:
        s=lock(s)
        require(s.count('req(false,"early activation")')==2
                and "lower||now>67?costs[now]:0" in s,"Chime trigger")
    if l>=3:
        s=(face if l==4 else stride)(s)
    return {"offer":p.survey(s).encode("ascii"),"check":p.audit(s).encode("ascii")}


def grid(tasks,n):
    return raw(tasks[plan()[n][0]]["inputs"]["g"])


def params(tasks,n,role):
    k,h,_,prev,_=plan()[n]
    return ["g",str(h),tasks[k]["args"][2],"0",
            "-" if role=="close"else "bid","prev" if prev else "-"]


def compilation(tasks,n):
    return dict(grid=sha(grid(tasks,n)),apps={
        role:dict(src=sha(body),args=params(tasks,n,role))
        for role,body in prepare(tasks,n).items()})


def index():
    import json
    data=(FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Chime index")
    return json.loads(data)


def inspect(tasks,ref,folder):
    jobs=plan()
    itinerary(jobs)
    require(ref["calendar"]==jobs and set(ref["jobs"])==set(jobs),"Chime steps")
    mass=alarms=slots=peak=0
    first={}
    for k,(_,h,start,_,_) in jobs.items():
        rec=ref["jobs"][k]
        result=compilation(tasks,k)
        for role,app in result["apps"].items():
            data=(folder/(k+"-"+role+".out")).read_bytes()
            app["log"]=sha(data)
            row=p.measure(data,role,h,start)
            if role=="offer":
                prior=row
                first[k]=result["first"]=int(data.splitlines()[-2].split()[1])
                result["bid"]=rec["bid"]
                require(len(result["bid"])==64 and
                        bytes.fromhex(result["bid"]).hex()==result["bid"],"Chime digest")
            if role=="check":
                p.pair(row,prior)
        require(result==rec,"Chime ledger "+k)
        days,cost,flags,prices=row
        mass+=cost
        alarms+=flags
        slots+=prices
        peak=max(peak,max(max(x[1:5])for x in days))
    require((first["wr"],first["as"])==(91,90),"Chime floor")
    return dict(steps=len(jobs),pairs=len(first),first=first,
                transfers=mass,terms=alarms,slots=slots,peak=peak)


def cache_file(cache,digest):
    return cache/("chime-"+digest+".bin")


def run_one(tasks,n,role,ref,cache):
    import tempfile
    from pathlib import Path
    from . import span,twelfth
    k,h,start,parent,_=plan()[n]
    source=prepare(tasks,n)[role]
    rec=ref["jobs"][n]
    args=params(tasks,n,role)
    expected=(FOLDER/(n+"-"+role+".out")).read_bytes()
    board=grid(tasks,n)
    require(rec["apps"][role]==dict(src=sha(source),args=args,log=sha(expected))
            and sha(board)==rec["grid"],"Chime identity")
    print("Run",n,role,h,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/"g").write_bytes(board)
        def need(path,owner):
            digest=ref["jobs"][owner]["bid"]
            entry=cache_file(cache,digest)
            require(entry.is_file(),"Chime missing "+owner+":offer (run producer first)")
            span.material(path,entry,digest)
            if owner in ("as","wr"):
                twelfth.compare(owner,path.read_bytes())
        if parent:
            need(wd/"prev",parent)
        if role=="check":
            need(wd/"bid",n)
        exe=p.engine(source,wd)
        got=p.process(exe,wd,args,limit=5400)
        require(got==expected,"Chime rerun "+n+":"+role)
        if role=="offer":
            f=wd/"bid"
            if n in ("as","wr"):
                twelfth.compare(n,f.read_bytes())
            span.keep(f,cache_file(cache,rec["bid"]),rec["bid"])
    print("Verified",n,role,sha(got),flush=True)


def choose(items):
    legs=[(n,role) for n in plan()
          for role in (("close",) if n in SINGLE else ("offer","check"))]
    keys={k+":"+role:(k,role) for k,role in legs}
    require(len(items)==len(set(items)) and all(i in keys for i in items),"Chime steps")
    return [keys[i] for i in items] if items else legs

def movement(tasks):
    # The deadline relaxations must still allow the day-51 and -73
    # separations. Use the original motion cover, not a sampled trajectory.
    clocks=crane7.inverseD()
    for h in (91,92):
        b=crane7.request7(h+1)
        for i,t in enumerate(b):
            if t:
                s=h-i
                require(0<=s<=48 and (t-1)*1000+500<min(clocks["rows"][s])
                        and min(clocks["rows"][s])>1500000,"Chime falling rate")
        require(max(b[:41])==0 and b[51]>=1527 and b[73]>=1602,"Chime separation")
    blocks={}
    for n,(k,h,count,prev,l) in plan().items():
        t=92 if n in SINGLE else h
        s=stages(tasks,k,t)
        off=26 if n=="cold" else 0
        require(f"int feeShift={off};" in s and f"int date=day+{off};" in s
                and "if(h<demand[date])return;" in s,"Chime calendar")
        f=53 if n in SINGLE or k.startswith("prime") else 59 if n[0]=="a" else 60
        actual=[int(x) for x in s.split("costs[]={")[1].split("}")[0].split(",")]
        expect=[crane7.maxD(i-37) if i<52 else crane7.maxD(i-f+1) if i<=73 else 0
                for i in range(len(actual))]
        require(actual==expect and len(actual)>t,"Chime shift")
        if l>=2:
            require(53+15==68 and f<=68,"Chime lag")
        blocks[n]=f
    return blocks


def join(floor,graph):
    from . import ford
    require(90<=floor<=94,"Chime joint range")
    pay=graph["higher"]
    picked=(2,14,59,182)
    require([pay[i]for i in picked]==[[0,3,396],[3,12,130],[12,36,129],[36,56,120]]
            and graph["potential"][86]==779 and ford.path(pay,picked)==775,
            "Chime Ford price")
    for place,v in zip((3,12,36,56),(0,3,12,36)):
        require([u for u,t,cost in pay if t==place]==[v],"Chime predecessor")
    require(all(t!=0 for _,t,cost in pay),"Chime origin")
    # Only the complete direct word is raised. In particular do NOT
    # require all paths ending in 8 8b 9 to pay these three room prices.
    return min(779,396+floor+169+120)


def settlement(prior,m):
    require(prior["gate10"]==212 and prior["room11"]==181 and
            prior["first9"] in (1730,1731) and prior["upper"]==2887
            and [prior[k]-prior["first9"]for k in ("lower","west")]==[957,1008]
            and 775<=m<=779,"Chime parent bill")
    new=prior["first9"]-775+m
    return dict(prior,first9=new,K9=m,lower=new+957,west=new+1008,
                ms=(new+957)*17,westMs=(new+1008)*17,gap=2887-new-957)


def check():
    from . import twelfth,ford
    tasks=manifests()["derrick7"]["tasks"]
    ref=index()
    old=crane7.receipt(tasks)
    require(old[1]==90,"Chime base")
    movement(tasks)
    receipt=inspect(tasks,ref,FOLDER)
    short=twelfth.sealed(ref["jobs"])
    limits=[PASSES[k][1]+1 for k in ("wr","as")]+[26+SINGLE["cold"][1]+1]
    require(receipt["steps"]==18 and receipt["pairs"]==15 and limits==[92,92,93],
            "Chime end")
    graph=ford.pack()
    floor=min(limits)
    m=join(floor,graph)
    require(m==777,"Chime invoice")
    return dict(receipt,short=short,prices=limits,floor=floor,middle=m)


def main():
    import tempfile
    import argparse
    from pathlib import Path
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and rerun")
    cli.add_argument("--cache",type=Path,help="keep prices for later checks")
    cli.add_argument("stages",nargs="*",help="e.g. ta:close w0:offer w0:check")
    flags=cli.parse_args()
    require((flags.run or not flags.cache) and (flags.cache or not flags.stages),
            "run subsets using --run --cache PATH")
    todo=choose(flags.stages)
    print("Chime:",check(),flush=True)
    if flags.run:
        with tempfile.TemporaryDirectory() as d:
            cache=flags.cache or Path(d)
            cache.mkdir(exist_ok=True,parents=True)
            tasks=manifests()["derrick7"]["tasks"]
            ref=index()
            for k,role in todo:
                run_one(tasks,k,role,ref,cache)


if __name__=="__main__":
    main()
