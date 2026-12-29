"""Joint lower and upper estimates at the 9 -> 9b handoff."""
from __future__ import annotations
from functools import lru_cache
from pathlib import Path
from collections import Counter
import argparse
import json
import tempfile

from .. import towpath as t
from .store import manifests, raw, require, sha, ROOT
from .pier import replace
from . import plumb as p

def static(s,end):
    # Stop counting from the end, not the beginning.
    a=end-23
    b=end-20
    s=replace(s,f"""    bool pocket=(rider&&day<={a})||(chip&&day<={b}&&g==2136)
                    ||(chip&&day<={a});""","""    bool pocket=(rider&&n>=23)||(chip&&n>=20&&g==2136)
                    ||(chip&&n>=23);""")
    return replace(s,f"        if(day>={end-11})","        if(stopAt-day<=11)")

def stable(k):
    task=manifests()["harbor9"]["tasks"][k]
    return raw(task["kernel"]).decode("ascii"),raw(task["inputs"]["g"]),raw(task["inputs"]["g.arm"])

def shadow(kind):
    # The current Towpath controller for physical moves in the earlier
    # serial Harbor container. Stamp includes the charged bit.
    orig=static(stable("g10")[0],41)
    base=static(t.program(kind).decode("ascii"),t.docket(kind)["days"])
    def graft(s,l,r):
        return p.block(s,l,r,base[base.index(l):base.index(r,base.index(l))])
    s=graft(orig,"constexpr int levelId=","Tank *src")
    s=graft(s,"// Maximal integer step","void drive(){")
    s=replace(s,"thread_local bool blank;","bool blank;")
    s=replace(s,"thread_local bool mightHaveGrace;","bool mightHaveGrace;")
    return s


def move(kind="c3"):
    s=shadow(kind)
    s=replace(s,"    for(unsigned u:k)liveMask.at(u)=day;",p.SET_DAY)
    s=replace(s,"b.a.mark==a.mark&&","b.a.charged==a.charged&&b.a.mark==a.mark&&")
    s=replace(s,"    return x+(y<<9)+(k<<17);",'''    req(k>=0&&k<75&&a.charged<=1,"stamp cells");
    return x+405*(y+240*(2*k+a.charged));''')
    return s


def fleet(subset,source,until=91):
    names=["bt"+k if k<"E" else "ft"+k for k in subset]
    a=t.certificate()["coverage"]["issuer"]
    lo,hi=a[names[0]][0],a[names[-1]][1]
    require([i for k in names for i in range(a[k][0],a[k][1]+1)]==list(range(lo,hi+1)),
            "Shoal merged phase")
    arm=b"".join(t.opening(k)for k in names)
    left,right=a[source][:2]
    s=t.program(source).decode("ascii")
    s=replace(s,f"origin={left},latest={right}",f"origin={lo},latest={hi}")
    s=replace(s,f"int t=max(69,day+{left});",f"int t=max(69,day+{lo});")
    s=replace(s,"            admit(t,x,y,q,a);","            (void)t;")
    return s,t.geometry(source),arm,until-lo

@lru_cache(1)
def early(names="abcdefghij"):
    # Each packet has its own clock. Only remove rows already proved
    # impossible at that price by the prior simultaneous crossing.
    return b"".join(t.consignment(k,k in ("j","d")) for k in names)


def receivers(s,first,until):
    # Transfer rows have already been rounded and have one dash.
    # Each delivery is inserted at the start of the next update.
    m=t.program("posta").decode("ascii")
    piece=m[m.index("struct Cargo"):m.index("struct Landing")]
    piece+="void introduce(int);\n"
    a=m[m.index("void launch("):m.index("#ifndef PROFILE")]
    a=replace(a,"int j=t-70;",f'''int j=t-{first-1};req(j>=1&&j<={until-first},"arrival");''')
    a=replace(a,"void introduce(){","void introduce(int turn){")
    a=replace(a,"delivered[day]","delivered[turn]")
    a=replace(a,'    cout<<"Seeds "<<count<<endl;', '''    introduce(1);
    cout<<"Seeds "<<count<<" "<<src->z.size()<<endl;''')
    s=p.block(s,"void launch(","#ifndef PROFILE",piece+a)
    s=replace(s,"        drive();","        if(day>1)introduce(day);\n        drive();")
    return replace(s,"int ask[60][6][15];","int ask[72][6][15];")


def seats(s):
    # Export the complete observations at any possible early start.
    m=t.program("posta").decode("ascii")
    wire=m[m.index("struct Landing"):m.index("void settle(")]
    s="#include <unordered_map>\n"+s
    s=replace(s,"void settle(",wire+"void settle(")
    s=replace(s,"    if(pocket){","    if(pocket){\n        seats(n,x,y,q,a,int(rider)+2*int(chip));")
    return replace(s,'    cout<<"Cleared "', '    tickets(string(argv[1])+".arm.out");\n    cout<<"Cleared "')

def transport(arms,n):
    s=t.program("ride1").decode("ascii")
    require(23<=n<=36,"Shoal rider time")
    s=replace(s,"        if(t<23||t>31)continue;",
              f'        req(t>=23&&t<={n},"rider dates");')
    grid=t.geometry("ride1")
    return s,grid,b"".join(arms),n

def wave(lo,hi):
    require(48<=lo<=hi<=56,"Shoal F range")
    s=t.program("ftF").decode("ascii")
    s=replace(s,"origin=48,latest=56",f"origin={lo},latest={hi}")
    s=replace(s,"int t=max(69,day+48);",f"int t=max(69,day+{lo});")
    s=replace(s,"            admit(t,x,y,q,a);","            (void)t;")
    return s,t.geometry("ftF"),t.opening("ftF"),91-lo

def speed(s,cap):
    f="        src->put(address(x,y,q,z,0),z,0);count++;"
    return replace(s,f,f"""        z.r=min(int(z.r),{cap});if(z.r+z.l<0)continue;
{f}""")


def trim(s):
    # A source delivered AFTER the first update pays for the previous
    # end-of-day cell, not the first result of the new update.
    f="        src->put(address(unit.x,unit.y,unit.q,unit.a,0),unit.a,0);"
    return replace(s,f,"""        if(turn>1){
            unsigned obs=stamp(unit.x,unit.y,unit.q,unit.a);
            if(liveMask.at(obs)!=unsigned(turn-1))continue;
        }
"""+f)


def survey(s):
    # New arrivals at the start of a day are roots, not edges. The
    # previous day's three layers have already been deposited.
    return replace(p.survey(s),"        if(day>1)introduce(day);",
                   "        if(day>1){introduce(day);tape.clear();}")


FIRST={
    "dawn":(25,39,5),
    "east":(40,47,5),
    "small":(48,50,6),
    "rim":(51,56,5),
    "dark":(57,81,4),
}

FOLDER=ROOT/"cases"/"shoal"
INDEX="a84ce5379a83cefecf10ca3fd44b3c1a123905be8ae74b01d461f29ef429d62b"


def lower(k):
    if k=="dawn":
        return fleet("ABCD","btA")
    if k=="east":
        return fleet("E","ftE")
    if k=="dark":
        return fleet("G","ftG")
    require(k in ("small","rim"),"Shoal section")
    return wave(*FIRST[k][:2])


def rows(data):
    # Stable file identity in the serial producer. The unordered writer
    # cannot serve as a substitute for a multiset comparison.
    table=Counter()
    for row in t.rows(data):
        n,key,*_=t.PACKET.unpack(row)
        x,y,q=key&511,key>>9&255,key>>17&15
        require(23<=n<=36 and key>>40&3==1 and
                ((x in (44,76) and q in (0,1) and 105<=y<=146)
                 or (44<x<76 and y==104)), "Shoal passenger")
        table[n]+=1
    return [[n,table[n]] for n in sorted(table)]


def ferries(dry,late,n):
    # Feed the entire group the longest time. Keep original order.
    require(n in (35,36),"Shoal departure")
    return [b"".join(z for z in t.rows(data) if
                     (t.U32.unpack_from(z)[0]==36)==(n==36))
            for data in (dry,late)]


def parameters(k):
    if k in FIRST:
        return FIRST[k][2],0
    if k in ("short","full"):
        return 3,0
    return 1,191 if k=="bank" else 0


def pitch(k,dry=b"",late=b""):
    if k in FIRST:
        code,g,a,n=lower(k)
    elif k=="cold":
        _,g,a=stable("g10")
        n=46
        code=seats(speed(move(),6000))
    elif k in ("wave","bank"):
        g=t.geometry("posta")
        a=early()
        n=62
        s=receivers(move(),71,133)
        code=seats(s) if k=="wave" else trim(s)
    else:
        require(k in ("short","full"),"Shoal name")
        n=35 if k=="short" else 36
        rows(dry)
        rows(late)
        code,g,a,n=transport(ferries(dry,late,n),n)
    apps=({"offer":survey(code),"check":p.audit(code)}
          if k in ("wave","bank") else {"close":code})
    return {k:s.encode("ascii")for k,s in apps.items()},g,a,n


def settings(k,role,n):
    lanes,mode=parameters(k)
    return dict(compiler=["-std=c++20",*p.OPTIONS,"-fopenmp","-DLANES="+str(lanes)],
                args=["g",str(n),str(mode),"0","-" if role=="close" else "bid",
                      "prev" if k=="bank" else "-"])

STAGES=(*FIRST,"cold","wave","bank","short","full")


def roles(k):
    return ("offer","check") if k in ("wave","bank") else ("close",)


def receipt(data,k,n,role):
    parts=data.splitlines()
    extra={}
    header=parts.pop(0).split()
    require(header[0]==(b"Paid" if k in ("full","short") else b"Seeds")
            and len(header)==(2 if header[0]==b"Paid" else 3),"Shoal total")
    counts=list(map(int,header[1:]))
    require(counts[0]>=counts[-1]>0,"Shoal start")
    if role=="offer":
        f=parts.pop(-2).split()
        require(f[::2]==[b"First",b"Live"] and len(f)==4,"Shoal mask length")
        extra["first"],extra["length"]=map(int,f[1::2])
    queries=[list(map(int,x.split()[1:]))for x in parts if x.startswith(b"Post ")]
    keep=b"\n".join(x for x in parts if not x.startswith(b"Post "))
    _,days,c=t.parse_layers(keep,n)
    mass,pigment,carried,live,terminal=c
    require(all(min(row)>=0 for row in days)
            and all(a[j]<=b[j] for a,b in zip(days,days[1:])for j in range(15,20)),
            "Shoal chronology")
    require(sum(sum(row[2:5]) for row in days)+days[0][1]<=mass and
            mass<=counts[0]+2*days[-1][15]+sum(days[-1][16:18])+terminal,
            "Shoal price range")
    if header[0]==b"Seeds":
        require(days[0][1]==counts[1],"Shoal distinct keys")
    if k not in ("wave","bank"):
        require(all(a[4]==b[1]for a,b in zip(days,days[1:])),"Shoal supply")
    else:
        ready=deliveries()
        require(days[0][1]<=ready[1] and
                all(a[4]<=b[1]<=a[4]+ready[b[0]]for a,b in zip(days,days[1:])),
                "Shoal admission")
    if role=="check":
        require(live>0 and pigment<=mass*(n+1) and
                carried<=sum(x[1] for x in days)*(n+1),"Shoal provenance")
        extra["length"]=live
    else:
        require(pigment==carried==live==0,"Shoal charge flag")
    require((terminal==0)==(role=="close"),"Shoal final alarm")
    if k in FIRST:
        require(not queries and max(d[14]for d in days)==0,"Shoal crossing")
    if k in ("wave","cold"):
        require(queries and all(len(x)==17 and 23<=x[0]<=36 and
                0<=x[1]<=3 and x[2]>0 for x in queries),"Shoal early chip or rider")
    if k in ("full","short"):
        require(not queries,"Shoal ferry delivery")
    return (days,queries,mass,terminal,counts),extra


@lru_cache(1)
def deliveries():
    return Counter(t.U32.unpack_from(b)[0]-70 for b in t.rows(early()))


def plan(k,cache):
    return cache/("shoal-"+k)


def sensors(a):
    return dict(id=sha(a),multiset=t.sorted_digest(a),byDate=rows(a))


def build(k,sources,grid,arm,n):
    code,material=sha(grid),sha(arm)
    jobs={role:dict(settings(k,role,n),source=sha(src))for role,src in sources.items()}
    return dict(grid=code,issuer=material,n=n,apps=jobs)


def run_one(k,role,info,cache):
    import subprocess
    from . import span
    rec=info["jobs"][k]
    print("Starting",k,role,flush=True)
    with tempfile.TemporaryDirectory()as tmp:
        root=Path(tmp)
        buyers=[]
        if k in ("short","full"):
            for name in ("wave","cold"):
                b=plan(name,cache).read_bytes()
                require(sensors(b)==info["jobs"][name]["seats"],"Shoal missing sensor")
                buyers.append(b)
        sources,g,a,n=pitch(k,*buyers)
        fresh=build(k,sources,g,a,n)
        step=fresh["apps"][role]
        code=sources[role]
        require(all(rec[q]==fresh[q] for q in ("grid","issuer","n")),"Shoal owner")
        expected=(FOLDER/(k+"-"+role+".out")).read_bytes()
        require(dict(step,log=sha(expected))==rec["apps"][role],"Shoal executable")
        (root/"g").write_bytes(g)
        (root/"g.arm").write_bytes(a)
        if k=="bank":
            span.material(root/"prev",plan("wave-bid",cache),info["jobs"]["wave"]["bid"])
        if role=="check":
            span.material(root/"bid",plan(k+"-bid",cache),rec["bid"])
        src=root/"unit.cc"
        src.write_bytes(code)
        walk=root/"walk"
        subprocess.run(["g++",*step["compiler"],str(src),"-o",str(walk)],
                       cwd=root,check=True,timeout=240)
        log=p.process(walk,root,step["args"],limit=5400)
        require(log==expected,"Shoal discrepancy "+k+":"+role)
        if "seats" in rec:
            path=root/"g.arm.out"
            require(sensors(path.read_bytes())==rec["seats"],"Shoal trip wire")
            span.keep(path,plan(k,cache),rec["seats"]["id"])
        if role=="offer":
            span.keep(root/"bid",plan(k+"-bid",cache),rec["bid"])
    print("Verified",k,role,sha(log),flush=True)

def index():
    data=(FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Shoal index")
    return json.loads(data)

def speed_limit(visible):
    # The last field is a maximum BEFORE the position and price filters on
    # the actual handoff. The no-car case is two independent histories.
    charge=t.certificate()["coverage"]["onset"]
    calendar=Counter()
    for key,start,stop,plus in (("dockA",23,30,0),("pulseI",31,81,0),("pulseR",17,57,24)):
        table=charge[key]["byDay"]
        require(len(table)>stop,"Shoal calendar")
        calendar.update({r+plus:table[r] for r in range(start,stop+1) if table[r]})
    require(sorted(calendar)==list(range(25,82)) and sum(calendar.values())==2153777,
            "Shoal first motion")
    partition=[r for lo,hi,_ in FIRST.values()for r in range(lo,hi+1)]
    require(partition==list(calendar.keys())==list(range(25,82)),"Shoal partition")
    maxima=[]
    for k,(lo,hi,_) in FIRST.items():
        logs,_,_,_,counts=visible[k]
        require(len(logs)==91-lo and counts[0]==sum(calendar[r] for r in range(lo,hi+1)),
                "Shoal first load")
        maxima.append(max(x[7]for x in logs))
    for key,hi in (("pfI",91),("dryR",67)):
        bill=t.docket(key)
        require(bill["days"]==hi and bill["previous"] is None,"Shoal free arm")
        _,logs,tail=t.parse_layers(t.trace(key),hi)
        require(not tail[-1] and not any(d[14]for d in logs),"Shoal free alarm")
        maxima.append(max(x[7]for x in logs))
    require(maxima==[5979,5804,5804,5761,4750,5075,0] and
            max(maxima)+3<=6000,"Shoal unsupported speed")
    return tuple(maxima)


def transfer(wire,cap):
    source=manifests()["harbor9"]["tasks"]["extend"]["outputs"]["g.arm"]
    require(wire==raw(source) and len(wire)==18592*t.SIZE,"Shoal last ascent")
    ages=set()
    eligible=0
    for packet in t.rows(wire):
        d,k,r,l,up,down,*fields=t.PACKET.unpack(packet)
        ages.add(d)
        x,y,q=k&511,k>>9&255,k>>17&15
        require(36<=x<=66 and 163<=y<=184 and q<=9 and r+l>=0 and up+down>=0 and
                fields[:4]==[1800]*4 and fields[4:12]==[0]*8 and
                fields[13]==0 and fields[22]==fields[23]==fields[26]==1,
                "Shoal uncovered resource")
        eligible+=min(r,cap)+l>=0
    require(ages==set(range(12,49)) and eligible==13053,"Shoal velocity slice")
    return eligible


def carriage():
    from ..sweep import sweep
    path=[0,0,0,1,1,2,3,4,6,7,9,10,12,14,16,19,21,24,26,29,32,35,38,41,44,47,51,54,57,61,64]
    code=t.program("ride1").decode("ascii")
    require("path[]={"+",".join(map(str,path))+"};" in code and
            "motor=48+path[clamp(t-8,0,30)]" in code,"Shoal car")
    offsets=[path[min(30,max(0,d-8))]for d in range(37)]
    require(offsets.index(1)==11 and all(0<=v-u<=4 for u,v in zip(offsets,offsets[1:])),
            "Shoal rate")
    tests,hit=sweep(t.geometry("ride1"),offsets,upper=True)
    require(tests==40432 and len(hit)==5 and all(q[0]==11 and not q[6]for q in hit),
            "Shoal crush")
    return tests


def inspect(info):
    slots=info["jobs"]
    require(set(slots)==set(STAGES),"Shoal index scope")
    visible={}
    sales=Counter()
    for k in STAGES:
        rec=slots[k]
        programs,g,a,n=pitch(k)
        schema=build(k,programs,g,a,n)
        require(rec["grid"]==schema["grid"] and rec["n"]==n,"Shoal horizon")
        # The rider arms are themselves outputs of full runs. Static
        # verification checks their sizes and receipts, not their contents.
        if k not in ("short","full"):
            require(schema["issuer"]==rec["issuer"],"Shoal input")
        require(set(rec["apps"])==set(roles(k)),"Shoal roles")
        for role in roles(k):
            data=(FOLDER/(k+"-"+role+".out")).read_bytes()
            step=dict(schema["apps"][role],log=sha(data))
            require(step==rec["apps"][role],"Shoal recipe "+k)
            view,extra=receipt(data,k,n,role)
            require(all(rec[key]==val for key,val in extra.items()),"Shoal audit size")
            if role=="check":
                require(view==visible[k],"Shoal paired traces")
            visible[k]=view
        logs,queries,_,_,counts=visible[k]
        if k in ("wave","cold"):
            schedule=rec["seats"]["byDate"]
            dates=[j for j,_ in schedule]
            require(dates==sorted({row[0]for row in queries}) and
                    all(0<count<=sum(row[2]for row in queries if row[0]==j)
                        for j,count in schedule),"Shoal dispatch")
            sales.update(dict(schedule))
        if k in ("wave","bank"):
            require(counts[0]==1040024 and (rec["first"],rec["length"])==
                    ((55,3219337) if k=="wave" else (57,1143440)),"Shoal proposal")
    require(sum(sales[j]for j in range(23,36))==visible["short"][-1][0]==10641
            and sales[36]==visible["full"][-1][0]==50,"Shoal early effects")
    top=speed_limit(visible)
    accepted=transfer(stable("g10")[2],6000)
    require(visible["cold"][-1]==[accepted,10447] and
            sorted(deliveries())==list(range(1,17)) and
            sum(deliveries().values())==1040024,"Shoal trace scope")
    return max(top),accepted,sum(sales.values()),carriage(),len(STAGES)+2


def check():
    from .apex import barriers
    token="roofB[]={"+",".join(map(str,barriers()))+"};"
    for src in (move(),t.program("ride1").decode("ascii")):
        require(token in src.replace(" ",""),"Shoal inverse barrier")
    return inspect(index())


def choose(items):
    keys={k+":"+r:(k,r)for k in STAGES for r in roles(k)}
    require(len(items)==len(set(items)) and all(x in keys for x in items),"Shoal command")
    return [keys[x]for x in items] if items else list(keys.values())


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and recompute")
    cli.add_argument("--cache",type=Path,help="directory for buyer and sensor files")
    cli.add_argument("stages",nargs="*",help="name:offer, name:check or name:close")
    flags=cli.parse_args()
    require((not flags.stages or flags.cache) and (flags.run or not flags.cache),
            "run subsets using --run --cache PATH")
    todo=choose(flags.stages)
    print("Shoal:",check(),flush=True)
    if flags.run:
        with tempfile.TemporaryDirectory()as d:
            cache=flags.cache or Path(d)
            cache.mkdir(exist_ok=True,parents=True)
            for k,role in todo:
                run_one(k,role,index(),cache)


if __name__=="__main__":
    main()
