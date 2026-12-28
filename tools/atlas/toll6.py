"""K6 -> first 6c -> exit. The fourth fee below pays only the prefix;
it is not a fee on every free return to room 1. Room names alone do not
determine either the car's motion or the cost on a second crossing.
"""
from fractions import Fraction as Q
from math import ceil
from . import account6, clock6, lockwall6, tide6, upper, support8
from .chain import certificate, doc
from .monitor import check_graph, tariff, weakened
from .store import require as need
from .valley import ITEM

# Motion date before the next player read, excluding the two internal cameras.
SHIFTS={"glowA":32,"glowB":32,"glowV":31,"glowAQ":31,"glowJT":31,
        "glowM":29,"wiN":28,"wiF":28,"wiR":28,"wiS":28,"wiB":28,"wiT":28}
CUTS={"A":280,"B":280,"U":279,"M":280,
      "vPocket":280,"vNarrow":276,"vSoon":276,"vFree":276}
END={"upA":(232,["glowA"]),"upB1":(232,["glowB"]),
     "west":(192,["glowA","glowB"]),
     "amber1":(233,["glowV","glowAQ","glowJT"]),"first1":(235,["glowM"]),
     "wing1":(236,["wiN","wiF","wiR","wiS"]),
     "lowB":(236,["wiB"]),"lateB":(236,["wiT"])}


def rail_headroom(data):
    """On the actual Year calculation, before saving the delivery."""
    axes={"x":1,"g":2,"r":4,"l":5,"ra":12,"rb":13,"rc":14,"rd":15,
          "la":16,"lb":17,"lc":18,"ld":19}
    lo=dict.fromkeys(axes,10**9)
    hi=dict.fromkeys(axes,-10**9)
    count=0
    for row in ITEM.iter_unpack(data):
        if row[0]>126:
            continue
        count+=1
        for key,off in axes.items():
            lo[key]=min(lo[key],row[off])
            hi[key]=max(hi[key],row[off])
    expected=certificate("arbor6")["returns"]["station"]
    need(count==expected["rows"] and [[k,lo[k],hi[k]] for k in axes]==expected["limits"],
         "station history")
    return count


def station():
    # Rebuilding after a 6a turn is cheap enough to matter only in this
    # interval. The broad cap is deliberately independent of expiry details.
    old=certificate("arbor6")["returns"]
    table=old["station"]
    need(table["rows"]==214021 and table["limits"][:4]==[
        ["x",2012,2018],["g",1128,1210],["r",0,4953],["l",-4679,0]] and
         all(a==b==0 for k,a,b in table["limits"][4:]),"early position")
    span=126-105
    speed=(1133+41*span+3*260+3)*Q(1201,1000)**3
    reach=2004+ceil(speed*Q(4473933,2**28))+5+2
    need(span<26 and 121+8>126 and 1133*6>=4953 and reach==table["X"]<=2104 and
         list(speed.as_integer_ratio())==table["speed"],"respawn reach")
    points=old["doors"]["stations"]["6b"]
    dist=[(2104-x)**2+(1210+y)**2 for x,y in points]
    need(all(x>=points[0][0] and y<=points[0][1] for x,y in points) and
         min(d-dist[0] for d in dist[1:])==table["margin"]==3680,"nearer restart")
    return reach


def flip(key,data):
    """Cardinals at the *first* east exit. Full receipt times, not ranks."""
    if key not in SHIFTS:
        return
    limits=[0]*9
    late=False
    for day,_,g,*_ in ITEM.iter_unpack(data):
        day+=SHIFTS[key]
        need(day>=180,"lower clock violated")
        if day>188:
            late=True
            break
        i=day-180
        limits[i]=max(limits[i],g)
    for i in range(1,len(limits)):
        limits[i]=max(limits[i],limits[i-1])
    rows=certificate("arbor6")["returns"]["low"]["rows"]
    need(late and limits==dict(rows)[key],"first passage support "+key)
    return limits


def advance(early):
    """Buy a second C even if every bit of the first crossing can be reused."""
    support=early["rows"]
    need(len(support)==len(SHIFTS) and {k for k,_ in support}==set(SHIFTS),
         "second passage sources")
    body=[]
    for j,values in enumerate(zip(*(v for k,v in support),strict=True)):
        g=max(values)
        n=8-j
        one=g+3+5*n
        other=max(1329+3+5*(n-1),1337+3+ceil(Q(4001,1000)*(n-1))) if n else 0
        need(0<=n<=8 and 0<g<1371 and max(one,other)<1371,"second C too early")
        body.append([180+j,g,n,one,other])
    need(len(body)==9 and body==[[t+5,*r] for t,*r in early["paid"]] and
         body==certificate("strake6a")["returns"]["pricing"] and
         1215+10*5<1304 and 1380-1378==2,"second C dates")
    return 80+body[-1][0]+1+21


def calendar(groups,fees):
    margin,plus,hot=fees
    old=certificate("arbor6")["runs"]["cases"]
    jobs=groups["arbor6"]["jobs"]
    spec=groups["watershed6"]["logic"]
    need(spec["cap"]==CUTS and set(spec["conditions"])==set(CUTS),"scope")
    for k,(cost,tags) in END.items():
        job=jobs[k]
        d=old[k]
        v=d["extra"]
        need(list(job["parents"])==tags and not d["summary"]["terminal"]
             and d["n"]+v["first"]+1==cost==int(v["order"].split("/")[1]),
             "unpaid terminal "+k)
        need(all(old[t]["extra"]["last"]>=v["last"] and
                 old[t]["extra"]["limits"]["t"][0]>=v["first"] for t in tags),
             "missing days at "+k)
        if d["prior"]:
            early=old[d["prior"]]
            need(d["n"]==early["n"] and v["tape"]==early["extra"]["tape"] and
                 old[k]["summary"]["terminal"]==0,"partial closure")
    tariffs={"A":32,"B":32,"U":hot,"M":plus,"vPocket":margin,"vNarrow":margin,
             "vSoon":plus,"vFree":margin+5}
    used=set()
    for k,(names,delta,_) in spec["conditions"].items():
        parents=names.split()
        used.update(parents)
        need(delta==tariffs[k] and all(delta>=SHIFTS[p] for p in parents),
             "date translation")
    need(used==set(SHIFTS),"omitted release")
    # A and B before activation, after a first H contact, after a west
    # clamp. Day 151 is denied for the clamp, a later release needs 16.
    dates=certificate("strake6a")["clock"]["fromH"]
    need(min(167,dates[-1][1],151+16)==135+32 and min(151,dates[0][1])==119+32
         and dates[1][1]>=151 and dates[2][1]>=151,"cold D")
    entries={t:old[t]["extra"]["limits"]["t"][0]+delta for t,delta in SHIFTS.items()}
    need(min(entries.values())==180 and 188+1>180 and 121+8+29+30==188 and
         138+8+29+30>199,"direct dates")
    # Alternatives: late A, early heat B after its refinement window,
    # the unrefined last two age classes, then unrestricted B.
    supplements=[193-150+END["amber1"][0],188-136+END["first1"][0],
                 188-147+min(END[k][0] for k in ("wing1","lowB","lateB")),
                 200-147+223]
    need([min(CUTS.values()),*supplements]==certificate("watershed6")["costs"]["cases"],
         "late schedules")
    # Virtual price 192 for cold west and 197 for warm west.
    return min(entries.values())+80,min(END["west"][0]+32,197+margin)+80

def complete(support,figures,renewed):
    first,up,back,west=figures
    # Three geometric exclusions before first 6c, and the old 7zb
    # barrier trading only against the immediate return from 6c.
    value={0:up,1:west,2:back,3:first,39:700,40:700,41:700,64:700,
           67:renewed-back-1}
    need(set(value)==support8.LEFT==set(support["separate"]) and
         support["fares"]+len(value)==support["both"]==49,"support split")
    rules,model=check_graph()
    words={0:"@ 7",1:"@ 7z",2:"@ 6b",3:"@ 1",39:"@ 6b 7z",40:"@ 6b s0 7z",
           41:"@ 6b s0 6c",64:"@ 6b 7zb",67:"@ 6b 6c 7"}
    need(all(rules[i][0]==w.split() and rules[i][2]<=value[i] for i,w in words.items()),
         "lower rule origin")
    base=doc("data/minimum.json")
    other=support8.variants(base,doc("data/extremes.json"))
    deps=[]
    for proposal in (base["sufficient"],other):
        current={i:proposal[i] for i in value}
        need(all(0<n<=value[i] for i,n in current.items()) and
             current[2]+1+current[67]<=renewed,"unfunded reversal")
        need(support8.settlements(rules,model,proposal)==5,"pending payment")
        reduced=weakened(rules,proposal)
        first_step=next(e for e in model[1] if e[0]==0 and e[4]==[0])
        _,_,n=tariff(reduced,first_step,range(len(rules)))
        need(n==40+up and first_step[2]==40,"bad first camera")
        deps.append(current)
    need(deps[0]==deps[1],"different bottom sector")
    return deps[0]


def check(groups,bridge,ledger,support):
    wall=lockwall6.check(groups)
    upstream=account6.account(groups["strake6a"]["jobs"])
    fees,warm=clock6.check()
    speeds=clock6.horizontal()
    x=station()
    first,west=calendar(groups,fees)
    old,_=tide6.check()
    need((first,first+1,west)==(old[0],old[2],old[3]) and old==[260,344,261,304],
         "early charge")
    coast=upper.check(groups)
    bill=min(coast["direct"],coast["bypass"])
    both=advance(certificate("arbor6")["returns"]["low"])
    need(both==290 and bill==356,"K coverage")
    prices=complete(support,(first,bill,first+1,west),both)
    value=ledger["bill"]
    need(bill+40==396 and bill+40+bridge["charge"]==value["K9"]==775 and
         value["firstK"]+value["K9"]==value["first9"]==1721,"K to 9")
    return {"wall":wall,"6a":upstream,"H":speeds,"V":warm,"station":x,"upper":coast,
            "needs":prices,"both":both,"charge":bill+40}
