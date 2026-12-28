"""Which original fares remain, and exactly what is needed on their histories."""
from . import turn8, red8, crossing8, upper8, crane7
from .store import require as need
from .chain import doc,certificate
from .monitor import (check_graph, minimal_support, verify_word, weakened, tariff,
                      FOUR,PAIRS)


def variants(base,extra):
    """Classify *all* 48-rule supports; do not trust an optimizer."""
    need(minimal_support(base)==48,"size")
    rules,model=check_graph()
    states,arcs,ends=model
    paired=set().union(*map(set,PAIRS))
    core=set(base["single"])
    available=core|set(FOUR)|paired
    need(len(available)==53 and base["pairs"]==[list(p) for p in PAIRS]
         and base["four"]==list(FOUR),"permission groups")
    # With exactly 48 nonzero fees none of the other 44 can fit.
    unused=set(range(97))-available
    force=set()
    for key,w in extra["single"].items():
        i=int(key)
        need(str(i)==key and i in available-core and set(w)=={"price","edges"},
             "irrelevant singleton")
        verify_word(rules,model,{**w,"drop":sorted(unused|{i})})
        force.add(i)
    need(force=={16,31,48,72,88,95} and
         all(len(set(pair)&force)==1 for pair in PAIRS) and
         set(FOUR)-force=={5,65},"not a dichotomy")
    fixed=core|force
    need({i for i,v in enumerate(base["sufficient"]) if v}==fixed|{5},"first support")
    payments=base["sufficient"].copy()
    i,n=extra["add"]
    need(i==65 and extra["remove"]==5 and n==28,"second support")
    payments[5]=0
    payments[i]=n
    need({i for i,v in enumerate(payments) if v}==fixed|{65},"wrong alternative")
    reduced=weakened(rules,payments)
    potential=extra["potential"]
    need(len(potential)==len(states) and potential[0]==0 and
         all(type(v)is int and v>=0 for v in potential),"potential")
    for arc in arcs:
        u,v,cost=tariff(reduced,arc,available)
        need(potential[v]<=potential[u]+cost,"second support: missing edge")
    need(min(potential[x] for x,_ in ends)==775,"second support: unguarded end")
    return payments


def broad():
    # These prices do not require uniqueness of either entrance from 6c.
    s=certificate("spindle")["sections"]["facts"]
    need(s["6c"]==[["spring",2376,-1328,None,None,[]],["spring",2488,-1312,None,None,[]]]
         and max(-row[2] for row in s["7"] if row[0]=="jumpThru")==1488,
         "unexpected supplier")
    for x in range(2316,2333):
        need([g for g in range(1295,1457)if crane7.atW(x,g)]==
             [*range(1304,1371),*range(1416,1435)],"nonstandard 6c inlet")
    need(1370+5+6<1384 and 1379+7*5<1416 and 1337+7*5<1416 and 26>7,
         "west charge")
    need(1490+35*5<1667 and 1490+12*5<1561 and 1490+(12+8)*5>1561 and
         1480+26>1490,"short 7")
    # Two plates in 7z. Give the lower one for free up to 1451 and
    # grant the full seven-pixel correction at ANY height in the band.
    need(sorted(-v[2]for v in s["7z"]if v[0]=="jumpThru")==[1416,1520],
         "plate heights")
    peak=[1451]
    for _ in range(22):
        p=peak[-1]
        if p>=1501:
            p=max(p,min(1522,p+7))
        peak.append(p+5)
    need(peak[-1]==1575<1579 and 26>22,"approach 7z")
    hot=crane7.brick8()
    need(len(hot)==28 and all(len(z)==30 for z in hot)
         and max(z[-1]for z in hot)==1577014<1579000 and 26+4==30,
         "active western approaches")
    # The 116 cells seal the attempted side lookup into s0, NOT its
    # reverse and not a visit arriving from another low room.
    need(crane7.slotsD()["seal"]==116,"wall on the left")
    return {5:8,6:36,24:20,26:23,33:30,65:30,70:700}


def clearance():
    """Recompute the eastbound free columns; one correction won't cross 45."""
    from .beam8 import stonesX
    stone=stonesX()
    need(stone==certificate("ramp8")["stone"] and
         (stone["poses"],stone["clear"])==(16510,910),"unproven follow")
    old=certificate("aqueduct")["geometry"]
    plates=[(x,-y,w)for k,x,y,w,_,_ in old["facts"]if k=="jumpThru"]
    need(old["facts"]==certificate("spindle")["sections"]["facts"]["8"] and
         all(x>2895 or x+w<=2884 for x,g,w in plates),"unmodelled ledge")
    free=set()
    for x in range(2828,2892):
        for g in range(1659,1881):
            for h in (6,11):
                if not crane7.atW(x,g,h):
                    continue
                for sign,limit in ((1,5),(-1,4)):
                    if crane7.atW(x,g+sign,h):
                        continue
                    for t in range(1,limit+1):
                        if not crane7.atW(x+t,g+sign,h):continue
                        if sign<0 and any(a-3<=x+t<=a+w+3 and g==b for a,b,w in plates):
                            continue
                        free.update(range(max(x,2833),min(x+t,2892)))
                        break
    need(sorted(free)==old["free"]==[*range(2839,2844),*range(2856,2860),
                                      *range(2887,2892)] and
         7*6<2892-2833-len(free)==old["width"]==45,"wrong free columns")
    return len(free)


def narrow():
    q=crossing8.tables(crossing8.inputs())
    west,south=turn8.portals(q)
    for tag in ("main","retained"):
        a=certificate("ramp8")["loops"]["prereq"][tag]
        need(a==[max(z[5]for z in q[tag]["rows"]if z[0]<=22),
                 certificate("aqueduct")["files"]["flow-"+tag+".json"]],
             "unrelated early estimates")
    band=[]
    for x in range(2877,2892):
        hs=[g for g in range(1659,1882) if crane7.atW(x,g)]
        band.append([x,min(hs),max(hs)])
    need(band==certificate("aqueduct")["geometry"]["band"]==
         [[x,1680,1754]for x in range(2877,2892)],"closed slit")
    # Final low crossing, then pass the curtain before opening the east door.
    p=1755
    for _ in range(7):
        p=(max(p,min(1794,p+7)) if p>=1773 else p)+5
    need(p==1804<1808,"short high crossing")
    def upward(p):
        z=[p]
        while z[-1]<1808000:
            a=p=z[-1]
            for s in (1680000,1704000,1720000,1792000):
                if p>=s-19000:a=max(a,min(s+1000,p+1000))
                if p>=s-6000:a=max(a,min(s+1000,p+7000))
            z.append(a+4001)
        return z
    e=certificate("ramp8")["loops"]["eastern"]
    need(upward(1688000)==e["spring"] and len(e["spring"])==25 and
         upward(1759000)==e["slit"] and len(e["slit"])==12,"high strips")
    need(26>=21 and clearance()==e["free"] and e["toll"]==q["east"]["rows"][-1][9]==21,"gate")
    return {16:west,17:south,31:9,35:21,48:west}

def collected(groups,bridge):
    """D2 and D3 contributions, not general per-room speed limits."""
    charge,results=red8.check(groups["wafer8"]["jobs"])
    need(charge==47 and 10+15+4<47 and 290-4*14<240,"late lift")
    calendar=certificate("gondola8")["layers"]
    last=calendar["core"]["pack"][-1]
    need(last[:3]==[94,"any",41316] and
         last[3]==groups["gondola8"]["jobs"]["arc"]["outputs"]["late"]["id"] and
         bridge["dates"][-1]==[94,74,41316] and calendar["calendar"]["domain"]==1200,
         "cold intake")
    need(calendar["reserve"]["cold"]==53 and 26+53>=74,"cold rebuild")
    cold=72  # Retain a shorter use than the final 74-read denial.
    seven,t,paid=bridge["body"]
    need([seven,t,paid]==[90,89,80] and 3*40+seven+t+paid==bridge["charge"]==379
         and seven>=36 and t+paid==169,"joint bill")
    # The 8->7->8 return admits the *same* post-transition A/W/N.
    # Reserve only the 82-read result on the second climb.
    need(t>=82 and min(certificate("viaduct8")["layers"]["prices"].values())==t,
         "second visit")
    side=upper8.climb()
    a,b,c=side["south"],side["north"],side["tower"]
    d=turn8.last_drop()
    need([a,b,c,d]==[17,63,36,23],"reserves")
    # North: only 24 is needed here. The old 35 is a different bill.
    # a >= 2 covers 1+1+24; a = 1 cannot export a new lift;
    # no external motor: ceil(104/4.001)=26, not ceil(104/5).
    still=(104000+4001-1)//4001
    short=min(26,3+still-1,28)
    need(still==26 and 1+1+24<=min(2+1+d,1+1+short),"north split")
    need(1+a+59==min(37+a+d,1+a+cold),"south split")
    # 700 entries below stand for geometry exclusions, not clocks.
    return {9:d,20:a,47:c,52:charge,57:24,68:seven,69:seven,71:65,72:65,
            73:seven,76:700,77:700,78:700,79:charge,80:cold,81:cold,82:59,
            83:b,84:paid,85:t,86:82,88:cold,89:59,90:b,91:cold,92:t,93:82,95:cold}


LEFT={0,1,2,3,39,40,41,64,67}


def settlements(rules,model,offer):
    """Check weighted edges used before nonlocal payments under THIS subset."""
    states,arcs,ends=model
    table=weakened(rules,offer)
    paid=[tariff(table,e,range(97))for e in arcs]
    sink={x for x,_ in ends}
    def prices(target,hops):
        ways=[(target,())]
        for _ in range(hops):
            ways=[(x,((states[x][0],c),)+tail)
                  for v,tail in ways for x,y,c in paid if y==v]
        return {t for _,t in ways}
    tests={57:(("9z",41),("8",41)),82:(("7a",41),("8",57)),
           89:(("7a",41),("8",57)),84:(("8",129),)}
    for id,trail in tests.items():
        indices=[i for i,e in enumerate(arcs)if id in e[4]]
        need(len(indices)==1,"ambiguous account")
        v,u,c=paid[indices[0]]
        need(states[v][0]=="8b" and u in sink and c==40+offer[id] and
             prices(v,len(trail))=={trail},"prior fares")
    # #67 uses spare time from the very first retreat: there is only
    # one prefix. Check its contribution has not been spent elsewhere.
    i,=[i for i,e in enumerate(arcs) if 67 in e[4]]
    v,u,c=paid[i]
    need(states[u][0]=="7" and c==40+offer[67] and
         prices(v,2)=={(("@",40+offer[2]),("6b",41))} and
         offer[2]+1+offer[67]<=261+1+28,"double spending at 6c")
    return len(tests)+1


def check(groups,bridge):
    wall=turn8.closed(turn8.patch(groups))
    cuts=turn8.exceptions()
    turn8.envelopes()
    proof=doc("data/minimum.json")
    prices=variants(proof,doc("data/extremes.json"))
    rules,model=check_graph()
    parts=(broad(),narrow(),collected(groups,bridge))
    facts={i:v for d in parts for i,v in d.items()}
    used={i for tariff in [prices,proof["sufficient"]] for i,v in enumerate(tariff) if v}
    need(len(used)==49 and set(facts)==used-LEFT and len(facts)==sum(map(len,parts)),
         "obligation coverage")
    for case in [prices,proof["sufficient"]]:
        need(all(case[i]<=facts[i]for i in facts),"unsupported upper sector")
        need(set(i for i,v in enumerate(case)if v)-set(facts)==LEFT,"lower sector")
        settlements(rules,model,case)
    return dict(curtain=wall,exceptions=len(cuts),supports=2,both=len(used),
                fares=len(facts),separate=sorted(LEFT))
