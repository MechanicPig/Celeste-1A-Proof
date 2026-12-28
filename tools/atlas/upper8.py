"""Rebind the prices from the two high rooms to actual incoming arcs.

The 79 is a cutoff, not a fare. The 59 is a terminal amortization, not
a minimum for 8b from an arbitrary side entry. Check *all* predecessor
arcs of these charges, not just the optimal word.
"""
from collections import defaultdict
from .store import require,raw
from .chain import certificate,doc
from . import beam8,crane7,cable,tariffs
from .monitor import check_graph


def lifts(h,n):
    track=[h]
    for _ in range(n):
        h=track[-1]
        if h>=1773:
            h=max(h,min(1794,h+1))
        if track[-1]>=1786:
            h=max(h,min(1794,track[-1]+7))
        track.append(h+5)
    return track


def climb():
    old=certificate("ramp8")["loops"]
    # The 16th update can reach the exit lip; the horizontal transfer
    # itself requires another read. Rebuilding alone pays more.
    under=lifts(1722,15)
    require(under==old["under"] and under[-1]==1804<1808,"under 7a")
    vt=beam8.roofVT()
    for label,record in vt.items():
        delay=26 if label=="N" else 0
        require(record[0]+delay==55 and record[1]<1851 and record[2]<=1814,"north exposure")
    require(1815000+8*4001<1851000 and 55+8==63,"north pass")
    # The highest early motor is allowed to give both its full motion
    # and a pointer. A later start cannot skip the doorway.
    red=crane7.calY(80)["high"][:7]
    h=1610+22*5
    last=max(h+7*5,1774)+2*red[-1]+6*5
    require([h,last,red]==old["red"] and h<1726 and last<1837 and 26+10==36,
            "old lift from 7z")
    return dict(south=17,north=63,tower=36)


def join(j,table,daily,invoice):
    # Recreate the birth dates, not just the bag of all packets.
    core=j["core"]
    p=core["programs"]["source"]
    body=raw(p["kernel"]).decode()
    start=min(daily.values())
    batches=table["core"]["pack"]
    n=table["core"]["n"]
    need="constexpr int partial[]={"+",".join(str(v[2])for v in batches)+"};"
    require(all(s in body for s in (need,"enter(day-1);","if(age>=6)return;",
            "req(inp.peek()==EOF","if((A||B)&&day<=39)sale[who].push_back",
            "day<=stopAt","v.grace=v.ground=0;","v.zeroX();v.zeroY();","v.charged=1;")),
            "missing intake date")
    require(p["args"]==["cells",str(n),"67","0","riders"] and
            n+start==invoice-1 and table["core"]["cut"]==39,"date alignment")
    tail=table["doors"]
    ages=[]
    for i,(day,kind,count,digest) in enumerate(batches):
        if kind=="any":
            require(i==5 and core["parents"]["late"]==j["arc"]["outputs"]["late"]
                    and core["parents"]["late"]["id"]==digest,"wrong closed inlet")
        else:
            require(sum(tail[kind+tag]["hist"][day] for tag in "AW")==count,
                    "early portal packets")
        require(i+start==day and day+n-i==invoice-1,"invented slack")
        ages.append([day,n-i,count])
    require([r[1] for r in ages]==[79,78,77,76,75,74],"missing cold envelope")
    return ages


def resettle(rules,graph,steam,late,side):
    # Delivery check for a historic order book. Even if all dates or all
    # end states are present, an extra incoming edge may double-charge.
    vertices,edges,goals=graph
    parents=defaultdict(list)
    terms={n for n,_ in goals}
    for i,j,amount in edges:
        parents[j].append((i,amount))
    phase={}
    for origin,paths,body in ((75,[1,17,59],82),(90,[1,17,59],89)):
        # The entire last word owes these amounts together. Positions
        # are stable ledger ids; parent and edge tests are independent.
        require(rules[body][2]==paths[2] and vertices[origin][0]=="8b","reentry")
        terminal=[(v,w)for u,v,w in edges if u==origin and v in terms]
        require(len(terminal)==1 and terminal[0][1]==40+paths[-1] and
                vertices[terminal[0][0]][0]=="9","absorbing edge")
        required=paths[0]+side["south"]+paths[2]
        require(required==min(37+17+23,1+17+72)==77,"split loan")
        sources=parents[origin]
        require(sources,"no upper loan")
        pulls=[]
        for mid,q in sources:
            require(vertices[mid][0]=="8" and q==40+paths[1] and parents[mid],"second debit")
            for left,p in parents[mid]:
                require(vertices[left][0]=="7a" and p==40+paths[0],"first debit")
                pulls.append([left,mid,origin,p,q,terminal[0][1]])
        phase[body]=pulls
    require(phase[82]+phase[89]==certificate("viaduct8")["monitor"]["reserves"],
            "unaccounted reserve")
    direct=[(i,j,price)for i,j,price in edges if i==36 and j in terms]
    require(direct==[(36,56,40+late-steam)] and parents[36]==[(12,40+steam)] and
            parents[12]==[(3,40+90)],"unpriced direct prefix")
    return 3*40+90+late


def check(groups,packages,ledger):
    first,seven=crane7.receipt(packages["derrick7"]["tasks"])
    a=certificate("viaduct8")
    b=certificate("gondola8")
    geo=dict(geometry=beam8.dimsVT(),north=beam8.roofVT(),wheels=beam8.wheelsVT(),
             impact=beam8.checkImpactVT())
    require(geo==a["cover"] and beam8.tunnelGD()==b["cover"]["tunnel"] and
            beam8.pointsGD()==b["cover"]["spikes"],"handoff geometry")
    z=groups["gondola8"]["jobs"]
    size=sum(len(x) for _,tables in beam8.clocks(z) for x in tables)
    require(size==36956,"date span")
    n,base=tariffs.viaduct(groups["viaduct8"]["jobs"])
    m,joint=cable.check(groups,base)
    table=b["layers"]
    dates=join(z,table,base,joint)
    side=climb()
    bill=ledger["monitor"]
    rows=bill["orders"]
    proof=bill["proof"]
    rules,_=check_graph()
    require(rows==rules and len(rows)==97,"tariff ledger")
    # The new starting prices do not change the application of the 8b
    # amortizations. Check each still corresponds to the intended word.
    require(rows[68:74]==[[w.split(),"derrick"+str(i),x]
                           for i,(w,x) in enumerate(certificate("derrick7")["monitor"]["prefix"])]
            and rows[74:]==b["monitor"]["orders"][74:],"qualified words")
    require([rows[i][2]for i in (68,69,73,96)]==[seven]*4 and
            [rows[i][2]for i in (71,72)]==[65,65] and
            [rows[i][2]for i in (83,90)]==[side["north"]]*2 and
            rows[20][2]==side["south"] and rows[47][2]==side["tower"],"edge prices")
    charge=resettle(rows,(proof["states"],proof["edges"],proof["term"]),min(base.values()),joint,side)
    require(charge==379 and rows[85][2]==rows[92][2]==min(base.values()) and
            rows[84][2]+rows[85][2]==joint,"trunk")
    return dict(totals=(first,n,m),body=[seven,min(base.values()),joint-min(base.values())],
                dates=dates,readings=size,charge=charge)
