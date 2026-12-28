"""Archway10: last cluster, last low portal, consumable and return bounds.

Produces the geometric hypotheses using the *same* tiles as the 169-read
check. Integers in the inverse and supplier envelopes are millipixels.
"""
from collections import defaultdict, deque
from functools import lru_cache
from . import spool10
from .chain import doc, certificate
from .receiver import f, DT
from .store import require as need, raw
from ..towpath import Invalid
from ..doors import reach


def field(tiles):
    @lru_cache(maxsize=180000)
    def free(x,g,h=6):
        a,b=(x-4)//8-455,(x+3)//8-455
        j,k=(-g-h)//8+306,(-g-1)//8+306
        need(0<=a<=b<62 and 0<=j<=k<39,"unknown 10a tile")
        return all("1" not in tiles[row][a:b+1]for row in range(j,k+1))
    return free


def walls(free):
    src=certificate("shuttle10")["cuts"]
    room=doc("data/port-slices.json")["boxes"]["10a"]
    need(room==[3672,-2416,320,224],"10a scale")
    # Include top and bottom overshoot. Only playable heights for roots.
    pts={(x,g)for x in range(3676,3989)for g in range(2184,2433) if free(x,g)}
    valid={p for p in pts if 2192<=p[1]<=2410}
    seed={p for p in valid if p[0]>=3829 or p[0]>=3812 and p[1]<=2242}
    q=deque(seed)
    open_set=seed.copy()
    out=set()
    n=0
    while q:
        x,g=q.popleft()
        for step in (-1,0,1):
            # An arbitrary length horizontal sweep factors into unit
            # edges; every vertical unit may include a full 5px shift.
            for dx in (range(-5,6)if step else (-1,1)):
                a=(x+dx,g+step)
                if a not in pts:
                    continue
                if x>=3829 and a[0]<3829 and g>=2344:
                    out.add((x,g,*a))
                    continue
                n+=1
                if a not in open_set:
                    open_set.add(a)
                    q.append(a)
    need(min(x for x,_ in open_set)>=3812 and min(g for _,g,_,_ in out)==2344 and
         (len(pts),len(seed),len(open_set),n,len(out))==
         tuple(src[k]for k in ("air","seed","seen","followed","removed"))==
         (35497,22352,22488,519380,1566),"east ridge opened")
    need(min(x for x,_ in valid)==3708 and max(x for x,_ in valid)==3980,
         "side corridor")
    for g in range(2184,2193):
        need([x for x in range(3676,3989)if free(x,g)]==list(range(3812,3829)),
             "lower exit")
    for g in range(2411,2417):
        need([x for x in range(3676,3989)if free(x,g)]==list(range(3708,3725)),
             "upper exit")
    boards=src["boards"]
    layers=defaultdict(list)
    for x,g in valid:
        if not free(x,g-1) or any(g==y and a-3<=x<=a+w+3 for a,y,w in boards):
            need(free(x,g,11),"stand")
            layers[g].append(x)
    need([[g,min(xs),max(xs),len(xs)] for g,xs in sorted(layers.items())]==src["supports"]
         and sorted(g for g in layers if g>=2266)==[2296,2320,2328,2336,2344],
         "support list")
    for size in (6,11):
        for g in range(2182,2216):
            need([x for x in range(3790,3858)if free(x,g,size)]==list(range(3812,3829)),
                 "carry wall")
        for x in range(3733,3748):
            need(free(x,2272-size,size) and not free(x,2273-size,size) and
                 not any(free(x,g,size)for g in range(2267,2416)),"thin barrier")
        need(all(free(x,g,size)for x in range(3708,3733)for g in range(2267,2272)),
             "incomplete shaft")
    need((5*160+6*40)*DT<17.34 and
         all(g+6<2267 or g-19>2271 for _,g,_ in boards),"well premises")
    claim=certificate("archway10")["witness"]["geometry"]
    need(claim==dict(openings={"6":2266,"11":2261},divider=2*149*15,
         cross=[3708,3732,2267,2271],tops=boards,other=[3928,2320],roots=25*5*75),
         "low portal record")
    return claim["roots"]


def plate(h,bands):
    u=h
    for y in bands:
        if h>=(y-19)*1000:
            u=max(u,min((y+1)*1000,h+1000))
        if h>=(y-6)*1000:
            u=max(u,min((y+1)*1000,h+7000))
    return u


def inverse(target,bands):
    # Find the *smallest* accepted integral potential by monotone
    # bisection. Different from the historical analytic inverse.
    rows=[[target*1000]*12]
    for _ in range(38):
        back=[]
        for age in range(12):
            bound=rows[-1][min(11,age+1)]-(4001 if age<10 else 3170)
            if age==11:
                bound=min(bound,rows[-1][0])
            lo,hi=bound-7001,bound
            while hi-lo>1:
                mid=(hi+lo)//2
                if plate(mid,bands)>=bound:hi=mid
                else:lo=mid
            need(plate(lo,bands)<bound<=plate(hi,bands),"inverse step")
            back.append(hi)
        rows.append(back)
    return rows


def reverse():
    top=inverse(2344,[2216,2336])
    crest=inverse(2411,[2320])
    fall=[-2266000]
    while fall[-1]>-2410000:
        u=fall[-1]-4001
        anchors=[(-g-3)*1000 for g in [2296,2320,2328,2336,2344]if u<=(1-g)*1000]
        fall.append(min([u,*anchors]))
    need(dict(top=top,crest=crest,fall=fall)==certificate("shuttle10")["reverse"] and
         min(crest[37])>2267000>=min(crest[38]) and
         next(i for i,p in enumerate(fall)if p<=-2343000)==16,"ridge inverses")
    return len(top)*24,len(fall)

def elapsed(value,dt=DT):
    z=[f(value)]
    while z[-1]>0:
        need(len(z)<512 and dt>0,"delay")
        z.append(f(z[-1]-dt))
    return z


def feeder(adj,arrival):
    region=set(reach(adj,start="9",omit={"10","10a"}))
    cluster={"9","9b","9c"}
    first=sorted([i,j]for i in region for j in adj[i]if j not in region)
    enter=sorted([i,j]for i in region-cluster for j in adj[i]if j in cluster)
    need(sorted(region)==arrival["active"] and "11z"not in region and
         first==arrival["exits"]==[["9b","10"],["9b","10a"]] and
         enter==arrival["entry"]==[["8b","9"]],"last cluster")
    boxes=doc("data/port-slices.json")["boxes"]
    for k in cluster:
        x,y,w,h=boxes[k]
        need([x,x+w,-y-h,-y]==arrival["area"][k] and -y-h+1<=2013,"side rebase")
    for i,j in (("9","9b"),("9b","9c")):
        need(arrival["area"][i][1]==arrival["area"][j][0],"vertical shortcut")
    need(arrival["rails"]==[["9",3312,2016,24,40,3448],
          ["9b",3576,2120,24,32,3640],["9c",3912,2032,32,16,3976]],"lifts")
    features=certificate("spindle")["sections"]["facts"]
    for k in ("9","9b"):
        objects=features[k]
        need([[k,x,-y,w,h,v[0][0]]for t,x,y,w,h,v in objects if t=="zipMover"
             and len(v)==1 and v[0][1]==y]==[r for r in arrival["rails"]if r[0]==k]
             and sum(row[0]=="zipMover"for row in objects)==1,"active rail")
        need(sorted([k,x,-y,w]for t,x,y,w,*_ in objects if t=="jumpThru")==
             sorted(r for r in arrival["boards"]if r[0]==k),"high plates")
    need([p for p in arrival["boards"]if p[0]=="9c"]==[["9c",3896,2112,16]],
         "other platform")
    bands=[p[2]for p in arrival["boards"]if p[2]>2128]
    need(bands==[2160] and 1813+50+33+1<1899 and
         2129000+4001<2134000,"source allowances")
    # If a later lift is written, count from the later event instead.
    height=[2134000]
    for _ in range(12):
        height.append(plate(height[-1],bands)+4001)
    credit=elapsed(.16)
    old=certificate("hem")["dry"]
    need(height==arrival["gate"]==old["upper"] and
         credit==arrival["clock"]==old["grace"] and
         height[11]==2185006<2187000 and credit[9]>0>=credit[10],"unexpired lift")
    return len(region),height[11]


def lease(witness,terrain,remaining):
    v=witness["devices"]
    need(v["devices"]==[dict(type="refill",id=6,x=3928,y=-2320),
         dict(type="spikesRight",id=17,x=3896,y=-2344,height=16,attrs={"type":"default"})],
         "trigger set")
    screens=[]
    for x,y,w,h in [(232,80,3,16),(256,96,16,16)]:
        xs=[i for i in range(404)if i-4<x+w and i+4>x]
        ys=[[j for j in range(241)if j-s<y+h and j-2>y]for s in (6,11)]
        need(ys[0][0]==ys[1][0],"height")
        screens.append([min(xs),max(xs),min(ys[0]),max(ys[0]),max(ys[1])])
    need(screens==v["screens"]==[[229,238,83,101,106],[253,275,99,117,122]],
         "hitbox")
    duration=elapsed(2.5)
    deadline=169-remaining
    need(len(duration)==151 and duration[149]>0>=duration[150] and
         deadline==122 and deadline<150 and v["clock"]==dict(duration=duration,
              dt=DT,delay=150,latestContact=deadline,terrain=terrain),"reusable crystal")
    return deadline


def ladder(tasks,t,roots):
    jobs=t["jobs"]
    chain="mistb velvetb ribb weaveb silverb alpineb rimeb irisbb dew".split()
    need(set(jobs)==set(chain)|{"low","startR"} and set(tasks)==set(jobs)|{"ladder"}
         and set(t["portals"])==set(chain[:-1]),"missing colour layer")
    m=tasks["low"]
    code=raw(m["kernel"]).decode()
    need("for(int x=44;x<=68;x++)for(int y=153;y<=157;y++)"in code and
         jobs["low"]["roots"]==roots and jobs["low"]["n"]==45 and
         jobs["low"]["summary"]["terminal"]==0,"insufficient shaft")
    need(jobs["startR"]["n"]==143 and jobs["startR"]["roots"]==1 and
         jobs["startR"]["summary"]["terminal"]==0,"reset")
    lens=None
    for name in chain:
        j=jobs[name]
        result=tasks[name]
        body=raw(result["kernel"]).decode()
        need(j["n"]==169 and j["roots"]==17*2*2 and j["prior"]==lens
             and j["world"]==m["inputs"]["g"]["id"],"clock in "+name)
        need(all(line in body for line in (
            "if(3&(1<<i))for(int x=148;x<=164;x++)","if(x>=158)a.wr[j]=HI;",
            "if(x<=154)a.wl[j]=HI;","a.attack=i==0?18:0;","a.mark=t;",
            "if((x>68||g<2267)&&n<=46)return;")),"inlet "+name)
        if lens is not None:
            need(result["inputs"]["keep"]==tasks[lens]["inputs"]["test"] and
                 j["masks"][lens]==jobs[lens]["masks"][lens],"wrong lens")
        if name=="dew":
            need("test" not in result["inputs"] and j["summary"]["terminal"]==0
                 and all(s in body for s in ("K(a.kick>=128)<<62","a.kick&128",
                    "w.kick|=128","w.charged=1","a.leg?122:117","c.kick|=p.kick&128"))
                 and "x>=229&&x<=238&&y>=83&&y<=106" in body,"refill flag")
        else:
            p=t["portals"][name]
            days=p["days"]
            need(len(days)==169 and days[-1]==0 and
                 sum(days)==j["summary"]["support"]==result["inputs"]["test"]["stamps"]
                 and j["summary"]["terminal"]>0,"empty preliminary front")
        lens=name
    sums={k:sum(r["summary"][k]for r in jobs.values())for k in t["sums"]}
    need(sums==t["sums"] and sums["support"]==120421484 and
         sums["Cleared"]==13126218912,"receipt totals")
    return [jobs[a]["n"]+1 for a in ("dew","startR")]


def verify_pages(values,page,info,first):
    need(len(values)==info["days"][page-1],"wrong paint count")
    inside=False
    for word in values:
        x=word&511
        y=(word>>9)&255
        if x<4 or x>404 or y<14 or y>232 or word>>17>74:
            raise Invalid("unmapped colour")
        if x<=68 and y<=157: inside=True
    return first if first or not inside else page


def membership(q,table):
    # Only needed for --tables. Transport checks verify bytes and order
    # separately. Here decode each member of every page, not a sample.
    from .store import undelta,location,sha
    import lzma
    for k,info in table.items():
        u=q[k]["inputs"]["test"]
        archive=location(u["file"]).read_bytes()
        need(sha(archive)==u["compressed"],"bad packed projection")
        first=0
        count=0
        for day,(size,head,body) in enumerate(undelta(lzma.decompress(archive)),1):
            first=verify_pages(memoryview(body).cast("I"),day,info,first)
            count+=size
        need(day==169 and count==u["stamps"] and first==info["firstPortal"],
             "first low acceptance "+k)

def wide():
    # Time-credit normalisation is only used for short legs. Any longer
    # leg has already paid its price, not a reason to reset the credit.
    def upward(z,c,slats):
        low=z
        for s in slats:
            if z<=s+19:low=min(low,max(z-1,s-2))
            if z<=s+8:low=min(low,max(z-7,s-2))
        return low-c
    first=[-2217]
    while first[-1]>-2336:
        first.append(upward(first[-1],6,(-2216,-2336)))
    middle=[-2335]
    while middle[-1]<-2273:
        z=middle[-1]
        adj=[min(z+3,y+1) for y in range(-2424,-2176,8)if z>=y-3]
        middle.append(max([z,*adj])+4)
    last=[-2274]
    while last[-1]>-2410:
        last.append(upward(last[-1],4,(-2320,)))
    until=10+len(elapsed(.25))-2
    latest=-2336+max(0,until+1-len(first))*8
    dom=certificate("shuttle10")["cuts"]
    ledges=[-s[0] for s in dom["supports"]]+[-s[1] for s in dom["boards"]]
    need(until==24 and latest==-2304 and latest<-2296-5 and
         not any(-2295<=g<=-2270 for g in ledges),"boost survived")
    items=[len(r)-1 for r in (first,middle,last)]
    need(items==[20,12,32] and dict(first=first,middle=middle,last=last,
         bodyParts=items,lateHotFootAtMost=latest,fractionalNecessaryExitCeil=-2410,
         paid=sum(items)-2+37)==certificate("shaftgate")["wide"],"fractional return")
    return sum(items)-2+40


def return_price(adj,narrow,control):
    # Count non-free doors before the last visit, stopping at first 11:E.
    # Saturate at 3; model zero-cost returns to room 1 explicitly.
    seen={("10a",0)}
    todo=deque(seen)
    finish=set()
    while todo:
        p=todo.popleft()
        x,d=p
        for y in adj[x]:
            if y=="11:E":
                finish.add(p)
                continue
            t=(y,min(3,d+int(y!="1")))
            if t not in seen:
                seen.add(t)
                todo.append(t)
    need(finish=={("10a",i) for i in (0,2,3)} and
         {x for x,d in seen if "10a"in adj[x]}=={"9b"},"reentry graph")
    # Meet every one-step predecessor explicitly, including the zero edge.
    need({x for x,d in seen if d<2 and "10a"in adj[x]}=={"9b"} and
         {x for x,d in seen if d<1 and "9b"in adj[x]}=={"10a"} and
         "10a"not in adj["1"],"two-door route")
    long=wide()
    joint=min(narrow[0],26+narrow[1])+40
    pair=min(control["A"],control["W"],26+narrow[1])+40
    arms=[joint,2*40+pair,3*37+long]
    need(arms==[210,258,213],"east charge")
    # For first E preceded by W but not Z. Deliberately keep the broader
    # permission I rather than smuggling in either of the dry bounds.
    via=min(control["I"]+40,26+narrow[1]+40,80+long,111+long)
    need(via==174 and long==102,"broader entrance")
    return min(arms),long,via


def check(packages,deep=False):
    inputs=packages["archway10"]["tasks"]
    t=certificate("archway10")
    w=t["witness"]
    rooms=doc("data/doors.json")["chambers"]
    geography=walls(field(spool10.terrain()[0]))
    inv=reverse()
    section=feeder(rooms,w["arrival"])
    known=ladder(inputs,t,geography)
    deadline=lease(w,inputs["low"]["inputs"]["g"]["id"],t["jobs"]["low"]["n"]+2)
    if deep:
        membership(inputs,t["portals"])
    controls=spool10.prices()
    first,broad,extra=return_price(rooms,known,controls)
    from .key10 import check as western
    wordcount,back=western(packages["cam9"]["tasks"])
    book=doc("data/ledger.json")
    start,other=book["bill"]["segment"]
    debit=book["payments"]
    need(known==t["rates"] and first==t["schedule"]["price"]==debit["upstream"]["crystal"]
         and first+start==debit["cascade"]==419 and start==min(debit["walks"]) and
         other+back+extra==debit["upstream"]["first"][1]==458,"stale 10a premise")
    return dict(cross=geography,reverse=inv,lastFeed=section,latest=deadline,
                levels=known,price=first,viaWest=extra,recut=broad,detour=[wordcount,back])
