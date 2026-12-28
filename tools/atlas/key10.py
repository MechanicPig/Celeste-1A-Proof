"""An independent replay of the detour from W to E.

The 26 and 24 inside the returning 9b chamber are alternative prices.
Changing calendars or taking independent minima invalidates the payment.
"""
from fractions import Fraction as Q
from math import ceil
from .chain import doc,certificate
from .store import raw,require as need
from .receiver import DT
from .crystal10 import elapsed


def routes(graph):
    queue=[("10",())]
    done=set(queue)
    history=set()
    for x,seen in queue:
        for y in graph[x]:
            row=seen if y=="1" else (*seen,y)
            if len(row)>3:continue
            if y=="10a":
                history.add(row)
            elif (y,row)not in done:
                done.add((y,row))
                queue.append((y,row))
    need([list(h)for h in sorted(history)]==certificate("underpass")["bound"]["paths"]
         ==[["11:W","9b","10a"],["9","9b","10a"],["9b","10a"]],"west diversion")
    need({v for v,h in done if not h}=={"10","1"} and
         not any(set(graph[i]) & {"9b","10a"}for i in ("1","2","3")),"free jump")
    return len(history)


def free_cells(pkg):
    m=pkg["max35"]["inputs"]["g"]
    grid=raw(m).decode("ascii").splitlines()
    need(grid[0]=="1 3544 -2192 20 332 0 64 201 -1000 -1000" and len(grid)==38 and
         all(len(t)==51 and set(t)<={"0","1"}for t in grid[5:]),"9b survey")
    blocks={(440+i,-277+j):int(v) for j,row in enumerate(grid[5:])for i,v in enumerate(row)}
    # Row immediately ABOVE the grid. Short bodies reach this row
    # when their feet are still one pixel below the crest.
    for i in range(443,452):
        blocks[i,-278]=0
    chart=doc("data/port-slices.json")
    for k,b in (("empty",0),("solidCuts",1)):
        for j,spans in chart[k].items():
            for l,r in spans:
                for i in range(l,r+1):
                    need(blocks.get((i,int(j)),b)==b,"10 overlap")
    return blocks


def western(blocks):
    def free(x,g):
        pairs=[(i,j) for i in range((x-4)//8,(x+3)//8+1)
               for j in range((-g-6)//8,(-g-1)//8+1)]
        need(all(p in blocks for p in pairs),"incomplete west support")
        return not any(blocks[p]for p in pairs)
    need(all(blocks[i,j] for i in range(443,446)for j in range(-277,-266)),
         "broken vertical screen")
    need(not any(blocks[i,j]for i in range(447,452)for j in range(-278,-273))
         and all(blocks[i,j] for i in (446,452)for j in range(-276,-273)),
         "well")
    need(all(not free(x,g)for x in range(3552,3557)for g in range(2133,2216)) and
         all(not free(x,g)for x in range(3613,3620)for g in range(2123,2197)),
         "either wall open")
    need(max(g for g in range(2040,2188)if free(3563,g))==2058,"west escape")
    surface={-g for x in range(3564,3613)for g in range(2122,2181)
             if free(x,g) and not free(x,g-1)}
    need(sorted(surface)==[-2176,-2136],"new traction")
    v=certificate("bubblegate")["tenRight"]
    need(v["firstDownFootOverrun"]==11 and v["downColumns"]==[[3580,3612]]
         and v["downProbes"]==1452 and 2192-11-1==2180,"reentry")
    return sorted(surface)


def fall10():
    dt=Q(DT)
    error=Q(1,1<<18)
    dv=Q(15001,1000)
    need(15<dt*900<dv and dt*240+error<Q(4001,1000) and
         3*(dt*(160+40)+2*error)<Q(21,2),"slow calendar")
    rows=[]
    for n in range(1,15):
        for k in (0,*range(12,n+1)):
            t=n if not k else k-1
            more=(n-k)*4001*1000 if k else 0
            def coast(m,initial):
                v=dv*m*(m+1)/2-m*initial
                return more+ceil(1000000*(dt*v+2*m*error))
            rows.append([n,k,coast(t,105),coast(max(t-4,0),0)])
    peaks=[max(z[c]for z in rows)for c in (2,3)]
    need(dict(calendar=rows,maxima=peaks)==certificate("underpass")["bound"]["drop10"] and
         peaks[0]<5500000 and peaks[1]<16000000 and
         all([[n,k]for n,k,p,q in rows if (p,q)[i]==v]==[[14,12]]
             for i,v in enumerate(peaks)),"early landing")
    return 15


def delay():
    contact=certificate("keystone")["barrier"]
    step=elapsed(.1)[:-1]
    probe=[4*i+1 for i in range(5)]
    need(max(probe)<19 and 3528+5+5<3552 and 3556+5<3580,"remote ride")
    # Before the last sample of the displacement the coroutine has two
    # additional yields. The wall can be re-crossed on the supply read.
    start=6+len(step)+2
    change=8*(16-start+1)
    need(change<25<=change+8 and contact==dict(wall=[3544,-2216,24,88],
          witness=[3552,3556],preSweep=probe,waits=step,earliestRider=6,
          earliestMotion=start,maxReturnBy16=change,required=25,oneEarly=change+8,
          lowerCar=17),"first motor")
    return 17


def rise(step):
    high=[2126000]
    board=certificate("spindle")["sections"]["facts"]["9b"]
    slats=sorted(-p[2]for p in board if p[0]=="jumpThru")
    need(slats==[2040,2088,2088,2104,2128,2160],"9b plate")
    while high[-1]<2187000:
        p=high[-1]
        a=[p+step]
        for s in slats:
            if p>=(s-19)*1000:a.append(min((s+2)*1000,p+1000)+step)
            if p>=(s-7)*1000:
                # A horizontal board correction cannot also have used
                # a pure-up wallbounce with the full vertical lift.
                a.append(min((s+2)*1000,p+7000)+4001)
        high.append(max(a))
    return high


def fall9b(surfaces):
    falls=[-2180000]
    for _ in range(14):
        h=falls[-1]
        snaps=[min(h+3000,(s+1)*1000)for s in surfaces+[-2120]if h>=(s-3)*1000]
        falls.append(max([h,*snaps])+4001)
    need(falls==certificate("underpass")["bound"]["profile"]["low"] and
         falls[13]<-2122000<=falls[14],"late fall")
    return len(falls)-1


def check(cam):
    k=routes(doc("data/doors.json")["chambers"])
    a=fall10()
    b=fall9b(western(free_cells(cam)))
    t=delay()
    cold=rise(4001)
    hot=rise(5000)
    need([len(cold),len(hot)]==[14,12] and hot[-2]==2186001 and cold[-2]==2186006,
         "coupled date")
    charges=[]
    for q in range(a,29):
        n=len(cold if q<t else hot)-1
        charges.append([q,n,q+80+min(28,b+n-1)])
    need(-2197-6*13-18>-2416 and -2197+6*13+12<-2088,"three paid cameras")
    reset=28+80+24
    three=7+40+2*37
    many=4*37
    price=min(reset,three,many,min(item[2]for item in charges))
    need(dict(cold=cold,hot=hot,charges=charges,reload10=reset,three=three,many=many,
              WtoE=price)==certificate("keystone")["prices"] and price==121,
              "west and east toll")
    return k,price
