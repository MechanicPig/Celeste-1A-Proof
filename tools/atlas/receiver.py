"""First ascent: small independent obligations behind the wide motion boxes.

These checks deliberately start from the same numerical terrain as the C++
runs. They do not infer collision from a screenshot or a picture. Binary32
is simulated by rounding after every single-precision operation. Vertical
history and refunds are not reset in the middle of the short calculation.
"""
from collections import defaultdict
from fractions import Fraction as Q
import json
import math
import struct

from .chain import doc, certificate
from .lip import f32 as f
from .store import raw, require, sha
from .shaft_entry import shaftG

DT=f(.0166667)


def cycles(initial):
    t=f(initial)
    count=0
    while t>0:
        require(count<100,"bad timer")
        t=f(t-DT)
        count+=1
    return count


def precision():
    air=f(f(400*f(.65))*DT)
    ticks=list(map(cycles,(.06,.1,.2,.25,.3)))
    require(ticks==[4,6,12,15,18],"upward timer")
    sums={}
    for edge,cap in [(1081,1295),(1295,1510),(1261,1510)]:
        value=f(edge/6)
        if value*6<edge:
            bits,=struct.unpack('<I',struct.pack('<f',value))
            value,=struct.unpack('<f',struct.pack('<I',bits+1))
        new=f(f(value-air)+40)
        require(6*value>=edge and 6*new<=cap,"air step")
        sums[str(edge)]=[value,new,new*6]
    rate=Q(DT)
    require(rate==Q(4473933,268435456) and f(210*DT)>3.5 and
            f(180*DT)>3 and f(240*DT)>4,"movement quantization")

    def error(v,power):
        return v*60*abs(60*rate-1) + 7200*Q(2)**power

    deltas=[error(20000,-15),error(240,-21),error(105,-22)]
    require(all(0<d<slack for d,slack in zip(deltas,[5,1,1])) and
            (deltas[2]+error(40,-23))*6<2,"position rounding")
    return dict(rate=str(rate),brake=air,ticks=ticks,add=sums,bounds=list(map(str,deltas)))


def step(y,u,v):
    z=f(u+f(v*DT))
    i=round(z)
    return y+i,f(z-i)


def vertical(short):
    states=[(175,0.,-105.)]
    answers=[]
    for day in range(1,4 if short else 7):
        following=[]
        for y,r,v in states:
            require(v<0 and (168<y<179 if short else y>160),"unexpected floor")
            for drift in ((-40,) if short else (-40,0)):
                pos,credit=step(y,r,drift)
                require(pos>=(169 if short else 161),"prior shaft end")
                choose=[-105.,f(v+f(900*DT))]
                if abs(v)<40:
                    choose.append(f(v+f(450*DT)))
                for speed in choose:
                    require(speed<0,"non-rising")
                    ny,nr=step(pos,credit,speed)
                    rise=-60*speed
                    bound=(.5-nr)*3600
                    if short:
                        require((173,170,168)[day-1]<=ny<=(173,171,169)[day-1] and
                                (6300-901*day if ny!=168 else 4497)<=rise<=6300 and
                                bound<=1800+8701*day-(175-ny)*3600,"room 3 lip")
                    if not short and day==6:
                        require(160<=ny<=175 and (ny!=160 or (rise==6300 and bound<=2))
                                and (ny!=161 or rise>=4498) and (ny!=162 or rise>=3598),
                                "room 2 / 4 lip")
                    following.append((ny,nr,speed))
        grouped=defaultdict(list)
        for y,u,v in following:
            grouped[str(y)].append((-60*v,(.5-u)*3600))
        answers.append({y:[len(pairs),min(t[0] for t in pairs),max(t[1] for t in pairs)]
                        for y,pairs in grouped.items()})
        states=following
    return answers


def ease(t):
    # The cosine implementation need not equal Python's. Assume absolute
    # error <= 2^-48 at exactly these *binary32* arguments. An alternating
    # rational series brackets the real value; both ends including this
    # slack must give the same ease value. The extra 2^-52 exceeds half a
    # double ulp anywhere in the bracket, including the conversion below.
    a=f(f(math.pi/2)*t)
    x=Q(a)
    require(0<=x<2,"cos domain")
    terms=[(-1)**k*x**(2*k)/math.factorial(2*k) for k in range(16)]
    eps=Q(2)**-48+Q(2)**-52
    low,high=sum(terms)-eps,sum(terms[:-1])+eps
    v,w=f(float(low)),f(float(high))
    # Near pi/2 the intermediate cosines span several tiny floats.
    # Preserve the entire interval until the actual subtraction: it is
    # monotone, so matching endpoint images certifies the whole interval.
    require((v==w or t==1) and f(1-v)==f(1-w),"ambiguous ease")
    return a,f(1-v)


def motor(movement):
    pad=Q(1,1024)
    require(72*Q(1,2**17)+6*Q(1,16384)+4*Q(1,2**21)<pad,"interpolation slack")
    t=0.
    samples=[]
    prev=Q()
    gap=margin=Q(1)
    require(len(movement)==31 and movement[0]==[112,80,0,0],"start of motor")
    for i,(x,y,vx,vy) in enumerate(movement):
        require((t==1)==(i==30),"phase count")
        angle,value=ease(t)
        samples.append({"s":2.0,"t":t,"a":angle,"e":value})
        q=Q(value)
        for actual,origin,delta,budget in [(x,112,72,vx),(80-y,0,8,vy)]:
            dist=Q(1,2)-abs(actual-origin-delta*q)
            require(dist>pad,"uncertain pixel")
            gap=min(gap,dist)
            if i:
                diff=(q-prev)*delta
                room=budget-(diff+2*pad)/Q(DT)-Q(1,2**14)
                require(diff>2*pad and room>Q(1,20),"lift charge")
                margin=min(margin,room)
        prev=q
        t=min(1.,f(t+f(2*DT)))
    for a,b in zip(movement,movement[1:]):
        require(0<=b[0]-a[0]<=4 and 0<=a[1]-b[1]<=1 and a[2]<=b[2] and a[3]<=b[3],
                "motion not monotone")
    return dict(angles=sha(json.dumps(samples).encode()),shift=str(pad),clearance=float(gap),
                slack=float(margin))


def calendar(end=74,last=62):
    waits=list(map(cycles,(.06,.1,.16,.2,.5)))
    require(waits==[4,6,10,12,30],"motor clock")
    rows=0
    for first in range(39,last+1):
        for day in range(first+1,end+1):
            for phase in range(2):
                start=first-6+phase
                for order in range(2):
                    date=day-order-start
                    i=max(0,min(30,date-7))
                    require(min(30,max(0,day-first-3))<=i<=min(30,day-first-1) and
                            date<7+30+30+1,"return already moving")
                    for old in range(2):
                        j=max(0,min(30,day-1-old-start-7))
                        require(j<=i<=j+2,"move count")
                        rows+=1
    return dict(dt=DT,wait=waits,rows=rows)


def pulse(table):
    dy=[80-y for x,y,vx,vy in table]
    spans=[max(dy[j]-dy[j-n] for j in range(n,31)) for n in range(14)]
    require(spans[2]==1 and spans[13]==5,"crossing distance")
    for base,bound in ((240,4001),(186,3201),(131,2368),(120,2001)):
        v=base*Q(DT)+Q(1,2**20)
        require(1000*(int(v)+min(1,2*(v-int(v))))<=bound,"sweep ceiling")
    caps=[482000+4001*i for i in range(10)]
    require(all(x>=486000+4001*i for i,x in enumerate(caps[1:])) and
            max(caps)<518010 and f(400*f(.65))*DT>4.33,"ceiling")
    amounts=[]
    for n in range(1,21):
        rate=Q(43,10)
        num=6*(25+Q(n,3000))/Q(DT)/n-3*rate*(n+1)+Q(1,100)
        ceiling=9001//n-12*(n+1)
        require(num<ceiling and f(1/60)<DT,"free flight")
        fees=[]
        for wall in range(4):
            for add in range(2):
                possible=518010+3201*n+(wall+1)*(2001 if add else 3201)>=547000
                due=max(1020,ceiling if possible else 0)+240*add
                require(due<=1430 and (not possible or n>=6+add),"age and height")
                fees.append(due)
        amounts.append([n,ceiling,float(num),max(fees)])
    require(max(a[-1] for a in amounts)==1429,"vane grant")
    return dict(timer=calendar(),span=spans,ceilings=caps,flights=amounts)


def board(data):
    cells=data.decode("ascii").splitlines()
    blocks=int(cells[0])
    require(0<=blocks<=32 and len(cells)==34+blocks,"wrong board height")
    spikes=[list(map(int,t.split())) for t in cells[1:1+blocks]]
    floor=cells[blocks+1:]
    require(all(len(v)==46 and not set(v)-{"0","1"} for v in floor),"wrong board width")
    return spikes,{(x-3,y-3) for y,row in enumerate(floor) for x,a in enumerate(row) if a=="1"}


def panels(data):
    # All 16 subsets of the four crumble barriers. Bit i = barrier absent.
    rows=data.splitlines()
    require(len(rows)==16*34,"panel count")
    items=[board(b"\n".join(rows[34*i:34*(i+1)])) for i in range(16)]
    blocks=[{(x+j,y) for j in range(3)} for x,y in ((29,19),(34,16),(28,13),(30,8))]
    baseline=items[15][1]
    require(not (baseline & set.union(*blocks)),"fixed wall occupies a panel")
    for mask,(spikes,walls) in enumerate(items):
        present=set().union(*(z for i,z in enumerate(blocks) if not mask&(1<<i)))
        require(not spikes and walls==baseline|present,"crumble geometry")
    return [],baseline


def terrain(groups,packages):
    def cells(section,job):
        return groups[section]["jobs"][job]["inputs"]["cells"]
    g=groups["gable4"]["jobs"]
    sections={"1":packages["iris1"]["tasks"]["before0"]["inputs"]["g"],
              "2":cells("prism2","base"),"3":cells("helix3","alpha"),
              "4":cells("gable4","one"),"3b":cells("shatter3b","g75")}
    shapes=doc("data/port-slices.json")["boxes"]
    obstacles=set()
    hazards=[]
    for k,ref in sections.items():
        left,top,w,h=shapes[k]
        require((w,h)==(320,180) and left%8==top%8==0,"room rectangle")
        spikes,solids=(panels if k=="3b" else board)(raw(ref))
        # Reconcile adjacent fixed grids in world coordinates. Outside the
        # 40 x 23 owner block there is padding from other rooms.
        obstacles.update((x+left//8,y+top//8) for x,y in solids if 0<=x<40 and 0<=y<23)
        if k in ("2","3"):
            for x,y,width,height in spikes:
                require(height==3,"vertical spike")
                hazards.append([k,left+x-3,left+x+width+3,top+y+height])
        if k=="4":
            old,stationary=board(raw(cells("gable4","flat4")))
            car={(x,y) for x in range(14,17) for y in (10,11)}
            require(old==spikes and not solids&car and stationary==solids|car,
                    "moving car still solid")
    for k,v in certificate("lamina")["tables"].items():
        room=v["recipe"].split(":")[1][0]
        require(cells("lamina",k)==sections[room],"different first window")
    for k in certificate("vane3b")["successor"]:
        require(g[k]["inputs"]["cells"]==sections["3b"],"wrong 3b fixture")

    def free(x,g,h):
        return all((i,j) not in obstacles
                   for i in range((x-4)//8,(x+3)//8+1) for j in range((-g-h)//8,(-g-1)//8+1))

    sense=certificate("lamina")["shape"]
    require(hazards==sense["hazards"] and sense["slats"]==[[248,-24,40],[512,-200,32]],
            "door obstacles")
    cuts=[]
    roof=[]
    for h in (6,11):
        for l,r,b,t in ((252,284,-11,23),(516,540,83,199),(764,788,357,391)):
            require(all(free(x,y,h)==(l<=x<=r) for y in range(b,t+1) for x in range(l-1,r+2)),
                    "shaft width "+str(l))
            if l<764:
                cuts.append([h,l,r,b,t])
        require(all(free(x,200,h) for x in range(516,554)) and
                all(free(x,-y,h) for y in range(3,17) for x in range(252,285)) and
                all(not free(x,-17,h) for x in range(277,285)) and
                all(not free(x,39,h) for x in range(349,372)),"lip or spring")
        require(all(free(x,g,h) for x in range(842,951) for g in range(442,482)),"zip clearance")
        changes=[]
        for y in range(495,556):
            xs=[x for x in range(893,968) if free(x,y,h)]
            require(xs and 932<=xs[-1]<=956 and xs==list(range(908,xs[-1]+1))
                    and (y<523 or xs[-1]==932),"tube disconnected")
            if not changes or xs[-1]!=changes[-1][1]:
                require(not changes or changes[-1][1]>xs[-1],"new support")
                changes.append([y,xs[-1]])
        roof.append([h,changes])
        require(all(free(x,y,h)==(908<=x<=932) for y in range(561,568) for x in range(903,938)),
                "receiver throat")
    require(cuts==sense["shape"] and roof==certificate("vane3b")["geometry"]["roof"],
            "different stair cuts")
    return free


def sweeps(free,movement):
    # The earlier static pad must be gone. Recheck each column in the
    # moving window; a horizontal correction is not a teleport.
    poses=drops=lips=0
    for mx,fy,*_ in movement:
        def wall(x,y,h):
            return (mx-4<x<mx+28 and fy<y<fy+16+h) or not free(x+736,552-y,h)
        for h in (6,11):
            for x in range(mx-10,mx+35):
                for y in range(fy-5,fy+31):
                    if wall(x,y,h):
                        continue
                    poses+=1
                    require(wall(x,y+1,h)==wall(x,y+1,6),"support height")
                    if not wall(x,y+1,h):
                        continue
                    require(not wall(x,y,11),"no standing pose")
                    for d in (1,-1):
                        for n in range(1,5):
                            if not wall(x+n*d,y+1,h):
                                require(all(not wall(x+p*d,y,h) for p in range(1,n+1)),
                                        "obstructed correction")
                                drops+=1
        for x in (mx-4,mx+28):
            for y in range(fy+9,fy+27):
                require(any(fy<=y-h<fy+16 for h in (7,11)) and 99<x<219,"side range")
                lips+=1
    return {"walls":poses,"drop":drops,"lips":lips}


def verify(groups,packages):
    l=certificate("lamina")
    g=certificate("gable4")
    v=certificate("vane3b")
    p=precision()
    profiles={str(k):vertical(k==3) for k in (2,3)}
    a=shaftG()
    require(p==l["precision"]==g["six"]["rounds"] and profiles==l["profile"]
            and profiles["2"][-1]==g["six"]["rise"] and
            profiles["3"]==v["geometry"]["vertical"] and a==g["six"]["shaft"],"day six")
    table=g["height"]["movement"]
    motion=motor(table)
    require(all(g["numeric"][k]==x for k,x in motion.items()),"motor evidence")
    timing=pulse(table)
    dates=calendar(80,66)
    require(timing==v["pulse"] and timing["timer"]==g["calendar"] and dates["rows"]==6160,
            "motor calendar")
    geom=sweeps(terrain(groups,packages),table)
    require(all(g["geometry"][k]==x for k,x in geom.items()),"live shaft")
    return {"six":[len(a)-1,a[0][0],a[-1][0],sum(t[1] for t in a)],
            "calendar":[timing["timer"]["rows"],dates["rows"]],
            "cost":max(t[3] for t in timing["flights"]),"sweep":geom}
