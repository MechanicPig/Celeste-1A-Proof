"""Room 7. Lift a twelve-day price word to a finite movement calculation.

Horizontal speeds in sixths of px/s, positions in 1/360 px. Vertical speeds
positive up, in halves of px/s; integral of speed in 1/120 px. Positions
may round to either side at EVERY tie. The core never enumerates buttons.
"""
from __future__ import annotations

from fractions import Fraction as Q
from functools import lru_cache
import json
from struct import iter_unpack
from .store import ROOT, require, sha
from . import crane7
from .receiver import DT, f, cycles


def pages(data):
    cursor=0
    result=[]
    for _ in range(12):
        n=int.from_bytes(data[cursor:cursor+4],"little")
        cursor+=4
        a=data[cursor:cursor+4*n]
        require(len(a)==4*n and 0<n<10000,"Chime short page")
        result.append([t[0] for t in iter_unpack("<I",a)])
        cursor+=4*n
    return result


def window(entries,limit,stamp):
    require(len(entries)==12,"Chime opening")
    placed=[]
    for d,nums in enumerate(entries,1):
        require(nums and len({v&0xffffff for v in nums})==len(nums),"Chime repeated")
        row=set()
        for v in nums:
            due=v>>24
            if due>limit:
                continue
            z,x=divmod(v&0xffffff,341)
            field,y=divmod(z,248)
            require(field in stamp and d<due,"Chime Normal")
            row.add((x,y))
        require(row,"Chime vacancy")
        placed.append(row)
    return placed


def profiles():
    # 84..100, then 84..116. Below and above the two lips, the same
    # side of a vertical wall is free in either posture.
    facts=crane7.cert("spindle")["sections"]["facts"]["7"]
    require(facts==[["fallingBlock",2688,-1512,32,24,[]],
        ["fallingBlock",2720,-1592,16,32,[]],["jumpThru",2592,-1480,24,None,[]],
        ["jumpThru",2656,-1488,8,None,[]]],"Chime solids")
    spikes=crane7.cert("derrick7")["physics"]["actors"]["actors"]["Spikes"]
    require(min(x[0]for x in spikes)>2512+124+8,"Chime ledge block")
    widths=[]
    for y in range(195,228):
        for h in (6,11):
            air=[x for x in range(79,125) if crane7.atW(2512+x,1688-y,h)]
            require(air==list(range(84,min(124,right(y))+1)),"Chime throat")
            widths.append(len(air))
    return sum(widths)


def error():
    # Cover up to 12 applications of an affine update. Saturation,
    # setting an impulse and taking the value from an earlier day are
    # nonexpansive. No charge, wind, moving wall or spring in this prefix.
    dt=Q(DT)
    require(0<dt-Q(1,60)<Q(34,10**9) and
            [cycles(x) for x in (.06,.2,.25)]==[4,12,15],"Chime integration")
    increments=[(f(f(400*f(.65))*DT),Q(26,6)),
                (f(f(1000*f(.65))*DT),Q(65,6)),(f(900*DT),Q(15))]
    require(all(abs(Q(z)-v)<Q(4,100000) for z,v in increments),"Chime friction")
    # One acceleration, one jump addition; every operation below 1024.
    e=Q(4,100000)+2*Q(1,2**15)
    deviation=12*(12*e*dt+650*(dt-Q(1,60))+Q(4,10**6))
    require(12*40+170==650 and 12*e<Q(1,6) and deviation<Q(1,360)
            and 12*(650*dt+1)<150,"Chime rounding")
    return deviation


def right(y):
    # Only used before the horizontal sweep. The last alternative
    # means the opening extends beyond all needed positions.
    return 100 if y>=209 else 116 if y>=201 else 172


def choices(z,m):
    low,r=divmod(z,m)
    if r*2==m:
        return low,low+1
    return (low+int(r*2>m),)


@lru_cache(maxsize=None)
def speed(v,d):
    q=540*d
    loss=26 if d*v>540 else 65
    return min(q,v+loss) if v<q else max(q,v-loss)


def restore(old,n,u,x,y):
    if not n or old*u<=0:
        # At nominal zero allow a sign change but also both ways below.
        yield u,0,0
        if not n or old*u<0:
            return
    if (old>=0 and x<right(y)) or (old<=0 and x>84):
        yield old,0,0
        if old:
            return
    yield (u,old,n-1) if n>1 else (u,0,0)


def vertical(v,j,auto,active,b):
    if not auto or not j:
        yield v-30,0,False,active,b
        if v<=80:
            yield v-15,0,False,active,b
    if j:
        yield v,j-1,auto,active,b


def moves(x,y,u,v,j,auto,active,b,rebate):
    for d in (-1,0,1):
        t=speed(u,d)
        for w,a,h,k,p in vertical(v,j,auto,active,b):
            yield t,w,a,h,k,p,max(0,rebate-1)
        for s,gap in ((1,right(y)-x),(-1,x-84)):
            if gap>=(5 if active else 3):
                continue
            if active:
                yield -s*1020,320,14,False,False,11,0
            yield -s*780,210,11,False,False,11,0
            if d==0 or d==s:
                yield t+240*d,210,11,False,False,b,0 if d else 12


def advance(body,slots):
    x,y,z,s,base,v,j,auto,active,b,prev,ttl,rebate=body
    # Assertions are proof obligations. If another window reaches a
    # descent, an unsupported jump or the end of the tube, this fails.
    require(v>80 and 84<=x<=116 and 201<=y<=227,"Chime pre-move")
    for impulse in ((base,780,-780) if rebate else (base,)):
        for u,kept,ticks in restore(prev,ttl,impulse,x,y):
            for h,w,count,extra,attack,posture,refund in moves(
                    x,y,u,v,j,auto,active,b,rebate):
                require(w>0 and abs(h)<=3900 and posture in (6,11),"Chime direction")
                lift=80 if 77<=x<=107 and 208<y<213+posture else 0
                # No preliminary MoveV means no new rounding decision.
                for y0 in (choices(s+lift,120) if lift else (227-y,)):
                    pre=227-y0
                    bound=right(pre)
                    for dest in choices(z+h,360):
                        require(79<=dest<=124,"Chime sweep")
                        nx=dest
                        hv=h
                        old,age=kept,ticks
                        hot=attack
                        zz=z+h
                        if not 84<=nx<=bound:
                            if not age:
                                old,age=hv,4
                            nx=max(84,min(bound,nx))
                            zz=360*nx
                            hv=0
                            hot=False
                        ss=s+lift+w
                        for off in choices(ss,120):
                            yy=227-off
                            require(195<=yy<=pre<=y,"Chime vertical range")
                            if (nx,yy) in slots:
                                yield nx,yy,zz,ss,hv,w,count,extra,hot,posture,old,age,refund


def exact(placed):
    require(len(placed)==12,"Chime duration")
    start={(x,227,x*360,0,0,210,11,True,True,h,0,0,0)
           for x in range(84,101) for h in (6,11)}
    sizes=[len(start)]
    for row in placed:
        start={after for before in start for after in advance(before,row)}
        sizes.append(len(start))
    return sizes


def pin(placed):
    xs=[{x for x,y in row}for row in placed]
    ys=[{y for x,y in row}for row in placed]
    require(all(min(a)>=92 and max(a)<=100 for a in xs[:8])
            and min(xs[3])>=98 and xs[4:8]==[{100},{100},{98,100},{100}] and xs[8:]==[
                {103,104},{107,108},{110,111},{114}],"Chime west wall")
    require(ys[:11]==[{u}for u in (225,223,221,219,216,214,211,209,207,205,203)]
            and ys[11]=={201,202},"Chime west height")
    # Upper bounds in 1/1000 px/s and nanoseconds: free travel between
    # two integer columns d apart cannot exceed d+1 continuous pixels.
    # The zero-remainder case after an actual hit is distinguished below.
    lo,hi=16666698,16666702
    eps=4000000  # 4e-6 px, in the product scale 1e12
    loss,acc=4332,10834
    free=lambda n: (10**12*(n+1)+eps+lo-1)//lo
    require(free(0)<=60001 and free(2)<=180001 and
            2*acc*hi+2*eps<10**12 and (60001+acc+40000)*hi+eps<2*10**12,
            "Chime short leg")
    # Normal prefix: any large early retained speed expires by t9.
    # t7 and t8 each write at most 165.668 (see the sign lemma).
    high=130000-loss+40000
    terms=[high+40000-loss*i for i in range(1,5)]
    require(min(terms)>high and sum(terms)*hi+4*eps<13*10**12,
            "Chime closing drift")
    # The exceptional t6 collision can retain until t10. Here x6 is
    # EXACT and a positive rebate must be used at t9, not before, else
    # x9<=102. With no earlier jump or rebate, t7,t8 are two accelerations
    # from zero. Two to the right hit, and reset; all others move <=0.181.
    retained=max(free(2),130000)-loss+40000
    totals=[high]+[retained-loss*i for i in (1,2,3)]
    require(retained<=215669 and 3*10833*lo-2*eps>500*10**9
            and acc*hi+2*eps<181*10**9 and min(totals[1:])>high
            and 181*10**9+sum(totals)*hi+4*eps<13500*10**9,
            "Chime late release")
    return terms,totals

WINDOW=ROOT/"cases"/"chime"/"entry.json"
SHEET="45138600682902daff9df557202e2b4125619b6deae99bf70c670d19132cb03e"


def table():
    raw=WINDOW.read_bytes()
    require(sha(raw)==SHEET,"Chime entry checksum")
    data=json.loads(raw)
    require(set(data)=={"as","wr"},"Chime opening sheets")
    return data


def compare(k,blob):
    require(pages(blob)==table()[k],"Chime terminal slice")


def price(data):
    # stamp: 2*mode+charged, after removing the two spatial axes.
    # Normal=0, with the deferred landing boost=73.
    arms=window(data["as"],91,{1})
    west=window(data["wr"],91,{1,147})
    counts=exact(arms)
    require(counts==[34,108,559,1013,2887,3778,6599,2827,2529,401,92,58,0],
            "Chime twelve steps")
    ordinary,deferred=pin(west)
    return dict(feet=profiles(),moves=counts,
                growth=[sum(ordinary),sum(deferred)],error=str(error()),
                sizes={k:sum(map(len,v)) for k,v in data.items()})

QUOTES="3bbd2fa9842857c2b5db1e3e39992a80df7fd191a0d933d6acf98b7a8a59c9eb"


def rebuild(raw):
    """Reverse the small text encoding. Do not trust a separately transcribed slice."""
    from struct import pack
    require(len(raw)==91 and not raw[-1],"Chime footer")
    b=bytearray()
    for day,row in enumerate(raw,1):
        last=-1
        b.extend(pack("<I",len(row)))
        for item in row:
            due,u=divmod(item,1<<24)
            require(last<u<341*248*2*75 and day<due<=91,"Chime price")
            b.extend(pack("<I",item))
            last=u
    return bytes(b)


def sealed(jobs):
    raw=WINDOW.with_name("quotes.json").read_bytes()
    require(sha(raw)==QUOTES,"Chime prices checksum")
    data=json.loads(raw)
    require(set(data)=={"as","wr"},"Chime final sheets")
    for k,rows in data.items():
        blob=rebuild(rows)
        require(sha(blob)==jobs[k]["bid"],"Chime full seal")
        compare(k,blob)
    return price(table())
