"""Iris: derive the residue obstruction on the final r13 language.

This recomputes the discrete conditions of plumb.py and pitch.py from
the PUBLIC grid and terminal mask. It does not assume that an alarm is a
real trajectory. The manual implications are in iris1/COVER.md.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import collections
import json
import math
import struct

from .store import raw, require as need, sha

dt=Q(4473933,268435456)
DT=float(dt)


def f32(x):
    return struct.unpack("<f",struct.pack("<f",x))[0]


DIAG=f32(f32(1/math.sqrt(2))*240)
TAIL=f32(f32(f32(1/math.sqrt(2))*160)*.75)
ROOTMASK=None


def readmask(name):
    b=name;p=0;days=[[]]
    while p<len(b):
        n,=struct.unpack_from('<I',b,p);p+=4
        vals=struct.unpack_from('<%dI'%n,b,p)
        need(list(vals)==sorted(set(vals)),'sorted')
        p+=4*n;tags=[]
        for v in vals:
            x=v&511;f=v>>9&255;m=v>>17
            mode,age=(m,0)if m<3 else(m-73,0)if m>=73 else(3+(m-3)//10,1+(m-3)%10)
            tags.append((x,f,'NCFUBRSDTL'[mode]+('+'if m>=73 else str(age) if age else '')))
        days.append(tags)
    return days


def cut(name=ROOTMASK):
    d=readmask(name)
    need(len(d)==80 and not d[-1]and all(d[t]for t in range(1,79)),'viable dates')
    d[0]=[(19,144,'N')]
    return d
def proof_shape(d,grid):
    v=grid.decode("ascii").splitlines()
    f=v[int(v[0])+1:]
    need(len(f)==33 and all(len(y)==46 for y in f), "room grid")
    @lru_cache(None)
    def solid(x,y,h=6):
        return any(f[j][i]!='0' for i in range((x-4+24)//8,(x+3+24)//8+1)
                   for j in range((y-h+24)//8,(y-1+24)//8+1))
    phase={j:collections.Counter(q for x,y,q in ds)for j,ds in enumerate(d)}
    groups=[(0,0,'N'),(1,1,'F'),(2,2,'R'),(3,7,'NR'),(8,21,'N'),(22,24,'NFB'),
            (25,25,'FB'),(26,32,'B'),(33,35,'NB'),(36,42,'N'),(43,43,'F'),(44,65,'N'),(66,66,'F')]
    for l,h,s in groups:
        for i in range(l,h+1):
            need(all(q[0]in s and '+'not in q for q in phase[i]),'tag '+str(i))
    # B1 can only arise from F. The allowed times therefore force one straight block.
    for t,ps in phase.items():
        for tag in ps:
            if tag.startswith('B'):
                need(22<=t-int(tag[1:])<=25 and 1<=int(tag[1:])<=10,'single angular')
    need([i for i,p in phase.items()if 'F'in p and 1<i<42]==[22,23,24,25],'starts')
    need(d[1]==[(19,144,'F')]and d[2]==[(23,144,'R1')],'initial')
    grounds=[];sides=[];gap=[];checks=0;impulse=[]
    for t,row in enumerate(d[:66]):
        for x,y,q in row:
            if solid(x,y+1):
                grounds.append([t,x,y,q])
                need((t<=7 and y==144)or (t==16 and y==128)or(t in (41,42,43,44,50)and y==80),'support')
                if t==44:need(146<=x<=149 and y==80 and q=='N','on the lip during ascent')
            if q=='N' and (solid(x+1,y,11)or solid(x-1,y,11)):
                sides.append([t,x,y])
                need((t==15 and x==76 and y==130)or(34<=t<=40 and x==140 and y>80)or
                     (t==63 and x==244 and y==57),'wall slide set')
            for sign in (-1,1):
                if solid(x+3*sign,y,11):
                    impulse.append([t,x,y,sign])
                    need(not(43<=t<=62),'extra wall jump')
            if t>=1 and q=='F':
                if t<22:need(t==1,'early')
                if 22<=t<=25:need(not any(solid(x,y+j)for j in range(4)),'no F snap')
            if q.startswith('R'):
                need(y==144 and 23<=x<=43 and 2<=t<=7,'horizontal')
            if 44<=t<=49:need(y<=80,'short')
            if t==50:need(y==80 and 175<=x<=179,'ground')
            if 51<=t<=62:need(y<80 and x<=241,'no grace renewal')
            if t==63:need(242<=x<=244 and y==57,'clock')
            if t==64:need(x==244 and y==55,'lip')
            if t>=1:
                for old in {b for _,b,_ in d[t-1]}:
                    # If an upward nudge occurred, its horizontal component
                    # was at most 5. Check both heights at the possible x.
                    if old-5<=y<=old:
                        for u in range(x-5,x+6):
                            for h in (6,11):
                                if not solid(u,old,h):
                                    checks+=1
                                    need(not any(solid(u,v,h) for v in range(y,old+1)),'head')
        if t>=4:gap.append((max(y for x,y,q in row)-min(y for x,y,q in d[t-4]),t))
    need(max(z[0]for z in gap)==2,'fall')
    # R1..6 cannot hit a wall even when taking their maximum integral move.
    for x in range(18,49):need(not solid(x,144,11),'side R')
    for t in [42,43]:need(all(y==80 and 141<=x<=143 for x,y,q in d[t]),'takeoff')
    need(max(y for x,y,q in d[45])==79 and max(y for x,y,q in d[49])==79 and max(y for x,y,q in d[51])==78,'short')
    for n in (65,66):
        need({(x,y)for x,y,q in d[n]}=={(x,y)for x in range(247,250)for y in [53,54]},'gun')
    # F43 on solid at y=80: if no starting onGround, F0 requests three
    # downward steps, stopped instantly at that floor (hence still zero).
    return dict(tags=[dict(z)for z in phase.values()],checks=checks,wall=sides,ground=grounds,
                jump=impulse,maxFourDown=max(gap)[0],volume=sum(map(len,d))-1)


MIC=10**6
def verify_error():
    # Deduced physical interval before 65: -170..160, no direct upward or
    # downward dash until the final launch. Use 171 including a trial update.
    e=Q(1,2**17)
    v=(900*dt-Q(15)+e)/60
    r=(170*(dt-Q(1,60))+2*Q(1,2**23))
    need(f32(900*DT)==900*DT or abs(f32(900*DT)-900*DT)<Q(1,2**20),'binary gravity')
    need((900*dt-15+e+Q(1,2**20))*MIC<60,'one speed')
    need(r*MIC<7 and float(v)>0,'one position')
    z=[abs(Q(DIAG)*MIC/60-2*1414214),abs(Q(TAIL)*MIC/60-1414214)]
    need(max(z)<2,'impulse')
    # Affine 8th-pixel grid with perturbation charged even on reset frames.
    fees={n:sum(j+8 for j in range(1,n+1)) for n in (50,7,15)}
    need(fees=={50:1675,7:84,15:240},'errors')
    return dict(heightError=r.as_integer_ratio(),velocityError=(v+Q(1,60*2**20)).as_integer_ratio(),
        angle=[h.as_integer_ratio()for h in z],fees=[[a,b]for a,b in fees.items()])
def angular():
    parts=[]
    for start in range(22,26):
        for last in range(32,min(start+10,35)+1):
            n=last-start
            need(1<=n<=10,'age')
            # From B through its cancellation, or after natural end plus
            # an integer number of further updates that retain its velocity offset.
            cases=[2*n]
            if n==10:cases+=list(range(2*n+1,2*n+43-last))
            need(min(cases)>=1 and max(cases)<=30,'theta window')
            parts.append([start,last,n,min(cases),max(cases)])
    return parts
def heights(z,n=30):
    need(z['fees']==[[50,1675],[7,84],[15,240]],'drift')
    points=[((1414214*k+62500)%125000-62500)for k in range(1,n+1)]
    need(n==30 and min(map(abs,points))==2424,'pitch set')
    # 50 passes from the origin, 15 more from the landing. Positive
    # displacement here means further DOWN.
    f=79500000+min(map(abs,points))-1675
    j=12*1750000+1500000+2*1750000
    bottom=f-j-240
    need(j==26000000 and (f,bottom)==(79500749,53500509),'margin')
    return dict(eighth=125000,diagonal=1414214,remainders=points,gap=min(map(abs,points)),
            arrival=f,allowRise=j+240,at65=bottom,margin=bottom-53500000)
def price(name, grid):
    d=cut(name);g=proof_shape(d,grid)
    need(g['volume']==1128 and all(22<=t<=25 or t==43 or t==1 or t>=66 for t,row in enumerate(d)if any(z=='F'for x,f,z in row)),'funnel')
    need(all(147<=x<=149 or x==146 for x,f,c in d[44]),'launch band')
    need(all(x<=140 for t in range(15,41)for x,y,q in d[t])and
         all(y==80 for t in [41,42,43]for x,y,q in d[t]),'left step')
    need(all(y==79 for x,y,q in d[49]),'rising threshold')
    last=collections.defaultdict(list)
    for t,x,y in g['wall']:last[t].append([x,y])
    need(set(last)=={15,*range(34,41),63},'slide epochs')
    need(max(y for x,y,q in d[16])<min(y for x,y in last[15]) and
         max(y for x,y,q in d[64])<min(y for x,y in last[63]),'rises')
    need(not any(17<=t<=40 for t,x,y,q in g['ground']),'recharge')
    # For ordinary motion and no external pushes, reaching final vy>=159
    # would require each of the last 4 post-speeds to exceed 110.  One
    # collision or impulse reset in this range is already impossible.
    need(159-16*3>110 and 4*110*dt-1>g['maxFourDown'],'no fast fall')
    need(Q(105)>6*(900*dt+Q(1,2**16)) and 36+7>42,'new jump')
    # No upward jump may be renewed before action 64 after leaving the
    # top surface; t=62 admits X=241 but the contact comparison is strict.
    need(not [q for q in g['jump']if 51<=q[0]<=62] and max(x for x,y,q in d[62])==241 and 241+4+3==248,'wall 62')
    need(7*525-15*210==525 and 79500000>80000000-875000+84,'stopped')
    z=verify_error()
    return dict(geometry=g,chords=angular(),errors=z,grid=heights(z))
