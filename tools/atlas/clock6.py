"""Rebuild the lift table, the true/virtual date relation and the extra
1/3-read constraints at A and B. All heights are thousandths or integers.
"""
from fractions import Fraction as Q
from math import ceil,floor

from .chain import certificate
from .store import require as need
from .receiver import DT,cycles,ease,f
from . import leases as l


def rail():
    # 48px upward trip. See Flume `rails; use the receiver's rational
    # cosine bracket rather than trusting the historic workstation samples.
    dt=Q(DT)
    need(dt==Q(4473933,2**28) and 1+cycles(.1)+1==8,"movement clock")
    t=0.
    h=[]
    while len(h)<31:
        need((t==1)==(len(h)==30),"movement length")
        h.append(48*Q(ease(t)[1]))
        t=min(1.,f(t+f(2*DT)))
    lo=[ceil(x-Q(33,64)) for x in h]
    hi=[floor(x+Q(33,64)) for x in h]
    lift=[ceil((y-x+Q(1,128))/dt) for x,y in zip(h,h[1:])]
    need(lo[0]==hi[0]==0 and lo[30]==hi[30]==48 and
         all(lo[i]<=hi[i]<=lo[i+1] for i in range(30)) and
         max(lift[:10])<=80 and lift[10:12]==[80,86],"rounded trip")
    rows=[]
    for d in range(1,24):
        for i in range(max(0,d-8)+1):
            movement=hi[min(30,d+4)]-lo[max(i-2,0)]
            rows.append([d,i,1166+hi[i],movement,1166+hi[i]+movement])
    caps=[max(h-v*(d-1) for d,i,_,_,h in rows if
              (i==0 if v==3 else (i>0 and d<=18) if v==4 else d>=19))
          for v in (3,4,5)]
    need(caps[0]==1168 and caps[1]<=1148 and caps[2]<=1112 and 1226-23*5<=1112,
         "rise credits")
    z=dict(samples=[lo,hi],velocity=lift,offers=rows,caps=caps)
    need(z==certificate("flume")["tower"]["rails"],"movement receipts")
    return z


def left(gates,stages,velocities):
    bills=[]
    for d,rent,start,*_ in gates:
        n=152-rent
        old=stages[d-1]
        need(rent==109+d and n>0 and start==1000*min(1215,old["base"]),"A clock")
        rates=old["rate"]+[4001]*8
        unlimited=l.lateAR(start,n,rates,True)
        if d<=13:
            v=max(185,162+max(velocities[:d-8]))
            free=max(3170,(v*100+2)//3-3000+2)
            need(185<=v<=198 and 3170<=free<=3603,"young car")
            z=l.relaxedAR(start,n,free)
            top=max(map(max,z))
            proof=dict(coldV=v,free=free,history=z)
        else:
            need(n<=len(rates) and max(rates)<=5000 and start+12*5000<1282000,
                 "late alignment")
            base=l.lateAR(start,n,rates,False)
            # Either the board cannot align, or there is a zero-rise
            # dash request. Permit even an alignment before its payment.
            one=[l.lateAR(start,n,rates,True,j)[-1] for j in range(1,n+1)]
            top=max(base[-1],max(one))
            proof=dict(ordinary=base,zero=one)
        need(top<1307000,"early A")
        bills.append(dict(day=d,paid=rent,steps=n,H=start,top=top,baseline=unlimited[-1],**proof))
    return bills


def right(gates,stages):
    age={}
    for d,c,p,*_ in gates:
        for j in range(1,14):
            # Allow full momentum until the upper lip. No west plate
            # bonus on an old pointer in the right bay.
            top=min(p+5000*j,stages[d-1]["rows"][0]["reach"][j])//1000
            age[c+j]=max(age.get(c+j,0),top)
    slot=[[t,v] for t,v in sorted(age.items()) if v>=1243]
    need(all(t>=140 and (t>=143 or h<=1254) and (t>=145 or h<=1263) and
             (t>=147 or h<=1273) for t,h in slot),"loaded B")
    d,t,p,j=gates[0][:4]
    base=l.relaxedAR(p,18,3170)
    need((d,t,p,j)==(9,118,1172000,18) and max(map(max,base))==1239202<1243000,
         "day nine")
    slots=[[a,b+n,n] for a,b,_,n,*_ in gates[1:]]
    need(len(slots)==20 and all(v>=137 and n>=13 for _,v,n in slots[:9]) and
         all(v>=140 and n>=6 for _,v,n in slots[9:]),"loaded ages")
    return dict(slow=slots[:9],last=slots[9:],slot=slot,base=base)


def check():
    plan=rail()
    stages=l.motor(plan)
    need(stages==certificate("arcade6")["movement"]["lift"],"physical drift")
    gates=l.bill_gate6()
    need([g[0] for g in gates]==list(range(9,30)) and
         gates==certificate("chicane6c")["heat"]["arms"],"missing car ages")
    A=left(gates,stages,plan["velocity"])
    B=right(gates,stages)
    H=l.waveZ(1158+32+6,18,5000)
    need(max(H)<1307000 and 241*1201**2<350*1000**2 and 291-14*4<=235 and
         6+12<24 and 17+1<2*12 and 10+11-17<=10,"west loan")
    book=dict(timers=l.timersAR(),ages=B,upper=A,west=dict(h=H,upper=350),
              tail=l.heightQ(),press=l.earlyHop(),sweep=l.earlyStep())
    need(book==certificate("arbor6")["physics"],"premium schedule")
    # Paid real dates, not elapsed time in the surrogate car.
    margin=min(138+d-1-t for d,t,*_ in gates)
    need(margin==28 and max(g[2] for g in gates)<=1215000,"settlement")
    return (margin,margin+1,margin+3),max(x["top"] for x in A)

def horizontal():
    z=certificate("wash6b")
    p=z["slope"]
    need([cycles(s) for s in (.06,.1,.16,.2,.25,.3)]==p["ages"]==[4,6,10,12,15,18],
         "retention clock")
    for speed,n in ((2,30),(.5,120)):
        diff=[]
        t=0.
        last=Q()
        for _ in range(n):
            need(t<1,"premature turnaround")
            t=min(1.,f(t+f(speed*DT)))
            pos=64*Q(ease(t)[1])
            diff.append(abs(pos-last)+Q(1,32))
            last=pos
        rates=[ceil(d/Q(DT)) for d in diff]
        need(t==1 and p["motion"][str(speed)]==[max(rates),ceil(max(diff)),rates] and
             max(rates)<=205 and ceil(max(diff))<=4,"out or back")
    m=Q(1201,1000)
    one,twice=m*(206+206),m*(m*(171+206)+206)
    peak=[l.gain(291-14*max(0,i-14)) for i in range(13,18)]
    need(one<500 and twice<800 and m*(250*m+206)<650 and 2*12>17 and
         m*(325+5*41)<650 and m*m*(325+2*41)<650 and m*m*(325+206)<780,
         "horizontal payments")
    credit=[1208000+2001+5*5000+7*4001,1215000+12*4001,1158000+12*5000+32000]
    need(1215000+4*4001+sum(peak)<1255994 and 1215000+8*5000<1255994 and
         max(credit)<1264000 and 1215000+9*5000<1264000 and 1158+32+10*5<1243
         and 1153000+2001+12*5000+7*3000<1243000 and 2196+3+4*2<2212,
         "prepaid movement")
    hi=2228+3*(ceil(650*Q(DT))+5+2)
    slot=certificate("arbor6")["physics"]["ages"]["slot"]
    need(hi==2282 and 1215+5*11<1274 and 1215+7*5<1255 and
         dict(newX=[str(one),str(twice)],climb=credit,oldLease=peak,
              positions=[2228,hi],oldGrid=slot)==z["figures"],"horizontal coupling")
    return [p["motion"][str(d)][0] for d in (2,.5)]
