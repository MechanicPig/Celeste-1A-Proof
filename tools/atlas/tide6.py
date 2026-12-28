"""Horizontal mover H. Charge the first player update that can
distinguish a particular activation from the fixed world. Then combine
with the vertical-car tariff and price the short detours."""
import math
import json
from fractions import Fraction as R

from .chain import certificate as cert
from .store import require as need
from .leases import waveZ,bill_gate6,plus
from .receiver import ease,f,DT,cycles


def this_curve():
    # Emit one scalar per update, independently of the archived
    # rounded positions. Keep the boost price separate from displacement.
    t=0.
    first=[]
    rates=[]
    old=R()
    for i in range(9):
        a,r=ease(t)
        v=R(r)*64
        z=round(v)
        need(abs(v-z)+R(1,32)<R(1,2),"horizontal rounding margin")
        if i:
            need(v-old>R(1,32),"horizontal displacement")
            rates.append(math.ceil((v-old+R(1,32))/R(DT)))
        first.append([i+7,z,math.ceil(abs(v-z)*10**6)])
        old=v
        t=f(t+f(2*DT))
    gifts=[11,24,38,51,64,76,89]
    need(all(4*u>=5*v+2 for u,v in zip(gifts,rates)),"post lift")
    ages=list(map(cycles,(.06,.1,.16,.2,.25,.3)))
    # Earlier alternate bound for the no-pressure case. Not a substitute
    # for the live 'float' computations at days 121..127.
    offers=cert("quarry6")["schedule"]["cheap"]
    late=[]
    for day,low,high,x,cap in offers:
        n=132-day
        value=(2085 if n>24 else 1790)*(max(325,cap)+41*n+2*25)
        need(value<62*59940,"legacy clearance")
        late.append([day,cap,n,value])
    need(len(late)==44 and max(t[3] for t in late)==3705045,"pressure")
    table=dict(first=first,rate=rates,gift=gifts,spacing=ages,late=late)
    archived=cert("foundry6")["conditions"]["clock"]
    need(all(archived[k]==v for k,v in table.items()),"horizontal clock")
    return table


def scheduleF(start,n=44):
    tariff=[[start*1000]*12]
    for _ in range(n):
        u=[plus(w,[1288,1328])for w in tariff[-1]]
        tariff.append([u[11]]+[w+4001 for w in u[:10]]+[max(u[10:])+3170])
    return tariff


def calendarSK():
    line=this_curve()
    prev=cert('foundry6')['conditions']
    need(line['first']==prev['clock']['first'],'moving clock')
    # H movement relative to P(h+i) sees the slot S(h+i-1).
    ramp=[0]*7+[k for t,k,w in line['first']]
    rate=[0]*8+line['rate']
    cum=[0]*8+[j[1]for j in line['first']]
    give=[0]*9+line['gift']+[103]
    need(cum==[0]*11+[1,1,2,3,4,6] and len(give)==17 and all(
        4*give[j]>=rate[j-1]*5+2 and 0<=cum[j]-cum[j-1]<=2 for j in range(9,17)),'gift')
    need(147>41+103 and 11>=5+2+2*2 and 148*10**4>1201**2,'obstacle')
    need(2134+3+5<2212 and 2132+6+4<2212,'late')
    # The final climbHop may be written early, but needs a strict
    # overlap in y, and a directional acceleration cannot follow it
    # on the very next main move.
    climb=(1151+1)*1000+2001+3170
    need(climb<1158000 and 121+7==128,'plate shift')
    z=scheduleF(1158,38)
    need(z==prev['rise']['full'],'old ascent')
    targets=[(1243,22),(1254,26),(1291,33),(1307,38)]
    table=[]
    for g,n in targets:
        height=max(max(v)for v in z[:n+1])
        need(height<1000*g,'before ascent')
        table.append([g,128+n+1,height])
    need([a for _,a,_ in table]==[151,155,162,167],'cold')
    # No useful moving V yet, or a reboot at the low station.
    back=[]
    for t,h in [(138,1180),(131,1129)]:
        for deadline,goal in [(151,1243),(151,1254),(151,1291),(167,1307)]:
            end=waveZ(h,deadline-1-t,4001)[-1]
            need(end<goal*1000,'no hot contribution')
            back.append([t,h,deadline,goal,end])
    arms=bill_gate6()
    need([d for d,*_ in arms]==list(range(9,30))and all(t==109+d and
         h%1000==0 and 138+d-1==t+28 for d,t,h,*_ in arms),'V ages')
    western=cert('arbor6')['returns']['western']
    late=[]
    for q in range(151,165):
        y=max(waveZ(h//1000,q-(137+d),5000)[-1]for d,t,h,*_ in arms if 137+d<=q)
        need(y<1291000 and western['s0'][q-151]==[q-5,y],'s0 exit')
        late.append([q,y])
    need(121+8+29+30>187 and 138+8+29+30>187 and 138+8==146,'outbound')
    # Non-reset late immediate exit; first e can be 22 as in low-return rule.
    lateEast=waveZ(1211,21,4001)[-1]
    new=max(waveZ(h//1000,32-(d-1),5000)[-1] for d,t,h,*_ in arms if d<=33)
    need(lateEast<1304000 and new<1304000 and 1180+4001*21/1000<1304,'no short east')
    # At a high respawn grant 1312 then the full plate (1329) outright.
    need(1329+2+5*4<1371 and 1337+4*5<1371,'high point')
    return dict(lift=give,positions=cum,hop=climb,fromH=table,reset=back,earlyV=late,lateEast=lateEast,newV=new)


def turnsSK():
    old=cert('arbor6')['returns']
    need(old['station']['rows']==214021 and old['station']['X']<=2104 and old['station']['margin']>0,'early reload')
    # Until 126 the H integer clock is shifted by at least four; cannot
    # have more car grants than in the old (unconditional) proof.
    need(121+8>126,'no early supply')
    west=old['western']
    need(west['new']<1304000 and west['sprint']<1371 and west['V']<1304000,'short corridor')
    early=old['low']['paid']
    later=[[d+5,*rest]for d,*rest in early]
    need(len(early)==9 and all(n==188-t and max(u,v)<1371 and g+3+5*n==u
            for t,g,n,u,v in later),'loop prefix')
    need(80+189+21==261+1+28,'accounting')
    # First 6c, upstairs, east-to-6b, west-side exit. The quoted prices
    # exclude the last exit's transition and include all preceding ones.
    def fee(p,a=21,w=8):return [p,p+a,p+1,p+w]
    p=106; turn=p+157+1
    costs={
      'coldA':[165+32+80,232+32+80,165+32+81,192+32+80],
      'coldB':[148+32+80,232+32+80,148+32+81,192+32+80],
      'hotA':[171+31+80,233+31+80,171+31+81,197+28+80],
      'early':[153+29+80,235+29+80,153+29+81,197+28+80],
      'live':[158+28+80,236+28+80,158+28+81,197+28+80],
      'lateHot':[188+1+80,223+(188-147)+80,188+1+81,197+28+80],
      'late':fee(225+80+22),
      'station':fee(180+80+26,29+29,18),
      's0far':fee(165+157+1),
      's0long':fee(151+157+15),
      's0short':fee(151+157+1,6+29),
      'turn6a':fee(turn+22,80-22,40-22),
      'otherStation':fee(127+157+26,5+29),
      'armed6a':fee(146+157+1+6,40-6),
      'fourth':fee(151+40+4*37,15),
      'fifth':fee(105+40+5*37,15)}
    # A reset of 6c, or fresh V in the second 6b, cannot inherit a
    # warm unspent pointer. For hot reentry price *at least* eight
    # actual reads before the first useful V displacement.
    small=[219-135,220-119,223-147+8,223-150+8]
    # After a <=126 low restart we cannot reuse a high-respawn rate.
    other=waveZ(1180,24,4001)[-1]
    need(other<1304000 and 1129<1180 and 1158<1180,'24 still low')
    # Earliest first-6b restart 105+26=131; excludes V even if the first
    # six moves could be made at the high ordinary rate.
    six=2016+6*(7+math.ceil((325+6*41)*1.48/59))
    need(six<2212 and 131+7==138,'fresh V')
    coldReset=[26+25+29,26+33+21,22+26+29+29]
    sWest=[191-135,191-119,197-150,197-147,26+22+8,22+26]
    need(min(small+coldReset)>=80 and min(sWest)>=40 and 26+33+21>=60 and 26+5+29>=60,'resale')
    mins=[min(c)for c in zip(*costs.values())]
    need(mins==[260,344,261,304]and min(a[0]for a in list(costs.values())[6:])>=286,'loop')
    return dict(grid=costs,minima=mins,pricing=later,low=small+coldReset,west=sWest,low24=other,freshX=six)


def check():
    clock=calendarSK()
    returns=turnsSK()
    q=cert("strake6a")
    need(clock==q["clock"] and returns==q["returns"],"price from motion")
    return returns["minima"],clock["fromH"]
