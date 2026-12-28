# spindle · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Spindle.lean](Spindle.lean)

- [back.py](#src-back-py)
- [check.py](#src-check-py)
- [model.py](#src-model-py)
- [proof.py](#src-proof-py)
- [sections.py](#src-sections-py)
- [west.py](#src-west-py)

<a id="src-back-py"></a>
## back.py

[回到本节](README.md)

~~~~~~python
"""Independent inverse threshold verifier. Index by remaining cost,
not by a forward history. Charges are unrestricted here as in Lean."""
from model import need

def undo(n,target):
    if n=='9b':
        if target<=2126000:target=min(target,2118000)
        if target<=2093000:target=min(target,2078000)
    if n=='9' and target<=2022000:target=min(target,2014000)
    return target

def barrier(n,v,speed):
    # Earliest altitude whose optimistically raised post-state can
    # satisfy v. Invert contact, primary, slats, then old contact.
    t=undo(n,v)-speed
    pools={'7':[1480,1488],'8':[1680,1704,1720,1792],
           '9':[1928,2048],'9b':[2040,2088,2104,2128,2160]}
    candidates=[t]
    for y in pools[n]:
        if t<=1000*y+2000:
            candidates.extend((max(t-1000,1000*y-19000),max(t-7000,1000*y-7000)))
    z=undo(n,min(candidates))
    if n=='8' and z<=1688000:return 1
    return max(z,1)

def invert(n,deadline,wins,fall=(),pier=None):
    fees={}
    for i in range(deadline,-1,-1):
        row=[wins]*12
        if i<deadline:
            follow=fees[i+1]
            for j in range(12):
                rate=4001 if j<10 else (3170 if n=='8' else 3000)
                row[j]=min(row[j],barrier(n,follow[min(j+1,11)],rate))
            if n=='9b' or i>=11:row[11]=min(row[11],barrier(n,follow[0],0))
        if pier and i>=34:
            for age,v in enumerate(pier[i]):
                if v<=2063000:row[age]=min(row[age],v)
        for date,q in fall:
            if i>=date:need(q<min(row),('alarm overtakes bound',n,i,q))
        fees[i]=row
    return fees

def independent(tab):
    r7=invert('7',54,1667000,[(12,1489000),(30,1561000)])
    r8=invert('8',27,1808000,[(18,1745000)])
    r9=invert('9',33,2048000)
    rB=invert('9b',58,2187000)
    linked=invert('9',58,10**9,pier=rB)
    gaps=[];pairs=[]
    for name,f,a in [('7',r7,tab[0]),('8',r8,tab[1]),('9',r9,tab[2]),
                     ('9b',rB,tab[3]),('9-9b',linked,tab[2])]:
        vals=[]
        for i,l in f.items():
            for j,floor in enumerate(l):
                if not a[i][j]:continue
                need(a[i][j]<floor,('crossed',name,i,j,a[i][j],floor))
                vals.append(floor-a[i][j])
        gaps.append([name,len(vals),min(vals),f[0][11]])
    for t in range(34,59):
        for age in range(12):
            bidder=min(tab[2][t][age],2063000)
            pairs.append([t,age,bidder,rB[t][age],rB[t][age]-bidder])
    need(len(pairs)==300 and min(p[-1] for p in pairs)>0,'dock')
    return dict(states=gaps,dockRows=pairs,closest=min(pairs,key=lambda p:p[-1]))
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Public offline C# replays + admission/terrain checks + two time DPs.
No connection to the live game.  Default is read-only."""
from sections import *
import proof,back,west,argparse
from films import START,EXE,rows_from_receipt,runs,wslpath,join,sim

def controls(tab):
    D=ROOT/'fork1/race_resume'
    z=read(D/'result.json'); movie=ROOT/z['source']
    need([z[x]for x in ('map','side','slot','valid','completed','recorded_from_start','native_ticks_100ns')]==
         ['Celeste/1-ForsakenCity','A',14,True,True,True,490790000],'wrong upper')
    words=rows_from_receipt(movie); west=P/'landmarks/westdoor.json'
    a=read(west);b=sim.compress(sim.expand(a['inputs'])[:a['localRawConsumed']])
    echo=read(P/'eastmerge/certificate.json')['controls']['inputsFrom9b'][2]
    ps=[join(words),join(words[:14],enter_after_last=True)+b+['40'],
        join(words[:14],enter_after_last=True)+echo+join(words[15:])]
    east,other,via=runs([dict(inputs=p,stop_on_room=False,time=True,track=['ZipMover','FallingBlock'])for p in ps])
    need(east['stop']=='cutscene' and east['events'][-1][1:]==['cutscene','end_city'] and
         east['time']==2887*170000 and other['time']==2126*170000 and other['room']=='10','bad films')
    f0=read(START)['frame']
    need(via['stop']=='cutscene' and via['events'][-1][1:]==['cutscene','end_city'] and
         via['time']==3363*170000,'seamed western witness')
    order=[[n,via['times'][f-1-f0]//170000,*via['frames'][f-1-f0][1:3]]
           for f,k,n in via['events'] if k=='entered' and n in ('9b','10','10a')]
    need([x[:2]for x in order]==[['9b',1968],['10',2126],['9b',2205],['10a',2548]] and
         order[1][3]==-2197 and order[2][3]==-2180,'western entry heights')
    marks={n:[f,east['times'][f-1-f0]//170000]for f,k,n in east['events']if k=='entered'}
    path=['7','8','8b','9','9b','10a']
    need([marks[n][1]for n in path]==[1438,1572,1710,1837,1968,2072],'entry charge')
    # At each paid row through the certified short horizons, read the
    # actual integer Actor position and movement remainder. Local starts
    # are the recorded states; verify against the uninterrupted film.
    queue=[];memo=[];entry={};probes=[]
    for n,limit,idx in [('7',54,0),('8',27,1),('8b',35,-1),('9',58,2),('9b',25,-1)]:
        slot=D/(n+'.state')
        state=read(slot);f,price=marks[n]
        p=next(e['f'] for e in state['entities'] if e['type']=='Celeste.Player')
        need(f==state['frame'] and p['Position']==east['frames'][f-f0-1][1:3] and
             p['movementCounter']==[0,0] and p['lastLiftSpeed'][1]==p['currentLiftSpeed'][1]==0,'entry drift')
        entry[n]=[f,price,*p['Position'],*p['Speed'],p['dashCooldownTimer']]
        raw=sim.expand(read(D/(n+'.plan'))['inputs'])
        queue.append(dict(state=wslpath(slot)));memo.append(None)
        qs=[];mm=[]
        for j in range(1,len(raw)+1):
            k=f+j-f0-1
            if east['times'][k]==east['times'][k-1]:continue
            t=east['times'][k]//170000-price
            if t>limit and not (n=='9' and 2978<=f+j<=2985):continue
            qs.append(dict(inputs=sim.compress(raw[:j]),rows='last',player=True,time=True,stop_on_room=False))
            mm.append([n,t,k,idx])
        queue.append(dict(batch=qs));memo.append(mm)
    age={n:11 for n in path};tight={};witness=[];total=0
    for ms,g in zip(memo,runs(queue),strict=True):
        if not ms:continue
        for (n,t,k,i),a in zip(ms,g['results'],strict=True):
            need(a['ok'] and not a['warnings'] and a['time']==t*170000 and a['frames'][-1]==east['frames'][k],
                 ('inconsistent room word',n,t))
            p=a['player'];x,y=p['Position'];u,v=p['movementCounter'];f=f0+k+1
            if t>58 and i==2:
                if 3445<=x<=3475:witness.append([n,t,x,y])
                continue
            age[n]=0 if p['dashCooldownTimer']==.2 and p['StateMachine.State']==2 else min(11,age[n]+1)
            if i>=0:
                H=-1000*y-2000*min(Q(v),0)
                left=tab[i][t][age[n]]-H
                need(left>=0,('past upper frontier',f,n,x,y,v,age[n]))
                tight[n]=min(tight.get(n,10**9),math.floor(left))
            if n=='8b' and 3093<=x<=3107:witness.append([n,t,x,y])
            total+=1
    need({m[0]for m in witness}=={'8b','9'} and all(
         y>=-1794 if n=='8b' else y<=-2048 for n,t,x,y in witness),'positive sections')
    movers={}
    for name,rows in east['tracked'].items():
        n=name.split('@')[1].split('#')[0]
        if n not in entry:continue
        first=next((g for g in rows if g[1:]!=rows[0][1:]),None)
        if first:need(first[0]>marks[n][0],'armed at camera')
        movers[name]=[rows[0],first]
    need([movers[k][1][0]for k in ['Celeste.ZipMover@8b#0','Celeste.ZipMover@8b#5',
            'Celeste.ZipMover@9#4']]==[2802,2815,2948],'different motor clocks')
    return dict(source=sh(movie),state=sh(START),fork=sh(west),exe=sh(EXE),official=sh(D/'result.json'),
          arrivals=entry,firstMotion=movers,sections=witness,controllerSamples=total,minimumMargins=tight,
          westThenEast=order)

def free(n,h):
    # Allow maximum-speed rise even on requests and ground contact.
    v=[1000*h]
    while v[-1]<1000*stop[n]:
        v.append(cart(n,pre(n,v[-1])+4001))
    return v

def independent_prices(q,kernel,topo):
    peak9=free('9',1928);peakB=free('9b',2063)
    need(len(peak9)-1>=20 and len(peakB)-1>=18,'reload gap')
    # Opening 8b: earliest drop, double carrier, final lease.
    v=-1803000;down=[v]
    for _ in range(10):
        w=v
        for floor in (-1872,-1808,-1792,-1760,-1752):
            if v>=(floor-3)*1000:w=max(w,min(v+3000,(floor+1)*1000))
        v=w+4001;down.append(v)
    k=next(i for i,h in enumerate(down) if h>=-1760000)
    notch=next(i for i,h in enumerate(down) if h>=-1794000)
    need(k>=10 and notch>=3,'early drop')
    reach=[]
    for n in range(10,28):
        reach.append(max(1766+3*(r-10)+5*(n-r+1)+3*max(0,n-13)for r in range(10,n+1)))
    need(max(reach)<1899 and 1813+10*5+max(q['rail'][s][12]for s in ['48','56'])<1899,
         'fast lease')
    prev=read(P/'ridge/certificate.json')['bill']
    pg=read(P/'passgraph/certificate.json')['bill']
    need(prev['fromFirstE']==345 and prev['fromFirstENo11z']==382 and prev['upper']==2887 and
         pg['startTo6']==454 and kernel['cells']==2412 and topo['firstNine']==490,'basis')
    through=59+2*(40-2)
    need(min(37*4,(34+28)+76,(20+18+28)+76)>=through,'shortcut')
    elapsed=pg['startTo6']+topo['firstNine']+through
    term=min(prev['fromFirstENo11z'],74+prev['fromFirstE'])
    lower=elapsed+term
    need(lower==1461,'cost update')
    return dict(free9=peak9,freeB=peakB,fall=down,lateCar=reach,
        bill=dict(startTo6=454,first9=490,coil=through,firstFork=elapsed,remaining=term,
              lower=lower,lowerMs=17*lower,upper=prev['upper']))

def price_ablation(tab):
    # Correct date but separately re-optimised cooldown, measured in the
    # *same* permissive model, never a legal controller claim.
    def cross(unrelatedX,unrelatedAge):
        a={(11,1):1913000};b={}
        for t in range(61):
            if t>=34:
                for (j,_),h in a.items():
                    v=2063000 if unrelatedX else min(2063000,h)
                    for i in (range(12) if unrelatedAge else (j,)):put(b,(i,1),v)
            if max(b.values(),default=0)>=2187000:return t
            a=step('9',t+1,a,anycharge=True)
            b=step('9b',t+1,b,delay=0,anycharge=True)
    return [[int(y),int(d),cross(y,d)]for y,d in itertools.product([False,True],repeat=2)]

def challenge(r,F,k,pre):
    from copy import deepcopy
    denied=[]
    def require(label,fn,expected):
        try:fn()
        except ValueError as e:
            need(expected in str(e),('unexpected guard',label,str(e)))
            denied.append([label,str(e)[:95]])
        else:raise ValueError('no detection: '+label)
    # Deliberately change only in-memory copies. Nothing in the game,
    # the source map, or any parent certificate is patched.
    for x,y in [(3000,-1944),(3008,-1760),(3096,-1808),(3872,-2048)]:
        require(f'remove {x},{y}',lambda:scan(r,F-{(x//8,y//8)},k),'curtain')
    for x,y in [(3312,-2016),(3600,-2104)]:
        require(f'add {x},{y}',lambda:scan(r,F|{(x//8,y//8)},k),'cart clearance')
    g=deepcopy(k);g['projection']['7'].append('9b')
    require('7 to 9b',lambda:routes(g,pre),'unexpected branch')
    h=proof.calc();h[2][34][10]=2057996
    require('upper at the wrong phase',lambda:back.independent(h),'crossed')
    print('negative guards:',[x[0] for x in denied],flush=True)

def run(write=False,test=False):
    r,F,k,pg,src=inputs()
    geo=scan(r,F,k);tim=clocks(k);branches=routes(k,pg)
    wb=west.cost(r,F,k,tim['dt'],test)
    tab=proof.calc();inv=back.independent(tab)
    variants=price_ablation(tab);need(variants[0][-1]==59 and variants[-1][-1]==56,'unglued')
    print('reverse',inv['states'],'closest',inv['closest'],'ablation',variants,flush=True)
    if test:challenge(r,F,k,pg)
    ok=controls(tab);print('chapter control',ok['sections'],ok['controllerSamples'],flush=True)
    lean=proof.check(tab,write)
    fees=independent_prices(tim,lean,branches)
    fees['bill']['ifWestFirst']=fees['bill']['firstFork']+min(wb['viaNoTapeOrTape'])
    need(fees['bill']['ifWestFirst']==1572,'west total')
    assets={n:sh(P/n/'certificate.json')for n in ['passgraph','landmarks','ridge','returngate','bubblegate','eastmerge']}
    logged=dict(parents=assets,sources=src,sections=geo,timing=tim,paths=branches,
         audit=inv,calendarPeaks=[[max(a) for a in l]for l in tab],ablation=variants,
         controls=ok,kernel=lean,westFirst=wb,**fees,liveAdvanced=False)
    dest=HERE/'certificate.json'
    if write:dest.write_bytes((json.dumps(logged,indent=1)+'\n').encode('utf8'))
    need(read(dest)==logged,'receipt changed')
    print('whole',fees['bill'])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['write','challenge']:p.add_argument('--'+k,action='store_true')
    args=p.parse_args();run(args.write,args.challenge)
~~~~~~

<a id="src-model-py"></a>
## model.py

[回到本节](README.md)

~~~~~~python
"""Generous potential upper bounds on the next vertical rise.
H = -foot - 2*min(rY,0). Unit: 1/1000 pixel, larger is higher.
This is an action cover, not a model for generating winning inputs.
"""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent; P=HERE.parent
sys.path.insert(0,str(P/'passgraph'))
from export import read,sh,ROOT,atlas,box,need

bars={'7':(1480,1488),'8':(1680,1704,1720,1792),
      '9':(1928,2048),'9b':(2040,2088,2104,2128,2160)}
stock={'7':1593,'8':9999,'9':2049,'9b':2161}
start={'7':1461,'8':1681,'9':1913,'9b':2063}
stop={'7':1667,'8':1808,'9':2048,'9b':2187}
slow={'7':3000,'8':3170,'9':3000,'9b':3000}

def cart(n,h):
    if n=='9' and h>=2014000:return max(h,2022000)
    if n=='9b':
        if h>=2118000:return max(h,2126000)
        if h>=2078000:return max(h,2093000)
    return h

def pre(n,h):
    h=cart(n,h)
    if n=='8':h=max(h,1688000) # spring
    z=h
    for s in bars[n]:
        if h>=(s-19)*1000:z=max(z,min(h+1000,(s+2)*1000))
        if h>=(s-7)*1000:z=max(z,min(h+7000,(s+2)*1000))
    return z

def put(row,key,h):
    row[key]=max(h,row.get(key,0))

def step(n,t,row,hot=False,delay=11,wake=(),anycharge=False):
    out={}
    for (age,c),hh in row.items():
        x=cart(n,hh)
        for j,k in [(0,x)]+([(1,min(x,stock[n]*1000))] if not c and age>=5 else []):
            supply=bool(c or j or anycharge)
            z=pre(n,k)
            v=5000 if hot else (4001 if age<10 else slow[n])
            put(out,(min(age+1,11),int(supply)),cart(n,z+v))
            if supply and age==11 and t>delay:put(out,(0,0),cart(n,z))
    for release,alt in wake:
        if t>=release:
            for a in range(12):put(out,(a,1),alt)
    return out

def solo(n,hot=False,delay=11,origin=None,anycharge=False):
    if origin is None:origin=start[n]
    locks={'7':[(1478,1489),(1550,1561)],'8':[(1734,1745)]}.get(n,[])
    # An early activation cannot move a falling block during its first
    # .2 wait. Charge only 8 reads, make any later contact free.
    row={(11,1):origin*1000}; layers=[row];wake=[]
    for t in range(101):
        peak=max(row.values())
        for sensor,post in locks:
            if peak>=sensor*1000 and not any(h==post*1000 for _,h in wake):wake.append((t+8,post*1000))
        if peak>=stop[n]*1000:break
        row=step(n,t+1,row,hot,delay,wake,anycharge)
        layers.append(row)
    need(t<100,'unreached')
    return dict(body=t,paid=t+38,peaks=[max(r.values())for r in layers],
                wake=wake,counts=[len(r)for r in layers],layers=layers)

def join9(unbound=False,delay=11,origin=1913,anycharge=False):
    # Keep the same dash age on a side transition.  The transition
    # clears the remainder but does not increase H or consume cooldown.
    # Since the upper sill must have been reached once, the 9 half
    # also has the earliest cost supplied by solo(). Old heights need
    # not still be attainable at the date of crossing.
    first=solo('9',delay=delay,origin=origin,anycharge=anycharge)['body']
    a={(11,1):origin*1000};b={};log=[];sides=[];layers=[]
    for t in range(93):
        if t>=first:
            for (age,c),h in a.items():
                v=2063000 if unbound else min(h,2063000)
                put(b,(age,1),v)
                if unbound:put(b,(0,1),v)
                sides.append((t,age,v))
        log.append([t,max(a.values()),max(b.values(),default=0)])
        layers.append((a,b))
        if log[-1][2]>=2187000:break
        a=step('9',t+1,a,delay=delay,anycharge=anycharge)
        b=step('9b',t+1,b,delay=0,anycharge=anycharge)
    need(t<92,'no door')
    return dict(body=t,paid=t+2*38,peaks=log,initial=first,
                handoffs=len(sides),layers=layers)

if __name__=='__main__':
    for n in ('7','8','9','9b'):
        for hot in ([False,True] if n=='7' else [False]):
            a=solo(n,hot=hot)
            print(n,'hot',hot,a['body'],a['paid'],a['wake'],a['peaks'][-4:])
    for opts in [{},{'unbound':True},{'anycharge':True}]:
        x=join9(**opts)
        print(opts,x['body'],x['paid'],x['initial'],x['peaks'][-2:])
~~~~~~

<a id="src-proof-py"></a>
## proof.py

[回到本节](README.md)

~~~~~~python
"""Machine-check a one-sided proof using the broad ALL-CHARGED
version of model.py, independent of any assumed recharge surface."""
from model import *
import tempfile,json,subprocess,os

def project(layer):
    return [max(layer.get((i,0),0),layer.get((i,1),0)) for i in range(12)]

def calc():
    r7=solo('7',anycharge=True)
    r8=solo('8',anycharge=True)
    j=join9(anycharge=True)
    need((r7['wake'],r8['wake'])==([(12,1489000),(30,1561000)],[(18,1745000)]),'alarms')
    need((r7['body'],r8['body'],j['initial'],j['body'])==(55,28,34,59),'rise calendar')
    tables=[[project(l) for l in z['layers'][:-1]]for z in (r7,r8)]+[
            [project(l[i]) for l in j['layers'][:-1]] for i in (0,1)]
    k=[max(q[-1]) for q in tables]
    need(k[2]<2187000 and k[3]==2186006,'joint upper drift')
    return tables

def literal(tables):
    rows=[]
    for i,(r,data) in enumerate(zip(['city7','city8','car9','exit9'],tables,strict=True)):
        table=',\n  '.join(json.dumps(x,separators=(',',':'))for x in data)
        rows.append(f'def {r} : Rows := [\n  {table}]\n'
                    f'theorem {r}Edges : test {i} {r} {len(data)-1} = true := by decide\n')
    rows.append("""theorem firstRock : before city7 4 1478000 = true := by decide
theorem nextRock : before city7 22 1550000 = true := by decide
theorem thirdRock : before city8 10 1734000 = true := by decide
theorem east7 : before city7 55 1667000 = true := by decide
theorem east8 : before city8 28 1808000 = true := by decide
theorem ridge9 : before car9 34 2048000 = true := by decide
theorem firstSplit : before exit9 59 2187000 = true := by decide
theorem seven {t a h : Nat} (path : Run 0 (init 1461000) t a h) (fin : 1667000 ≤ h) :
    55 ≤ t := by
  by_cases k : t ≤ 54
  · exact lower east7 (firstBound city7Edges (by decide) path k) fin
  · omega
theorem eight {t a h : Nat} (path : Run 1 (init 1681000) t a h) (fin : 1808000 ≤ h) :
    28 ≤ t := by
  by_cases k : t ≤ 27
  · exact lower east8 (firstBound city8Edges (by decide) path k) fin
  · omega
theorem high {t a h : Nat} (path : Run 2 (init 1913000) t a h) (fin : 2048000 ≤ h) :
    34 ≤ t := by
  by_cases k : t ≤ 33
  · exact lower ridge9 (firstBound car9Edges (by decide) path (by omega)) fin
  · omega
-- Keep both the HEIGHT and the AGE at the side interface.
theorem sideCells : (List.range 59).all (fun t => (List.range 12).all fun a =>
    if 34 ≤ t then decide (min 2063000 (cell car9 t a) ≤ cell exit9 t a)
    else true) = true := by decide
def dock (t a h : Nat) : Prop :=
  34 ≤ t ∧ ∃ b, Run 2 (init 1913000) t a b ∧ h ≤ b ∧ h ≤ 2063000
theorem joint {t a h : Nat} (path : Run 3 dock t a h) (fin : 2187000 ≤ h) :
    59 ≤ t := by
  by_cases k : t ≤ 58
  · have transfer : ∀ i j x, i ≤ 58 → j < 12 → dock i j x → x ≤ cell exit9 i j := by
      intro i j x date mask d
      obtain ⟨p,b,w,u,v⟩ := d
      have z := (firstBound car9Edges (by decide) w date).2.2
      have e := List.all_eq_true.mp (List.all_eq_true.mp sideCells i (List.mem_range.mpr (by omega)))
        j (List.mem_range.mpr mask)
      rw [if_pos p] at e
      have l := of_decide_eq_true e
      omega
    exact lower firstSplit (invariant exit9Edges transfer path k) fin
  · omega
#print axioms seven
#print axioms eight
#print axioms high
#print axioms joint
""")
    return '\n'.join(rows)

def check(tables,write=False):
    dest=HERE/'Spindle.lean';old=dest.read_text(encoding='utf8')
    src=old[:old.index('-- DATA')]+ '-- DATA\n'+literal(tables)+old[old.index('-- GLUE'):]
    runner=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        f=Path(d)/'Spindle.lean'; f.write_bytes(src.encode('utf8'))
        p=subprocess.run([str(runner),'-DwarningAsError=true',str(f)],capture_output=True,
                         encoding='utf8',timeout=165)
    s=p.stdout+p.stderr;print(s.strip()[:1800],flush=True)
    need(not p.returncode and all('Spindle.'+q in s for q in ['invariant','seven','eight','joint','high','chapter',
         'low9','up9','firstW','replaceW'])
         and not any(q in s for q in ['sorryAx','Lean.ofReduceBool']),'kernel failure')
    if write:dest.write_bytes(src.encode('utf8'))
    need(src==dest.read_text(encoding='utf8'),'kernel table drift')
    return dict(sha=sh(dest),cells=sum(len(q)*12 for q in tables))

if __name__=='__main__':print(check(calc(),'--write'in sys.argv))
~~~~~~

<a id="src-sections-py"></a>
## sections.py

[回到本节](README.md)

~~~~~~python
"""Directed cuts, terrain apertures and leases used by the middle chain.
Pixels are read from the reconstructed solid grid, not from a screenshot.
"""
from model import *
from fractions import Fraction as Q
import itertools,json,math,struct,subprocess
from interface import KB,sources

def inputs():
    m,r,attrs,F=atlas()
    pre=read(P/'passgraph/certificate.json')
    k=read(P/'landmarks/certificate.json')
    need(sources(k,r,F,attrs,m)==pre['native'],'map or source drift')
    code={
        'Level':['player.Right > (float)bounds.Right','player.Right = bounds.Right;',
          'player.Top >= (float)bounds.Top && player.Bottom < (float)bounds.Bottom',
          'player.Top = bounds.Top - 24;','player.Top > (float)(bounds.Bottom + 4)',
          'player.Center - Vector2.UnitY * 12f','player.BeforeSideTransition();',
          'player.Center + Vector2.UnitX * 8f','Session.LevelData.Spawns.ClosestTo(to)'],
        'Player':['dashCooldownTimer = 0.2f;','wallSpeedRetentionTimer > 0f',
          'Speed.Y = -160f;', 'liftSpeed.Y = -130f;','Speed += LiftBoost;',
          'if (Speed.Y == 0f && Speed.X != 0f)','TrySquishWiggle(data, 3, 5)',
          'Position = data.TargetPosition;','climbHopSolidPosition = climbHopSolid.Position;',
          'MoveVExact(3);','Position += new Vector2(-j, -1f);','MoveVExact((int)(entity.Top - Bottom));',
          'Speed = DashDir * 160f;', 'Speed.Y *= 0.75f;', 'if (forceMoveXTimer > 0f)'],
        'Actor':['public float LiftSpeedGraceTime = 0.16f;','liftSpeedTimer -= Engine.DeltaTime;',
           'TargetPosition = targetPosition','MidpointRounding.ToEven'],
        'Solid':['entity.MoveHExact(moveH, entity.SquishCallback, this);',
           'entity.MoveVExact(moveV, entity.SquishCallback, this);','player.MoveV(1f);',
           'entity.MoveVExact(move);','entity.MoveHExact(move);','entity.LiftSpeed = LiftSpeed;'],
        'ZipMover':['yield return 0.1f;','MoveTo(vector);','yield return 0.5f;', 'if (!HasPlayerRider())'],
        'FallingBlock':['while (!Triggered && (finalBoss || !PlayerFallCheck()))','yield return 0.2f;',
           'MoveVCollideSolids(speed * Engine.DeltaTime','return HasPlayerRider();'],
        'Checkpoint':['level.AutoSave();'], 'Spikes':['new StaticMover'],
        'Spring':['player.SuperBounce(Top);'], 'JumpthruPlatform':[], 'CrumblePlatform':[],
        'FakeWall':[]}
    hashes={}
    for name,guards in code.items():
        f=KB/(name+'.cs')
        body=f.read_text(encoding='utf-8-sig')
        need(all(v in body for v in guards),(name,[v for v in guards if v not in body]))
        if name=='Player':
            seg=body[body.index('public void BeforeSideTransition'):body.index('public void BeforeDownTransition')]
            need(seg.split('{',1)[1].split('}',1)[0].strip()=='','side now changes speed')
            seg=body[body.index('public void OnTransition()'):body.index('public bool TransitionTo')]
            need('RefillDash();' in seg and 'forceMoveXTimer = 0f;' in seg and 'dashCooldownTimer' not in seg,
                 'side erases timers')
        if name in ['FallingBlock','ZipMover','Player']:need('Tags.TransitionUpdate' not in body,name)
        if name in ['Spikes','JumpthruPlatform','CrumblePlatform','FakeWall']:
            need('TriggerPlatform(' not in body,'remote trigger')
        hashes[name]=sh(f)
    return r,F,k,pre,hashes

def routes(k,pre):
    g=k['projection']; stop={'10','10a'};todo=['1']
    for n in todo:
        if n not in stop:todo.extend(j for j in g[n] if j not in todo)
    net={n:g[n] if n not in stop else [] for n in todo}
    L=pre['lowerCertificate']
    rank={n:f for n,(f,size) in L['roomRanksAndLabelCounts'].items()}
    need(set(rank)==set(net) and L['cap']==539,'incompatible paid-rank cover')
    before=lambda v:sorted([n for n in net if v in net[n]])
    cluster={'7','7a','8','8b','8z','8zb','9z','9','9b','9c'}
    incoming=sorted([n,v] for n in net.keys()-cluster for v in net[n] if v in cluster)
    need(incoming==[['6c','7'],['7z','8z']],'other hot entrance')
    rules={n:before(n) for n in ('6c','7','8','8b','9','9b','9c','10','10a')}
    need(rules['8b']==['7a','8','9','9z'] and rules['9']==['8b','9b','9c'] and
        rules['9b']==['9','9c'] and rules['9c']==['9','9b'] and
        rules['10']==rules['10a']==['9b'],'unexpected branch')
    # Retain re-entries. A reset to 1 is free, never a zero-cost
    # relocation to a late room. Eliminate only physically denied edges.
    omit=[['7a','8b'],['9z','8b'],['9','9c']]
    def reach(mask):
        h=['1']
        for a in h:h.extend(b for b in net[a] if [a,b] not in mask and b not in h)
        return h
    shores=[]
    for e in [['8','8b'],['8b','9'],['9','9b']]:
        shore=reach(omit+[e])
        need(not set(shore)&stop,'bypass at '+str(e))
        shores.append([e,sorted(shore)])
    # Last direct ancestry of the first 9.  Prefix inequality valid
    # also on an admission reached by a longer history.
    cases=[]
    def offer(a,pay):
        for n in a:cases.append([n,rank[n],pay,rank[n]+pay])
    offer(['7'],93+66+66)
    offer([n for n in rules['6c'] if n!='6b'],40+40+74+66+66)
    offer([n for n in rules['7'] if n!='6c'],40+40+40+61)
    offer([n for n in rules['8'] if n!='7'],40+40+61)
    need(all(n not in ('s1','6zb')for n,g,c,b in cases),'non-ordinary camera')
    need(sorted({n for n in rules['6c']})==['6b','7','7z','8z','8zb','s0'],'6c predecessors')
    price=min(b for n,g,c,b in cases)
    need(price==490,'earlier cross admission')
    # Shortest non-direct continuation to either fork. Distinguish a
    # mere extra door from a round-trip; do not assume no backtracking.
    seen={('9',0)};todo=[('9',0)]
    for s,i in todo:
        for v in (net[s]+['1'] if s not in stop else []):
            if [s,v] in omit:continue
            j=i+int(v!='1')
            if j>3 or (v,j) in seen:continue
            if v in stop:need(i==1 and s=='9b','short detour')
            seen.add((v,j));todo.append((v,j))
    # Permit 9 -> 1 at no door cost, then 1 -> 2. This still cannot
    # lead to a fork in the remaining two paid doors.
    need({n for n,i in seen if i==1}=={'9b','8b','1','2'},'other one-hop state')
    return dict(before=rules,incoming=incoming,forbidden=omit,shores=shores,ranks=rank,
           firstNineCandidates=cases,firstNine=price,shortHistories=sorted([n,i]for n,i in seen))

def clocks(k):
    fp=lambda a:struct.unpack('<f',struct.pack('<f',a))[0]
    dt=fp(.0166667)
    need(k['source']['unitDelta']==dt,'clock')
    out=[]
    for wait in [.1,.15,.16,.2,.5]:
        p=fp(wait);n=0
        while p>0:p=fp(p-dt);n+=1
        out.append(n)
    need(out==[6,9,10,12,30],'waits')
    for v,cap in [(160,3000),(185,3170),(240,4001),(290,5000),(40,1000)]:
        u=Q(dt)*v+Q(1,2**18);i=int(u)
        need(i+min(1,2*(u-i))<=Q(cap,1000),'rate')
    raw=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
        capture_output=True,text=True,check=True,timeout=25).stdout)
    def span(w):
        phases=[]
        for rate in [2,.5]:
            shift=[]
            for v in raw:
                if v['s']!=rate:continue
                a=w*Q(v['e'])
                if rate!=2:a=w-a
                shift.append(list(range(math.ceil(a-Q(33,64)),math.floor(a+Q(33,64))+1)))
            need(len(shift)==(31 if rate==2 else 121) and all(shift),'zip sample')
            phases+=shift+[shift[-1]]*28
        # All pairs of phases in 12 mover callbacks, even across a
        # wait; sample roundoff at a stationary position only once.
        ext=phases+phases[:13];maximum=[0]*13
        for t,L in enumerate(phases):
            for a in L:
                old={a:0}
                for d in range(1,13):
                    old={b:max(v+max(b-i,0) for i,v in old.items())for b in ext[t+d]}
                    maximum[d]=max(maximum[d],max(old.values()))
        return maximum
    bounds={str(w):span(w) for w in [48,56,64,72]}
    need(all(bounds[str(w)][1]<=3 and bounds[str(w)][12]<=33 for w in [48,56])
           and max(v[2] for v in bounds.values())<=8,'lease costs')
    return dict(dt=dt,waits=out,rail=bounds)

def scan(r,F,k):
    rooms=('6b','6c','7','7a','7z','8z','8','8b','9z','9','9b')
    rect=lambda n:[r[n][s] for s in ('x','y','width','height')]
    reg={n:rect(n) for n in rooms}
    need(reg=={'6b':[2008,-1384,320,288],'6c':[2328,-1456,320,180],'7':[2536,-1672,320,216],
        '7a':[2856,-1672,368,216],'7z':[2008,-1584,320,200],'8z':[2056,-1888,320,304],
        '8':[2696,-1856,320,180],'8b':[3016,-1904,320,180],'9z':[2696,-2048,320,192],
        '9':[3240,-2088,320,180],'9b':[3560,-2192,320,180]},'map edges')
    need(all(r[n]['y']+r[n]['height']<=r[p]['y']+6 for p,n in [('6c','7'),('7z','8z')]),
         'up reflection')
    shape={}
    for n in rooms:
        a=r[n];bits={q['type']for q in a['entities']+a['triggers']}
        need(bits <= set(('jumpThru crumbleBlock checkpoint refill spikesLeft spikesUp spikesRight '
           'spikesDown coverupWall fakeWall wire lightbeam fallingBlock dashBlock zipMover spring strawberry '
           'changeRespawnTrigger cameraTargetTrigger cameraOffsetTrigger').split()),('unpriced type',n,bits))
        shape[n]=sorted([v['type'],v['x'],v['y'],v.get('width'),v.get('height'),v.get('nodes',[])]
             for v in a['entities'] if v['type']in ('zipMover','spring','crumbleBlock','fallingBlock','jumpThru'))
    for n,s in bars.items():
        need(tuple(sorted({a[2]*-1 for a in shape[n] if a[0]=='jumpThru'}))==s,('slat mismatch',n))
        need(n=='9b' or not r[n]['triggers'],'reselect')
    def kind(n,s):
        return [a[1:] for a in shape[n] if a[0]==s]
    need(not kind('6c','zipMover') and not kind('6c','fallingBlock') and
         min(q[1] for q in kind('6c','spring'))==-1328 and
         [a[0]+a[2]+max(0,a[-1][0][0]-a[0]) for a in kind('6b','zipMover')]==[2192,2256],
         'late pusher after 6b query')
    need(not kind('7a','fallingBlock') and
         sorted([q[1]-q[-1][0][1],q[-1][0][1]] for q in kind('7a','zipMover'))==
              [[72,-1608],[72,-1600],[72,-1592]] and
         min(q[1] for q in kind('7a','jumpThru'))==-1592,'high trigger')
    need(max(max(a[0],a[-1][0][0])+a[2]for a in kind('9z','zipMover'))==2984 and
         not kind('9z','fallingBlock'),'9z east edge')
    need(kind('7','fallingBlock')==[[2688,-1512,32,24,[]],[2720,-1592,16,32,[]]] and
         kind('8','fallingBlock')==[[2808,-1800,16,56,[]]] and
         kind('9','zipMover')==[[3312,-2016,24,40,[[3448,-2016]]]] and
         kind('9b','zipMover')==[[3576,-2120,24,32,[[3640,-2120]]]] and
         kind('8b','zipMover')==[[3152,-1760,32,16,[[3152,-1808]]],
                                 [3240,-1752,48,16,[[3240,-1808]]]],'suppliers')
    need(len(shape['8b'])==2 and len(shape['7'])==4 and len(shape['8'])==9 and
         len(shape['9'])==3 and len(shape['9b'])==8 and kind('8','spring')[0][:2]==[2944,-1680],
         'new capability')
    for n in ('7','8','8b','9','9b'):
        safe={'spikesLeft','spikesUp','spikesRight','spikesDown','crumbleBlock','wire','jumpThru',
              'zipMover','fallingBlock','checkpoint','strawberry','fakeWall','spring'}
        need(all(e['type'] in safe for e in r[n]['entities']),(n,'new impulse'))
        lands=kind(n,'jumpThru')
        dz=sorted(Y-y for x,y,w,*_ in lands for X,Y,W,*_ in lands
                  if y<Y and x+w+7>=X and X+W+7>=x)
        need(dz=={'8':[40,88],'9b':[40,56]}.get(n,[]) and all(d>11+5+7 for d in dz),
             ('consecutive snap risk',n,dz))
    need(r['7']['spawns']==[[2600,-1480]] and r['8b']['spawns']==[[3024,-1808]] and
         r['9']['spawns']==[[3280,-1928],[3552,-2040]] and
         r['8']['spawns']==[[2720,-1704],[3008,-1808],[2960,-1680],[2908,-1792]],'admission')
    for n,xs,y in [('8',range(2716,2733),-1681),('9',range(3276,3301),-1913)]:
        for x in xs:
            d=lambda p:(x-p[0])**2+(y-p[1])**2
            a=r[n]['spawns']
            need(all(d(a[0])<d(p) for p in a[1:]),'spawn')
    bounds=k['conditionedRoof']
    for n,xs,base in [('6c',[[2596,2612]],-1459),('7',[[2716,2732]],-1675),('8b',[[3276,3300]],-1913)]:
        need(bounds[n]['ok'] and bounds[n]['upFloorXRanges']==xs and bounds[n]['minUpFoot']==base,
             'reprice aperture')
    def clear(x,y,h=6):return not box(x-4,y-h,8,h)&F
    # 3008..3031 is filled below the entry lip. All approaches to
    # the rising hole beyond it have to pass under the 3096 tooth.
    walls=[[3000,-2056,24,216],[3008,-1808,24,152],[3096,-1896,8,96],
           [3544,-1944,16,64],[3872,-2128,16,144]]
    need(all(box(*w)<=F for w in walls),'curtain missing')
    need(all(not clear(x,f)for x in range(3093,3108) for f in range(-1922,-1794)),'throat')
    # A lower side approach at X=3013 has already crossed the old
    # portal. The greatest vertical cost after its main X sweep is 5.
    need(all(not clear(x,f)for x in range(3013,3036)for f in range(-1807,-1657)),
         'low entry')
    support=sorted({y for y in range(-1807,-1756) for x in range(3020,3333)
           if clear(x,y) and not clear(x,y+1)})
    need(support==[-1792],'new descending snap')
    # The 9 side outlet is reached only in the UPPER open band.
    ranges=[[3445,3560,-2039,-2019],[3445,3475,-2047,-2019],[3541,3571,-2112,-2059],
            [3541,3571,-2039,-1885],[3869,3876,-2080,-2000]]
    for lo,hi,a,b in ranges:
        need(hi-lo+1>5 and all(not clear(x,y) for x in range(lo,hi+1) for y in range(a,b+1)),
             ('corridor reopened',lo,a))
    # Near 9's first downward crossing, all candidates with a map
    # below really leave: no rejection at the four-pixel lower probe.
    exits=[]
    for x in range(3244,3336):
        for y in range(-1907,-1899):
            for h in (6,11):
                if not clear(x,y,h):continue
                need(clear(x,y+4,h) and -1904<=y-h/2+12<-1724 and
                     3276<=x<=3300,'bottom wedge')
                exits.append([x,y,h])
    need(len(exits)>0,'no real down poses')
    # Upper 8, upper 9 and vertical passage between 9's low and high
    # wings: inspect the free core in real coordinates.
    need(all(not clear(x,f) for x in range(3013,3036) for f in range(-1860,-1834)),
         'upper side outside the 8b entry')
    need(all(not clear(x,y) for x in range(3576,3580)
         for y in range(-2135,-2129)),'rear roof changed')
    # A right-going shove toward either wall is collision-free here.
    # For 9b the left end is NOT empty. The short westbound return
    # stroke is excluded by the elapsed phase bound, not by geometry.
    paths=[[3304,-2024,176,64],[3576,-2128,96,40]]
    need(all(not box(*p)&F for p in paths) and
         box(3568,-2128,8,40)&F=={(446,k)for k in range(-264,-261)},'cart clearance')
    need(kind('9b','crumbleBlock')==[[3600,-2136,8,None,[]]],'extra collision on rail')
    return dict(rooms=reg,facts=shape,walls=walls,confinement=ranges,downProbes=len(exits),
          dropSurfaces=support,rails=paths)
~~~~~~

<a id="src-west-py"></a>
## west.py

[回到本节](README.md)

~~~~~~python
"""Price the W-first case at the fork, not just after its last E.
No W history is assumed to have a match.  For the substitution test the
full EastMerge relation is an explicit precondition, never inferred here.
"""
from sections import *

def routes_w(b):
    graph=b['cut']['adj']
    need(b['cut']['required'][0]==['9b','10a'],'lost required E')
    # Histories ending in their first E, allowed to reset freely to 1.
    todo=[('10',0)]; short=[]
    for n,d in todo:
        for target in graph[n]:
            j=d+int(target!='1')
            if j>2:continue
            if target=='10a':
                short.append([n,j])
            elif (target,j) not in todo:todo.append((target,j))
    need(short==[['9b',2]] and '9b' in graph['10'] and '9b' not in graph['1'],
         'cheaper W-E trace')
    need('11z' not in graph['10']+graph['1'] and '11z' not in
         {x for x,i in todo if i<2},'early tape')
    return sorted([n,d] for n,d in todo)

def passage(F):
    # Shafts are checked in physical positions, NOT center-on-top keys.
    need(not box(3576,-2224,40,40)&F and
        box(3568,-2208,8,24)<=F and box(3616,-2208,8,24)<=F,'10 shaft')
    need(all(box(x-4,y-6,8,6)&F for x in range(3613,3620)
          for y in range(-2196,-2122)),'9b curtain')
    needs=set()
    for x in range(3540,3620):
        for h in (6,11):
            for f in range(-2200,-2119):
                a=box(x-4,f-h,8,h)
                if not a&F and box(x-4,f-h+1,8,h)&F:needs.add(f)
    need(needs=={-2176,-2136},'9b snap')
    return sorted(needs)

def fall10(dt):
    # Bound only the suffix strictly BELOW the slat.  If there was a
    # visit above, even allow a bonk/reset at the very first body read.
    limits=[]
    for initial,first in [(105,0),(0,1)]:
        u=Q(0);row=[]
        for i in range(1,12):
            vy=max(0,Q(15001,1000)*(i-first)-initial)
            u+=vy*Q(dt)+Q(1,2**18)
            row.append(math.ceil(1000*u))
        limits.append(row)
    need(limits[0][-1]<=2502 and limits[1][-1]<=13752,'10 early')
    return limits

def dive9(support):
    d=[-2180000]
    for _ in range(14):
        v=d[-1];w=v
        for f in support+[-2120]:
            if v>=1000*(f-3):w=max(w,min(v+3000,1000*(f+1)))
        d.append(w+4001)
    # Full 5, even allowing a live +130 lift on every step.
    up=[2126000]
    for _ in range(10):up.append(pre('9b',up[-1])+5000)
    need(max(d[:14])<-2122000 and max(up[:10])<2187000,'9b early')
    return d,up

def cost(r,F,k,dt,challenge=False):
    b=read(P/'bubblegate/certificate.json');e=read(P/'eastmerge/certificate.json')
    old=read(P/'returngate/certificate.json');tail=read(P/'ridge/certificate.json')['bill']
    prefix=routes_w(b);supports=passage(F)
    src=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    need(all(t in src for t in ('Speed.X = 0f;', 'varJumpSpeed = (Speed.Y = -105f);',
        'Speed.Y = Calc.Approach(Speed.Y, target, 900f * num7 * Engine.DeltaTime);',
        'Speed.Y = Calc.Approach(Speed.Y, num, 900f * Engine.DeltaTime);',
        'Speed.Y *= 0.2f;', 'Speed.Y = Math.Min(Speed.Y, varJumpSpeed);')), 'gravity')
    a=r['10'];roof=k['conditionedRoof']['9b'];ret=b['tenRight']
    need([a[z] for z in ('x','y','width','height')]==[3352,-2416,320,224] and
         not a['triggers'] and roof['ok'] and roof['upFloorXRanges']==[[3580,3612],[3812,3828]]
         and roof['survivingFootAtLeast']==-2189 and roof['minUpFoot']==-2195 and
         ret['downColumns']==[[3580,3612]] and ret['firstDownFootOverrun']<=11 and
         ret['noRightSideTo10a'],'early entry changed')
    need(all(t['type']in ('wire','spikesLeft','spikesRight','jumpThru','crumbleBlock','zipMover')
             for t in a['entities']) and
         sorted([t['type'],t['x'],t['y'],t.get('width'),t.get('nodes',[])] for t in a['entities']
             if t['type'] in ('jumpThru','crumbleBlock','zipMover'))==
         [['crumbleBlock',3576,-2352,24,[]],['jumpThru',3488,-2360,32,[]],
          ['jumpThru',3576,-2208,24,[]],['zipMover',3480,-2216,48,[[3480,-2264]]]],'10 supplies')
    limits=fall10(dt);down,up=dive9(supports)
    if challenge:
        from copy import deepcopy
        g=deepcopy(b);g['cut']['adj']['10'].append('10a')
        for err,f in [('10 shaft',lambda:passage(F|{(448,-275)})),
                      ('cheaper W-E trace',lambda:routes_w(g))]:
            try:f()
            except ValueError as ex:need(err in str(ex),str(ex))
            else:raise ValueError('accepted '+err)
    gate=min((12-2)+40+(14+10-1-2)+40,3*37)
    tape=old['tape']['returnPrice']
    bids=[gate+tail['fromFirstENo11z'],2*37+tape+tail['fromFirstE']]
    discount=[ [a['x'],a['face'],a['demo'],a['early'],a['early']+1-gate] for a in e['table']]
    need({(x,f,d) for x,f,d,_,_ in discount}==
         set(itertools.product(range(3812,3829),('L','R'),(False,True))) and len(discount)==68,
         'domains changed')
    cuts=sorted({s for x,f,d,g,s in discount}); w=old['films']['west'][0][2]
    need(gate==111 and bids==[493,567] and (cuts[0],cuts[-1],w)==(1962,1977,2126),'conditional price')
    return dict(shortBeforeE=prefix,supports=supports,dropTen=limits,drop9b=down,return9b=up,
        firstWToFirstE=gate,viaNoTapeOrTape=bids,absoluteCutoff=2887-min(bids),
        conditionalOnly=['x','face','demo','direct g','first W g sufficient IF matched'],
        matchRows=discount,uniformIfMatched=max(cuts),exampleEarliestE=w+gate,
        exampleSavingIfMatched=w+gate-max(z[3]for z in discount))
~~~~~~
