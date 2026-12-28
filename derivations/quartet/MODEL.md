# quartet · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Quartet.lean](Quartet.lean)

- [archway.py](#src-archway-py)
- [bank.py](#src-bank-py)
- [bounds.py](#src-bounds-py)
- [check_quartet.py](#src-check-quartet-py)
- [entrance_check.py](#src-entrance-check-py)
- [first.py](#src-first-py)
- [quartet_film.py](#src-quartet-film-py)

<a id="src-archway-py"></a>
## archway.py

[回到本节](README.md)

~~~~~~python
"""Forward vertical and backward horizontal envelopes from a joint 4+3b
turn. Times are PAID and normalized by subtracting 82 from the sum of
both room clocks, never from the elapsed time of the latter alone."""
from bounds import *
def arch():
    j=Q('1.75002');w=Q('2.66669')
    # S>=42, Y prior to S >=90.74 - j*(S-42). Up to 8 WB steps.
    def floor(t):return Q('90.74')-(t-41)*j-8*(w-j)-E
    def decay(k):return sum((105-min(105,G*a))*L for a in range(k))
    def needBrake(m):return Q('14.9998')*m*(m+1)/2*L
    # No 4-step wall approach; and 9 or more left steps cannot
    # stay near this wall, even if turning back at full acceleration.
    short=4*170*T+E;slides=[(170*n-B*n*(n-1)/2)*L-E for n in range(9,20)]
    need(short<13 and min(slides)>Q('18.98'),'WB length')
    # To stand through G=67, crossing at 62 needs at least 4
    # deceleration updates; for G<=65, C=63 needs at least 5.
    def speedLimit(k):
        if k==0:return 0
        return min(k*G, ((1+E)/L+G*k*(k+1)/2)/k)
    a=max(speedLimit(k)for k in range(6))
    b=max(speedLimit(k)for k in range(3))
    y=[floor(64)+decay(7),floor(61),floor(62)+needBrake(4),floor(63)+needBrake(5)]
    need(all(u>Q('48.5')for u in (y[0],y[2],y[3])) and floor(60)>Q('48.5') and
      105-3*G>a and 105-4*G>b,'braking')
    # C=61 and G<=67 needs separate k=6. Even 3 decays suffice.
    need(speedLimit(6)<105-2*G and floor(61)+needBrake(3)>Q('48.5'),'61')
    # C=63 and G<=67: P<=59. A bank paying out at C+1
    # requires impact at or after 60. If only one move preceded
    # impact, cap the velocity of the preceding jump.
    need(max(speedLimit(k)for k in range(5))<105-3*G,'last jump')
    v=Q('115.50');err=Q('.001')
    # At most two right boosts since WB: additive acceleration bound.
    ordinary=-170+(59-42)*B+2*J
    mv=[((m+1)*v-m*J-B*m*(m+1)/2)*L-err for m in range(1,12)]
    need(ordinary<v and min(mv)>3 and all(v-J-d*B>0 for d in range(1,7)), 'narrow motion')
    # In a long interval the early summands may be negative. Permit
    # both signs, and use a lower bound after signed time scaling.
    need(all(u-Q('.0002')>3 for u in mv),'signed movement')
    U=Q('111.17')
    need(v-A<U and 2*U*L-err>3,'delay')
    # At 65 and 66, or before a jump on 67.
    x=Q('140.5')
    x65=x+air(U,1)
    x66=x+air(U,3)
    last=max(90,U-3*A-Q('6.6665'))+J
    x67=x66+T*last
    need(x65+T*(U-A+J)<x66 and x+air(U,4)<x67,'later jump')
    # A ground jump on 66 would need one more frame of motion:
    # the fast bank cannot release after C>=64, and with P<=58
    # a hit at 61 or later implies 3 moves before reaching the wall.
    slow65=x+90*T+E
    need(slow65+(130+126)*T<x67 and slow65+130*T<x66 and
         x+air(130,3)<x67 and x+air(130,2)<x66,'short bank')
    # Correction max 4, after 10 diagonal movements and possibly
    # an end step. Earlier attempts cannot reach even 175.5.
    d=Q('169.707')*T;tail=Q('113.14')*T
    need(x65+10*d+tail+E<Q('175.5') and x66+10*d+E<Q('175.5'),'before 78')
    c78=max(x66+10*d+tail,x67+10*d)+4+E
    need(c78<Q('180.5') and c78-4<Q('179.5'),'correction at 78')
    # Upright: neutral walljump, neutral CJ; retain the refund
    # until next room. Last movement may benefit from R.
    def drift(n):
        return (n*130-n*(n-1)//2*Q('10.8332')+2*B)*T+E
    last87=c78+drift(9)
    last88=Q('180.5')+max(drift(9),drift(10))
    need(last87<Q('193.5') and last88<Q('194.5') and
        21-8*j-E>Q('5.5') and 21-10*j-E>Q('2.5') and
        Q('47.5')-10*d-9*j-E>Q('2.5'),'roof')
    return dict(verticalLower=[math.floor(z*1000)for z in y],
        left9=math.floor(min(slides)*1000),jumpLimit=milli(v),bank=milli(U),
        before=list(map(milli,[x65,x66,x67,c78])),endpoints=list(map(milli,[last87,last88])),
        tightSlack=math.floor((Q('193.5')-last87)*1000000),
        pairs=[[169,1065],[170,1066],[171,1076]])
if __name__=='__main__':print(arch())
~~~~~~

<a id="src-bank-py"></a>
## bank.py

[回到本节](README.md)

~~~~~~python
"""Inputs from this workspace only. Replay archived proposals, not
state imports. Compare paid times at actual entered edges from the
same original chapter. Not an exhaustion of the legal input alphabet."""
import sys,os,itertools,math,json,struct,time,gzip,subprocess,hashlib
from collections import Counter
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'flume'))
from conduit import need,read,sh,ROOT,P,atlas,KB
import tracks
g=tracks.film
from upseam import REPO,compact
from oracle import keys
from concurrent.futures import ThreadPoolExecutor
H=ROOT/'host_port'
names='1 2 3 4 3b 5 6 6a'.split()
C=170000
fbase=read(g.START)['frame']
def get(name):
    return json.loads(gzip.open(H/'folios'/(name+'.gz')).read())
def archive():
    films=get('films')
    ids=sorted({tuple(v[:7])for v in films})
    need((len(films),len(ids))==(134357,40251),'input archive changed')
    bank=get('words')
    lut=[keys(i) for i in range(2048)]
    def expand(s):
        return [lut[m]for m in struct.unpack('<%dH'%(len(s)//4),bytes.fromhex(s))]
    words={}
    for u in set(itertools.chain.from_iterable(ids)):words[u]=g.sim.compress(expand(bank[u]))
    return ids,words
def req(inp):
    return dict(inputs=inp,time=True,rows='last',stop_on_room=False)
class Batch:
    def __enter__(self):
        self.proc=subprocess.Popen(['wsl.exe','--exec','env','CELESTE_SIM_MAPS='+g.wslpath(REPO/'maps'),
            g.wslpath(g.EXE),'serve','--state',g.wslpath(g.START)],stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,text=True,encoding='utf8')
        return self
    def run(self,args):
        if not args:return []
        self.proc.stdin.write(compact({'batch':args})+'\n')
        self.proc.stdin.flush()
        val=json.loads(self.proc.stdout.readline())
        need(val['ok'] and len(val['results'])==len(args),'incomplete batch')
        need(all(x['ok'] and not x['warnings'] for x in val['results']),'simulation warnings')
        return val['results']
    def __exit__(self,typ,*kw):
        self.proc.stdin.close()
        rc=self.proc.wait(timeout=15);self.proc.stdout.close()
        need(rc==0,('sim status',rc))
def data(batch,rows):
    # No estimated freezes: repeat at the actual frame for each edge.
    plans=[g.join(r,enter_after_last=True)for r in rows]
    z=batch.run([req(p)for p in plans])
    cuts=[];out=[];unique={}
    for i,(p,res) in enumerate(zip(plans,z,strict=True)):
        e=[(f-fbase,k)for f,t,k in res['events']if t=='entered']
        if [k for f,k in e[:7]]!=names[1:]:
            out.append(['other',res['stop'],res['room'],len(e)]);continue
        w=g.sim.expand(p)
        def slot(t):
            x=tuple(w[:t])
            return unique.setdefault(x,len(unique))
        here=[slot(t) for t,n in e[2:7]]
        out.append(None);cuts.append((i,here,[t for t,n in e[2:7]]))
    q=[req(g.sim.compress(k))for k in unique]
    y=[x for j in range(0,len(q),64)for x in batch.run(q[j:j+64])]
    for i,h,raw in cuts:
        v=[y[k]for k in h]
        need(all(x['stop']=='done' and x['time']%C==0 and not x['transitioning'] and x['room']==n and
           x['count']==t and [fbase+t,'entered',n]in x['events'] for x,t,n in zip(v,raw,names[3:],strict=True)),'cut')
        dates=[a['time']//C for a in v]
        out[i]=[dates,[a['frames'][-1][1:3]for a in v],raw]
    return out
def survey(first,end,workers=4):
    ids,W=archive();end=min(end,len(ids))
    st=time.monotonic();directory=D/'receipts';directory.mkdir(exist_ok=True)
    def job(k):
        data1=[]
        with Batch()as sim:
            for start in range(first+k*48,end,workers*48):
                rows=[[W[j]for j in r]for r in ids[start:min(start+48,end)]]
                rec=data(sim,rows)
                data1.extend((i,r)for i,r in enumerate(rec,start))
                if start%2400<48*workers and k==0:print(start,len(ids),round(time.monotonic()-st,2),flush=True)
        return data1
    with ThreadPoolExecutor(max_workers=workers) as e:
        result=sorted(itertools.chain.from_iterable(e.map(job,range(workers))))
    need([a for a,r in result]==list(range(first,end)),'partial invoice')
    pay=Counter(r[0][-1]-r[0][0]-160 for i,r in result if r[0]!='other')
    print('range',first,end,len(result)-sum(pay.values()),sorted(pay.items())[:15],round(time.monotonic()-st,1),flush=True)
    f=directory/f'from{first}to{end}.json.gz'
    body=compact(result).encode()
    if f.exists():need(gzip.open(f).read()==body,'replay mismatch')
    else:f.write_bytes(gzip.compress(body,mtime=0))
if __name__=='__main__':survey(*map(int,sys.argv[1:]))
~~~~~~

<a id="src-bounds-py"></a>
## bounds.py

[回到本节](README.md)

~~~~~~python
"""Fixed outer rounding, not replay-derived costs. Every conclusion here is
conditional on the scope in FAMILY.md. Positive examples are verified separately."""
from bank import *
from fractions import Fraction as Q
from functools import lru_cache
T=Q('0.01666672')
L=Q(1,60)
A=Q('4.3332')
B=Q('10.8335')
J=Q('40.0001')
G=Q('15.0001')
E=Q('.005')
half=Q(1,2)
def milli(q):
    return math.ceil(1000*q)
def speed(u,n):
    return sum(max(90,u-A*k)for k in range(1,n+1))
def air(u,n):
    return T*speed(u,n)+E
def hit(u,d):
    return next(n for n in range(1,81)if air(u,n)>=d)
def head5():
    # Last fresh jump into the low face of wall 1076 must precede
    # its release. Only the cap and earliest release are needed.
    rows=[]
    for label,e,dead,start,t,v in [
          ('left',169,22,1056,0,170+A),
          ('refund-short',169,22,1065,0,130),
          ('refund',170,20,Q('1076.5'),5,Q('170.001')),
          ('no-impulse',170,20,1070,0,90),
          ('double',171,19,Q('1076.5'),5,Q('210.001')),
          ('late',172,18,Q('1076.5'),5,Q('250.001'))]:
        # Any dash starts after movement 11. Even grant all remaining
        # moves at 240, saving only the one required launch. A delayed
        # request (or none) is also priced. The old retention at 1076
        # is charged at the first available movement, not at request.
        def x(d):
            free=d-1-t
            b=air(v,free)
            return start+b+max(0,dead-d)*T*max(240,v-A*free)+E
        m=max(x(k)for k in range(12,dead+2))
        # Delay of the sole refund: before the impulse v<=90,
        # never an advantage compared with taking it immediately.
        if label=='refund-short':
            need(90*T+air(130,10)<air(130,11)+Q('.000001'),'refund order')
        need(m<Q('1124.5')and e+dead+1>=191,('gate',label,float(m)))
        rows.append([label,e,dead,milli(m)])
    need(1065+air(130,4)<Q('1073.5') and 1066+air(130,3)<Q('1073.5')
         and 1056+4*170*T+E<Q('1073.5') and 1070+10*B*T+E<Q('1073.5'),'early face')
    need(741+4*145*T+E<Q('751.5') and 741+5*145*L-E>Q('751.5'),'slat steps')
    return rows
def classify(e,x,v,b,h):
    if x<=1056 and e>=169 and v<=170:return 'left'
    if x<=1065 and e>=169 and not h and v<=0:return 'refund-short'
    if x<=1066 and e>=170 and not h and v<=130:return 'refund'
    if x<=1070 and e>=170 and b<=0 and v<=0:return 'no-impulse'
    if x<=1076 and e>=171 and v<=130:return 'double'
    if x<=1076 and e>=172 and v<=170:return 'late'
    return None
def waveform():
    z=json.loads(subprocess.run(['pwsh','-NoProfile','-File',str(P/'gateway/zipaudit.ps1')],
       capture_output=True,text=True,encoding='utf8',timeout=40,check=True).stdout)
    m=[80*Q(t['e'])for t in z if t['s']==2]
    h=[round(x)for x in m]
    need(len(h)==31 and h[:4]==[0,0,0,1] and h[-1]==80 and
         max(abs(x-y) for x,y in zip(m,h))<Q('.49'),'ambiguous height')
    return h
def coil(h):
    # Put the passenger on a clock starting at the first trigger Z.
    def top(s):return 760+half+h[min(30,max(0,s-7))]
    # If the last propulsive interaction s<=25 then the first
    # dash-jump at d and the following regular jump at j are early.
    xmax=Q('1124.5')+(7*325-21*Q('16.6668'))*L-E
    need(xmax>Q('1156.5'),'first wall')
    early=[]
    for d in range(1,22):
        # Before movement seven: at most five hyper steps + one
        # full jump, recomputed from every possible platform touch.
        a=max(top(s)+(max(0,d+4-s)*Q('117.501')+max(0,d+5-max(d+4,s))*Q('235.001'))*T+E
            for s in range(d-1,d+6))
        early.append(milli(a))
    need(max(early)<797500,'miss low first wall')
    low=[milli(top(s)+(45-s)*Q('235.001')*T+E)for s in range(26,35)]
    # s>=35 leaves too little room to get from the moving car to
    # the second jump and then ascend to the last shelf.
    slow=Q('1163.5')+3*Q('405.001')*T+E
    late=Q('847.5')+6*Q('235.001')*T+E
    need(max(low)<871500 and slow<Q('1185.5') and late<Q('871.5'),'last drive')
    # Bound the last stored speed from BOTH sides. Last 4 unobstructed
    # moves may not have covered more than 24.5.
    v1=Q('405.001')
    m=hit(v1,29);v2=v1-A*(m+1)+J
    n=hit(v2,21)
    v3=((Q('24.5')+E)/L-6*A)/4-A+J
    far=Q('1212.5')+air(v3,15)+4
    need(m>=5 and n>=4 and v3<Q('396.8') and far<Q('1308.5'),'spring approach')
    return dict(early=early,middle=low,late=milli(late),runup=milli(slow),n=[m,n],
                speeds=list(map(milli,[v1,v2,v3])),spring15=milli(far),toSpring=46+16)
def launch():
    # One post-spring upward launch. If a wallbounce is used, even
    # allow the first spring tail movement at 170 and every residual
    # movement at 160, plus a possible rounding credit.
    fast=(10*240+11*185+170+14*160)*T+E+half
    normal=(43*105+11*80+65+50+35+20+5+10*135+15)*T+E
    need(fast<116 and normal<116,'spring to door')
    return dict(spent37=milli(fast),saved44=milli(normal),cost=[38,45])
def vent():
    # Paid reads AFTER 6 entry. A natural vertical dash ending has
    # 10 full directed steps, then -120, then at least 8 regular
    # steps to a non-rising shelf. 7 final deceleration steps cost
    # >=420 in speed sum versus a flat 105.
    def rise(t,initial,count,nudge):
        ordinary=t-12
        need(ordinary>=count+7,'tail occupancy')
        return (count*initial+(ordinary-count-7)*105+21*G+10*240+120+3*40)*T+E+nudge
    hot=rise(33,160,13,half)
    cold=rise(40,105,0,0)
    need(hot<Q('86.5') and cold<Q('86.5') and cold+half>=Q('86.5'),'need nudge check')
    # If we had lost even a 1/10 pixel, the cold branch could be
    # closed with a free half. Otherwise the pre-dash rise is on its
    # maximal lattice, so clipping resets to a discrete height.
    angles=[]
    for stop in [1086,1091]:
        for n in range(11,18):
            for k in range(1,11):
                ideal=1035+Q(7,4)*n+4*k
                bonus=stop-ideal
                if -1<=bonus<=half+E:angles.append([stop,n,k,milli(bonus)])
    worst=max(row[-1]for row in angles)
    need(worst==250 and max(cold+half-Q('.1'),cold+Q(worst,1000)+E)<Q('86.5'),'clearance')
    need(1091-(1035+18*Q(7,4)+6*4)==half,'border at n=18')
    return dict(hot33=milli(hot),cold40=milli(cold),critical=angles,
                 cold40WithRoof=milli(max(cold+half-Q('.1'),cold+Q(worst,1000)+E)),
                 cost=[34,41])
def finish():
    res=[]
    # Time zero is the first charged footing on 1120, not the
    # activation of the reverse launch. Ages are local to this cut.
    for k in [1,2]:
        until=24 if k==1 else 22
        high=(1 if k==1 else 5)*Q('52.501')*T + (10 if k==1 else 8)*Q('169.707')*T+105*T+E
        need(high<Q('31.5'),'first cap')
        v=325-A*(k-1)+J;steps=[];speeds=[];limits=[]
        for d in (77,29,128):
            n=hit(v,d);steps.append(n);speeds.append(milli(v))
            limits.append(milli(air(v,n-1)));v=v-(n+1)*A+J
        cost=until+1+sum(steps)+2
        need(cost==74 and all(d*1000>u for d,u in zip((77,29,128),limits)),'cap gap')
        res.append([k,until,milli(high),speeds,steps,limits,cost])
    return res
def table():
    h=waveform()
    return dict(keys=head5(),heights=h,coil=coil(h),spring=launch(),vent=vent(),end=finish())
if __name__=='__main__':print(table())
~~~~~~

<a id="src-check-quartet-py"></a>
## check_quartet.py

[回到本节](README.md)

~~~~~~python
"""Read-only unless --write is specified. Large replay instructions:
see README. No live game or bridge is contacted."""
import bank
from bank import *
import argparse,copy
import entrance_check,archway,first,bounds,quartet_film as film
def shape(r,F):
    for n,xx,yy in [('4',736,-552),('3b',872,-736),('5',1024,-1024),('6',1296,-1208)]:
        need([r[n]['x'],r[n]['y'],r[n]['width']]==[xx,yy,320],n+' origin')
    def solid(n,x,y):
        return ((r[n]['x']+x)//8,(r[n]['y']+y)//8)in F
    spans=[['4',64,72,96],['4',160,0,56],['4',200,0,24],
           ['3b',144,48,64],['3b',160,48,96],['3b',168,0,16],
           ['5',56,272,288],['5',136,200,216],['5',168,176,216],
           ['5',192,152,216],['6',40,88,112],['6',80,56,72],['6',160,48,72],['6',192,40,56]]
    for n,x,y,h in spans:
        need(all(solid(n,x,b)for b in range(y,h,8)),('shape',n,x,y))
    for n,x,y in [('4',168,48),('4',64,96),('3b',176,8),('3b',144,40),
               ('5',48,272),('5',136,216),('5',168,168),('5',192,144),('6',40,112)]:
        need(not solid(n,x,y),('clear',n,x,y))
    sides=[['4',816,-480,16],['3b',904,-568,32],['5',1048,-752,32],['6',1304,-1040,24]]
    for n,x,y,w in sides:
        need(any(q['type']=='jumpThru'and(q['x'],q['y'],q.get('width'))==(x,y,w)
             for q in r[n]['entities']),('slat',n))
    z,=[q for q in r['5']['entities']if q['type']=='zipMover']
    need([z[k]for k in ['x','y','width','height','nodes']]==[1128,-760,32,16,[[1128,-840]]],'lift')
    need([(q['x'],q['y'])for q in r['5']['entities']if q['type']=='spring']==[(1320,-896)],'spring')
    return dict(spans=spans,boards=sides,motor=z)
def lean():
    e=H/'toolchain/lean-4.24.0-windows/bin/lean.exe'
    z=subprocess.run([e,'-DwarningAsError=true',D/'Quartet.lean'],capture_output=True,text=True,encoding='utf8',timeout=55)
    names='rim first funnel firstDrive lateDrive wall3 charges last join equality wall noPair'.split()
    v=z.stdout.splitlines()
    need(not z.returncode and not z.stderr and len(v)==len(names) and all(l.startswith("'Quartet."+t+"'")
          for t,l in zip(names,v)) and 'sorryAx'not in z.stdout and 'ofReduceBool'not in z.stdout,('Lean',v[:2]))
    return v
def negative(r,F,h,ids,W,recs):
    tests=[]
    def deny(name,k,fn):
        try:fn()
        except ValueError as e:need(k in str(e),('wrong error',e));tests.append(name)
        else:raise ValueError(('missed',name))
    deny('first wall','shape',lambda:shape(r,F-{((1024+136)//8,(-1024+200)//8)}))
    a=copy.deepcopy(r);a['5']['entities']=[t for t in a['5']['entities']if t['type']!='spring']
    deny('lost spring','spring',lambda:shape(a,F))
    v=h[:];v[18]+=1
    deny('extra push at 18','miss low first wall',lambda:bounds.coil(v))
    v=h[:];v[21]+=1
    deny('extra push at 21','last drive',lambda:bounds.coil(v))
    deny('split the earlier prefix','false marginal',lambda:film.proveIntervals([[169,21],[170,21]],191))
    z=copy.deepcopy(recs[:1])+recs[1:];z[0][0][-1]-=1
    deny('fictitious 405','literal minima',lambda:film.checkBank(ids,W,z))
    z=copy.deepcopy(recs[:1])+recs[1:];z[0][2][2]+=1
    deny('wrong seam','misalignment',lambda:film.checkBank(ids,W,z))
    need(bounds.classify(169,1066,0,1,0)is None and bounds.classify(170,1070,0,1,0)is None and
         bounds.classify(170,1066,0,1,0)=='refund'and
         bounds.classify(169,1065,0,1,0)=='refund-short','wrong accepted class')
    return tests+['early refund at X=1066','old right refund at X=1070']
def audit():
    for m in [bank,entrance_check,bounds,archway,first,film]:
        need(Path(m.__file__).resolve().parent==D,('module identity',m.__file__))
    _,r,at,F=atlas()
    rules=shape(r,F);lemmas=lean()
    old=read(P/'flume/certificate.json')
    sources=old['mechanics']['hashes']
    need(all(sh(KB/(k+'.cs'))==v for k,v in sources.items()) and old['mechanics']['charges']==40,'engine')
    p=(KB/'Player.cs').read_text(encoding='utf8')
    cut=p[p.index('private void SuperWallJump('):p.index('private void SuperWallJump(')+680]
    need(all(e in cut for e in ['dashAttackTimer = 0f;','varJumpTimer = 0.25f;','Speed.Y = -160f;']),'wallbounce')
    a=first.pass4();b=archway.arch();c=bounds.table()
    ids,W=archive();recs=entrance_check.receipt_data()
    tab=film.checkBank(ids,W,recs)
    x=film.witnesses(ids,W,tab,c['heights'])
    need(x['root']==old['probes']['root']and x['simulator']==old['probes']['sim']
         and x['measured']==old['clocks']['upper'],'replay build')
    proof=film.proveIntervals([(169,23),(170,21),(171,20),(172,19)],191)
    landing=film.proveIntervals([(38,41),(45,34)],79)
    offsets=sorted({tuple(m['fall'])for m in x['examples']})
    need(len(offsets)==4 and all(q[0]+q[1]==191 and q[2:4]==(46,16)and q[4]+q[5]==79 and q[6]==74 for q in offsets),'controls')
    need(min(e+q+1 for n,e,q,b in c['keys'])==191 and
         [c['coil']['toSpring'],c['spring']['cost'],c['vent']['cost'],[s[-1]for s in c['end']]]==[62,[38,45],[34,41],[74,74]],'join')
    tests=negative(r,F,c['heights'],ids,W,recs)
    paths=sorted(f for f in D.rglob('*') if f.suffix in ('.py','.lean','.gz'))
    return dict(files={f.relative_to(D).as_posix():sh(f)for f in paths},old=sh(P/'flume/certificate.json'),
        banks={n:sh(H/'folios'/n)for n in ('words.gz','films.gz')},materials=sources,shape=rules,
        four=a,turn=b,later=c,entryPrice=proof,transferPrice=landing,axioms=lemmas,library=tab,
        trials=x,tests=tests,bodyConditional=406,throughCameras=566,
        universal=False,newChapterBound=False,liveInput=False)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');args=ap.parse_args()
    data=audit();path=D/'certificate.json'
    new=json.dumps(data,indent=1,ensure_ascii=False)+'\n'
    if args.write:path.write_bytes(new.encode())
    need(read(path)==json.loads(new),'changed certificate')
    print('conditional',data['bodyConditional'],'joint',data['throughCameras'],'universal',data['universal'],
          'heads',data['library']['entries'],'tests',len(data['tests']),'Lean',len(data['axioms']))
~~~~~~

<a id="src-entrance-check-py"></a>
## entrance_check.py

[回到本节](README.md)

~~~~~~python
"""Check ingress at the *true* 5 seam. Only this seam uses a finite
prefix bank; do not identify these with all reachable states."""
from bank import *
def receipt_data():
    allrows=sorted((i,z)for f in (D/'receipts').glob('from*.json.gz') for i,z in json.loads(gzip.open(f).read()))
    need([i for i,z in allrows]==list(range(40251))and all(z[0]!='other'for i,z in allrows),'incomplete receipts')
    return [r for i,r in allrows]
def gate(p):
    x,y=p['Position']
    need(y==-741 and p['Speed']==[0,-105] and p['movementCounter']==[0,0]and p['StateMachine.State']==0
        and p['Dashes']==1 and p['dashCooldownTimer']==.2 and p['varJumpSpeed']==-105
        and p['varJumpTimer']==.2 and p['jumpGraceTimer']<=0 and p['forceMoveXTimer']<=0
        and p['AutoJump']and not p['hopWaitX'] and p['Stamina']==110,'nonordinary five')
    return [x, p['wallSpeedRetained'] if p['wallSpeedRetentionTimer']>0 else 0,
          p['wallBoostDir'] if p['wallBoostTimer']>0 else 0, p['moveX'],int(p['wasDucking']),
          int(p['DashDir']==[0,-1]and p['dashAttackTimer']>0),
          int(p['DashDir'][0]!=0 and p['DashDir'][1]>0)]
def entrances(workers=5):
    ids,W=archive();R=receipt_data()
    pre={}
    for i,v in enumerate(ids):pre.setdefault(v[:5],i)
    I=list(pre.values());need(len(I)==27457,'distinct')
    def part(k):
        acc=[]
        with Batch()as sim:
            for j in range(48*k,len(I),48*workers):
                ns=I[j:j+48];cmd=[]
                for i in ns:
                    p=g.join([W[u]for u in ids[i][:5]],enter_after_last=True)
                    cmd.append(req(p)|dict(player=True))
                rows=sim.run(cmd)
                for i,r in zip(ns,rows,strict=True):
                    t,s,raw=R[i];p=r['player']
                    need(r['room']=='5'and r['stop']=='done'and not r['transitioning'] and
                         r['count']==raw[2] and r['time']==C*t[2] and p['Position']==s[2] and
                         [fbase+raw[2],'entered','5'] in r['events'],'actual cut')
                    acc.append((i,[t[2]-t[0]-80,*gate(p)]))
        return acc
    with ThreadPoolExecutor(max_workers=workers)as e:
        out=dict(itertools.chain.from_iterable(e.map(part,range(workers))))
    need(len(out)==len(I),'lost')
    data=[[i,*out[i]]for i in I]
    y=compact(data).encode()
    path=D/'entrances.json.gz'
    if path.exists():need(gzip.open(path).read()==y,'changed')
    else:path.write_bytes(gzip.compress(y,mtime=0))
    return data
if __name__=='__main__':
    d=entrances()
    print(len(d),len(set(tuple(t[1:])for t in d)))
    for j in range(1,9):print(j,Counter(t[j]for t in d).most_common(7))
~~~~~~

<a id="src-first-py"></a>
## first.py

[回到本节](README.md)

~~~~~~python
"""Check the regular shelf/roof family up to the reverse wallbounce.
No recorded prices in these inequalities. Dashes, refunds and actions
without vertical progress all consume their ordinary clock slot."""
from bounds import *
def low1000(x):return math.floor(x*1000)
def loom():
    # Rise before the refill on the stationary y=72 sill. With no
    # correction, give all the wallbounce and up-dash excess.
    tail=sum([15*55,40,25,10,10*135,15,5*40])
    def bank(t):
        return 175-((t-1)*105+tail-420)*T-E
    need(bank(39)-half>Q('72.5') and bank(40)>Q('72.5'),'platform')
    orbit=[]
    for u in range(12,22):
        # Minimize Y at F0 and find the earliest corrective step.
        hi=200+min(15,u-1)*160+sum(max(105,160-15*s)for s in range(1,max(1,u-15)))
        j=next(k for k in range(1,13)if 175-(hi+240*k)*T-E<=Q('101.5'))
        bottom=101-((10-j)*240+120+(40-u-11)*105-420)*T-E
        orbit.append([u,j,low1000(bottom)])
    need([a[:2]for a in orbit if a[-1]<=72500]==[[19,6]],'only one correction')
    # Five braking updates through 38 are necessary to stand on 40.
    z=101-(4*240+120+8*105-225)*T-E
    need(z>Q('72.5') and 3*B+J<90 and Q('60.5')+90*T+Q('.001')<Q('62.002'),'through 40')
    return orbit
def ceiling():
    # The slat must yield new ground. At least 7 hyper steps
    # are necessary. The seventh cannot already be to its east.
    def free(h):
        return Q('72.5')-Q('52.5')*h*L+G*T*h*(h-1)/2+E
    need(max(free(i) for i in range(5,7))<Q('71.5') and 3*G<Q('52.5'),'return')
    def move(m,h):
        return Q('62.002')+T*(325*m-A*m*(m-1)/2+(m-h)*(J+A-Q('6.6665')))+E
    short=Q('99.5')+air(325-6*A+J,13)
    need(short<Q('167.5') and Q('99.5')+air(325-6*A+J,14)<Q('171.5'),'distance')
    need(move(21,10)<Q('167.5') and move(21,7)<Q('171.5') and move(22,11)<Q('171.5')
        and move(22,7)<174,'canopy')
    # For each last free jump step, minimize the speed sum BEFORE it.
    # In units of 7.5. 0 is not upward. At 37.5 and under allow
    # re-holding. The min jump hold can be 1. Time bounds are finite.
    v={(14,True):14}
    at12=None
    for n in range(2,17):
        nxt={}
        for (speed,held),cost in v.items():
            for h in (True,False):
                alive=held and h and n<=12
                k=14 if alive else speed-(1 if h and speed<=5 else 2)
                if k<=0:continue
                nxt[k,alive]=min(nxt.get((k,alive),100000),cost+k)
        if n>=12:
            mm=min((cost-k for (k,held),cost in nxt.items()if k>0),default=None)
            ff=min((cost-k for (k,held),cost in nxt.items()if k>=5),default=None)
            if n==12:at12=[mm,ff]
            if mm is not None:need(mm*Q('7.4998')*L-E>Q('73.627')-Q('61.5'),'still rising')
            if ff is not None:need(ff*Q('7.4998')*L-E>Q('74.26')-Q('61.5'),'last speed')
        v=nxt
    return dict(c20=milli(short),c21=milli(move(21,10)),c22=milli(move(22,7)),last=at12)
def pass4():
    # Local C=63 with budget 81 leaves 17 real movements after
    # charging the request; C>=64 leaves at most 16.
    distances=[(n*170-A*n*(n-1)/2)*T+E for n in [6,7]]
    need(distances[0]+Q('176.5')<Q('193.5')and distances[1]+174<Q('193.5'),'too near')
    demand=[]
    for c,y in [(63,Q('60.98')),(64,Q('59.73'))]:
        best=999
        for up in range(11):
            for w in range(7,19):
                small=81-c-1-up-w
                if small<1:continue
                if up+w+1==17 and w==7:continue
                v=y-(240*up+160*w+105*small)*T-E
                best=min(v,best)
        need(best>Q('5.5'),'premature 4')
        demand.append(low1000(best))
    # y>=151.75 at super, then 12 or more normal moves and a full
    # up dash; from charge recovery first super cannot precede 19.
    need(Q('151.75')-(12*105+10*240)*T-E>=Q('90.74')and
         82+19+12+11==124,'reverse origin')
    return dict(orbit=loom(),canopy=ceiling(),cost=82,miss=demand)
if __name__=='__main__':print(pass4())
~~~~~~

<a id="src-quartet-film-py"></a>
## quartet_film.py

[回到本节](README.md)

~~~~~~python
"""Independent checks of the two seam substitutions; replay from raw local
words, no new game chapter and no use of reference movie inputs."""
from bank import *
from entrance_check import receipt_data,gate
from bounds import classify
from itertools import groupby
def bill(t):
    return tuple(y-x-40 for x,y in zip(t,t[1:]))
def proveIntervals(tab,target):
    intervals=sorted((b,target-a)for a,b in tab)
    chosen=[];forced=[]
    for b,l in intervals:
        need(l<=b,'false marginal')
        if not chosen or chosen[-1]<l:
            chosen.append(b);forced.append([l,b])
    need(all(any(l<=s<=r for s in chosen)for r,l in intervals)
        and all(t[1]<u[0]for t,u in zip(forced,forced[1:])),'interval optimality')
    return dict(points=chosen,disjoint=forced,independent=min(a for a,b in tab)+min(b for a,b in tab),
                rows=[list(t)for t in tab])
def checkBank(ids,W,records):
    hist=Counter();winners=Counter();dates=Counter();first={}
    length={i:len(g.sim.expand(w)) for i,w in W.items()}
    for i,(t,x,f)in enumerate(records):
        raw=list(itertools.accumulate(length[k]+40 for k in ids[i]))[2:]
        need(raw==f and len(t)==len(x)==5,'archived chamber misalignment')
        b=bill(t);u=sum(b);hist[u]+=1
        dates[t[0]]+=1
        if u==406:
            winners[b]+=1;first.setdefault(b,i)
    need(sum(hist.values())==40251 and min(hist)==406 and hist[406]==36313 and
         winners=={(82,89,127,108):23424,(82,88,128,108):12110,
                    (82,89,120,115):730,(82,88,121,115):49},'literal minima')
    t5=json.loads(gzip.open(D/'entrances.json.gz').read())
    found=set();res=Counter();arms=Counter()
    for ix,e,x,v,b,m,d,u,r in t5:
        t,s,_=records[ix];k=ids[ix][:5]
        need(k not in found and e==t[2]-t[0]-80 and s[2]==[x,-741] and not r,'signed entry')
        found.add(k)
        tag=classify(e,x,v,b,u)
        need(tag is not None,('unpriced',ix))
        res[tag]+=1;arms[e]+=1
    need(found==set(r[:5]for r in ids)and len(found)==27457,'missing entry')
    tables=[]
    for k in (1,2,3):
        z={}
        for t,x,f in records:
            a=t[k]-t[0]-k*40;b=t[4]-t[k]-(4-k)*40
            z[a]=min(z.get(a,999),b)
        tables.append(proveIntervals(sorted(z.items()),406))
    need([len(w['points']) for w in tables]==[2,3,2],'unexpected table')
    return dict(entries=len(t5),admissibleProjections=len(set(tuple(x[1:]) for x in t5)),
             prefixPrice=arms,keys=res,distributions=hist,into4=dates,
             examples=[[list(k),v,first[k]] for k,v in sorted(winners.items())],
             empiricalOnly=tables,minAt6a=min(t[4]for t,s,r in records))
def play(w):return dict(inputs=w,time=True,stop_on_room=False,track=['ZipMover'])
def paid(z):
    need(len(z['frames'])==len(z['times']) and all(t%C==0 for t in z['times']),'time series')
    a={}
    for f,t in zip(z['frames'],z['times']):a.setdefault(t//C,f)
    return a
def capture(z,h):
    a=paid(z);ev=z['events']
    dates=[];dashes=[]
    for n in names[3:]:
        u,=[f for f,k,v in ev if k=='entered'and v==n]
        need([u-40,'room',n]in ev and z['times'][u-fbase-1]-z['times'][u-fbase-41]==40*C,'camera')
        dates.append(z['times'][u-fbase-1]//C)
    need(dates[0]==407 and dates[-1]==973 and sum(bill(dates))==406,'bill')
    e=dates[2]-487;v=dates[3]
    need(a[447][4]>=0 and a[447][1]<=798.002 and abs(480+a[447][2])<=.501
        and a[470][1]>=907.5 and a[470][2]==-491 and a[481][3:5]==[170,-160]
        and a[488][4]==-105,'first arch')
    need(a[547][2]>=-584.251 and a[548][3:5]==[260,-105]and
         1025.5<=a[570][1]<=1028.48 and a[570][2]>=-645.26 and a[571][3:5]==[-170,-160],'turn')
    if e==170:
        need(a[dates[2]][1]==1066 and a[617][2]>=-731.5 and
             a[dates[2]+4][1]>=1073.5 and a[dates[2]+5][3]>145,'upright')
    else:
        need(e==171 and a[dates[2]][1]==1072 and a[618][2]<=-733.5,'duck')
    f=next(t for t in range(dates[2]+1,700)if a[t][1]>=1124.5 and abs(a[t][2]+760)<=.501)
    need(f==678 and a[703][3]==325 and a[708][4]==-235,'drive')
    m=next(l for k,l in z['tracked'].items()if '@5#'in k)
    for raw,x,y in m:
        t=z['times'][raw-fbase-1]//C
        if f<=t<f+40:need(y==-760-h[max(0,min(30,t-f-7))],('lift',t,y))
    need(all(a[t][1]==x for t,x in [(709,1156),(718,1188),(723,1212)])
       and a[723][2]>-871.5>=a[724][2]and a[725][3]>380 and a[740][4]==-185 and
       a[739][1]<1308.5<=a[740][1],'spring')
    W=[t for t in range(741,v-39)if a[t][4]==-160]
    if v==818:need(W and a[819][4]==-105,'spent')
    else:
        need(v==825 and not W and a[826][4]==-160 and all(abs(a[t][2]-a[t-1][2]-a[t][4]/60)<.003
               for t in range(741,785)),'saved')
    need(a[v][2]==-1033 and a[858][4]<0<=a[859][4]and
         all(a[t][5]=='Dash' for t in (860,872))and a[871][3]==325 and
         [a[t][1]for t in (883,899,906)]==[1372,1452,1484] and
         a[932][1]<1612.5<=a[933][1],'six')
    ts=[447,470,481,488,547,570,571,607,608,dates[2],dates[2]+4,678,703,708,718,723,724,
         739,740,v-40,v,v+1,858,859,871,872,883,899,906,932,933,973]
    return dict(dates=dates,body=list(bill(dates)),fall=[e,678-dates[2],46,16,v-780,859-v,74],
                samples=[[t,*a[t][1:]]for t in ts],wallbounce=W[:1])
def witnesses(ids,W,summary,h):
    rs=[[W[u]for u in ids[i]]for b,n,i in summary['examples']]
    rs+=[g.ROW[:7],[read(ROOT/'fork1/race_equal'/(n+'.plan'))['inputs']for n in names[:7]]]
    pair=read(H/'aperture5/paired-best.json')['rows']
    need(pair[4][-3:]==['1,J','2','1,R'],'local branch')
    fast=pair[:4]+[pair[4][:-3]+['2,K','1,R,K']]
    controls=[play(g.join(r,enter_after_last=True)) for r in rs]
    twin=[play(g.join(v,enter_after_last=True)+g.sim.compress(g.sim.expand(pair[5])[:28]))for v in [fast,pair[:5]]]
    full,*data=g.runs([play(g.join(g.ROW))]+controls+twin)
    need(full['time']==2887*C and full['events'][-1][1:]==['cutscene','end_city'],'chapter')
    checks=[capture(z,h)for z in data[:-2]]
    need(all(x['body']==q[0]for q,x in zip(summary['examples'],checks))
         and checks[4]['body']==[82,88,121,115],'control group')
    lower=[]
    for p,z in zip((656,657),data[-2:],strict=True):
        a=paid(z)
        need([a[p][0],'entered','5']in z['events'],'different twins')
        lower.append([[t,*a[t][1:5]]for t in [607,p,p+4,p+5,678]])
    need(lower[0][2][1]<1073.5<=lower[1][2][1]and lower[0][-1][1]<1124.5<=lower[1][-1][1],'early drift')
    return dict(examples=checks,earlyLate=lower,root=sh(g.START),simulator=sh(g.EXE),
        measured=sh(g.D/'result.json'),movie=sh(g.MOVIE))
if __name__=='__main__':
    import bounds
    ids,W=archive()
    b=checkBank(ids,W,receipt_data())
    print(b['examples'])
    print([r['fall']for r in witnesses(ids,W,b,bounds.waveform())['examples']])
~~~~~~
