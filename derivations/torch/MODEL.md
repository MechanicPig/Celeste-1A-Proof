# torch · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Torch.lean](Torch.lean)

- [Split.lean](#src-split-lean)
- [torch_core.py](#src-torch-core-py)
- [torch_cut.py](#src-torch-cut-py)
- [torch_duo.py](#src-torch-duo-py)
- [torch_map.py](#src-torch-map-py)
- [torch_meter.py](#src-torch-meter-py)
- [torch_proposed.py](#src-torch-proposed-py)
- [torch_tail.py](#src-torch-tail-py)
- [verify_torch.py](#src-verify-torch-py)

<a id="src-split-lean"></a>
## Split.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxRecDepth 6000
namespace Torch

theorem late (n y : Nat)
    (b : 2371*1000 + 4834*n + 1000 ≥ y*1000)
    (door : 2411 ≤ y) : 9 ≤ n := by omega
theorem passage (x g : Int) (xa : 2164 ≤ x) (xb : x ≤ 2188)
    (ya : 1579 ≤ g) (yb : g ≤ 1587) :
    x-4 < 2192 ∧ 2160 < x+4 ∧ g < 1592 ∧ 1568 < g+6 := by omega
theorem launch (a b c : Nat) (h : b ≤ a+5) (z : c ≤ b+5) :
    c ≤ a+10 := by omega
theorem shaft (x : Nat) (stay : x ≤ 4) : 1461*1000 + 2417*x + 510 < 1480*1000 := by omega
theorem split (camera n g : Nat) (t : g ≤ 2626)
    (pay : n+738+477+200+camera ≤ g+5) (main : camera≥160)
    :
    n ≤ 1056 ∧ (225 ≤ camera → n ≤ 991) := by omega
theorem gold (n : Nat) (paid : n+738+477+200+370 ≤ 2626+5+20) :
    n ≤ 866 := by omega
theorem prior (k n : Nat) (cost : k ≤ 1549) (due : n+738 ≤ k+28) :
    n ≤ 839 := by omega
theorem top (n : Nat) (paid : n+1219+477+120 ≤ 2886+28) : n ≤ 1098 := by omega
theorem high (n : Nat) (paid : n+1219+477+200 ≤ 2886+8) : n ≤ 998 := by omega
theorem red (n : Nat) (paid : n+1191+477+200 ≤ 2886+28) : n ≤ 1046 := by omega
theorem heat (n : Nat) (paid : n+1191+477+237 ≤ 2886+8) : n ≤ 989 := by omega
theorem orbit (n : Nat) (paid : n+1191+477+259 ≤ 2886+28) : n ≤ 987 := by omega
theorem warm (n : Nat) (paid : n+1549+225+120 ≤ 2886) : n ≤ 992 := by omega
theorem wide (n : Nat) (paid : n+1549+225+148 ≤ 2886+20) : n ≤ 984 := by omega
theorem flight (n : Nat) (paid : n+1549+373+148 ≤ 2886+20) : n ≤ 836 := by omega
theorem last (n : Nat) (paid : n+1549+376+111 ≤ 2886+20) : n ≤ 870 := by omega
theorem credit (c : Nat) (a : c≥225) : c+148≥373 := by omega
theorem assured (x : Nat) (b : x ≤ 126866224045) :
    4473933*x + 256*268435456 < 2147483647*268435456 := by omega
~~~~~~

<a id="src-torch-core-py"></a>
## torch_core.py

[回到本节](README.md)

~~~~~~python
"""Remove the global circular dependency; expose a single remaining interface."""
from torch_tail import *
def cadenceT(G=2626):
    c=cert('isthmus')
    need(c['paths']['into6b']==[['6a','6b']]and c['paths']['into6c']==[['6c']],'short')
    h=oldPressure.fronts()
    need(h['transfer']==289 and h['short']==[['6a','6b']],'horizontal credit')
    a=bankT();path=graphT()['adj']
    # The doors at the two endpoints have already been paid when they are chosen.
    terms=a['terms']
    for name in ('7','7z'):
        for r,z in terms[name]['words'].items():
            for name2,price,thermal in z:
                if name2=='7 8 8b 9':
                    need(price+36+28+23>=200,'short7')
                else:need(price>=200,'remaining')
    head=occlusionT()['pre']
    # lower number of still-unpaid doors to a first R. We may stop in 7z
    # without paying a 7z exit: the suffix starts at the brick, not at 8z.
    omit={('6zb','6a'),('6zb','6b'),('7zb','6b'),('7zb','s0'),('6b','7z'),('s0','7z'),('s0','6c')}
    short=[]
    w=[('6',)]
    for i in range(5):
        t=[]
        for row in w:
            u=row[-1]
            for v in path[u]:
                if v=='1'or (u,v)in omit:continue
                if v in ('7','7z'):
                    short.append(list(row+(v,)))
                else:
                    need(v in head,'premature')
                    t.append(row+(v,))
        w=t
    need(short==[['6','6a','6b','6c','7'],['6','6a','6b','6c','7z']],'quick suffix')
    need(path['6b']['6c']==40 and 5*37+40==225,'ordinary compulsory transfer')
    clean=G-738-477-200+5
    # 4 versus >=6. A longer route with <=5 to early 7z is
    # safe under cold 192 as well, including the return to 6c.
    marks={}
    for k,clk,cold,more in [('fast',160,192,0),('wide',225,0,0),('gold',370,0,20)]:
        n=clean-clk+more
        vals=oldPressure.digits(7000,cold,n+1)
        marks[k]=[n,cold,clk,vals[-2],int(2147483647-256-dtw*vals[-2]),oldPressure.signed(vals[-1])]
    return dict(G=G,days=clean,report=marks,short=short,paid=h['transfer'])
def canT():
    a=cadenceT()
    need(min(v[4]for v in a['report'].values())>0,'sign')
    need(not a['report']['fast'][-1],'extra tick')
    test=oldPressure.digits(7000,0,a['days']-222)[-1]
    need(int(2147483647-256-test*dtw)==-15490185,'initial hazard')
    return a
if __name__=='__main__':print(canT())
~~~~~~

<a id="src-torch-cut-py"></a>
## torch_cut.py

[回到本节](README.md)

~~~~~~python
"""Triangular dependencies: downstream clocks, assuming a signed prefix
ending at the first R trigger. G=2886. No future X-signed cut is reused early."""
from torch_map import *
@functools.cache
def homeT():
    need(sh(SURGE/'certificate.json')=='584e0acfee76e35ce8b0cd45584dbec41a211ed81c625d1d4eaf16dad104ae2a','Surge')
    sg=cert('surge')
    need(sg['guard']['next']==738 and sg['guard']['expires']==7000,'handoff')
    need(sh(P/'wash6b'/'certificate.json')=='7a399379b51b229cb27f9af37181208871a4787d160e97bcc7e0c495e2063031','wash')
    need(shore_bound()==sg['base'],'map')
    return sg
def graphT():
    c=cert('chicane6c')['dfa']
    rows={k:v for k,p,w,v in c['quotes']}
    # cover corrected conditions on 284; fresh and discounted entries are
    # prices of concrete prefixes, not independent minima for the room.
    b=cert('wash6b')
    need(b['bill']==b['parent']['bill']and b['parent']['rules']==c['proof']['stats'],'repair')
    need(c['rules'][0]==[['@','7'],'upper',284]and b['bill']['toK']==157,'quote')
    need('9'in rows and len(rows)==65 and sum(map(len,rows.values()))==330,'states')
    g=c['proof'];seats=g['pay']
    need(len(g['states'])==len(seats)==66 and len(g['term'])==2 and len(g['edges'])==330,'product')
    need(seats[0]==0 and all(seats[z]<=seats[x]+v for x,z,v in g['edges']),'dual')
    path={};alt={'@':0}
    for _ in range(len(rows)+1):
        old=alt.copy()
        for k,land in rows.items():
            key=k.split()[-1]
            dst={z.split()[-1]:f for z,p,f,v,u in land}
            need(key not in path or path[key]==dst,'projection')
            path[key]=dst
            if k not in old:continue
            for z,p,f,v,u in land:alt[z]=min(alt.get(z,10**7),old[k]+p+f)
        if old==alt:break
    need(old==alt and len(alt)==len(rows),'reachable')
    for k,land in rows.items():
        for z,p,f,v,u in land:need(alt[z]<=alt[k]+p+f,'prefix cost')
    floor={v:min(n for k,n in alt.items()if k.split()[-1]==v)for v in ('7','7z','9')}
    full={v:min(y for s,y in zip(g['states'],seats,strict=True)if s[0]==v)for v in floor}
    need(floor==full,'terminal identification')
    need(floor==dict(zip(('7','7z','9'),(324,296,654))),'R')
    need(path['@']==path['6c'],'origin')
    del path['@']
    return dict(adj=path,labels=alt,minimum=floor,paid={k:738+157+u for k,u in floor.items()})
def occlusionT():
    a=graphT()['adj']
    start={'6'};C=cert('isthmus')['closures']
    omit={('s0','7z'),('s0','6c'),('6b','7z')}
    while True:
        u=start|{v for k in start for v in a[k]if (k,v)not in omit and v not in ('7','8z')}
        if u==start:break
        start=u
    need(start==set(C['preRed'])|{'6c','7z'},'curtain')
    exits=[(k,v)for k in sorted(start)for v in a[k]if v not in start]
    need(exits==[('6c','7'),('7z','8z')],'first exit')
    # The first ride above 7z cannot take the pillar without having removed it.
    W=field('7z')
    need(W==[(2156,2196,1592,24,'dashBlock')]and
          case('7z','dashBlock')[0]['attrs']==dict(permanent=True,tiletype=3,blendin=False,canDash=True),'break')
    count=0
    for h in (6,11):
        for y in range(1579,1588):
            for x in range(2012,2325):
                if y*2+h<=3168 or not atW(x,y,h):continue
                need(coll(W,x,y,h),'lane')
                count+=1
    roof=cert('landmarks')['conditionedRoof']['7z']
    need(count>=20 and roof['ok']and roof['targets']==['8z']and roof['minUpFoot']==-1587,'access')
    need(city['7z']['spawns']==[[2320,-1416]]and all(-f<1540 for k,d,f in roof['inlets']if k!='8z'),'entry')
    need(W[0][2]-W[0][3]>1540+11,'clear')
    comp=(KB/'DashBlock.cs').read_text(encoding='utf-8-sig')
    need(all(s in comp for s in ['if (CollideCheck<Player>())','return DashCollisionResults.Rebound;',
        'Break(player.Center, direction);','DoNotLoad.Add(id)']),'collision')
    return dict(pre=sorted(start),excepted=sorted(omit),exit=exits,blocked=count)
def towerT(a,b,lo,hi):
    t=0
    for h in (6,11):
        for y in range(lo,hi+1):
            for x in range(a-5,b+6):
                need(atW(x,y,h)==(a<=x<=b),('shaft',x,y,h))
                t+=1
    return t
def underT():
    C=cert('landmarks')['conditionedRoof']['6c']
    need(C['ok']and C['targets']==['7']and C['upFloorXRanges']==[[2596,2612]]and C['survivingFootAtLeast']==-1453,'7')
    need(C['minUpFoot']==-1459 and border('7')[2]==1456,'handoff')
    need(shelves('7')==[(2588,2620,1480),(2652,2668,1488)]and
         min(x[0]for x in field('7'))>=2684,'inside')
    need(not shelves('6c') and all(y<=1328 for x,u,y in bounces('6c')),'last edge')
    need(all(v[-1]!='zipMover'for v in field('6c'))and field('6c')[0][4]=='dashBlock','immobile')
    need(1378+11*6<1451 and 1459<1461,'clear')
    n=towerT(2596,2612,1432,1479)
    need(1451-6>1432 and 1461+4*(105+40)*dtw+Fraction(51,100)<=1479,'lands')
    need(16>2*6 and (600-41)*dtw>9 and -105+5*16<0,'reverse')
    need(oldPressure.digits(900,5,5)[-1]==1400,'credit')
    return dict(band=n,gate=C['upFloorXRanges'],start=1461,mark=1500)
def chimneyT():
    c=cert('landmarks')['conditionedRoof']['10a']
    need(c['ok']and c['targets']==['11']and c['upFloorXRanges']==[[3708,3724]],'11')
    need(c['survivingFootAtLeast']==-2413 and c['minUpFoot']==-2419,'roof')
    need(not any(field('10a'))and not bounces('10a')and max(v[-1]for v in shelves('10a'))==2336,'inert')
    need(city['10a']['spawns']==[[3824,-2216]],'spawn')
    adj=cert('bubblegate')['cut']['adj']
    before=['9'];seen={'9'}
    while before:
        k=before.pop()
        for z in adj[k]:
            if z not in ('11:E','12')and z not in seen:seen.add(z);before.append(z)
    prev=sorted(k for k in seen if '10a' in adj[k])
    need(prev==['9b']and sorted(k for k in seen if '11:E'in adj[k])==['10a'],'entries')
    need(max(-y for k,s,y in c['inlets']if k in prev)==2222,'low')
    t=towerT(3708,3724,2363,2419)
    for x in [3696,3728]:
        need(all((x//8,(-g-1)//8)in tiles for g in range(2368,2432)),'separation')
    need(2222+12*6+3*23<2367 and 2336+20<2367,'cool')
    # entrance from below; 5 and the whole residual advantage even at y=2366
    top=2366+5+8*(290*dtw+Fraction(1,2**18))+1
    depth=oldPressure.slots.source_bound()[0]
    need(top<2411 and depth['frontier'][-1]==[]and depth['fresh'][-1]<7000,'clean')
    return dict(band=t,top=str(top),gate=c['upFloorXRanges'],initial=2421,depth=depth)
if __name__=='__main__':
    print(graphT()['paid']);print(occlusionT());print(underT());print(chimneyT())
~~~~~~

<a id="src-torch-duo-py"></a>
## torch_duo.py

[回到本节](README.md)

~~~~~~python
"""Two independent periodic event sources, price by total demand only.
Uses earliest-in-independent-clock and cooldown together. Candidate study."""
from torch_proposed import *
import torch_proposed as prop
def dates(m,first,pre):
    H=Wt;A=[0]*219
    for a,b in m:A[a:b+1]=[1]*(b-a+1)
    wait=[next(x for x in range(219)if A[(q+x)%219])for q in range(219)]
    Z=[-1]+[90000]*H
    for x in range(-218 if first else 0,30):
        z=pre
        for j in range(1,H+1):
            z=max(x,z);z+=wait[(z-x)%219]
            Z[j]=min(z,Z[j]);z+=12
    return Z
def pairs(ms,first,head,tail):
    # First day relative to f+1 (0 one day before first upward motion)
    bounds=[]
    for m,p in ms:
        a=dates(m,first,head);b=dates(p,first,head)
        bound=[min(max(a[i],b[j-i])for i in range(j+1))for j in range(Wt+1)]
        bounds.append(bound)
    low=[min(r[j]for r in bounds)for j in range(Wt+1)]
    rows=[]
    for c in range(1 if first else 12):
        unit=(head+11-c)//12
        g=[c-12]
        for j in range(1,Wt+1):
            g.append(max(g[-1]+12,low[max(0,j-unit)]))
        rows.append([[max(0,g[max(0,j-(tail+s)//12)]+12*(min(j,(tail+s)//12)+1)-s)
                    for s in range(12)]for j in range(Wt+1)])
    return np.array(rows,dtype=np.int32)
S0plan=[([[20,29],[71,140]],[[21,25],[115,136]]),([[2,19],[141,180]],[[15,21],[137,145]])]
def duo(plan,entry=144,tail=16,header=18,slow=False):
    t={z:pairs(plan,z,header,tail)for z in (0,1)}
    old=prop.model
    def mix(m,first,t0,f0):
        if m=='V':return t[first]
        return old(m,first,t0,f0)
    prop.model=mix
    try:
        M=explore('post',entry,tail,header)
    finally:prop.model=old
    return M
if __name__=='__main__':
 for n in [144,152,169]:
  m=duo(S0plan,n)
  print([min(x[k-64]for x in m)for k in (66,67)])
~~~~~~

<a id="src-torch-map-py"></a>
## torch_map.py

[回到本节](README.md)

~~~~~~python
"""Geometry probe for global arithmetic. Sign and phase labels only."""
import sys,math,itertools,functools,collections
from pathlib import Path
sys.setrecursionlimit(max(10000,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'surge'))
from verify_surge import *
TORCH=Path(__file__).resolve().parent
def trips(k):
    acts=case(k,'zipMover')
    H=[e for e in acts if e['nodes'][0][0]!=e['x']]
    V=[e for e in acts if e['nodes'][0][1]!=e['y']]
    cold=[v for v in field(k)if v[-1]!='zipMover']
    need(len(H)<=1 and len(V)<=1 and len(H)+len(V)==len(acts),'lamps')
    def axis(z,u,v):
        for y in z:
            start=u(y);end=v(y)
            return range(min(start,end),max(start,end)+1)
        return [0]
    for a in axis(H,lambda z:z['x'],lambda z:z['nodes'][0][0]):
        for b in axis(V,lambda z:-z['y'],lambda z:-z['nodes'][0][1]):
            for bits in range(1<<len(cold)):
                hm=[(a-4,a+e['width']+4,-e['y'],e['height'],'H')for e in H]
                vm=[(e['x']-4,e['x']+e['width']+4,b,e['height'],'V')for e in V]
                yield tuple(hm+vm+[v for i,v in enumerate(cold)if bits>>i&1]),a,b
def test_region(k,m):
    l,r,b,t=border(k)
    for g in set(heights(k))|{z for a,b,z,h,q in m}:
        s=supportsW(k,g,m)
        if not s:continue
        for h in (6,11):
            mm=tuple(v for v in m if v[2]>g and v[2]-v[3]<g+h)
            for y,z in plane(k,g,h,mm):
                starts=[(max(a,y,l),min(u,z,r))for a,u in s if max(a,y,l)<=min(u,z,r)]
                if not starts:continue
                for d,x in ((1,z),(-1,y)):
                    while -32<=x<=4232 and insideQ(k,g,m,x+d,h):x+=d
                    ob=x+d
                    f='void'
                    if not atW(ob,g,h):f='rock'
                    else:
                        for j in mm:
                            if coll((j,),ob,g,h):f=j[-1]
                    if h==6:
                        yield d,x,g,f,min(a for a,b in starts),max(b for a,b in starts)
                    elif insideQ(k,g,m,ob,6):
                        for dy in range(6):
                            if any(a<=x<=u for a,u in supportsW(k,g-dy,m)):
                                yield d,x,g,'post_'+f,min(a for a,b in starts),max(b for a,b in starts)
                                break
def pilot(k):
    l,r,b,t=border(k);z=collections.defaultdict(set);fields=set()
    for M,a,v in trips(k):
        for d,x,g,f,s,e in test_region(k,M):
            if not l<=x<=r:
                if edge(k,x,g)=='S':continue
                f='clamp_'+f
            h=near_things(k,x,g)
            if f=='rock'and not h and (not v or g!=v):
                fields.add((d,x,g))
                continue
            if f=='rock'and x in (1172,1188)and g<v:continue
            x0='H'if f.endswith('H')else x
            y0='V'if g==v else g
            z[f,d,x0,y0,h].add((a,v))
    print(k,len(fields),len(z))
    for item,val in z.items():
        u=[i for i,b in val];v=[b for i,b in val]
        add='' if not any(u+v)else (min(u),max(u),min(v),max(v))
        print(*item,add)
    if k=='6b':print(sorted(fields))
if __name__=='__main__':
    for k in sys.argv[1:]:pilot(k)
~~~~~~

<a id="src-torch-meter-py"></a>
## torch_meter.py

[回到本节](README.md)

~~~~~~python
"""Scope tests. Price min number of days for dangerous pressure; does NOT
prove the masks or door graph. Uses inactive pre/post lower costs too."""
from torch_tail import *
from functools import cache
ghost='X'
typecode={'5':'A','5a':'B','6b':'C','s0':'V','4':'H'}
A=[[0,43],[69,119],[129,163],[169,180]]
B=[[0,43],[84,106],[145,155],[165,175]]
C=[[0,43],[88,124],[126,138],[145,152],[157,180]]
H=[[0,0]]
allD=[[0,218]]
dry=[[0,0]]
sets={'A':A,'B':B,'C':C,'H':H,'X':dry,'V':allD}
Wt=68
def stepsT(k):return typecode.get(k,'X')
def flows(flat=40,legal=False):
    adj=graphT()['adj']
    omit={('s0','7z'),('s0','6c'),('6b','7z')}
    # exclude western shortcut only before 6b. state=(room,seen6b)
    rad={}
    states=[('6',0)]
    for state in states:
        v,a=state
        row=[]
        for w in adj[v]:
            if (v,w) in omit or w=='1':continue
            if not a and (v,w)in {('6zb','6a'),('6zb','6b'),('7zb','6b'),('7zb','s0')}:continue
            if legal and (v,w) in {('6','5a'),('6a','5a'),('6z','4'),('6z','3b'),('6zb','3'),('6zb','3b'),('6zb','4'),('7z','6b'),('7z','s0')}:continue
            if w in ('7','8z'):continue
            u=(w,int(a or w=='6b'))
            row.append((u,flat if v not in ('6zb','s1')else 37))
            if u not in states:states.append(u)
        rad[state]=row
    return rad
def suffix(rad):
    pay={k:0 if k[0]=='7z' else 40 if k[0]=='6c'else 10**6 for k in rad}
    for _ in range(24):
        nxt=pay.copy()
        for k,row in rad.items():nxt[k]=min([pay[k]]+[p+pay[w]for w,p in row])
        if nxt==pay:break
        pay=nxt
    return pay
def fore(rad,logic=0):
    # previous cost to the *start* of large run. Optimistic ≤ costs.
    start={k:(14000,'')for k in rad};start[('6',0)]=(0,'6')
    res={};d0={}
    for _ in range(22):
        nxt=start.copy()
        for k,row in rad.items():
            y,z=start[k]
            for v,p in row:
                add=p
                nxt[v]=min(nxt[v],(y+add,z+'/'+v[0]))
        if nxt==start:break
        start=nxt
    for k,st in start.items():
        if logic==0:res[k]=st[0]+156
        else:
            u=st[0];i=156
            if not k[1]:
                # cold until a detour east or south. WIP
                i=223 if u<74 else 156
            else:i=214 if u<151 else 156
            res[k]=st[0]+i
            if k[1]:res[k]=max(298+st[0]-80,res[k])
        d0[k]=st
    return res,d0
@cache
def model(m,first,tail=16,left=18,period=219):
    return mker(sets[m],first,tail,left,period)
def mker(mask,first,tail=16,left=18,period=219):
    z=list(range(period));D=99999
    permit=[any(a<=i<=b for a,b in mask)for i in z]
    wait=[next(t for t in z if permit[(i+t)%period])for i in z]
    tabs=[]
    for c in range(1 if first else 12):
        f=[c-12]+[D]*Wt
        for u in range(1-period if first else 0,left+13):
            b=c
            for j in range(1,Wt+1):
                if b>=left:
                    b=max(u,b);b+=wait[(b-u)%period]
                f[j]=min(f[j],b)
                b+=12
        rr=[]
        for j in range(Wt+1):
            row=[]
            for s in range(12):
                n=max(0,j-(tail+s)//12)
                row.append(max(0,f[n]+12*(j-n+1)-s))
            rr.append(row)
        tabs.append(rr)
    return np.array(tabs,np.int32)
def con(A,M):
    D=np.full((Wt+1,12),99999,np.int32)
    for n in range(Wt+1):
        D[n]=(A[:n+1,:,None]+M[:,n::-1].transpose(1,0,2)).min(axis=(0,1))
    return D
def drum(legal=False,logic=0,late=16,early=18):
    r=flows(40,legal);pre,info=fore(r,logic);back=suffix(r)
    D={}
    T={}
    top=[]
    for q in range(1,13):
        for w,row in r.items():
            m=stepsT(w[0])
            arr=model(m,q==1,late,early)
            if q==1:
                A=pre[w]+arr[0]
            else:
                prev=[T[q-1,v]+p for v,batch in r.items()for z,p in batch if w==z]
                if not prev:continue
                A=con(np.minimum.reduce(prev),arr)
            T[q,w]=A
        for z in [64,65,66,67,68]:
            top.append(min((a[z].min().item()+back[w],q,z,w)for (j,w),a in T.items()if j==q))
    def getPath(item):
        n,j,k,w=item
        u=T[j,w]
        b=u[k].argmin()
        price=int(u[k,b])
        p=[]
        end=w;fee=back[w]
        while j>1:
            rmin=10**6;ptr=None
            M=model(stepsT(w[0]),False,late,early)
            for x,seq in r.items():
                for z,paid in seq:
                    if w!=z or not (j-1,x)in T:continue
                    d=T[j-1,x][:k+1]+paid+M[:,k::-1,b].T
                    i,h=np.unravel_index(d.argmin(),d.shape)
                    if int(d[i,h])<rmin:rmin=int(d[i,h]);ptr=(x,int(i),int(h),int(M[h,k-i,b]))
            need(rmin==T[j,w][k,b],'layer')
            x,i,h,t=ptr
            p.append((w[0],k-i,t))
            j-=1;w,k,b=x,i,h
        p.append((w[0],k,int(T[j,w][k,b])-pre[w]))
        return pre[w],info[w][1],p[::-1],fee
    return top,getPath
def demo(legal=True,logic=1):
    top,trace=drum(legal,logic)
    a=min(t for t in top if t[2]==67);print(a,trace(a))
    for v in (64,65,66,67,68):
        print(v,[p for p,j,i,x in top if i==v])
if __name__=='__main__':
    demo()
~~~~~~

<a id="src-torch-proposed-py"></a>
## torch_proposed.py

[回到本节](README.md)

~~~~~~python
from torch_meter import *
def currents(where):
    # pre D until inside 6a; after D first 6a -> 6b mandatory, then open graph
    rad=flows(40,True)
    r={}
    if where=='pre':
        for k in rad:
            if k[1]:continue
            r[k[0]]=[(v[0],p)for v,p in rad[k] if not v[1]]
        r['6a'].append(('G',0))
    else:
        r['cut']=[('6b',40)]
        for k in rad:
            if not k[1]:continue
            r[k[0]]=[(v[0],p)for v,p in rad[k] if v[1]]
        r['6c'].append(('G',40))
        r['7z'].append(('G',0))
    return r
def startV(where,r,entry=145):
    d={'6' if where=='pre'else 'cut':(0,'')}
    end={'G':0}
    for _ in range(22):
        for k,row in r.items():
            for v,x in row:
                if k in d:d[v]=min(d.get(v,(10**8,'')),(d[k][0]+x,d[k][1]+' '+k))
                end[k]=min(end.get(k,100000),end.get(v,100000)+x)
    arms={}
    for k in r:
        if k not in d:continue
        u,h=d[k]
        if where=='pre':p=(223 if u<74 else 156)
        else:
            p=entry
            if k=='cut':p=192
        arms[k]=p+u
    return arms,end,d
@cache
def frosty(s,h,w):
    if s=='X':
        # no actual factors beyond first h or last w
        return np.array([[[max(0,i+12*j-t) if
          (12*(max(0,j-(w+t)//12)-1)+i<h or j<=(w+t)//12)else 95000 for t in range(12)]
         for j in range(Wt+1)]for i in range(12)],np.int32)
    raise ValueError()
def explore(where,entry=144,tail=16,front=18,scope=68):
    rad=currents(where)
    pre,back,info=startV(where,rad,entry)
    D={};T={}
    rows=[]
    def nodes(k,q):
        m=stepsT(k)
        if m=='X':
            v=frosty('X',front,tail)
            return v[:1]if q==1 else v
        return model(m,q==1,tail,front)
    for q in range(1,12):
        for w,row in rad.items():
            if w not in pre:continue
            arr=nodes(w,q)
            if q==1:A=pre[w]+arr[0]
            else:
                prev=[T[q-1,v]+p for v,batch in rad.items()for z,p in batch if w==z and(q-1,v)in T]
                if not prev:continue
                A=con(np.minimum.reduce(prev),arr)
            T[q,w]=A
        def get(q,k):
            amt,w=min((a[k].min().item()+back[w],w)for (j,w),a in T.items()if j==q)
            j=q;b=T[j,w][k].argmin()
            ptr=[];fee=back[w]
            while j>1:
                opt=[]
                p0=nodes(w,j)
                for x,row in rad.items():
                    for v,f in row:
                        if w!=v or (j-1,x)not in T:continue
                        r=T[j-1,x][:k+1]+f+p0[:,k::-1,b].T
                        i,l=np.unravel_index(r.argmin(),r.shape)
                        opt.append((int(r[i,l]),x,int(i),int(l),int(p0[l,k-i,b])))
                _,x,i,l,t=min(opt)
                ptr.append((w,k-i,t));w,k,b=x,i,l;j-=1
            ptr.append((w,k,int(T[j,w][k,b])-pre[w]))
            return amt,(pre[w],info[w][1],ptr[::-1],fee)
        rows.append([get(q,h)for h in range(64,scope+1)])
    return rows
def showq(where,entry=144,tail=16,front=18,w=67):
    a=explore(where,entry,tail,front)
    for h in (65,66,67,68):
        z=[p[h-64][0]for p in a];print(h,min(z),z)
    p=min(x[w-64]for x in a)
    print('minimum',p)
if __name__=='__main__':
    sets['V']=B
    showq('pre')
    showq('post')
~~~~~~

<a id="src-torch-tail-py"></a>
## torch_tail.py

[回到本节](README.md)

~~~~~~python
"""Bridge from R to the ordinary end or the last needed cut before flight.
Conditional in the earlier time-representation lemma only."""
from torch_cut import *
def compactT(a,b,clk,extra=0,seats=477):
    n=2886-a-clk+extra-seats
    z=oldPressure.digits(b,0,n)[-1]
    return [a,b,clk,seats,extra,n,z,int(2147483647-256-z*dtw)]
def termsT():
    g=graphT();adj=g['adj'];start=g['paid']
    terms={}
    names={k for k in adj if k in city and any(z['x']!=z['nodes'][0][0] for z in case(k,'zipMover'))}
    need(names=={'4','5a','6b','s0','9','9z'},'H list')
    need(not any(k in ('11','11z')for k in adj),'domain')
    need(oldPressure.sc.steps({k:list(z)for k,z in adj.items()},'1','9')>=13,'reload')
    for face in ('7','7z'):
        short={};W=[(face,)]
        for d in range(1,7):
            W=[q+(v,)for q in W for v in adj[q[-1]]if v!='1']
            options=[[' '.join(w),sum(adj[u][v] for u,v in zip(w,w[1:])),not bool(set(w[:-1])&names)]
                     for w in W if w[-1]=='9']
            if options:short[str(d)]=options
        cold=min(f for h in short.values()for _,f,q in h if q)
        warm=min(f for h in short.values()for _,f,q in h if not q)
        need(warm<=7*37 and cold<=warm,'long')
        # In the short, hot branch no odd timer or extra controls.
        need(all('6zb'not in w and 's1'not in w for L in short.values() for w,_,_ in L),'ordinary')
        terms[face]=dict(words=short,first=start[face],cold=cold,warm=warm)
    need([terms[v][t]for v in ('7','7z')for t in ('cold','warm')]==[120,200,200,237],'cameras')
    return terms
def bankT():
    # No dependence on the signed prices of 9b, 10a, 11 or 12 here.
    a=graphT()['paid'];z=termsT();seats=earlyW()
    side=cert('gantry12a');v=cert('bubblegate')['cut']['adj']
    need(side['first']==[376,458]and side['second']==[575,511],'ordinary')
    need(min(seats['range'])==477,'post 9')
    pre=oldPressure.sc.steps
    need([pre(v,k,j)for k,j in [('9','11z'),('9','11:E'),('11z','11:E'),('11:E','end')]]==[4,3,4,3],'doors')
    q=[('9',)]
    for s in range(3):q=[u+(r,)for u in q for r in v[u[-1]]if r!='1']
    need([u for u in q if u[-1]=='11:E']==[('9','9b','10a','11:E')],'direct')
    a7=z['7'];r7=z['7z']
    vals={}
    def get(k,p,s,m,b,extra=0,isCold=False):
        n=2886-p-m-b+extra
        row=compactT(p,s,m,extra,seats=b)
        if isCold:
            row[-2]=oldPressure.digits(s,n,n)[-1]
            row[-1]=int(2147483647-256-row[-2]*dtw)
        need(n>0 and row[-1]>0 and oldPressure.signed(row[-2]),k)
        vals[k]=row
    for k,u,i in [('7',a7,1500),('7z',r7,900)]:
        get(k+'-pure',u['first'],i,u['cold'],477,28,True)
        get(k+'-ordinary',u['first'],i,u['warm'],477,8)
        get(k+'-long',u['first'],i,7*37,477,28)
    get('9-short',a['9'],7000,3*40,225)
    get('9-long',a['9'],7000,4*37,225,20)
    get('9-flight',a['9'],7000,4*37,225+4*37,20)
    get('11',a['9']+376,7000,3*37,0,20)
    # even the independent 225 after 11:E is a weaker choice than the 233
    # normally used by Fuse. Last 8 carried from the 9 handoff already paid.
    need(min(row[-1]for row in vals.values())>0 and vals['9-short'][5]==992,'census')
    # Upstream fees before either split are small enough even if ALL the
    # subsegment from 6 was warmed and no cameras deducted. This also proves
    # the conditional lower prices for all histories (otherwise already paid).
    need(a['9']==1549 and a['9']-738+20+8==839,'arrival 9')
    n=839
    L=oldPressure.digits(7000,0,n)
    need(oldPressure.signed(L[-1]),'no circular price')
    return dict(terms=z,cuts=a,post=vals,safePurchase=L[-1])
if __name__=='__main__':print(*bankT()['post'].items(),sep='\n')
~~~~~~

<a id="src-verify-torch-py"></a>
## verify_torch.py

[回到本节](README.md)

~~~~~~python
"""Core deadline and the downstream conditional guard. Later extensions
must replace cadenceT only, not assume R as a free charged transfer."""
from torch_core import *
def verifyLedgerT():
    parts=bankT();pre=canT()
    tests=[]
    for k,data in parts['post'].items():
        a,s,c,b,e,n,p,r=data
        need(n+a+b+c==2886+e and r>0 and p<=126866224045,'row '+k)
        col=(52 if k.endswith('pure')else 360)
        tests.append((k,s,n,p,col))
    for k,(n,cold,b,p,m,q)in pre['report'].items():
        need(p<=126866224045,'worst')
        tests.append((k,7000,n,p,52 if cold else 360))
    for k,s,n,p,c in tests:
        y=s
        for i in range(1,n+1):
            d=(52 if i<=192 else 360)if k=='fast'else c
            y=math.ceil(Fraction(100001*y,100000))+d
            if (n-i)%12==0:y=math.ceil(Fraction(1201*y,1000))
        need(y==p,'last-clock '+k)
    danger=oldPressure.digits(7000,0,994)[-1]
    need(not oldPressure.signed(danger) and not oldPressure.signed(oldPressure.digits(7000,192,1057)[-1]),'edge')
    need(pre['days']==1216,'residual')
    return dict(cuts=parts,base=pre,prices=tests,stress=danger)
def checkT(write=False):
    path=TORCH/'certificate.json'
    need(not(write and path.exists()),'sealed')
    h=homeT()
    data=verifyLedgerT()
    gates=dict(main=graphT(),arrows=occlusionT(),ante=underT(),post=chimneyT())
    parents=['isthmus','sieve','fuse','chicane6c','wash6b','wick','surge','delta12','gantry12a','bubblegate','returngate']
    ln=chan.panes.proofs(write,TORCH,'Split.lean','Torch')
    fs=['torch_map.py','torch_cut.py','torch_core.py','torch_tail.py','Split.lean','Torch.lean','verify_torch.py']
    v=dict(ledger=data,geometry=gates,tied={n:sh(P/n/'certificate.json')for n in parents},
           code={n:sh(TORCH/n)for n in fs},proof=ln,
           guaranteed=data['base']['G'],throughFirst6=h['guard']['goal'],afterR=2886,
           beforeRRemaining=[738,1476],gameAdvanced=False,bill=cert('wash6b')['bill'])
    keep(path,json.loads(json.dumps(v)),write)
    print('Torch',v['guaranteed'],v['afterR'],len(ln),max(n[3]for n in data['prices']),sh(path))
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--write',action='store_true')
    checkT(args.parse_args().write)
~~~~~~
