# notch6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Notch.lean](Notch.lean)

- [approach6.py](#src-approach6-py)
- [atoms6.py](#src-atoms6-py)
- [calendar6.py](#src-calendar6-py)
- [hinge6.py](#src-hinge6-py)
- [lattice6.py](#src-lattice6-py)
- [notch.py](#src-notch-py)
- [refit6.py](#src-refit6-py)
- [stress.py](#src-stress-py)
- [thin.py](#src-thin-py)
- [three.py](#src-three-py)
- [turn6.py](#src-turn6-py)
- [verify_notch.py](#src-verify-notch-py)

<a id="src-approach6-py"></a>
## approach6.py

[回到本节](README.md)

~~~~~~python
"""Shake the moment at which a threshold is paid, not only the cost after it.
All trajectories are continuous from the same 1A chapter state."""
from pathlib import Path
import sys
ND=Path(__file__).resolve().parent
sys.path.insert(0,str(ND.parent/'fork6b'))
from anchors6 import *
def raw(inputs):
    return [s.partition(',')[2] for s in inputs for _ in range(int(s.partition(',')[0]))]
def enc(w):
    return g.sim.compress(w)
def archive(name,v,write=False):
    d=(compact(v)+'\n').encode()
    p=ND/(name+'.gz')
    if write:p.write_bytes(gzip.compress(d,mtime=0))
    need(gzip.open(p).read()==d,'replay '+name)
    return sh(p)
def load(n):return json.load(gzip.open(ND/(n+'.gz')))
def frames(s):
    return [[t//C,*f[1:]] for t,f in zip(s['times'],s['frames'],strict=True)]
def inspect_prev(i,s):
    M=W.marks(s)
    start=M[6][1]-1
    r=frames(s)
    j=next(k for k in range(start,len(r)) if -r[k][2]<=1080)
    a=r[j][0]
    p=next((k for k in range(start,j)if r[k][2]>=-1090),j)
    return [i,a,p,j,r[start][:6],r[max(p-2,start):j+1]]
def startbank(write):
    roots=hold.unpacked('low')[0];s={}
    for i,b,*_ in roots:s.setdefault(b[0],i)
    I=sorted(s.values())
    o=many([(i,edge(i))for i in I],inspect_prev)
    print('starts',len(o),archive('dips',o,write))
def outline():
    low=Counter();a=[];Z=Counter()
    for i,t,p,j,v,b in load('dips'):
        for k,x,y,u,w,m,d,*_ in b[:-1]:
            if m!='Normal' or not d or not 1080<-y<1082.5:continue
            if x<1657.68:
                low[round(x)]+=1
                a.append((abs(x-1657.1),k,i,x,y,u,w))
            Z[(k,round(x))]+=1
    print('bays',sum(low.values()),sorted(low.items()),'nearest',sorted(a)[:4])
    print('popular',Z.most_common(8))
if __name__=='__main__':
    if '--write'in sys.argv:startbank(True)
    outline()
~~~~~~

<a id="src-atoms6-py"></a>
## atoms6.py

[回到本节](README.md)

~~~~~~python
"""Small replay-only cut obstruction: do not import fitting code, the
calibration table, or the calendar solver. Reads actual positions in order."""
import math,sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'method'))
from cases import Batch,g,fbase,req,need,ROOM,gzip,json,C,sh,native,request
INF=10**7
def corpus(words):
    with Batch()as b:
        states=b.run([req(s)|dict(rows='all')for k,s,stop in words])
    ret=[]
    for (key,p,stop),s in zip(words,states,strict=True):
        r=s['frames'];time=s['times']
        need(len(r)==len(time)==r[-1][0]-fbase and s['time']==time[-1]and
             all(y-x in (0,C)for x,y in zip([0]+time,time)),'clock')
        inside=[(j-fbase-1,n)for j,e,n in s['events']if e=='entered']
        leave=[(j-fbase-1,n)for j,e,n in s['events']if e=='room']
        need(len(inside)>=7 and [n for j,n in inside[:10]]==ROOM[1:min(11,len(inside)+1)],'arrival')
        origin=time[inside[6][0]]//C-973
        def t(j):return time[j]//C-origin
        seg=[]
        for i in (7,8,9):
            if i>len(inside)or i>stop:seg.append((INF,INF,[]));continue
            j=inside[i-1][0];u=len(r)-1-int(s['stop']!='done');a=INF
            if len(leave)>i:
                u,n=leave[i];need(j<u and n==ROOM[i+1],'exit')
                a=t(u)
                if i<len(inside):need(inside[i]==(u+40,n)and t(u+40)==a+40,'camera')
            obs=[(t(q),(x,-x,-y,y))for q in range(j,u+1)for x,y in [r[q][1:3]]]
            seg.append((t(j),a,obs))
        end=t(inside[9][0]) if len(inside)>=10 and not isinstance(key[0],int) else INF
        ret.append((seg,end))
    return ret
def earliest(samples,m,t,integer):
    # Each atom must fire no earlier than t on every test. The disjunction
    # of all such atoms gives the strongest possible shot at every deadline.
    before=list(samples[0][0][m][2][0][1])
    for rooms,end in samples:
        for day,y in rooms[m][2]:
            if day>=t:break
            before=[max(a,b)for a,b in zip(before,y,strict=True)]
    if integer:before=list(map(math.floor,before))
    canIn=all(r[m][0]>=t for r,e in samples)
    first=[]
    for rooms,end in samples:
        a,b,w=rooms[m]
        first.append(a if canIn else next((d for d,q in w if any(
             (math.floor(x) if integer else x)>h for x,h in zip(q,before,strict=True))),b))
    return before,first
def cuts(samples,m,integer):
    ref=samples[0][0][m]
    out=[];bad=[]
    for t in range(ref[0],ref[1]+1):
        limits,v=earliest(samples,m,t,integer)
        if min(v)<t:
            j=v.index(min(v))
            need(samples[j][0][m][1]<t,'only a fallback can be forced early')
            bad.append([t,~j])
            continue
        fail=[i for i,(d,(_,e))in enumerate(zip(v,samples,strict=True))if e<INF and d>t+e-1438]
        if fail:bad.append([t,fail[0]])
        else:out.append(t)
    return out,bad
def detail(samples):
    return [[cuts(samples,m,i)[0] for m in range(3)]for i in (True,False)]
def single(samples):
    active=[]
    for m in range(3):
        a,b,w=samples[0][0][m]
        days=set()
        for k in range(4):
            for h in range(math.floor(w[0][1][k])+1,math.floor(max(v[k]for t,v in w))+1):
                arrival=[next((t for t,v in rooms[m][2] if v[k]>=h),rooms[m][1])for rooms,e in samples]
                if min(arrival)==arrival[0] and all(e>=INF or t-arrival[0]<=e-1438 for t,(_,e)
                             in zip(arrival,samples,strict=True)):days.add(arrival[0])
        for k in (0,1):
            fee=samples[0][0][m][k]
            if all(rooms[m][k]>=fee and (e>=INF or rooms[m][k]-fee<=e-1438)
                   for rooms,e in samples):days.add(fee)
        active.append(sorted(days))
    return active
def check():
    f=base/'small.gz'
    need(sh(f)=='f654ec569ab7ad242f3eddcb7cebc558c3a74296b4cff9072e43cc5de0760dcc','reduced core')
    words=json.load(gzip.open(f))
    need(len(words)==32 and words[0][1]==request(g.ROW)['inputs']and native()[0][7]==973,'control')
    s=corpus(words)
    col=single(s)
    days,real=detail(s)
    need(max(col[0])==984 and not col[1] and min(col[2])==1398,'individual')
    need(days==[list(range(973,985)),list(range(1177,1184)),[1398]],'integer OR')
    need(max(real[0])==985 and min(real[1])==1176 and max(real[1])==1184,'real test')
    return dict(single=col,integer=days,real=real,limits=earliest(s,0,1007,False)[0])
if __name__=='__main__':print(check())
~~~~~~

<a id="src-calendar6-py"></a>
## calendar6.py

[回到本节](README.md)

~~~~~~python
"""Check whether a one-bit price is necessary on A, using actual
first arrivals rather than prices assigned to unrelated actors."""
from notch import *
import core6 as co
def oldinput(k,targets):
    if isinstance(k,str):return request(co.inventory()[k])['inputs']
    if isinstance(k[0],int):return co.strikegrid.offer(k)
    name,i=k
    if name=='target':return targets[tuple(i)]
    # For old descendants up to A the original 6b-ready word is sufficient.
    if name in ('new','low'):return edge(i)
    if name=='ridge':return W.tape(i)
    raise KeyError(k)
def cap(s,limit):
    p=[]
    for u in s:
        n,sp,v=u.partition(',');b=min(int(n),limit)
        if b:p.append(str(b)+sp+v)
        limit-=b
        if limit==0:break
    return tuple(p)
def pickA(dummy,s):
    high=len(s['times'])-int(s['stop']=='death')
    t,j=W.marks(s)[6][:2]
    j-=1
    fs=s['frames'];ts=s['times']
    first=next((k for k in range(j,high) if fs[k][2] is not None and -fs[k][2]<=1080),None)
    if first is None:return [t]
    k=first
    need(k>j and -fs[k-1][2]>1080 and ts[k]-ts[k-1]==C,'actual first crossing')
    return [t,ts[k]//C-t+973,k+1,fs[k-1][1:5],fs[k][1:]]
def col(p,d,name):
    return d[:,next(i for i,v in enumerate(p)if co.lname(v)==name)]
def collect(p,d,names,write=False):
    targets={tuple(k):v for k,v in co.aftergate.plans()}
    L=col(p,d,'6a:z<=1080')
    tables={};refs=[]
    for i,k in enumerate(names):
        if L[i]==30000:refs.append(-1);continue
        start=oldinput(k,targets)
        pr=cap(start,1120)
        refs.append(tables.setdefault(pr,len(tables)))
    print('bank',len(names),'inspect',len(tables),'missing',refs.count(-1),flush=True)
    rows=many(list(enumerate(tables)),pickA)
    short=[j for j,r in enumerate(rows)if len(r)==1]
    if short:
        print('extend',len(short),flush=True)
        extra=[]
        for j in short:
            links=[i for i,k in enumerate(refs) if k==j]
            a=oldinput(names[links[0]],targets)
            need(len(links)==1 or all(cap(oldinput(names[i],targets),1210)==cap(a,1210)for i in links),'split after 1120')
            extra.append((j,cap(a,1210)))
        for (j,a),r in zip(extra,many(extra,pickA),strict=True):rows[j]=r
    mismatches=[(i,names[i],int(L[i]),rows[r])for i,r in enumerate(refs)
           if r>=0 and (len(rows[r])<2 or rows[r][1]!=1007+L[i])]
    need(not mismatches,('observed vs expected A',len(mismatches),mismatches[:1]))
    print('arrivals',Counter((r[1],r[-1][4])for r in rows).most_common(10))
    print(archive('invoices',[digest(names),refs,rows],write))
def old():
    p,d,n=co.final_data()
    need(len(n)==55426 and len(p)==1402,'old scope')
    return p,d,n
def view():
    d,I,H=load('invoices')
    print('totals',len(I),len(H))
    c=Counter((r[1],r[-1][4])for r in H)
    print(c.most_common(15))
    print([(fee,len(v),min(v),max(v)) for fee in range(1007,1012)if(v:=[r[-1][2]for r in H if r[1]==fee])])
if __name__=='__main__':
    if '--write'in sys.argv:collect(*old(),True)
    view()
~~~~~~

<a id="src-hinge6-py"></a>
## hinge6.py

[回到本节](README.md)

~~~~~~python
"""Buy both extremes. Construct the same obstruction using the true
reference 6a entrance and not only a different 6-prefix."""
from turn6 import *
from calendar6 import pickA
from itertools import combinations
def inlet(u):
    return (stock()[2] if u==233 else raw(edge(394)))[:1048]
def table():
    # No landing test in the proposal stage except k=19. Choose a
    # witness in each projected cell. Never load this projection as state.
    candidates={}
    for u,n in [(226,6),(233,5)]:
        good={}
        for T in combinations(range(1,17),n):
            speed=6*u;x=0
            for j in range(1,20):
                speed=step(speed,1 if j in T else -1,'ground' if j==19 else'air')
                x+=speed
                if j==7 and x>=24.5*360:break
            if j==19 and 17100<=x and x+east(speed,17)<=13564:
                good.setdefault((speed,x),''.join('R' if k in T else 'L' for k in range(1,20)))
        for (v,x),z in good.items():
            P={(v,x):z}
            for t in range(17):
                N={}
                for (a,b),w in P.items():
                    for key,d in zip('L.R',[-1,0,1]):
                        speed=step(a,d,'air')
                        y=b+speed
                        if y+east(speed,16-t)<=13564:N.setdefault((speed,y),w+key)
                P=N
            for (s,y),w in P.items():
                if 13550<=y<=13564:candidates.setdefault((u,y),w)
    return sorted([[u,y,t]for (u,y),t in candidates.items()])
def previous(u,h):return inlet(u)+[q.strip('.')+(',D'if k==7 and h else '')for k,q in enumerate(
    ('RRRRRLLLR' if u==226 else 'RRRLRLLLLLLLLR') .ljust(36,'L'),1)]
def menu2():
    for u in (226,233):
        high=inlet(u)
        yield [u,'charge'],(stock()[2] if u==233 else raw(edge(394)))[:1082]
        left=10 if u==226 else 9
        for h in range(15,27):
            yield [u,'old',h],high+['R,D']*left+['L,D']*(h-left)+['L,D,X']*5+['R']*27
        for h in [0,1]:yield [u,'east',h],previous(u,h)+ray()
    for u,y,t in table():
        for h in [0,1]:
            head=inlet(u)+[k.strip('.')+(',D'if j==7 and h else '')for j,k in enumerate(t,1)]
            for lane in ['upper','lower']:
                yield [u,'new',y,h,lane],head+ray()+endpart(lane)
def motion(k,s):
    r=pickA(None,s)
    t=frames(s);e=W.marks(s)
    j=e[6][1]-1
    need(e[6][0]==973 and e[6][2:]==[1620,-1176,k[0],135,'Normal',1,0],'inlet')
    first=next((v for v in t[j:len(t)-int(s['stop']=='death')] if v[2]>-1127.5),None)
    if first is None:need(len(r)==1 and k[1]=='old',('missing edge',k))
    ks=[r[1]if len(r)>1 else None,first[0]-973 if first else None,first[1:5] if first else None,r[-1]if len(r)>1 else None]
    z=check_path('local',s) if s['stop']!='cutscene' else None
    if z:span=z['span']
    else:
        need(s['events'][-1][1:]==['cutscene','end_city'],'full')
        h=next(q for q in t[e[7][1]-1:] if q[1]>=2184 or -q[2]>=1254)
        span=h[0]-r[1]
    return [s['stop'],s['time']//C,span,*ks,digest(t)]
def build2(write):
    o=[(k,enc(t))for k,t in menu2()]
    traces=many(o,motion)
    print('fast',len(o),archive('fast',[[k,t,z]for(k,t),z in zip(o,traces,strict=True)],write))
def examine():
    v=load('fast')
    print(table()[:1])
    print(Counter((k[0],z[0],z[1],z[2])for k,w,z in v if k[1]=='new'))
    print('fastest',[k for k,w,z in v if z[0]=='cutscene'][:4])
    print([(k,z[3],z[4],z[6][:3])for k,w,z in v if k[1]in ('charge','east') or k[1]=='old' and k[2]==23])
if __name__=='__main__':
    if '--write'in sys.argv:build2(True)
    examine()
~~~~~~

<a id="src-lattice6-py"></a>
## lattice6.py

[回到本节](README.md)

~~~~~~python
"""Synthesize a late first dip from the low runway by inverting the
horizontal alignment of the subsequent top board. The lattice proposes
inputs only. All successful inputs must be replayed."""
from approach6 import *
# Use 1/360 px and 1/6 px/s. 1629.9167*360=586770; speed 187.5.
start=(1629*360+330,1125)
def solve(stop=52):
    enter={start:''};out={}
    for n in range(1,stop+1):
        nxt={}
        for (x,u),w in enter.items():
            for k in 'L.R':
                aim=-540 if k=='L'else 540 if k=='R'else 0
                a=40 if abs(u)>540 and u*aim>0 else 100
                v=u+min(a,max(-a,aim-u))
                y=x+v
                if y>=1667.5*360:
                    if v<=544 and v>=240:out.setdefault((y,v),w+k)
                elif y>=1628*360 and v>=0:nxt.setdefault((y,v),w+k)
        enter=nxt
        if n%5==0 and out: print(n,len(enter),len(out),flush=True)
        if len(out)>120:break
    print('ground',n,len(out))
    return out

def lines(out):
    res={}
    for (x,u),w in out.items():
        # first and last corrections may be lost to quantization. Keep
        # multiple representatives close to the two opposite thresholds.
        E={(x,u):''}
        for a in range(22):
            nxt={};n=21-a
            for (p,v),t in E.items():
                for k in 'L.R':
                    aim=-540 if k=='L'else 540 if k=='R'else 0
                    j=v+min(65,max(-65,aim-v))
                    y=p+j
                    if y<1655*360 or y-540*n>1658*360:continue
                    if a<=3 and y<1668*360:continue
                    nxt.setdefault((y,j),t+k)
            E=nxt
        for (p,v),t in E.items():
            if 1657.64*360<=p<=1657.69*360:
                key=p
                if key not in res or len(res[key][0])>len(w):
                    res[key]=[w,t,x,u,v]
    return res
def example(write):
    o=lines(solve())
    print([(k/360,v[:2])for k,v in sorted(o.items())])
    return archive('lowWords',sorted(o.items()),write)
if __name__=='__main__':print(example('--write'in sys.argv))
~~~~~~

<a id="src-notch-py"></a>
## notch.py

[回到本节](README.md)

~~~~~~python
"""Actual refutation of a local fee, not a new PB. Raw indices are
0-based. Every candidate starts in 1 and must be timed as one input."""
from approach6 import *
import lattice6
from functools import lru_cache
@lru_cache(None)
def stock():
    board=raw(edge(18569));route=raw(W.proposed(5477))
    ref=raw(request(g.ROW)['inputs'])
    need(len(board)>1083 and len(route)>1280 and ref[1157]=='R,J'and route[1100]=='R,K','stock')
    return board,route,ref
def endpart(lane):
    board,route,ref=stock()
    if lane=='upper':return route[1100:1157]+ref[1157:]
    if lane=='hold':return ref[1100:]
    if lane=='lower':return route[1100:]
    if lane=='lost':return route[1101:]
    raise ValueError(lane)
def slide(w,t,h):
    return [k.strip('.')for k in w+t[:-h]]+[(k+',D').strip(',.')for k in t[-h:]]
def ray():
    return ['R,D,X']*5+['R,D']*14
def notch(index=0,h=2,lane='upper'):
    w,t=load('lowWords')[index][1][:2]
    return stock()[0][:1051]+slide(w,t,h)+ray()+endpart(lane)
def menu():
    # Keep both threshold errors, a one-off source index failure, and
    # the foreground canary of the mistaken direct splice.
    board,route,ref=stock()
    yield 'standard',enc(ref)
    yield 'known-low',enc(route)
    for k in ['lower','lost']:
        yield 'short-'+k,enc(board[:1083]+ray()+endpart(k))
    yield 'hold',enc(notch(lane='hold'))
    for v in range(3):
        for h in range(2,8):
            for k in ['upper','lower']:
                yield f'notch-{v}-{h}-{k}',enc(notch(v,h,k))
def check_path(name,s):
    t=frames(s);e=W.marks(s)
    need(len(t)==len(s['frames'])==len(s['times'])==s['frames'][-1][0]-fbase and t[-1][0]*C==s['time'] and
         all(t1-t0 in (0,C)for t0,t1 in zip([0]+s['times'],s['times'])),'paid')
    high=len(t)-int(s['stop'] in ('death','room'))
    def cut(i,pred):
        if len(e)<i:return None
        start=e[i-1][1]-1;lim=(e[i][1]-40 if len(e)>i else high)
        return next((j for j in range(start,lim)if pred(t[j])),None)
    a=cut(7,lambda r:-r[2]<=1080)
    b=cut(7,lambda r:-r[2]<=1040.5)
    h=cut(8,lambda r:r[1]>=2184 or -r[2]>=1254)
    def stamp(j):return None if j is None else [j,t[j]]
    end=s['stop']=='cutscene' and s['events'][-1][1:]==['cutscene','end_city']
    span=None if h is None else t[h][0]-t[a][0]
    z=dict(name=name,stop=s['stop'],room=s['room'],completed=end,
      a=stamp(a),b=stamp(b),h=stamp(h),span=span,total=s['time']//C,gate=e[6:10],
      trace=digest(t),events=digest(s['events']))
    if name.startswith('notch-'):
        z['probe']=[t[j]for j in (1068,1090,1091,1095,1109,1120,1166)if high>j]
    if h:z['before']=t[h-1]
    if end:
        original=dict(menu())[name]
        need(len(raw(original))>=len(t),'real input length')
        paid=data(name,[original],s)[1]
        need(paid[-1]==z['total'],'matching prices')
        z['paid']=paid
    return z
def movies(write):
    a=list(menu());result=many(a,check_path)
    print('films',len(a),archive('films',[[n,x,y]for (n,x),y in zip(a,result,strict=True)],write))
    print(Counter((z['stop'],z['span'],z['total'])for z in result))
    print([r['name']for r in result if r['span'] is not None and r['span']<170])
if __name__=='__main__':movies('--write'in sys.argv)
~~~~~~

<a id="src-refit6-py"></a>
## refit6.py

[回到本节](README.md)

~~~~~~python
"""Unchanged old domain + new physical rows. Independent accounting of the
formerly indispensable 1007, not a lower bound on game motion."""
from stress import *
import verify_partition as vp
def snapshot(s,p):
    t=brief(s)
    z=[]
    for i in range(7,11):
        spec=[q for q in p if q.i==i]
        if i>=len(t):z+=[30000]*len(spec)
        else:z.extend(co.hits(t[i],spec))
    return [a-q.g-(t[7][0]-973) if a<30000 else 30000 for a,q in zip(z,p,strict=True)]
def newrows(p):
    def cb(k,s):
        a=pickA(k,s)
        gate=W.marks(s)
        r=gate[8][2:6] if len(gate)>8 else None
        return snapshot(s,p),a,r
    v=many(list(menu()),cb)
    keys=[x[0]for x in menu()]
    need([x[2]['name']for x in load('films')]==keys,'ordering')
    return np.array([u for u,a,r in v],dtype='i2'),keys,[a for u,a,r in v],[r for u,a,r in v]
def dry(p,d,keys):
    simple=co.paths.solve(p,d,range(len(p)))
    days,ev,V=co.all_or(p,d)
    left=[(t,k)for i,t,k in ev if i==7]
    print('revised dates',days,'latest',left[-1],flush=True)
    print('single',simple['b']['optimum'],simple['b']['gap'],simple['b']['chain'],flush=True)
    print('or',vp.optim(p,d)['unions']['b']['chain'],flush=True)
def refit(p,d,n):
    ids,ref,A=load('invoices')
    need(digest(n)==ids and len(n)==len(ref),'invoice IDs')
    mat,N,Z,R=newrows(p)
    Q=np.vstack((d,mat))
    K=n+N
    print('test',Q.shape,flush=True)
    saved=co.manifest()[0]
    ai=[A[r] if r>=0 else None for r in ref]+Z
    u=[saved[str(k)][3] if str(k)in saved else None for k in n]+[r[2]if r else None for r in R]
    L,split,D,dispatch,seven=co.keymarks(p,Q)
    H=split(1177,1254,2184)
    plus=np.zeros(len(K),dtype='i2')
    clock=np.copy(D)
    for i,(a,v)in enumerate(zip(ai,u,strict=True)):
        if L[i]<30000:
            need(len(a)>1 and a[1]==1007+L[i],('a3',i))
            plus[i]=int(a[4][2]>0)
        if v is not None:
            need(D[i]<30000,'uncredited row')
            clock[i]+=4*int(v<390)
        else:need(D[i]>=30000,'missing velocity')
    bad=(L>H)
    print('old inequality false',int(sum(bad)),[K[i] for i in np.where(bad)[0][:2]],'prices',int(sum(plus)),flush=True)
    need((L>=plus).all()and (L-plus<=H).all()and (H<=clock).all()and
         (clock<=dispatch).all()and (dispatch<=seven).all(),'price test')
    return Q,K,[L,plus,H,clock,dispatch,seven]
def direct():
    p,d,n=old()
    Q,K,v=refit(p,d,n)
    dry(p,Q,K)
if __name__=='__main__':direct()
~~~~~~

<a id="src-stress-py"></a>
## stress.py

[回到本节](README.md)

~~~~~~python
"""Recast the arrival at the low plate, not the suffix after it.
User's anti-splice rule: rerun each candidate from the chapter start."""
from calendar6 import *
def offers():
    # Two fixed controls, then a finite catalogue of tested histories.
    dips=load('dips');bank={}
    for i,t,p,j,st,R in dips:
        for m,z in enumerate(R[:-1]):
            n=z[0]-st[0]
            if not(29<=n<=33 and z[5]=='Normal' and z[6]==1):continue
            r=j+1-len(R)+m
            # Deliberately *proposal* deduplication, never a proof of equivalence.
            bank.setdefault((n,*z[1:5]),(i,r+1))
    items=[(17917,1079),(5477,1080)]
    for k in sorted(bank):
        if bank[k]not in items:items.append(bank[k])
    for i,r in items:
        w=raw(edge(i))[:r]
        for key in ('D,X','R,D,X','L,D,X','D,Z'):
            yield [i,r,key],enc(w+[key]*8+['R']*15)
def check(k,s):
    z=pickA(k,s)
    return z+[s['stop'],s['time']//C]
def replay(write):
    O=list(offers())
    M=many(O,check)
    print('casts',len(M),archive('casts',[[i,z]for (i,v),z in zip(O,M,strict=True)],write))
def stats():
    a=load('casts');D=Counter();pop=Counter()
    found={}
    for name,r in a:
        D[(name[2],r[-2])]+=1
        if len(r)==3:continue
        t,k,j,prior,body,stop,end=r
        category=(body[4],int(body[2]>0)-int(body[2]<0))
        pop[category]+=1
        if category not in found or k<found[category][1][1]:
            found[category]=[name,r]
    print('motions',pop);print('trials',D)
    for q,r in found.items():print(q,r)
if __name__=='__main__':
    if '--write'in sys.argv:replay(True)
    stats()
~~~~~~

<a id="src-thin-py"></a>
## thin.py

[回到本节](README.md)

~~~~~~python
"""First-flight challenge census. Old sources retained by ID, new
failures kept along with usable complete traces."""
from refit6 import *
import atoms6
def extra(src):
    c=load('casts')[0]
    w=next(offers())[1]
    need(c[0]==[17917,1079,'D,X'],'vertical control')
    return [[n,y,9]for n,y,z in load('films') if n in src]+[['straight',w,7]]
def build_small(p,Q,K,write):
    q=co.compressed(p,Q,K,984,1398)
    new={k:s for k,s in menu()}
    keys=list(q['names'])
    print('core',len(keys),flush=True)
    jobs=co.make_jobs([k for k in keys if not isinstance(k,str)or k not in new])
    for n in ['notch-0-2-upper','notch-0-2-lower','notch-1-2-upper']:
        if n not in keys:keys.append(n)
    jobs.extend(extra([k for k in keys if isinstance(k,str)and k in new]))
    print('small',len(jobs),archive('small',jobs,write),flush=True)
    return q
def make_rows(p,d,n,write):
    Q,K,v=refit(p,d,n)
    archive('residual',[q.tolist()for q in v],write)
    small=build_small(p,Q,K,write)
    a=vp.optim(p,Q)
    summary=[[e[0],e[1],e[2]]for e in a['earliest'] if (e[0]==7 and e[1]==984) or e[0]==8 and e[1]==1177]
    print('charges',summary,flush=True)
    z=v[2]
    ok=[]
    for day in range(984,972,-1):
        # earliest disjunction in 6a. For H take the fixed fork.
        u,e,q=co.all_or(p,Q,8,7)
        j=next(j for j,r in enumerate(e)if r[1]==day)
        branch=q[j]
        ok.append([day,int(sum(branch>z)),e[j][-1]])
    print('comes before H',ok[:4])
    print('fees',[(k,a[k]['b']['optimum'],a[k]['g']['optimum'])for k in ('single','unions')])
    bad=np.flatnonzero(v[0]>v[2])
    ai=load('invoices')
    info=dict(forbidden=small,span=a,prior=digest(n),invoiceCount=len(ai[2]),arrivalCount=len(ai[1])-ai[1].count(-1),
      changed=[K[r]for r in bad],charges=digest([q.tolist()for q in v]),n=len(K),before=ok)
    return info
if __name__=='__main__':
    out=make_rows(*old(),'--write' in sys.argv)
    print(archive('pattern',out,'--write'in sys.argv))
~~~~~~

<a id="src-three-py"></a>
## three.py

[回到本节](README.md)

~~~~~~python
"""Three complete counterexamples on the SAME chamber opening. No
candidate or search caches, predicted state, or room splice. All times
from the project's C# simulator starting at the actual chapter start."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'method'))
from cases import Batch,need,g,req,request,sh,native,ROOM,C,fbase,digest
left=['9,R,D','14,L,D','5,L,D,X','11,R','1,R,J','42,R']
right=['3,R','1,L','1,R','5,L','1,R','12,L','1','10,L','2',
       '5,R,D,X','14,R,D','8,R,K','3,R,G,K','10,U,X','1,D,J',
       '7,R,U,K','1,R,J','13,R,U,K','1,R,G,K,Z','3,R,Z','3,R,K',
       '3,R,J','1,L,J','2,R','1,L,J']
def inputs():
    ref=g.sim.expand(request(g.ROW)['inputs'])
    out=[ref[:1048]+g.sim.expand(left)+ref[1100:],ref,
         ref[:1048]+g.sim.expand(right)+ref[1157:]]
    return [g.sim.compress(w)for w in out]
def check():
    need(sh(g.START)=='fd9d2345ccf1f688e13e92a4533b4e167c0244f46f306f5d722ad2a0b1afa11a'
         and sh(g.EXE)=='1118104b54b31f896e7e9266b6f65c1b4bda05f7b8efb5a4f2808cae27aecaed','start/solver')
    tapes=inputs()
    allrows=[]
    with Batch()as b:
        results=b.run([req(w)|dict(rows='all')for w in tapes])
        # Compare raw player fields at the first aligned read, later ground
        # jump and 6b arrival. This is not equality of hidden game states.
        fields=[]
        for j in [1164,1170,1249]:
            c,d=b.run([req(g.sim.compress(g.sim.expand(w)[:j+k]))|dict(player=True)
                       for w,k in zip(tapes[1:],[0,3])])
            fields.append([j,sorted(t for t in set(c['player'])|set(d['player'])
                       if c['player'].get(t)!=d['player'].get(t))])
    for s in results:
        t=s['times'];r=s['frames']
        need(s['stop']=='cutscene'and s['events'][-1][1:]==['cutscene','end_city']
          and s['time']==t[-1]and len(t)==len(r)and s['events'][-1][0]==fbase+len(t)
          and all(row[0]==fbase+i+1 for i,row in enumerate(r))
          and all(b-a in(0,C)for a,b in zip([0]+t,t)),'chapter')
        arrivals=[(z-fbase-1,n)for z,k,n in s['events']if k=='entered']
        departures=[(z-fbase-1,n)for z,k,n in s['events']if k=='room']
        need([n for i,n in arrivals]==ROOM[1:20] and
             all(j==i+40 and u==v and t[j]-t[i]==40*C for (i,u),(j,v)in
                 zip(departures,arrivals,strict=True)),'rooms')
        a,b,c,d=[arrivals[j][0]for j in range(6,10)]
        i=next(p for p in range(a,b-39) if -r[p][2]<=1080)
        h=next(p for p in range(b,c-39) if -r[p][2]>=1254 or r[p][1]>=2184)
        price=[t[p]//C for p in [a,i,b,h,c,d,-1]]
        allrows.append(dict(dates=price,toH=price[3]-price[1],lower=1438-price[5]+price[1],
             upper=price[1],pre=r[i-1][1:],A=r[i][1:],H=r[h][1:],
             frameDigest=digest(r),timeDigest=digest(t)))
    need(all(s['frames'][:1048]==results[1]['frames'][:1048] and
        s['times'][:1048]==results[1]['times'][:1048]for s in results),'common start')
    a,b,c=allrows
    need(native()[0][7:11]==[973,1159,1297,1438] and
        [x['dates'][-1]for x in allrows]==[2917,2887,2890] and
        [x['dates'][1]for x in allrows]==[1003,1007,1011] and
        a['upper']==1003<b['lower']==b['upper']==1007<c['lower']==1008
        and c['toH']==169 and b['toH']==170,'three disjoint prices')
    ref,alt=results[1:]
    need(len(ref['frames'])+3==len(alt['frames']) and
        all(x[1:]==y[1:]and u+3*C==v for x,y,u,v in zip(
         ref['frames'][1163:],alt['frames'][1166:],ref['times'][1163:],alt['times'][1166:],strict=True))
         and ref['frames'][1162][1:]!=alt['frames'][1165][1:],'aligned observations')
    return dict(words=tapes,records=allrows,fieldChanges=fields)
if __name__=='__main__':
    for v in check()['records']:print(v['dates'],'A price:',v['lower'],v['upper'])
~~~~~~

<a id="src-turn6-py"></a>
## turn6.py

[回到本节](README.md)

~~~~~~python
"""Downward fork at the spike board. Game-conditioned integer envelopes,
separate from the finite calendar test. x units 1/360, velocity 1/6.
Heights 1/60000 pixel, with independent rounding allowances."""
from notch import *
from itertools import product
EPS=5 # units of 1/360 px
def step(v,d,mode):
    a=540*d
    if mode=='duck':a=0;rate=50
    else:rate=(26 if mode=='air' else 40) if abs(v)>540 and a*v>0 else (65 if mode=='air'else 100)
    return v+min(rate,max(-rate,a-v))
def extend(P,modes):
    N={}
    for v,x in P.items():
        for d,s in product((-1,0,1),modes):
            u=step(v,d,s)
            N[u]=max(N.get(u,-10**9),x+u)
    return N
def area(u):
    # Any blocked steps between impact and restoration can be omitted.
    # Keep one maximum cumulative east motion per last nominal speed.
    p={6*u:0};basis={}
    for j in range(1,20):
        a=extend(p,['air'])
        b=extend(p,['air','ground','duck'])
        basis[j]=(a,b)
        p=a
    return basis
def allspeeds(P,mode,n):
    return {v for t in range(1,n+1)for v,x in P[t][mode].items() if x+EPS>=17100}
def inverse(u):
    # Backward test the maximum early eastward motion, never using
    # forward labels: end speed may not exceed w.
    @lru_cache(None)
    def best(v,n,mode,w):
        if not n:return 0 if v<=w else -10**8
        moves=['air','ground','duck'] if mode and n==1 else ['air']
        return max(x+best(x,n-1,mode,w) for x in {
            step(v,d,m)for m in moves for d in (-1,0,1)})
    return lambda w,mode,k:max(best(6*u,n,mode,w) for n in range(1,k+1))
def ceiling_after(v,n):
    # Minimum horizontal displacement given a nonnegative final velocity.
    return sum(max(-540,v-65*j,-65*(n-j))for j in range(1,n+1))
def fallmax(n):
    # .0..33 Normal before any new F0. Fastest gravity from vy=135.
    return sum(min(240,150 if t==1 else 160+5*(t-2)) for t in range(1,n+1))*1000+8*n
def east(v,n):
    return sum(max(-540,v-65*j)for j in range(1,n+1))
def xpos(v,k,n):
    return 600300+east(v,n-k)-EPS # 1667.5*360
def remain(k,n,ys):
    # Before K-1: first drop has not occurred yet.
    return max(1176*S-fallmax(n),1127*S+S//2-(n-k+1)*240010) - ys

def turn(u):
    p=area(u);inv=inverse(u)
    out=[]
    for k in range(16,20):
        mode=int(k>16)
        speeds=allspeeds(p,mode,k);v=min(speeds)
        lift=[inv(w,mode,k)for w in(v-1,v)]
        need(lift[0]+EPS<17100<=lift[1]+EPS,'inverse')
        normal=min(xpos(v,k,t) for t in range(k,34))
        # A new pure downward dash can steer after its natural end.
        vertical=min(xpos(v,k,t)-540*max(0,28-t-11) for t in range(k,28))
        need(normal>1660.5*360 and vertical>1664.5*360,'not west enough')
        diag=[]
        for t in range(k,28):
            j=28-t
            lg=remain(k,t,min(j,10)*169710+max(0,j-10)*240010)
            if lg>1080*S+S//2:continue
            lx=xpos(v,k,t)-min(j,11)*1019-540*max(0,j-11)
            # Only j<=3 can get this far down. No natural end reachable.
            need(k==16 and j<=3 and lx>1664.5*360,'short DL')
            diag.append([t,j,lg,lx])
        pos=min(600300+ceiling_after(v,t-k)-EPS for t in range(k,38))
        eastcast=min(xpos(v,k,t)for t in range(k,35 if u==230 else 36))
        need(pos>1660.5*360 and eastcast+1018>1660.5*360,'fast payment')
        out.append([k,v,lift,normal,vertical,diag,pos,eastcast])
    return out
def geom():
    m,r,attr,F=atlas();a=r['6a'];E=a['entities']
    need([q['type']for q in a['triggers']]==['cameraTargetTrigger'],'crossing')
    need(attr['6a']['windPattern']=='None' and not attr['6a']['space'] and not attr['6a']['underwater'],'conditions')
    clips=[e for e in E if e['x']<1744]
    solid=[[x,h]for x in range(1616,1728,8)for h in range(1056,1200,8)if(x//8,-h//8)in F]
    lines=[(x,h)for x,h in solid if 1080<=h<=1176 and x<1696]
    need(set(lines)=={(x,h)for l,r,b,t in [(1616,1640,1080,1128),(1648,1656,1176,1176),
             (1688,1696,1152,1176)]for x in range(l,r,8)for h in range(b,t+1,8)},'turn section')
    need(all([1696,h]in solid for h in range(1072,1177,8)),'east wall')
    need(sorted((e['type'],e['x'],-e['y'],e.get('width',0))for e in clips if e['x']<1728)==
       [('jumpThru',1640,1128,24),('jumpThru',1664,1080,32),('spikesUp',1664,1080,32)],'low boards')
    need(fallmax(15)<48*S-S//2 and (1176*S-fallmax(15))>1128*S+S//2,'no early K')
    return dict(tiles=solid,entities=clips)
def tables():
    xs={str(u):turn(u)for u in range(216,235)}
    vv=[e for q in xs.values() for e in q]
    need(len(vv)==76 and min(x[3] for x in vv)==597805 and min(x[4]for x in vv)>599220,
         'whole speed strip')
    # A larger opening-speed set needs extra information. Deny
    # blanket extension of the powered 38, or of unspent 34.
    alerts=[[u,k,min(allspeeds(area(u),1,19)),xpos(min(allspeeds(area(u),1,19)),19,k)]
             for u,k in [(230,35),(235,33)]]
    need(alerts[0][3]+1018<=597780 and alerts[1][3]<=597780,'price sensitivity')
    return dict(geometry=geom(),xs=xs,alerts=alerts)
if __name__=='__main__':print(tables()['xs'])
~~~~~~

<a id="src-verify-notch-py"></a>
## verify_notch.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. --full rebuilds the surveys; --write for maintenance only."""
from hinge6 import *
import three, thin, calendar6, atoms6, stress, approach6, subprocess,re
import core6 as co
def anchors():
    need(sh(HERE/'certificate.json')=='3221e7dc451cdfb17285d61b21c23ca779dd6523e3cc19fcdad7aad111fc4d70','old fork')
    prev=read(HERE/'certificate.json')
    need(all(sh(HERE/n)==h for n,h in prev['files'].items()),'fork sources')
    need(prev['sources']==json.loads(compact(constants())),'old sources and geometry')
    need(sh(KB/'Player.cs')=='25d9229130b3c83b3bd207389254944f98ae4ef8fc257e8eb23be13732c5907a','player')
    old=read(co.TOP/'report.json')
    need(all(sh(co.TOP/fs)==h for fs,h in old['sources'].items() if fs.endswith(('.py','.gz'))),'matrix')
    with Batch()as b:
        x=b.run([req(enc(inlet(u)))|dict(player=True)for u in (226,233)])
    labels=[]
    for u,s in zip((226,233),x,strict=True):
        p=s['player']
        need(s['events'][-1]==[fbase+1045,'entered','6a'] and s['time']==973*C and
          s['frames'][-1][1:]==[1620,-1176,u,135,'Normal',1,0] and
          p['maxFall']==160 and p['lastLiftSpeed']==p['currentLiftSpeed']==p['movementCounter']==[0,0]
          and p['DashDir'][1]<0 and all(p[k]<=0 for k in
          ['jumpGraceTimer','varJumpTimer','forceMoveXTimer','hopWaitX','dashCooldownTimer',
           'wallSpeedRetentionTimer','wallBoostTimer','dashAttackTimer','Engine.FreezeTimer']),'source player')
        labels.append([u,digest(inlet(u)),s['frames'][-1]])
    return labels
def leanproof():
    p=ND/'Notch.lean';w=p.read_text(encoding='utf-8')
    m=re.findall('^theorem (\\w+)',w,re.M)
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    z=subprocess.run([exe,'-DwarningAsError=true',p],check=True,capture_output=True,text=True,timeout=45)
    rows=z.stdout.splitlines()
    need(len(rows)==len(m)==10 and not z.stderr,'Lean')
    for n,r in zip(m,rows,strict=True):
        need(r.startswith("'Notch."+n+"'")and not any(p in r for p in ('sorryAx','ofReduceBool')),'axioms')
    return rows
def charge(v):
    if v[5]:return 1007
    return 1008 if v[4]=='Dash' and v[2]>0 and v[3]>0 else 1003
def check_calendar(trio):
    bank=load('pattern');ids,refs,iv=load('invoices')
    need(ids==bank['prior'] and len(refs)==55426 and
      len(iv)==11298 and refs.count(-1)==1408,'census')
    actors=[r for r in iv if not r[4][5]]
    need(len(actors)==3 and all(r[1]>=1008 and r[4][2]==0 for r in actors),'original spent')
    # Calendar6's recorded order is from normalized 6a intake.
    # The only earlier-than-1007 prices in the old rows are 3 spent
    # bodies, so check NONE received H less than 174 ticks later.
    body=load('residual')
    need(bank['charges']==digest(body)and len(body)==6,'charges')
    l,bit,h,r,out,f=body
    need(all(len(v)==55467 for v in body),'complete ledger')
    counts=Counter();cursors=[]
    for i,ref in enumerate(refs):
        if ref<0:need(l[i]==30000,'A sentinel');continue
        a=iv[ref]
        need(a[1]-1007==l[i],'timestamp')
        fee=charge(a[4]);counts[fee]+=1
        s=a[1]-fee
        need(0<=s<=h[i]<=r[i]<=out[i]<=f[i],'repaired price')
        if fee!=1007:cursors.append([i,s,h[i]])
    need(bank['before'][0]==[984,0,['6a:x>=1654','6a:z<=1127']]and
         bank['span']['possible']==dict(zip(['6a','6b','6c'],[list(range(973,985)),list(range(1177,1184)),[1398]])),
         'price boundaries')
    need([bank['span'][kind][k]['optimum']for kind in ('single','unions')for k in ('b','g')]==
          [334,414,175,215],'gap')
    casts=load('casts');tests=Counter()
    for k,row in casts:
        if len(row)==3:continue
        tests[(row[4][4],row[4][2]==0)]+=1
        need(charge(row[4])<=row[1],'sweep price')
    need(len(casts)==2980 and sum(tests.values())==1397 and casts[0][1][1]==1007 and
       casts[0][1][4][2:6]==[0,240,'Dash',0],'not by Dash')
    panels=[(k,w) for k,w,z in load('films')+load('fast')]
    panels+=[(['three',i],w)for i,w in enumerate(trio['words'])]
    def one(k,s):
        # Truncate at the last charged event, do not charge a death.
        a=pickA(k,s);m=W.marks(s)
        if len(a)==1:return [k,None]
        v=a[4];fee=charge(v);terms=[a[1]-fee]
        if len(m)>=8:
            rows=frames(s);lo=m[7][1]-1
            end=m[8][1]-40 if len(m)>8 else len(rows)-int(s['stop']=='death')
            seen=next((r[0]for r in rows[lo:end]if r[1]>=2184 or r[2]<=-1254),None)
            if len(m)>=9 and seen is None:seen=m[8][0]-40
            if seen is not None:terms.append(seen-1177)
        if len(m)>=9:terms.append(m[8][0]-(1297 if m[8][4]>=390 else 1293))
        if len(m)>=10:terms.append(m[9][0]-1438)
        need(m[6][0]==973 and 0<=min(terms)and terms==sorted(terms),('late pricing',k,terms))
        return [k,fee,terms]
    issued=many(panels,one)
    need([r[1]for r in issued[-3:]]==[1003,1007,1008],'3 prices')
    return dict(old=dict(counts),spent=cursors,extended=issued,pressure=sorted([[k[0],k[1],n]for k,n in tests.items()]))
def survey():
    # Regenerate original source motions under all mutations. Earlier
    # research archives are hash-pinned by anchors().
    approach6.startbank(False)
    stress.replay(False)
    p,d,n=calendar6.old()
    calendar6.collect(p,d,n,False)
    z=thin.make_rows(p,d,n,False)
    archive('pattern',z,False)
def controls():
    lattice6.example(False)
    movies(False);build2(False)
    a=load('films');f=load('fast')
    need(len(a)==41 and len(f)==70,'runs')
    need([sum(r['span']==169 and k.endswith(z)for k,w,r in a)for z in ('upper','lower')]==[10,10],
         'both arms')
    need([k for k,w,r in f if r[4] is None]==[[226,'old',15],[233,'old',15]],'missing K')
    results=[]
    for u in (226,233):
        tests=[]
        for label,length,fee in [('charge',34,1007),('old',30,1003),('east',38,1008)]:
            key=[u,label]+({'charge':[],'old':[23],'east':[0]}[label])
            word,v=next((w,r)for k,w,r in f if k==key)
            need(v[3]==973+length and charge(v[6])==fee and
                 v[4]==(16 if label=='old'else 19),'attainment')
            tests.append([key,v[3:7],digest(word)])
        results.append(tests)
    return results
def build(write,full):
    seeds=anchors();z=leanproof()
    if full:survey()
    origin=three.check()
    core=atoms6.check()
    eq=controls()
    exposure=tables()
    ledger=check_calendar(origin)
    files={p.name:sh(p)for p in sorted(ND.iterdir())if p.suffix in('.gz','.py','.lean')}
    out=dict(scope='fixed admission, explicit chamber families and finite proof language; no new game bound',
      globalInterval=[2072,2887],seeds=seeds,mini=core,original=origin,turn=exposure,attained=eq,
      calendar=ledger,axioms=z,files=files)
    b=(compact(out)+'\n').encode();file=ND/'certificate.json'
    if write:file.write_bytes(b)
    need(file.read_bytes()==b,'certificate')
    print('OK',sh(file),'prices',ledger['old'],'conditional 30,34,38; not global')
if __name__=='__main__':build('--write'in sys.argv,'--full'in sys.argv)
~~~~~~
