# thimble · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Thimble.lean](Thimble.lean)

- [arch.py](#src-arch-py)
- [check_thimble.py](#src-check-thimble-py)
- [invoice.py](#src-invoice-py)
- [layers.py](#src-layers-py)
- [lintel.py](#src-lintel-py)
- [loom.cpp](#src-loom-cpp)
- [loom.py](#src-loom-py)
- [loomfilm.py](#src-loomfilm-py)

<a id="src-arch-py"></a>
## arch.py

[回到本节](README.md)

~~~~~~python
"""Extend the first-sweep stop a few columns. Offline only."""
from pathlib import Path
import sys
T=Path(__file__).resolve().parent
sys.path.insert(0,str(T.parent/'runnel'))
from core import *
import pillar
def arch(p,threshold):
    need(3625<=threshold<=3700,'arch column')
    f=D/'pillar.cpp'
    s=f.read_text(encoding='utf-8')
    anchor='(x>=3625&&y>=-2730)'
    need(s.count(anchor)==1,'wrong pillar')
    src=p/'arch.cpp'
    src.write_bytes(s.replace(anchor,'x>='+str(threshold)).encode())
    inc=p/'kernel.inc'; inc.write_bytes(monitor().encode())
    g=pillar.rockgrid(p);e=p/'arch'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,src,'-o',e,capture=False)
    return e,g,[sh(k) for k in (g,inc,src)]
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as d:
        a=arch(Path(d),int(sys.argv[1]))
        for s in sys.argv[2:]:
            z=pillar.scan(a,s[0],int(s[2:]),int(s[1]))
            print(z['rows'][-6:])
~~~~~~

<a id="src-check-thimble-py"></a>
## check_thimble.py

[回到本节](README.md)

~~~~~~python
"""Contract & receipt checker. Recompute all C++ tables with layers.py."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'runnel'))
import check_runnel
from invoice import *
import loomfilm as witness,argparse
for mod in [layers,witness]:
    need(Path(mod.__file__).parent==T,('local import',mod.__file__))
def parents():
    u=cert('runnel')
    need(u['parents']==check_runnel.sources(),'ancestor changed')
    for n,v in u['files'].items():need(sh(D/n)==v,n)
    need(cert('runnel')['bill']['lower']==1828 and cert('runnel')['bill']['west']==1953,'previous interval')
    need(account.clock(u['bill'])==u['clocks'],'previous date checks')
    return {**u['parents'],'runnel':sh(D/'certificate.json')}
def logic():
    ns=('byLayer credit remaining carry water reset ten cold localCold rock nonpure seam sideReset upper '
        'westMotion westSensor westDoor westTape east west aggregate reject deadline').split()
    exe=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    q=subprocess.run([exe,'-DwarningAsError=true',T/'Thimble.lean'],text=True,encoding='utf8',capture_output=True,timeout=80)
    ls=q.stdout.splitlines()
    need(q.returncode==0 and not q.stderr and len(ls)==len(ns) and
         all(s.startswith("'Thimble."+n+"'")for n,s in zip(ns,ls))and
         not any(v in q.stdout for v in ('sorryAx','ofReduceBool')),('Lean',q.stdout[:400],q.stderr[:360]))
    return ls
def challenges(records,q,art,b):
    miss={}
    def reject(key,w,fn):
        try:fn()
        except (ValueError,AssertionError,RuntimeError) as v:
            need(w in str(v),('another error',key,str(v)))
            miss[key]=str(v);return
        raise ValueError('accepted '+key)
    def label(k,where,test):
        c=copy.deepcopy(records[k])
        i,j=where;c['rows'][i][j]+=1
        reject(k+str(where),test,lambda:layers.route(c,k,art[k]))
    label('I9127',(-2,-1),'roof')
    label('U5130',(80,6),'cold interior')
    label('R2101',(-2,6),'reset')
    label('I5127',(-1,9),'last phase')
    label('I6127',(-1,8),'last phase')
    u=copy.deepcopy(records['A'])
    u['chron']['rows'][-1][1]=3669
    reject('pass through 12','breakthrough',lambda:layers.aperture(u,'A',art['A']))
    v=copy.deepcopy(records['U'])
    v['rescan']['rows'][-1][4]=22
    reject('early contact','safety window',lambda:layers.aperture(v,'U',art['U']))
    a=copy.deepcopy(q);a.pop('U5130')
    reject('missing witness','coverage',lambda:signatures(a))
    a=copy.deepcopy(q);a['R2101'][1]=44
    reject('old reload','opening price',lambda:signatures(a))
    c=copy.deepcopy(b['side']['rows'])
    reject('drop date','side interval',lambda:join(c[:-1],q))
    v=copy.deepcopy(cert('runnel')['upperRooms']['side']['rows']);v[44][3]-=1
    reject('free ascent','side price',lambda:join(v,{k:q[k]for k in layers.arches}))
    d=copy.deepcopy(b);d['west']=1974
    reject('unprotected','sign window',lambda:account.clock(d))
    d=copy.deepcopy(b);d['tail']['margin'][0]=0
    reject('tape discount','cassette costs',lambda:account.clock(d))
    g=copy.deepcopy(cert('bubblegate')['cut']['adj']);g['9b'].append('11z')
    reject('new west link','exceptional return',lambda:joins(g))
    x=copy.deepcopy(cert('bubblegate')['cut']['adj']);x['9c'].append('11z')
    reject('premature tape','early doors',lambda:joins(x))
    return miss
def check():
    base=parents();geom=system();logicproof=logic()
    receipts={};q={};art={}
    with tempfile.TemporaryDirectory(dir=T)as tmp:
        p=Path(tmp);a=layers.compile10(p);r=arch(p,3669)
        for k in layers.tenruns+layers.arches:
            body=k in layers.tenruns
            art[k]=a if body else r;receipts[k]=read(layers.file(k))
            q[k]=(layers.route if body else layers.aperture)(receipts[k],k,art[k])
        b=bill(q,cert('bubblegate')['cut']['adj'],west())
        guards=windows(b)
        miss=challenges(receipts,q,art,b)
        print('bill',b['lower'],b['west'],b['tail']['dates'],flush=True)
        f,c=witness.make(p)
        need([c['pairs'],c['unique'],c['first'],c['west'],len(c['dead'])]==[4029,742,[124,3742,-2255],1321,15],'physical controls')
        need(c['sources'][2:]==[cert('runnel')['controls'][k]for k in ('film','exe')],'control path')
        controls=witness.positive(a,f,c)
    files=sorted(p.name for p in T.iterdir() if p.suffix in ('.json','.cpp','.py','.lean')and p.name!='certificate.json')
    return dict(files={k:sh(T/k)for k in files},parents=base,geometry=geom,logic=logicproof,logs=q,
              bill=b,clocks=guards,checks=c,controls=controls,failed=miss,liveAdvanced=False)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    data=check();out=json.dumps(data,ensure_ascii=False,indent=1)+'\n'
    f=T/'certificate.json'
    if args.write:f.write_bytes(out.encode('utf-8'))
    need(read(f)==json.loads(out),'saved result differs')
    print('verified',data['bill']['ms'],data['bill']['westMs'],len(data['logic']),len(data['failed']),data['checks']['pairs'])
~~~~~~

<a id="src-invoice-py"></a>
## invoice.py

[回到本节](README.md)

~~~~~~python
"""From the opening and cut prices to the chapter interval."""
from lintel import *
from account import sealclock
import layers,copy
def partition():
    _,r,_,F=atlas()
    columns=list(range(3812,3829));y=-2197
    blank=[x for x in columns if all(not (box(x+d-4,y-11,8,11)&F)for d in range(-5,6))]
    need(blank==list(range(3817,3824)),'initial wall opportunity')
    # First licence cannot produce a WB past its last turn; no other read
    # of p.attack except setting v and decrementing it before the branch.
    s=layers.kernel()
    take=s[s.index('    void begin('):s.index('    void advance(')]
    need(take.count('p.attack')==1 and 'p.attack&&a.wall'in take and
         take.index('if(v.attack)v.attack--;')<take.index('p.attack&&a.wall')and
         'a.wall=a.left||a.right;'in s and 'a.left|=m.rock(x-i,y,a.stand?6:11);'in s
         and 'a.right|=m.rock(x+i,y,a.stand?6:11);'in s,'licence guard')
    return [[x,[(0,1 if x in blank else 0,130),(2 if x in blank else 1,18,127)]]for x in columns]
def joins(g):
    need(account.tolls(g)==cert('runnel')['bill']['tail']['graph'],'alternative')
    step=sealclock.steps
    # Leaving 10a directly for 10 before the first 11 east is impossible
    # even for an unlimited horizontal dash (same solid curtain).
    a={x:[k for k in g[x]if k!='11:E']for x in g}
    prev=step(a,'10a','11z')
    need('10'in a['10a'],'missing challenge')
    a['10a'].remove('10')
    d=[prev,step(a,'10a','11z'),step(g,'11z','11:E'),step(g,'1','11z')]
    need(d==[3,4,4,17],'early doors')
    need([u for u in g['10'] if '11z'in g[u]]==['11:W'] and
         not [(i,j)for i in g['10']for j in g[i] if '11z'in g[j]],'west shortcut')
    return d
def signatures(q):
    need(set(q)==set(layers.tenruns+layers.arches),'coverage')
    first=[q[k][1]for k in layers.tenruns]
    need(first==[127,127,127,76,76,130,130],'opening price')
    need(cert('switchback')['tail']['proper']['final']==45 and
         cert('switchback')['bill']['options']==[155,155,176],'shaft')
    return dict(open=first[0]+40,cold=first[5]+40,reset=28-2+first[3]+45+40,reentry=176)
def windows(b):
    # Runnel protects the first fork and late cassette (through first 11:E).
    # Also protect departure from 10a in the *early* cassette history:
    # use only the old 3+4 cameras, NOT the newly removed edge.
    clocks=account.clock(b)
    earlier=cert('passage')['bill']['E'][2]
    need(earlier==7*37+225==484,'old early tape')
    g=cert('bubblegate')['cut']['adj']
    need(sealclock.steps(g,'10','10a')==2,'first W')
    signs=[sealclock.peak(900,b[k]-1-paid*37-earlier+20)
           for k,paid in [('lower',15),('west',17)]]
    signs.append(sealclock.peak(900,b['west']-1-17*37-148-345+20))
    need([v[0]for v in signs]==[822,873,864]and all(s[-1]>0 for s in signs),'early tape window')
    return dict(**clocks,earlyTape=signs)
def bill(q,g,z):
    parent=cert('runnel')
    b=parent['bill'];e=parent['upperRooms']
    slots=partition()
    legs=signatures(q)
    hand=join(e['side']['rows'],{k:q[k]for k in layers.arches})
    doors=joins(g)
    need(z==west(),'west assumptions')
    Wtape=min(sum(z['body'])+z['camera'],4*37)
    need([e['to12'],e['retreat'],e['four'],e['more']]==[103,273,186,185],'end alternatives')
    narrow=min(hand['prices'])+80
    after11=min(e['to12']+min(narrow,e['four'],e['more']),e['retreat'])
    old=cert('ridge')['bill']
    need(old['throughEnd']==225 and old['fromFirstE']==345 and
         b['tail']['margin']==[30,37]and cert('keystone')['prices']['WtoE']==121,'tape or backtrack')
    early=(doors[1]+doors[2])*37+old['throughEnd']
    switch=cert('sieve')['bill']
    finish=switch['afterE'][0]-cert('switchback')['bill']['room']-switch['after11']
    need(finish==47 and b['prices']==[95,104,105,91,102,112] and b['extra']==1 and b['mid']==603,'fees')
    h=sum(b['prices'])+b['extra'];mid=h+b['mid']
    fork=[mid+142,mid+146];need(fork==b['fork']==[1355,1359],'approach')
    def east(s):
        rate=min(legs[s],legs['reset'],legs['reentry'])
        return [rate+after11+finish,rate+8*37+min(b['tail']['margin']),early]
    E=east('open');U=east('cold')
    W=[121+min(E),Wtape+148+old['fromFirstE']]
    need([narrow,after11,E,U,W]==[170,273,[487,493,521],[490,496,521],[608,608]],'composition')
    low=fork[0]+min(E);w=fork[1]+min(W)
    need([low,w]==[1842,1967]and low<w,'chapter')
    prices=[min(E),min(U),min(W)]
    guards=[[2887-t,sealclock.peak(1201000,t-1+20)] for t in prices]
    need(all(u[-1]>0 for _,u in guards),'late cutoff')
    tail=dict(E=E,U=U,W=W,earlyDoors=doors,tape10=Wtape,margin=b['tail']['margin'],dates=guards)
    return dict(first6=h,first9=mid,fork=fork,entry=slots,legs=legs,after11=after11,narrow=narrow,side=hand,
         westWall=z,tail=tail,lower=low,west=w,ms=low*17,westMs=w*17,gap=2887-low,upper=2887,optimal=False)
if __name__=='__main__':
    q=partition();print(q[0],q[5],joins(cert('bubblegate')['cut']['adj']))
~~~~~~

<a id="src-layers-py"></a>
## layers.py

[回到本节](README.md)

~~~~~~python
"""Read-only by default. Rebuild ledgers using the actual atlas."""
from loom import *
import argparse
tenruns=['I9127','I5127','I6127','R2101','R0101','U5130','U6130']
arches=['A','U']
def file(k):return T/('log-'+k+'.json')
def route(r,k,art):
    need(r['source']==art[-1]and r['name']==k,'stamp')
    h=r['header'];u=r['rows'];f=u[-1]
    need(h[:3]==[ord(k[0]),int(k[1]),int(k[2:])]and len(h)==5 and min(h[3:])>0,'header')
    need(0<len(u)<=h[2] and all(len(v)==15 and v[0]==i for i,v in enumerate(u,1)),'calendar')
    if k[0]=='I':
        need(len(u)==127 and all(not v[-1]for v in u[:-1]) and f[-1]==1,'roof')
        need([v[6] for v in u]==[0]*78+[79]*49 and
             [v[13]for v in u]==[0]*93+[94]*34,'interior')
        need(f[7:11]==[2268,2268251,2267,0]and u[-2][-3]==2409,'last phase')
    elif k[0]=='U':
        need(len(u)==130 and all(not v[-1]for v in u[:-1]) and f[-1]==1,'cold roof')
        need([v[6] for v in u]==[0]*81+[82]*49 and
             [v[13]for v in u]==[0]*96+[97]*34,'cold interior')
        need(f[7:11]==[2268,2268251,0,0]and u[-2][-3]==2409,'cold phase')
    else:
        need(k[0]=='R'and all(not v[6]and not v[-1]for v in u[:-1])and f[6]==len(u),'reset')
        need(f[6]+26+45>=127,'local spawn')
    return [k,len(u),h[-2:],f[6:11],f[-3:]]
def aperture(r,k,art):
    need(r['source']==art[-1] and r['name']==k,'arch stamp')
    for i,ch in enumerate(('delta','rescan','chron')):
        z=r[ch];h=z['head'];u=z['rows']
        need(h[:3]==[ord(k),36,i]and h[3]>0 and h[4]==0,'arch header')
        need([v[0]for v in u]==list(range(1,37))and all(len(v)==8 and v[1]<3669 and not v[-1] for v in u),'breakthrough')
        first=23 if k=='A'else 26
        need(u[-1][4:6]==[first,first] and u[-1][6]==28,'safety window')
        need(u[-1][1]==(3649 if k=='A'else 3636),'width')
    need(r['delta']['rows']==r['rescan']['rows'],'arch replay')
    return [k,u[-1], [r[ch]['head'][3]for ch in ('chron','rescan','delta')]]
def run(k,a,write):
    check=route
    if k in arches:
        z=dict(source=a[-1],name=k)
        for i,ch in enumerate(('delta','rescan','chron')):
            y=pillar.scan(a,k,36,i);del y['source']
            z[ch]=y
        check=aperture
    else:z=trial(a,k)
    print(check(z,k,a),flush=True)
    if write:file(k).write_bytes((json.dumps(z,indent=1)+'\n').encode())
    need(z==read(file(k)),'mismatch '+k)
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--write',action='store_true')
    arg.add_argument('keys',nargs='*');args=arg.parse_args()
    keys=args.keys or tenruns+arches
    with tempfile.TemporaryDirectory(dir=T)as d:
        last=None
        for k in keys:
            typ=k in arches
            if not typ==last:
                a=arch(Path(d),3669) if typ else compile10(Path(d))
                last=typ
            run(k,a,args.write)
~~~~~~

<a id="src-lintel-py"></a>
## lintel.py

[回到本节](README.md)

~~~~~~python
"""Guards for the upper three accounts, in physical integer pixels."""
from arch import *
from config import atlas,box
import shape,account
from fractions import Fraction as Q
import rails
def constants():
    out={}
    g=cert('switchback')['physics']
    for key,v in g['sources'].items():
        f=rails.KB/(key+'.cs')
        need(sh(f)==v,'different physics '+key)
    for n,samples in [
         ('Platform',['public bool MoveVCollideSolids(float moveV,','movementCounter.Y += moveV;',
                'int num = (int)Math.Round(movementCounter.Y);','if (num != 0)','return MoveVExactCollideSolids(num,']),
         ('FallingBlock',['yield return 0.2f;', 'float speed = 0f;', '500f * Engine.DeltaTime',
                         'MoveVCollideSolids(speed * Engine.DeltaTime']),
         ('Coroutine',['if (waitTimer > 0f)', 'waitTimer -=','else','if (enumerator.MoveNext()', 'waitTimer = (float)enumerator.Current;']),
         ('Refill',['new Hitbox(16f, 16f, -8f, -8f)','new PlayerCollider(OnPlayer)','if (player.UseRefill(twoDashes))']),
         ('Level',['Vector2 playerTo = player.Position;', 'playerTo += direction','if (player.Top >= (float)bounds.Top && player.Bottom < (float)bounds.Bottom']),
         ('Player',['Speed.Y >= 0f && Math.Sign(Speed.X) != 0 - Facing','MoveVExact(-i);','if (CanDash)','Speed.Y *= 0.2f;'])]:
        f=(rails.KB if n!='Coroutine'else rails.KB.parent/'Monocle')/(n+'.cs')
        s=f.read_text(encoding='utf-8-sig');p=0;rows=[]
        for word in samples:
            p=s.index(word,p)+1;rows.append(s.count('\n',0,p)+1)
        out[n]=[sh(f),rows]
    dt=Q(g['dt'])
    need(g['waits'][4:]==[12,15,18]and 500*dt*dt<Q(139,1000)and dt*170<Q(2834,1000)
         and dt*290<Q(4834,1000) and dt*900<16,'duration')
    need(len(cert('switchback')['geometry']['spikes'])==11,'unsafe surface')
    return out
def system():
    _,r,_,F=atlas()
    need(shape.check()==cert('runnel')['geometry'],'inherited map')
    def clear(x,y,h=6):return not (box(x-4,y-h,8,h)&F)
    # 10a has no lateral escape; include side edges in the *other*
    # histories. No conditioning on a particular route to E.
    doors=0
    for y in range(-2416,-2183):
        for x in (*range(3670,3692),*range(3981,3996)):
            need(not clear(x,y),'curtain')
            doors+=1
    for y in range(-2191,-2183):
        for h in (6,11):
            need([x for x in range(3670,3996)if clear(x,y,h)]==list(range(3812,3829))
                and all(clear(x,y+4,h)for x in range(3812,3829)),'bottom hole')
    e=r['10a']['entities']
    need({b['type']for b in e}==set('spikesUp spikesRight jumpThru refill'.split()),'supplier')
    need(sorted([b['x'],b['y'],b['width']]for b in e if b['type']=='spikesUp')==
         cert('switchback')['geometry']['spikes'],'hazards')
    # After *last* rightward passage into x >= 3625. The low interval
    # on the left is separated from the inaccessible upper component.
    sep=cert('ridge')['terrain']['sealed']
    for x,z,y,k in sep:
        need(all(not clear(i,j)for i in range(x,z+1)for j in range(y,k+1)),'ridge geometry')
    need([3625,3668,-2759,-2747]in sep and [3669,3675,-2930,-2747]in sep,'split')
    n=0;support=0
    for h in (6,11):
        for i in range(3620,3625):
            for y in range(-2730,-2679):
                for j in range(3625,i+6):
                    n+=1
                    need(clear(i,y,h)or not clear(i,y+1,h)or not clear(j,y,h),'pass by U nudge')
        for i in range(3625,3821):
            for y in range(-2746 if i<=3675 else -2794,-2730):
                need(not clear(i,y,h)or clear(i,y+1,h),'high step')
                support+=1
    need([e['y']for e in r['12']['entities']if e['type']=='jumpThru'and e['x']+e['width']+4>=3625]==[-2712],'east slat')
    need(3592+24+4+3<3625 and 2731+3*16+3<2794,'seam')
    return dict(walls=doors,head=n,steps=support,lines=constants())
def join(rows,logs):
    need(len(rows)==113 and [z[0]for z in rows]==list(range(2680,2793)),'side interval')
    need(set(logs)=={'A','U'}and min(x[1][0]for x in logs.values())==36,'short arch')
    data=[];less=[10**5,10**5,10**5]
    for f,q,j,l,r,c,d,*_ in rows:
        need(q==max(1,math.ceil(Q((f-2731)*1000,4001)))and l==34+q and r==54+q and c==38+j and d==54,'side price')
        # After slot: F0 spent / no U / do not need any case after 16.
        non=max(1,math.ceil(Q(f-2734,3)))
        w=34+min(q+1,non,17)
        a=max(37,w,l)
        data.append([f,q,j,non,a,r,c,d,a+c,a+d,r+c,r+d])
        less=[min(u,min(c,d)+v)for u,v in zip(less,[l,max(l,37),max(l,w)])]
    values=[min(z[i]for z in data)for i in range(8,12)]
    need(values==[90,91,108,109] and less==[88,89,88],'inconsistent passage')
    return dict(rows=data,prices=values,relax=less)
def west():
    _,r,_,F=atlas()
    old=account.first_west()
    need(old['source']==14,'lift epoch')
    count=22+2-14+1
    v=cert('ridge')['clock']['rail'][count]+2
    cap=2216+16+2*v+22*6+21
    need(v==12 and cap==2409 and cap<2411,'W opening')
    # The broad upper window of 10 enters somewhere INSIDE the west barrier.
    a=min(i for i in range(3356,3669) for j in range(-2425,-2410) if not box(i-4,j-6,8,6)&F)
    need(a==3396 and r['11']['y']+r['11']['height']==-2416,'W aperture')
    need([v['y']for v in r['11']['entities']if v['type']=='jumpThru'and v['x']<3584]==[-2432],'west slat')
    need([b['y']for b in r['11']['entities']if b['type']=='spring'and b['x']<3584]==[],'spring')
    z=[k for k in r['11']['entities']if k['type']=='zipMover'and k['x']<3584]
    need([[e[k]for k in ('x','y','width','height')]for e in z]==[[3360,-2504,24,24]],'west car')
    walls=F|box(3360,-2504,24,24)
    count=sum(not bool(box(x-4,y-6,8,6)&walls)for x in range(3357,3364)for y in range(-2510,-2403))
    need(count==0 and cert('returngate')['west']['openWithCar']==0,'W barrier')
    # Give all slat gains, edge slack up to 2434, and even 6 pixels per tick.
    # First rider possible at 6 only; day 6 plus 6 decrement-only updates.
    heights=[2434+6*t for t in range(12)]
    need(heights[5]<2470 and heights[-1]<2511 and 6+6>11,'W rider or top')
    return dict(phase=11,cap=cap,left=a,heights=heights,body=[min(23,28),min(12,28)],camera=2*40)
if __name__=='__main__':
    print({k:v for k,v in system().items()if k!='lines'},west())
~~~~~~

<a id="src-loom-cpp"></a>
## loom.cpp

[回到本节](README.md)

~~~~~~cpp
#include "warp.inc"
struct Observer{
    int t=0,first=0,high=0,crown=0,xmin=9988,xmax=0,north=0,top=0,shaft=0,gate=0,limit=0;
    int stock=0,cast=0,maxVy=0,upper=0;
    long long keys=0;
} m0;
static bool hit(int stage,int key,A p){
    if(stage||!m0.t)return false;
    int x=key%W+3672,y=key/W%Y-2416,q=key/N;
    m0.xmax=max(x,m0.xmax);
    m0.north=max(-y,m0.north);
    if(y<=-2343&&!m0.high)m0.high=m0.t;
    if(y<=-2339&&x<=3828&&!m0.crown)m0.crown=m0.t;
    if(m0.crown&&y>-2296)m0.xmin=min(m0.xmin,x);
    if(x>3744&&m0.limit>0&&m0.t>m0.limit-46)return true;
    if(x<=3744){
        m0.shaft=max(-y,m0.shaft);
        if(y<=-2320&&!m0.gate)m0.gate=m0.t;
        if(m0.first&&m0.t>m0.first)return false;
        if(!m0.first)m0.first=m0.t;
        m0.top=max(m0.top,-y);
        m0.upper=max(m0.upper,-y*1000+int(p.cred)-500);
        if(stock(q)||p.clk>=16)m0.stock=max(m0.stock,-y);
        if(up(q)||q==2)m0.cast++;
        m0.keys++;
        return !m0.limit;
    }
    return false;
}
int main(int argc,char**argv){
    require(argc==5||argc==6,"grid lane mode through [file]");
    ifstream src(argv[1]);Map m;m.read(src);
    int through=atoi(argv[4]),mode=atoi(argv[3]);char k=argv[2][0];
    require(through>0&&through<=150&&m.bx==3672&&m.by==-2416&&mode>=0&&mode<=9,"grid");
    if(mode>=5)m0.limit=(mode==9?-1:through);
    require(k=='I'||k=='R'||k=='A'||k=='U',"source");
    auto ptr=make_unique<Game>(m,through,32+(mode==1?16:0)+(k=='R'?0:256)+(mode==3?128:0)+(mode==4?512:0));
    Game& g=*ptr;
    if(mode==7||mode==8)g.mode|=131072|8388608;
    g.prepared.stage=1;g.swept.stage=2;
    if(argc==6){
        g.mode|=(mode==1?2097152:0);
        if(mode==4)g.mode=(32|256|131072|8388608|4096);
        ifstream test(argv[5]);require(bool(test),"specimens");g.probes(test);
        require(test.eof(),"partial probes");return 0;
    }
    g.start.exact=g.prepared.exact=g.swept.exact=(mode>=2&&mode!=6&&mode!=8);
    A a{};a.rx=a.lx=a.cred=a.down=500;a.clk=1;a.lease=12;
    if(k=='R'){
        a.clk=12;g.start.add(adr(m.sx,m.sy,1),a);
    }else{
        if(k!='U')a.attack=18;
        if(k!='A'){a.saveR(INF);a.saveL(INF);}
        for(int x=m.left;x<=m.right;x++)g.start.add(adr(x,m.foot,36),a);
    }
    vector<array<int,15>> out;
    while(g.tick<through&&!g.won&&(!m0.first||m0.limit)){
        m0.t=g.tick+1;
        g.advance();require(!g.won||m0.limit,"reached directly");
        out.push_back({g.tick,m0.xmax,m0.north,m0.high,m0.crown,m0.xmin,m0.first,m0.top,m0.upper,m0.stock,m0.cast,int(g.start.list.size()),m0.shaft,m0.gate,int(g.won)});
    }
    cout<<int(k)<<" "<<mode<<" "<<through<<" "<<g.rows<<" "<<m0.keys<<endl;
    for(auto &v:out){for(int x:v)cout<<x<<' ';cout<<endl;}
}
~~~~~~

<a id="src-loom-py"></a>
## loom.py

[回到本节](README.md)

~~~~~~python
"""Room 10a: Reed up / Switchback down, still no reverse prune."""
from arch import *
from config import atlas
import hashlib
def kernel():
    s=monitor()
    s=s[:s.index('    void run(bool fresh)')]+'};\n'
    def sub(a,b,n=1):
        nonlocal s
        need(s.count(a)==n,('anchor',a[:55],s.count(a)))
        s=s.replace(a,b)
    sub('Y=216','Y=248')
    sub('string,33','string,37')
    sub('f>195||','f>224||')
    sub('y<196','y<225')
    sub('    void clearWall','    uint16_t fall,down,pad[6];\n    void clearWall')
    sub('struct Pair{__m128i x,y;','struct Pair{__m128i x,y,z;')
    sub('auto change=_mm_or_si128(','''auto f=_mm_max_epu16(a.z,b.z);
        auto change=_mm_or_si128(''')
    sub('if(_mm_testz_si128','change=_mm_or_si128(change,_mm_xor_si128(a.z,f));\n        if(_mm_testz_si128')
    sub('Pair{d,e}','Pair{d,e,f}')
    sub('sizeof(A)==32','sizeof(A)==48')
    sub('array<uint16_t,16>','array<uint16_t,24>')
    sub('>>ls>>la)', '>>ls>>la>>a.fall>>a.down)')
    sub('tick=(mode&16777216)?20:0;', 'tick=t-1;')
    sub('require(t==last+1,"gap in sample");','require(last==0&&t>=1&&t<401,"pair date");')
    sub('bool edge=false,','bool barb=false,edge=false,')
    sub('a.charge=a.ground;', '''a.charge=a.ground;
            for(auto b:m.spikes)if(y==b.y+3&&b.hits(x,y,6)&&!(mode&512))a.barb=true;''')
    sub('bool floor=a.ground','bool floor=!a.barb&&a.ground')
    sub('if(at(x,z).inside)return;', '''if(at(x,z).inside)return;
        if(at(x,z).barb&&(q==2||flat(q)))return;''')
    sub('if(mode&2)charge=true;', '''if((mode&2)||(abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302))charge=true;''')
    sub('if((up(q)||diag(q))&&(at(x,z-1).stand', '''if(!(mode&4096)&&abs(x+m.bx-3928)<=11&&f+m.by>=-2327&&f+m.by<=-2302){
            if(normal(q)){if(!stock(q))q++;}
            else p.clk|=16;
        }
        if((up(q)||diag(q))&&(at(x,z-1).stand''')
    # Since the previous horizontal lift can affect X, remove all clipping
    # of strong-jump X from that period, even for late recoveries.
    sub('auto cut=[&](A h,int v){','auto cut=[&](A h,int v){\n                    if(tick<=34)return h;')
    sub('if(!(mode&8388608)&&e','if(tick>5&&!(mode&8388608)&&e',2)
    sub('if(tick>4&&!(mode&131072))','if(tick>10&&!(mode&131072))')
    sub('auto put=[&](int y,A u){prepared.', '''if((mode&256)&&tick<=5&&!up(q)){p.r=p.l=INF;p.rx=p.lx=1000;}
        if(a.snap||a.drift||a.stand)p.down=1000;
        auto put=[&](int y,A u){prepared.''')
    # The incoming zero-y, slammed legs and unconsumed ordinary falls.
    sub('v.grace=last;v.clk=t+1;', '''v.grace=last;v.clk=t+1;
        v.fall=min(240,int(p.fall)+16);
        if(locked(source)||up(source)||diag(source)||stuck(source)||source==2)v.fall=16;''')
    sub('A c=v;c.clk=1;', 'A c=v;c.fall=0;c.clk=1;')
    sub('auto b=v;b.clk=2+', 'auto b=v;b.fall=0;b.clk=2+')
    sub('plan(x,f,25,b);','''b.fall=240;plan(x,f,25,b);b.fall=0;''')
    sub('if(diag(source))plan(x,f,source+1+12,b);',
        'if(diag(source)){b.fall=240;plan(x,f,source+1+12,b);}')
    sub('z.hot=18;', 'z.fall=0;z.hot=18;')
    sub('z.hot=z.grace=z.attack=z.late=0;', 'z.fall=0;z.hot=z.grace=z.attack=z.late=0;')
    sub('z.r=z.l=205;z.rx=z.lx=1000;', 'z.r=z.l=205;z.rx=z.lx=z.down=1000;',2)
    # Phase grants while up have no downward packet from an older fall.
    sub('if(at(x,z).barb&&(q==2||flat(q)))return;', '''if(at(x,z).barb&&(q==2||flat(q)))return;
        if(q>=2&&!flat(q))p.fall=0;''')
    sub('int y0=f-u/1000,y1=f+((q<2||flat(q))?5:0);','''int down=p.down+((q<2||flat(q))?((1000*p.fall+59)/60+2):0);
        if(mode&128)down=5002;
        int y0=f-u/1000,y1=f+down/1000;''')
    sub('auto &a=at(x,max(0,y));','''auto &a=at(x,max(0,y));
            v.down=min(1000,down+(f-y)*1000);
            if(a.stand||at(x,max(0,y-1)).stand||a.ground||a.slip||a.corner)v.down=1000;''')
    sub('corrected.rx=corrected.lx=1000;', 'corrected.rx=corrected.lx=corrected.down=1000;')
    return s
def ten(p):
    _,rs,_,F=atlas()
    z=rs['10a'];x,y=3672,-2416
    need([z[k] for k in ('x','y','width','height','spawns')]==[x,y,320,224,[[3824,-2216]]],'map')
    def items(v):
        return [e for e in z['entities']if e['type']==v]
    def pack(b):return ' '.join(map(str,[len(b)]+[v for a in b for v in a]))
    need([[e['x'],e['y']] for e in items('refill')]==[[3928,-2320]],'crystal')
    b=[[e['x']-x,e['y']-y,e['width'],5]for e in items('jumpThru')]
    u=[[e['x']-x,e['y']-y-3,e['width'],3]for e in items('spikesUp')]
    a=['1 3672 -2416 140 156 219 152 200 0 0',pack(b),pack(u),'0','0']
    for j in range(-3,34):a.append(''.join('1' if (x//8+i,y//8+j)in F else'0' for i in range(-3,43)))
    g=p/'ten';g.write_bytes(('\n'.join(a)+'\n').encode())
    return g
def compile10(p):
    inc=p/'warp.inc';inc.write_bytes(kernel().encode());exe=p/'loom'
    g=ten(p);f=T/'loom.cpp'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',p,f,'-o',exe,capture=False)
    return exe,g,[sh(k)for k in [inc,g,f]]
def trial(a,tag):
    t=time.monotonic()
    rows=[list(map(int,v.split()))for v in wsl(a[0],a[1],tag[0],str(int(tag[1])),str(int(tag[2:]))).splitlines()]
    print(tag,rows[0],rows[-1],round(time.monotonic()-t,2),flush=True)
    return dict(source=a[2],name=tag,header=rows[0],rows=rows[1:])
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as d:
        a=compile10(Path(d))
        for s in sys.argv[1:]:
            z=trial(a,s)
            print(z['rows'][-4:])
~~~~~~

<a id="src-loomfilm-py"></a>
## loomfilm.py

[回到本节](README.md)

~~~~~~python
"""Probe exact one-step projections, including AFTER first crossing."""
from loom import *
import recheck
from run_reed import wslpath
film=recheck.films
def point(p,t,prev):
    a=recheck.state(p,t,prev[:23] if prev else None)
    return a+[math.ceil(max(0,p['Speed'][1])),math.ceil(1000*(.5+p['movementCounter'][1]))]
def make(p):
    d=film.D;native=read(d/'result.json');movie=ROOT/native['source']
    r=film.rows_from_receipt(movie);w=r[15]
    z,=film.runs([dict(inputs=film.join(r),time=True,stop_on_room=False)])
    path=d/'10a.state';snap=read(path);raw=film.sim.expand(w)
    start=snap['frame'];off=start-read(film.START)['frame']
    need(z['stop']=='cutscene' and z['events'][-1][1:]==['cutscene','end_city'] and
         z['time']==2887*170000 and z['times'][off-1]==2072*170000 and
         [i for i,k,v in z['events']if k=='entered' and v=='10a']==[start],'film')
    ref=next(e for e in snap['entities']if e['type']=='Celeste.Player')
    machine,=[m['f']['state']for m in ref['c']if m['type']=='Monocle.StateMachine']
    p0={**ref['f'],'StateMachine.State':machine}
    need(machine==0 and p0['Position']==[3815,-2197]and p0['movementCounter']==[0,0],'start')
    req=[];words=[]
    for i,b in enumerate(raw):
        t=z['times'][off+i]//170000-2072
        if t==z['times'][off+i-1]//170000-2072:continue
        branches=['','R','L','U','D','R,G','L,G','R,J,K','L,J,K','G,J,K','R,G,J,K','L,G,J,K',
                  'D,R,X','U,R,Z','L,D,X,J','R,G,U,X','R,Z,J','U,X','L,U,X','D','D,L','D,R']
        for j,e in enumerate(dict.fromkeys([b]+branches)):
            req.append(dict(inputs=film.sim.compress(raw[:i]+[e]),rows='last',player=True,time=True,stop_on_room=False))
            words.append((i,t,j))
    rr=film.runs([dict(state=wslpath(path))]+[dict(batch=req[i:i+96])for i in range(0,len(req),96)])[1:]
    tests=[];unique=set();opened=[];n=0;west=0;counts=[0]*4
    hist=[point(p0,0,None)];dead=[]
    for (i,t,j),a in zip(words,(k for v in rr for k in v['results']),strict=True):
        need(a['ok']and not a.get('warnings'),('probe',i,j))
        if not j:need(a['frames'][-1]==z['frames'][off+i] and a['time']==170000*t,('trunk',t))
        if a['transitioning']:
            if not j:opened.append(t)
            continue
        if a['stop']=='death':continue
        need(a['stop']=='done'and a['time']==170000*t,('timing',t))
        b=hist[t-1];u=point(a['player'],t,b)
        if t>10 and ((u[4] and u[7]>205)or(u[5] and u[6]>205)):
            w=a['player']
            vx=w['Speed'][0];stored=w['wallSpeedRetained']
            boost,direction,old,wait=[w[k]for k in ('wallBoostTimer','wallBoostDir','moveX','hopWaitX')]
            dead.append([n,t,[i,j],vx,stored,boost,direction,old,wait])
        if not j:need(len(hist)==t,'time');hist.append(u)
        v=[0,*b[1:]]
        key=tuple(v+u);unique.add(key)
        tests.extend([v,u]);n+=1
        if b[1]<=3744:west+=1
        for idx,v0 in enumerate([b[3]==2,3<=b[3]<=12,max(b[6:8])>0,b[3]in (23,24,51,52)]):
            if v0:counts[idx]+=1
    need(opened==[len(hist)] and len(hist)>124 and west>100,'socket')
    f=p/'specimens'
    f.write_bytes((''.join(' '.join(map(str,v))+'\n'for v in tests)).encode('ascii'))
    return f,dict(sources=[sh(film.START),sh(path),sh(movie),sh(film.EXE)],pairs=n,unique=len(unique),west=west,
                  cases=counts,through=len(hist)-1,first=next(v[:3]for v in hist if v[1]<=3744),sha=sh(f),dead=dead)
def probe(a,f,c,m=7):
    try:
        s=wsl(a[0],a[1],'I',str(m),'150',f)
        need(s.split()==['1','tested',str(c['pairs'])],'unread tests')
    except subprocess.CalledProcessError as e:
        if m in (1,2,4,8):return e.stderr.strip()
        print(e.stderr);raise
    need(m!=1,'unexpected challenge pass')
def positive(a,f,c):
    probe(a,f,c)
    # Regression for passing prev.down instead of prev.late to recheck.
    b=f.read_text().splitlines()
    src=b[44].split();v=b[45].split()
    need((src[3],src[22],src[-1],v[3])==('24','0','834','24'),'wrong specimen')
    v[3]='52';v[22]=v[11];v[11]='0'
    b[45]=' '.join(v)
    bad=f.with_suffix('.slot')
    bad.write_bytes(('\n'.join(b)+'\n').encode('ascii'))
    err=probe(a,bad,c,8)
    need(err and 't=2 prev 146 216 24 now 149 214 52 after 22'in err,'wrong-slot check')
    r=probe(a,f,c,4)
    need(r and 't=50 prev 243 113 23 now 245 110 24 after 1066' in r,'pickup order')
    first=probe(a,f,c,2)
    need('t=117 prev 84 133 1 now 86 131 36 after 2547' in first,'raw sign check')
    lines=f.read_text().splitlines()
    for n,t,_,vx,stored,boost,direction,old,wait in c['dead']:
        need(vx*stored<0 and (boost<=0 or direction!=old or direction*stored<0),'refund')
        k=2*n+1;u=lines[k].split()
        need(int(u[0])==t and t>10,'date')
        for i in (6,7,13,14,15,16,17,18):u[i]='0'
        lines[k]=' '.join(u)
    g=f.with_suffix('.claimable')
    g.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    probe(a,g,c,0)
    return dict(rawMiss=first,claimable=sh(g),pickup=r,wrongField=err)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=T)as d:
        p=Path(d);a=compile10(p)
        f,c=make(p);print({k:v for k,v in c.items()if k not in ['sources','dead']},len(c['dead']),c['dead'][:2],flush=True)
        print(positive(a,f,c))
~~~~~~
