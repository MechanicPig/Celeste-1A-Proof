# casement · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Casement.lean](Casement.lean)

- [check_casement.py](#src-check-casement-py)
- [lattice.py](#src-lattice-py)
- [movies.py](#src-movies-py)
- [nominate.py](#src-nominate-py)
- [scope.py](#src-scope-py)

<a id="src-check-casement-py"></a>
## check_casement.py

[回到本节](README.md)

~~~~~~python
"""Standalone audit. --replay compares the 224 physical runs again."""
from scope import *
import movies,copy,subprocess,json,argparse

def lean():
    k=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    z=subprocess.run([k,'-DwarningAsError=true',HERE/'Casement.lean'],capture_output=True,text=True,timeout=45)
    s=z.stdout.splitlines()
    names='layer band lateLip needDrift paid price margin scale upper'.split()
    need(z.returncode==0 and not z.stderr and 'sorryAx'not in z.stdout and 'ofReduceBool'not in z.stdout
         and len(s)==len(names) and all("'Casement."+n+"'" in t for n,t in zip(names,s)),('kernel',s))
    return s
def split(d,mode):
    # Test both edges of EVERY intersection of a declared output interval
    # with an entire fixed-pixel history, not just its outside endpoints.
    rows=d['cells'];lo,hi=(-MAX,MAX) if mode=='kick' else (LO,HI)
    cur=lo
    for b in rows:
        l,h=b['start']['keys']
        need(cur==l and l<=h,'cell partition')
        p,a=path(l,mode);q,c=path(h,mode)
        need(p==q and list(map(list,p))==b['log'] and b['final']==[a,c] and a<=c,'not a uniform history')
        cur=h+1
    need(cur==hi+1,'missing last')
    bills=d['values'] if mode!='kick' else [[*j['keys'],j['paid']]for j in d['values']]
    cur=lo;parts=0
    for l,h,v in bills:
        need(l==cur and l<=h,'price partition')
        for b in rows:
            x,y=b['start']['keys']
            if y<l or h<x: continue
            parts+=1
            for pos in [max(x,l),min(h,y)]:
                pts,z=path(pos,mode)
                val=38+int(z>T) if mode=='kick' else pts[-1][1]
                need(v==val,'price on an intersected piece')
        cur=h+1
    need(cur==hi+1,'price coverage')
    return parts
def verify(t,u,r):
    need([v['keys']for v in u['values']]==[[-MAX,-1042983285],[-1042983284,959549440],[959549441,MAX]],'bad Y cuts')
    need([v['paid']for v in u['values']]==[39,38,39] and len(u['cells'])==8,'phase')
    need([t[k]['values'][0][1]for k in ['one','two','gift','airborne']]==[T,T-31,T,T+4],'clock boundaries')
    need(r['buffered']==['late-3723','late-3724']and r['jobs']==224 and len(r['real'])==23 and
        r['head']==sh(movies.START)and r['sim']==sh(movies.EXE) and r['raw']==sh(HERE/'controls.json')
        and r['other']==sh(SG/'control-words.json'),'film audit')
    for k,v in r['real'].items():
        a,b=v['first'],v['slat']
        need(b[2]in range(3720,3725) and b[3]==-2320 and v['trigger']==b[0]+31+int(b[5]>T)and
             v['camera']==v['trigger']+40 and v['local']==v['trigger']-a[0],'unpaid extension')
        need(v['finalX']==(3710 if b[5]<=T else 3708),'unexpected successor column')
        if a[3]==-2313:need(path(a[5],'kick')[1]==b[5] and b[0]==a[0]+7,'lost prior read')
    return {k:split(v,k)for k,v in [*t.items(),('kick',u)]}
def negative(t,u,r):
    failed=[]
    def test(n,f,msg):
        try:f()
        except ValueError as e:need(str(e)==msg,('different failure',e))
        else:raise ValueError('accepted '+n)
        failed.append([n,msg])
    z=copy.deepcopy(t);z['two']['values'][0][1]=T
    test('grant the second coast an exact -105',lambda:verify(z,u,r),'clock boundaries')
    z=copy.deepcopy(t['one']);z['cells'][0]['start']['keys'][1]+=1
    test('merge one more native residue',lambda:split(z,'one'),'not a uniform history')
    z=copy.deepcopy(u);z['values'][0]['paid']=38
    test('monotone launch height',lambda:split(z,'kick'),'price on an intersected piece')
    z=copy.deepcopy(u);z['cells'].pop(-3)
    test('omit a 16-key history',lambda:split(z,'kick'),'cell partition')
    z=copy.deepcopy(r);z['buffered'].clear()
    test('erase earlier Dash2',lambda:verify(t,u,z),'film audit')
    z=copy.deepcopy(r);z['real']['kick0']['trigger']-=1
    test('discard a paid read',lambda:verify(t,u,z),'unpaid extension')
    z=copy.deepcopy(r);z['real']['kick0']['finalX']=3708
    test('exchange columns without a witness',lambda:verify(t,u,z),'unexpected successor column')
    return failed
def audit(replay):
    par=upstream();l=lean();c=coarse();x=reach()
    t=top();u=lower();r=read(HERE/'traces.json')
    parts=verify(t,u,r)
    y=confirm(t,u);reject=negative(t,u,r)
    if replay:need(movies.account()==r,'replay mismatch')
    return dict(parents=par,lean=l,coarse=c,approach=x,top=t,kick=u,pieces=parts,second=y,negative=reject,
          boundary=interval(T,T+1),costs=[31,32,38,39],real=len(r['real']),paidLimit=2887,liveAdvanced=False,
          hashes={n:sh(HERE/n)for n in ['lattice.py','scope.py','movies.py','check_casement.py',
             'Casement.lean','controls.json','traces.json']})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--replay',action='store_true');p.add_argument('--write',action='store_true')
    z=p.parse_args();a=audit(z.replay);jf=HERE/'certificate.json'
    data=json.dumps(a,ensure_ascii=False,indent=1)+'\n'
    if z.write:
        need(z.replay,'write requires replay')
        jf.write_bytes(data.encode('utf8'))
    need(json.loads(data)==read(jf),'ledger changed')
    print(a['boundary'],a['kick']['values'],a['second'],len(a['negative']),a['real'])
~~~~~~

<a id="src-lattice-py"></a>
## lattice.py

[回到本节](README.md)

~~~~~~python
"""Exact dyadic calculation at the top board of 10a.
A signed key is sign(x)*bits(abs(x)), ±0 merged. One integer arithmetic
unit = 2**-149 pixel (or unit of speed). All multiplications, additions and
conversions below have 24-bit round-to-nearest-even at the operation.
No C# simulator state is constructed from lattice points.
"""
import struct,sys,collections
from pathlib import Path
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
SG=HERE.parent/'shaftgate'
sys.path.insert(0,str(SG))
import envelope as old
from envelope import need
ONE=1<<149
def ev(a,p):
    """nearest integer to a / 2**p; divmod handles negatives too."""
    if p==0:return a
    b,c=divmod(a,1<<p);mid=1<<(p-1)
    return b+int(c>mid or (c==mid and b&1))
def rn(a,p=0):
    drop=max(0,abs(a).bit_length()-p-24)
    return ev(a,p+drop)<<drop
def prod(a,b):return rn(a*b,149)
def signed(a,x):return -x if a<0 else x
def decode(k):
    e,m=divmod(abs(k),1<<23)
    need(e<255,'non-finite')
    return signed(k,((m+(1<<23))<<(e-1)) if e else m)
def key(x):
    b=abs(x);d=max(0,b.bit_length()-24)
    r=signed(x,(d<<23)+(b>>d))
    need(decode(r)==x,'not binary32')
    return r
def word(a):return signed(a,int.from_bytes(struct.pack('>f',abs(a)),'big'))
def value(k):return decode(k)/ONE
def interval(a,b):return dict(keys=[a,b],values=[value(a),value(b)],size=b-a+1)
DT=decode(word(.0166667))
G=prod(900*ONE,DT)
MAX=word(.5)
# [-.251,-.249] expanded one unit at both ends.
LO=-word(.251)-1
HI=-word(.249)+1
T=-1048564625
def step(p,r,shift):
    t=rn(r+shift)
    q=ev(t,149)
    return p+q,rn(t-q*ONE)
def speedtable():
    v=-105*ONE;k=[]
    for _ in range(7):
        v=rn(v+G);k.append(v)
    coast=[-160*ONE]*15
    for _ in range(4):coast.append(rn(coast[-1]+G))
    ascend=[-240*ONE]*10+[-120*ONE]
    a=ascend+coast[:18]+[-105*ONE]
    b=ascend+[rn(-120*ONE+G)]+coast[:18]
    c=ascend+[-105*ONE]+coast[:18]
    d=ascend+coast
    early=[-105*ONE]+ascend+coast[:18]
    need(len(a)==len(b)==len(c)==len(d)==len(early)==30 and len(k)==7,'price')
    return dict(one=a,two=b,gift=c,unassisted=d,airborne=early,kick=k)
V=speedtable()
MOV={n:[prod(v,DT)for v in vs]for n,vs in V.items()}
DRIFT=prod(-40*ONE,DT)
def path(k,name):
    """No ceiling collisions in these candidate free flights.
    Anchor -2313 for kick, -2320 for all final strokes.
    For kick the board horizontal overlap is established by ShaftGate.
    """
    y=0;r=decode(k);log=[]
    for i,d in enumerate(MOV[name]):
        if name=='kick' and i>=3 and V[name][i]<=0 and -7<y<9:
            y,r=step(y,r,DRIFT);log.append([i,-y])
        y,r=step(y,r,d);log.append([i+1,-y])
    return tuple(map(tuple,log)),key(r)
def cells(name,L,H):
    """Within a fixed sequence of integer movements, the residue at each
    step is nondecreasing in the initial residue. The very first differing
    movement cannot return to the old value further along this interval.
    Split whenever the integer path changes, including a plate-only move.
    """
    out=[];lo=L
    while lo<=H:
        oldlog,x=path(lo,name)
        hi=H+1;i=lo
        while hi-i>1:
            m=(hi+i)//2
            if path(m,name)[0]==oldlog:i=m
            else:hi=m
        end,z=path(i,name)
        need(oldlog==end and x<=z and (i==H or path(i+1,name)[0]!=end),'unsplit interval')
        out.append(dict(start=interval(lo,i),log=[list(t) for t in oldlog],final=[x,z]))
        lo=hi
    need(sum(o['start']['size'] for o in out)==H-L+1,'missing cases')
    return out
def compact(bills):
    out=[]
    for a,b,t in bills:
        if out:
            need(a==out[-1][1]+1,'gap')
            if t==out[-1][2]:
                out[-1][1]=b;continue
        out.append([a,b,t])
    return out
def top():
    need(Q(decode(LO),ONE)<Q(-251,1000) and Q(decode(HI),ONE)>Q(-249,1000),'coverage')
    data={}
    for name in V:
        if name=='kick':continue
        c=cells(name,LO,HI)
        val=compact([(*o['start']['keys'],o['log'][-1][1]) for o in c])
        data[name]=dict(moves=[key(v) for v in MOV[name]],strokes=[key(v)for v in V[name]],
                        cells=c,values=val)
    for n in ['one','gift']:
        need(data[n]['values']==[[LO,T,91],[T+1,HI,90]],'sharp bound')
    need(data['two']['values'][0][1]<T and data['two']['values'][1][2]==90,'unrounded delay')
    need(data['airborne']['values'][0][1]>T and data['unassisted']['values']==[[LO,HI,90]],'contrasts')
    return data
def lower():
    cases=cells('kick',-MAX,MAX)
    out=[]
    for o in cases:
        lo,hi=o['start']['keys'];x,z=o['final']
        need(o['log'][-1][1]==7 and -MAX<=x<=z<=MAX,'landing missed')
        if x<=T<z:
            a=lo;b=hi
            while b-a>1:
                m=(a+b)//2
                if path(m,'kick')[1]<=T:a=m
                else:b=m
            out.extend([[lo,a,38],[b,hi,39]])
        else:out.append([lo,hi,38 if z<=T else 39])
    result=compact(out)
    need(result[0][0]==-MAX and result[-1][1]==MAX,'missing WJ endpoint')
    for lo,hi,v in result:
        for x in [lo,hi]:
            need(38+int(path(x,'kick')[1]>T)==v,'endpoint')
    return dict(cells=cases,values=[dict(**interval(a,b),paid=t)for a,b,t in result],
                checks=[[x,value(x),path(x,'kick')[1],value(path(x,'kick')[1]),len(path(x,'kick')[0])-7]
                   for a,b,t in result for x in (a,b)])
if __name__=='__main__':
    print(LO,T,HI,[(k,len(d['cells']),d['values'])for k,d in top().items()])
    d=lower();print(len(d['cells']),d['values'],d['checks'])
~~~~~~

<a id="src-movies-py"></a>
## movies.py

[回到本节](README.md)

~~~~~~python
"""Check raw inputs from an unedited chapter start, not endpoint files."""
from lattice import *
from turngeom import read,sh
from shaftfilms import runs,START
from upseam import EXE
import json
EARLY=['1,U,X','14,U','18,L,J','1,R,K']
LATE=['1,U,X','15,U','19,L,J']
STEER=['3,R','4']
BUFFER=('late-3723','late-3724')
def player(v,name):
    need(v['stop']=='done' and v['room']=='10a' and not v['transitioning']and v['time']%170000==0,'not a live origin')
    q=v['player'];x,y=q['Position'];u,t=q['Speed']
    need(q['StateMachine.State']==0 and q['Dashes']==0 and not q['wasDucking'] and
         q['currentLiftSpeed']==q['lastLiftSpeed']==[0,0] and not q['AutoJump']and
         all(q[k]<=0 for k in ('dashAttackTimer','wallBoostTimer','dashCooldownTimer','forceMoveXTimer',
            'jumpGraceTimer','dashRefillCooldownTimer','wallSpeedRetentionTimer','Engine.FreezeTimer'))
         and not q['hopWaitX'] and q['DashDir']==[0,-1],('unsupported origin',name))
    if name in BUFFER:
        # Separate branch: these two old prefix controls have a live Y
        # buffer on the native floor read. Exercise release and X takeover.
        need(q['MInput.Current']==q['MInput.Previous']==['Up','Dash2'] and
             q['Input.Dash.bufferCounter']==.046666604 and not q['Input.CrouchDash.bufferCounter'],'Y boundary')
    else:need(set(q['MInput.Current'])<={'Left','Right','Jump','Jump2'},'unknown key')
    if y==-2313:
        need(x==3711 and [u,t]==[130,-105] and q['varJumpTimer']==.2 and q['varJumpSpeed']==-105,'not kick')
    else:
        need(y==-2320 and 3720<=x<=3724 and 0<=t<.001 and abs(u)<=130 and q['varJumpTimer']<=0,'not slat')
    return [v['time']//170000,v['frames'][-1][0],x,y,word(q['movementCounter'][0]),word(q['movementCounter'][1]),word(u),word(t)]
def query(entries):
    rs=[]
    for i in range(0,len(entries),42):
        jobs=[dict(inputs=w,time=True,rows='last',player=True,stop_on_room=False)for w in entries[i:i+42]]
        rs+=runs(jobs)
    need(len(rs)==len(entries),'trace count')
    return rs
def account():
    ws=read(HERE/'controls.json')
    ws.update({k:v['inputs'] for k,v in read(SG/'control-words.json').items()})
    origins={};slats={};intro={}
    for k,v in zip(ws,query(list(ws.values())),strict=True):
        origins[k]=player(v,k)
        need((origins[k][3]==-2313)==k.startswith('kick'),'bad tag')
        slats[k]=ws[k]+(STEER if k.startswith('kick') else [])
    sub=lower()['values']
    for k,v in zip(slats,query(list(slats.values())),strict=True):
        z=origins[k];a=player(v,k)
        if k.startswith('kick'):
            log,pos=path(z[5],'kick')
            need(a[:2]==[j+7 for j in z[:2]]and a[2]in (3723,3724)and a[5]==pos and
                 a[7]==key(V['kick'][-1]) and log[-1][1]==7,'bad drift')
            t,=[r['paid']for r in sub if r['keys'][0]<=z[5]<=r['keys'][1]]
            need(t==38+(pos>T),'wrong upstream price')
        else:need(z==a,'reused input drift')
        intro[k]=a
    seq={'one':EARLY,'two':LATE[:-1]+['18,L,J'],'unassisted':EARLY[:-1]+['1,L,J'],
         'touch':EARLY[:-1],'snapL':['1,L,J','1,U,X'],'snapR':['1,R,J','1,U,X']}
    jobs={}
    for k,w in slats.items():
        if k in BUFFER:
            for f in ('1,L,J','1,R,J','1,U,X'):jobs[k,f]=w+[f]
        for d,t in seq.items():jobs[k,d]=w+t
        if intro[k][5]>T:jobs[k,'late']=w+LATE
        jobs[k,'entered']=w+(EARLY if intro[k][5]<=T else LATE)+['40']
    ended={};summary={}
    for (k,d),v in zip(jobs,query(list(jobs.values())),strict=True):
        origin=origins[k];a=intro[k];r=a[5];q=v['player'];x,y=q['Position'];u,t=q['Speed']
        fr=v['frames'][-1][0];paid=v['time']//170000
        cost=31+int(r>T)
        if k in BUFFER and d.startswith('1,'):
            need(not q['Input.Dash.bufferCounter'] and q['MInput.Previous']==['Up','Dash2']
                 and [q['StateMachine.State'],q['Dashes'],y,t]==([2,0,-2320,0] if d=='1,U,X' else [0,1,-2322,-105]),'Y control')
            continue
        if d.startswith('snap'):
            need([paid,y,word(q['movementCounter'][1]),q['StateMachine.State']]==[a[0]+2,-2320,0,2]and 3717<=x<=3728,('precast magnet',k,d,q['Position'],y))
            continue
        if d=='entered':
            need(v['events'][-2:]==[[fr-40,'room','11'],[fr,'entered','11']]and not v['transitioning']and
                 paid-a[0]==cost+40 and fr-a[1]==cost+43 and y==-2421 and q['movementCounter']==[0,0],('incomplete door',k))
            summary[k]=dict(first=origin,slat=a,trigger=paid-40,local=paid-40-origin[0],camera=paid,finalX=x)
            continue
        if d=='touch':
            need(paid==a[0]+30 and x==3708 and word(t)==key(V['one'][-2]) and q['StateMachine.State']==0,'left miss')
            continue
        need(paid-a[0]==31+int(d=='late') and fr-a[1]==paid-a[0]+3,'raw timing')
        hit=v['events'][-1]==[fr,'room','11']
        if d=='late':need(hit and q['Position'][1]<=-2411,('late launch',k));continue
        log,m=path(r,d)
        need(y==-2320-log[-1][1] and m==word(q['movementCounter'][1]) and hit==(y<=-2411) and
             (d!='one' or hit==(r<=T)),('integration',k,d,r,y,log[-1][1],word(q['movementCounter'][1]),m))
        ended.setdefault(k,{})[d]=[hit,x,y,m]
    need(len(summary)==23 and len(sub)==3 and
         sorted(summary[k]['slat'][2]for k in summary if k.startswith('touch')and LO<=summary[k]['slat'][5]<=HI)==list(range(3720,3725)),
         'no critical examples')
    need({a['local']for a in summary.values()}=={31,32,38,39},'missing launch')
    return dict(real=summary,probes=ended,jobs=len(jobs)+len(ws)*2,buffered=list(BUFFER),head=sh(START),sim=sh(EXE),
                scripts=dict(one=EARLY,two=LATE,intake=STEER),raw=sh(HERE/'controls.json'),other=sh(SG/'control-words.json'))
if __name__=='__main__':
    a=account()
    print(a['jobs'],[(k,b['local'],b['trigger'])for k,b in a['real'].items()])
    (HERE/'traces.json').write_text(json.dumps(a,separators=(',',':'))+'\n',encoding='utf8')
~~~~~~

<a id="src-nominate-py"></a>
## nominate.py

[回到本节](README.md)

~~~~~~python
"""Old generated coordinates only nominate inputs, never witness arrival."""
from lattice import *
from shaftfilms import unpackword,join
import gzip,json
def nominate():
    base=old.ROOT/'host_port/needle'
    parents=json.load(gzip.open(base/'roots.gz'))
    choices={}
    for f in ('WJ','ground'):
        for i,h,t,(x,y,u,w,st,d,on),end in json.load(gzip.open(base/(f+'.gz'))):
            if st!='Normal':continue
            if f=='WJ' and u==130 and w==-105 and not on and not d and round(x)==3711 and round(y)==-2313:
                tag='kick'+str(round(12*(y+2313)))
            elif f=='ground' and 3720<=round(x)<=3724 and abs(y+2320.25)<.0015 and w>=0:
                tag='touch'+str(round(x))
            else:continue
            if tag not in choices:choices[tag]=join(parents[i][-1],enter_after_last=True)+unpackword(h)
    (HERE/'controls.json').write_text(json.dumps(choices,separators=(',',':'))+'\n',encoding='utf8')
if __name__=='__main__':nominate()
~~~~~~

<a id="src-scope-py"></a>
## scope.py

[回到本节](README.md)

~~~~~~python
"""Replay-free vertical and horizontal coverage checks. Upper envelope
uses the same ShaftGate clock and more precise near-contact errors."""
from lattice import *
from turngeom import KB,read,sh,atlas,evidence,inner
from mapaudit import verify
import math,itertools
ROOT=old.ROOT;P=SG.parent
def upstream():
    m,r,at,F=atlas()
    parent=read(SG/'certificate.json')
    base=read(P/'turngate/certificate.json')
    need(parent['basis']==sh(P/'turngate/certificate.json') and
         verify(m,at,F)==read(P/'gateway/certificate.json')['geometry'],'map')
    need(evidence(r,F)==base['geometry'] and inner(r,F)==base['separator'] and
         old.mapcheck(r,F,base)==parent['geometry'] and old.local()==parent['slat'],'old assumptions')
    for n,h in parent['source'].items():
        need(sh((KB if n!='Coroutine'else KB.parent/'Monocle')/(n+'.cs'))==h,n)
    a=(KB/'Actor.cs').read_text(encoding='utf-8-sig')
    p=(KB/'Player.cs').read_text(encoding='utf-8-sig')
    for src,events in [(a,['bool MoveV(float moveV','movementCounter.Y += moveV;',
                             'Math.Round(movementCounter.Y, MidpointRounding.ToEven)','movementCounter.Y -= num;',
                             'MoveVExact(num','if (moveV > 0 && !IgnoreJumpThrus)','movementCounter.Y = 0f;']),
            (p,['!onGround && Speed.Y <= 0f','MoveV(-40f * Engine.DeltaTime);',
                'DashAttacking && DashDir.Y == 0f','MoveVExact(3);',
                'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime']),
            (p,['private void SuperWallJump(int dir)','varJumpTimer = 0.25f;','Speed.Y = -160f;']),
            (p,['private int NormalUpdate()', 'if (CanDash)','return StartDash();',
                  '900f * num7 * Engine.DeltaTime','Speed.Y = Math.Min(Speed.Y, varJumpSpeed);',
                  'if (Input.Jump.Pressed','WallJumpCheck(1)','SuperWallJump(-1);']),
            (p,['Speed = DashDir * 160f;','Speed.Y *= 0.75f;','StateMachine.State = 0;'])]:
        b=0
        for token in events:b=src.index(token,b)+len(token)
    objects=[(o['type'],o['x'],o['y'],o.get('width'))for o in r['10a']['entities']if o['x']<3740 and o['y']<-2290]
    need(objects==[('jumpThru',3720,-2320,16)],'west slat or spikes')
    return dict(parent=sh(SG/'certificate.json'),vertical=sh(SG/'envelope.py'),objects=objects,
                prechecked={n:parent['slat'][n] for n in ('all30Max','oneIdle31Max','onlyNineFast31Max',
                         'pre16OrMoreMax','noWB31Max','all31LateMax')})
def coarse():
    # T+1 through -.249. At this height a successful ascent cannot
    # touch the standing lip during the eighth fast step after three hops.
    need(Q(-decode(T),ONE)<Q(249831,1000000),'critical height')
    dt=Q(DT,ONE)
    need(240*abs(dt-Q(1,60))+Q(1,2**20)<Q(1,100000),'precision envelope')
    short=Q(249831,1000000)+3*Q(105,60)+8*4+Q(11,100000)
    need(short<Q(75,2),'premature ceiling contact')
    offers=old.offers(31,Q(-251,1000))
    danger=[tuple(v[1:])for v in offers if v[0]>=old.GOAL]
    # No spacing or direction restrictions were used to obtain these.
    expected=({(0,b,d,x) for b in (1,2) for d,x in ((0,0),(1,0),(1,1))}
               |{(3,0,0,1),(1,1,1,0),(1,1,0,0)})
    # Include the generous a=20 shell of profiles (no WB time left).
    product=set(itertools.product(range(21),range(8),range(2),range(2)))
    need(len(offers)==len(product)==672 and {tuple(x[1:])for x in offers}==product
         and set(danger)==expected,'missing profile')
    # If the correction is on step 9 or later, grant height 38 plus the
    # last full fast step; if there is no correction, the most favorable
    # reading gives a free flight from the same initial height.
    late=old.maxprofile(31,3,0,False,False,3*old.step(105)+15060)
    corner=38*old.S+old.step(240)+sum(old.step(old.post(t)) for t in range(1,18))
    # An F0 in the support halo loses all pre-jump height. If a run
    # somehow had neither the magnet nor the required -105 on step 1,
    # one idle or at least one gravity decrement loses much more than .002.
    snap=old.maxprofile(31,1,1,False,False,old.S//2)
    # A genuine slower choice in the last two strokes costs at least
    # 4 px/s on one move. A full stroke with an actual y-bonk in the
    # narrow band can leave the boot at most 43 at the 2nd slow step.
    loss=Q(251,1000)+Q(361,4)+Q(30,60000)-Q(4,60)
    last=43*old.S+sum(old.step(old.post(t))for t in range(1,19))
    need(max(late,corner,snap,last)<old.GOAL and loss<Q(181,2),'relaxed contact')
    need(Q(170)*dt+Q(1,2)+Q(1,10000)<Q(7,2) and
         all(x+4>3720 and x-4<3736 for x in range(3717,3729)),'magnet missed')
    return dict(initialCases=len(offers),candidates=danger,remainingUpper=max(i[0]for i in offers if i[0]<old.GOAL),
                eighth=str(short),pre3=[late,corner],one=snap,shortfall=str(loss),lastCorrection=last)
def approach(v,goal,dx):return min(goal,rn(v+dx)) if v<goal else max(goal,rn(v-dx))
def reach():
    # X on entry is physical 3711. Full range of rX. All three steering
    # commands per step; no assumption that holding left is optimal.
    acc=prod(650*ONE,DT);drag=prod(260*ONE,DT)
    def run(v,u):
        return approach(v,u*90*ONE,drag if u>0 and v>90*ONE else acc)
    sols={(130*ONE,0)};edges=[[3711,3711]]
    u=130*ONE;dist=0;pos=[[3711,3711]]
    def band(lo,hi):
        # 7 float additions at |a|<4 plus possible round-to-even.
        e=Q(1,10000)
        return [3711+math.ceil(Q(lo,ONE)-1-e),3711+math.floor(Q(hi,ONE)+1+e)]
    for i in range(7):
        sols={(z,r+prod(z,DT))for v,r in sols for u0 in (-1,0,1)for z in [run(v,u0)]}
        u=run(u,1 if i<3 else 0);dist+=prod(u,DT)
        need(all(0<v<=130*ONE for v,r in sols),'acceleration branch')
        edges.append(band(min(r for v,r in sols),max(r for v,r in sols)))
        pos.append(band(dist,dist))
    need(all(3711<=a<=b<=3729 and (b<=3716 if j<=2 else (j==3 or a>=3717))
             for j,(a,b) in enumerate(edges))and 3720<=edges[-1][0]<=edges[-1][1]<=3725,'7 inputs hull')
    need(all(3717<=a<=b<=3724 for a,b in pos[3:]),'purchase steering')
    # At most twice through the slat if overlap is missed on the fourth.
    two=Q(1,2)+Q(315+80,60)+Q(9,60000)
    need(two<Q(7)+Q(249,1000)and V['kick'][5]<0<V['kick'][6]<ONE//1000,'two drifts too high')
    # Force against the left wall. Every real remainder must hit; at
    # first collision all further negative speeds leave X unchanged.
    left=-170*ONE;span=0
    for i in range(7):
        if i:left=approach(left,-90*ONE,drag)
        span+=prod(-left,DT)
    need(Q(span,ONE)>Q(17)+Q(1,10000),'cannot reach left wall')
    impulse=Q(prod(130*ONE,DT),ONE)
    # After the first wall impact, -1/2 <= Rx <= 0 while holding left.
    need(Q(3,2)<impulse-Q(1,2)-Q(1,1000000) and impulse<Q(5,2)-Q(1,1000000),'final wall step')
    return dict(raw=edges,construct=pos,driftLimit=str(two),leftInSeven=str(Q(span,ONE)),
                lastJump=str(impulse),successorX=[3710,3708],
                finalSpeed=[min(key(v)for v,r in sols),max(key(v)for v,r in sols)])
def confirm(top,sub):
    # A second, direct binary32 implementation. The narrow interval is
    # small enough to iterate without exploiting path monotonicity.
    pack=struct.Struct('>f')
    def f(a):return pack.unpack(pack.pack(a))[0]
    def raw(k):return signed(k,pack.unpack(abs(k).to_bytes(4,'big'))[0])
    dt=f(.0166667);g=f(900*dt);v=-160.;acc=[]
    for i in range(4):v=f(v+g);acc.append(v)
    u=[-240.]*10+[-120.]
    tail=[-160.]*15+acc[:3]
    vals=dict(one=u+tail+[-105.],two=u+[f(-120.+g)]+tail,gift=u+[-105.]+tail,
           unassisted=u+tail+[acc[3]],airborne=[-105.]+u+tail)
    out={}
    for name,vs in vals.items():
        add=[f(v*dt)for v in vs]
        need([word(x)for x in add]==top[name]['moves'],'incorrect motion')
        n=0
        for k in range(LO,HI+1):
            t=raw(k);pos=0
            for dv in add:
                a=f(t+dv);m=round(a);pos+=m;t=f(a-m)
            expect=top[name]['values']
            need(-pos==(expect[0][2]if k<=expect[0][1]else expect[-1][2]),('discrepancy',k,name))
            n+=int(pos==-91)
        out[name]=n
    keys={k for r in sub['cells']for k in r['start']['keys']}|{x[0]for x in sub['checks']}
    for k in keys:
        v=-105.;y=-2313;t=raw(k)
        for i in range(7):
            v=f(v+g)
            if i>=3 and v<=0 and y>-2320:
                a=f(t+f(-40*dt));m=round(a);y+=m;t=f(a-m)
            a=f(t+f(v*dt));m=round(a);y+=m;t=f(a-m)
        need(y==-2320 and word(t)==path(k,'kick')[1],('kick endpoint',k))
    return dict(checked=(HI-LO+1)*len(vals),hits=out,upstreamEndpoints=len(keys))
~~~~~~
