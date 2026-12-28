# reed · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Reed.lean](Reed.lean)

- [bands.py](#src-bands-py)
- [bridge.py](#src-bridge-py)
- [carry.py](#src-carry-py)
- [chamber.py](#src-chamber-py)
- [check_reed.py](#src-check-reed-py)
- [collar.py](#src-collar-py)
- [debit.py](#src-debit-py)
- [edits.py](#src-edits-py)
- [grid.py](#src-grid-py)
- [recheck.py](#src-recheck-py)
- [run_reed.py](#src-run-reed-py)
- [shaft.py](#src-shaft-py)
- [socket8.py](#src-socket8-py)
- [well8.py](#src-well8-py)
- [why.py](#src-why-py)

<a id="src-bands-py"></a>
## bands.py

[回到本节](README.md)

~~~~~~python
"""Queries on the actual *positive* W account. The negative
account is deliberately unrestricted. No changes to other actions."""
from run_reed import *
def build_band(p):
    old='if(mode&8192){b.clearWall();b.saveL(512);b.saveR(512);}'
    s=gen()
    need(s.count(old)==1,'band')
    s=s.replace(old,'''if(mode&8192){
             b.clearWall();b.saveL(INF);b.saveR(allowance);
          }''')
    s=s.replace('struct Game{','static int allowance;\nstruct Game{')
    s=s.replace('if(argc>6){','''require(argc==7 && selected.room==4,"band");
    allowance=atoi(argv[6]);require(allowance>=0&&allowance<=2400,"credit");
    if(argc>7){''')
    cpp=p/'band.cpp';cpp.write_bytes(s.encode())
    g=p/'world';g.write_bytes(world()[0].encode('ascii'));e=p/'band'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',e,capture=False)
    return e,g,[sh(cpp),sh(g)]
def run(a,limit,how='delta',t=68):
    m=534784+dict(delta=0,rescan=16,chron=32+262144)[how]
    row=wsl(a[0],a[1],'4',str(t),str(m),'0',str(limit)).split()
    z=list(map(int,row[:12]))
    need(len(z)==12 and z[:4]==[4,0,m,t]and z[4]<=t and min(z[6:])>0,'band row')
    print(how,limit,z[4:6],row[12:14],flush=True)
    return [z,row[12:]]
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as foot:
        a=build_band(Path(foot))
        for v in sys.argv[1:]:run(a,int(v))
~~~~~~

<a id="src-bridge-py"></a>
## bridge.py

[回到本节](README.md)

~~~~~~python
"""Exploratory ONLY; not a supporting premise of the bill.
Room 4 A receives X<=783; room 5 A receives X=1076. W is a superset.
The two contacts are independent projections, not native motion."""
from run_reed import *
AB=P/'abutment'
sys.path.insert(0,str(AB))
import throat,walkway
for m in throat,walkway:need(Path(m.__file__).parent==AB,'wrong abutment')
def assembly(d):
    grid=throat.grids(d)
    code=gen().split('int main(')[0]
    def edit(c,old,new):
        need(c.count(old)==1,('bridge',old))
        return c.replace(old,new)
    code=edit(code,'struct Table{','static bool hit(int,int,A);\nstruct Table{\n    int stage=0;')
    code=edit(code,'arc++;','arc++;if(hit(stage,key,p))return;')
    inc=d/'kernel.inc';inc.write_bytes(code.encode())
    s=(AB/'front.cpp').read_text(encoding='utf8')
    s=edit(s,'500;x.clk=1;', '500;x.clk=1;x.lease=12;')
    s=edit(s,'for(int q=36;q<=44;q+=2)', 'for(int q=36;q<=48;q+=2)')
    s=edit(s,'g.start.add(adr(i,f,1),x);','// Still rising at day 5: no ceiling or WB in this well.')
    s=edit(s,'if(family==0||family==3)x.attack=18;', '''if(family==0||family==3)x.attack=18;
    if(family==0&&room==4)m.right=783-m.bx;
    if(family==0&&room==5)m.left=1076-m.bx;''')
    s=edit(s,'g.start.add(adr(i,m.foot,1),a);', 'g.start.add(adr(i,m.foot,36),a);')
    s=edit(s,'32+(dense?16:0)', '32+(dense==1?16:0)')
    s=edit(s,'Game& g=*proc;', '''Game& g=*proc;
    if(dense==2)g.start.exact=g.swept.exact=g.prepared.exact=true;''')
    f=d/'front.cpp';f.write_bytes(s.encode())
    e=d/'front'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror','-I',d,f,'-o',e,capture=False)
    return e,grid,[sh(x)for x in [grid,inc,f]]
def trace(a,n,t,wide=2):
    k=n[0];room=4 if k=='4'else 5
    kind=(20 if k=='p' else 10)+(7 if n[-1]=='W' else 0)
    y=throat.front(a,room,kind,t,wide)
    rows=y['rows']
    need([b[0] for b in rows]==list(range(6 if kind%10 else 1,t+1)),n)
    first=next((row for row in rows if row[3]),None)
    score=walkway.fee(rows) if room==4 else []
    price=min([t+1]+[s[-1]for s in score]) if room==4 else (first[0] if first else t+1)
    print(n,wide,first,price,score[:2],flush=True)
    return dict(raw=y,fee=score,price=price)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as folder:
        a=assembly(Path(folder))
        for n in ['4A','4W','5A','5W','padA','padW']:
            trace(a,n,49 if n[0]=='4' else 14,0)
~~~~~~

<a id="src-carry-py"></a>
## carry.py

[回到本节](README.md)

~~~~~~python
"""No free interchange between a wall bounce and its post-dash return.
Labels and packed arithmetic here are only for 3 and 3b (no springs)."""
def apply(sub,splice):
    # Split the two spare bytes, taking the max in each separately.
    sub('uint16_t r,l,sr,sl,clk,grace,cred;', '''uint16_t r,l,sr,sl;
    uint8_t clk,lease,grace,late;
    uint16_t cred;''')
    sub('offsetof(A,hot)==14','offsetof(A,hot)==14&&offsetof(A,lease)==9&&offsetof(A,late)==11')
    sub('_mm_max_epu8(a.x,b.x),128','_mm_max_epu8(a.x,b.x),176')
    sub('int checks=0,h,b;', 'int checks=0,h,b,cl,gr,ls,la;')
    sub('>>a.clk>>a.grace>>a.cred','>>cl>>gr>>a.cred')
    sub('>>a.rx>>a.lx){','>>a.rx>>a.lx>>ls>>la){a.clk=cl;a.grace=gr;a.lease=ls;a.late=la;')
    sub('A startval{};', 'A startval{};startval.lease=12;')
    sub('if(v.hot)v.hot--;','if(v.hot)v.hot--;if(v.lease)v.lease--;if(v.late)v.late--;'.replace(';if',';\n        if'))
    sub('if(mode&65536)c.hot=0;', '''c.late=max(c.hot,c.late);c.hot=0;
            if(mode&65536)c.late=0;''')
    sub('z.hot=18;z.attack=0;', 'z.hot=18;z.lease=z.late=0;z.attack=0;')
    sub('z.hot=z.grace=z.attack=0;', 'z.hot=z.grace=z.attack=z.late=0;z.lease=12;')
    # The release case in Climb may also jump, after losing its wall.
    # This cannot be a WB or carry horizontal momentum.
    sub('bool lip=false;', 'bool lip=false,near=false;')
    sub('            a.xr=a.blockedR', '''            if(y>3&&y<Y-4)for(int k=-3;k<=3;k++)
                for(int j=max(LO,x-5);j<=min(x+5,HI);j++)
                    if(at(j,y+k).wall)a.near=true;
            a.xr=a.blockedR''')
    splice('                int lastRate=', '            }\n        }\n        if((p.attack', '''                auto cut=[&](A h,int v){
                    h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                    for(uint16_t* k:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                        *k=min<int>(*k,v);
                    return h;
                };
                int k=rate(source);
                if(hot(source)){
                    // -160 ... -130 -> at least 105.007, or a new action.
                    A d=cut(z,source>=51?240:170);
                    plan(x,f,49+charge,d,false);
                    plan(x,f,tier(7,charge),d,false);
                }else{
                    int lo=(k<=3&&a.near)?0:max(0,k-1);
                    int hi=(k<=3&&a.near)?3:k;
                    for(int j=lo;j<=hi;j++)plan(x,f,tier(j,charge),z,false);
                    if(p.lease&&k<7)plan(x,f,tier(7,charge),z,false);
                    if(p.lease&&k<=3)plan(x,f,tier(4,charge),z,false);
                    if(k<=3&&a.near){
                        A h=z;h.r=h.l=160;plan(x,f,49+charge,h,false);
                        h.hot=h.late=h.attack=h.grace=0;h.lease=12;h.r=h.l=205;
                        plan(x,f,tier(7,charge),h,false);
                    }
                }
                if(p.hot){
                    A h=cut(z,170);h.late=h.attack=h.lease=0;
                    plan(x,f,23+charge,h,false);
                }
                if(p.late){
                    A h=cut(z,240);h.late=min(6,int(h.late));h.hot=h.lease=0;
                    plan(x,f,51+charge,h,false);
                }
''')
    # Side micro nudge may be followed by a jump.
    sub('A z=v;z.r=z.l=205;z.rx=z.lx=1000;\n                for(int k=0;', '''A z=v;z.r=z.l=205;z.rx=z.lx=1000;z.lease=12;
                for(int k=0;''')
    sub('if(p.hot)plan(i,f,23+charge,z,false);','''if(p.hot)plan(i,f,23+charge,z,false);
                if(p.late)plan(i,f,51+charge,z,false);''')
    sub('if(flat(q)){\n            auto &b=','if(flat(q)||stuck(q)){\n            auto &b=')
    # Adjacent optional obstacles must not make a static correction compulsory.
    sub('if(z.hits(x,y-1,11))a.optional=true;', '''if(z.hits(x,y-1,11))a.optional=true;
                if(x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y-5&&y<=z.y+z.h+15)a.lip=true;''')
    # Limit the generous correction to an actual adjacent wall.
    sub('if(b.lip)for(int i=', 'if(b.lip&&(b.mayR||b.mayL))for(int i=')
    # Counterfactuals only. The two missed physical pairs are
    # independently replayed against these restrictions.
    sub('if(riseMin>0&&f-y<riseMin', 'if((riseMin>0||(mode&2097152))&&f-y<riseMin')
    sub('plan(x,f,49+charge,d,false);','if(!(mode&4194304))plan(x,f,49+charge,d,false);')
    # Direct row checks with a past can use the always-on late test.
    sub('won=false;tick=0;', 'won=false;tick=(mode&16777216)?20:0;')
    sub('if(e < -6)', 'if(!(mode&8388608)&&e < -6)')
    sub('if(e > 6)', 'if(!(mode&8388608)&&e > 6)')
    # Explicit marker prevents applying to springs or the spawn variant.
    sub('auto game=make_unique<Game>', 'require((selected.room==3||selected.room==4)&&argc>5&&!atoi(argv[5]),"not a cold inlet");\n    auto game=make_unique<Game>')
~~~~~~

<a id="src-chamber-py"></a>
## chamber.py

[回到本节](README.md)

~~~~~~python
"""3b W -- a narrow horizontal release, even for an arbitrarily fast inlet."""
from run_reed import *
from config import atlas,box
import batonfilms as films,struct,rails
from fractions import Fraction as Q
def f(x):
    return struct.unpack('f',struct.pack('f',x))[0]
DT=f(.016666699200868607)
def move(y,r,dv):
    r=f(r+f(dv*DT));e=round(r)
    return y+e,f(r-e)
def vertical(slat=True):
    # Exact binary32, split each elementary MoveV. Count BOTH endpoints
    # at every sweep: pre motion and end. W has no attack or lift.
    a={(175,0.,-105.)};ledger=[]
    for t in range(1,9):
        mid=set();out=set()
        for y,r,v in a:
            need(v<0,'nonnegative pre-speed')
            options={-105.}
            if t>1:
                options.add(f(v+f(900*DT)))
                if v>-40:options.add(f(v+f(450*DT)))
            for u in options:
                h,s=(move(y,r,-40)if slat and y>168 and u<=0 else (y,r))
                mid.add(h)
                g,m=move(h,s,u);out.add((g,m,u))
        ys=[x for x,_,_ in out]
        ledger.append([t,min(mid),max(mid),min(ys),max(ys),len(out),
            min(v for _,_,v in out),max(v for _,_,v in out)])
        a=out
    need([r[1]for r in ledger[:3]]==[174,172,169] and ledger[2][3:5]==[168,168],'slat timing')
    need(min(r[1]for r in ledger)>=159 and min(r[3]for r in ledger)==159 and
         all(r[4]<=168 for r in ledger[2:]),'foot range')
    cred=max(math.ceil((.5-m)*1000)for y,m,v in a if y==159)
    need(cred<=509,'fractional entry')
    return dict(steps=ledger,credit=cred)
def boxes(F):
    # In the chamber, f=168 has floor to the right, slat to the left.
    x0,y0=872,-736
    solid=lambda x,y,w,h:box(x+x0,y+y0,w,h)
    need(not solid(32,142,80,26)&F and not solid(32,168,32,8)&F,'interior')
    need(solid(24,152,8,24)<=F and solid(112,152,8,24)<=F and
         solid(64,168,48,8)<=F,'stacks')
    need(all(solid(i,f+1-h,8,h)&F for i in (27,105)for h in(6,11)for f in range(153,169)),'flank')
    info=world()[1]['3b']
    need(info['plates']==[[32,168,32,5]]and info['inlet']==[908,932,-561]
         and min(x for x,*_ in info['optional'])>=224,'chamber')
    check={}
    for n in ['CrumblePlatform','Strawberry','JumpThru','JumpThruPlatform','LedgeBlocker']:
        p=rails.KB/(n+'.cs');s=p.read_text(encoding='utf8')
        need(('new LedgeBlocker'not in s)and(n!='LedgeBlocker'or
             'player.Position - Vector2.UnitY * 2f' in s),'drift blocker')
        check[n]=sh(p)
    return dict(left=[36,60],upper=[36,108],hashes=check)
def runout(span=51,limit=800):
    # More than 650 of true speed, and no dash. Use a lower bound
    # allowing movement-counter endpoints to differ by 1.
    raw=650
    need(Q(raw)*Q(1,60)*5-Q(1,100)>span+1,'five motions')
    need(Q(raw)*Q(1,60)*3-Q(1,100)>24+1 and
         Q(raw,60)>10,'three motions')
    need(650*1201+1<=1000*limit,'pending multiplier')
    # Subsequent WSR checks occur BEFORE the next plate or main motion.
    need(159000-509-3*1751>153000 and 8+4==12,'sides open')
    return dict(lastNarrow=3,firstWide=4,last=8,expiry=12,cap=raw,rounded=limit)
def probe():
    # A real input change: it intentionally breaks AutoJump at t=1,
    # then lets go. Frame.ExactPosition tips to an apparent tie.
    src=films.D/'3b.state'
    s=read(src);start=next(z['f']for z in s['entities']if z['type']=='Celeste.Player')
    need(start['Position']==[932,-561]and start['AutoJump']and start['wallSpeedRetentionTimer']>0 and
        start['dashAttackTimer']==0 and start['movementCounter']==[0,0],'start mismatch')
    words=[['1,R,G,J,K']+([str(n-1)]if n>1 else []) for n in range(1,9)]
    _,z=films.runs([dict(state=wslpath(src)),dict(batch=[dict(inputs=w,time=True,player=True,
             rows='last') for w in words])])
    rows=[]
    for i,v in enumerate(z['results'],1):
        need(v['ok']and not v.get('warnings')and v['stop']=='done' and
            v['time']==170000*i and v['room']=='3b','example')
        p=v['player']
        rows.append([i,p['Position'],p['movementCounter'],p['Speed'],p['wallSpeedRetentionTimer'],
            v['frames'][-1][2]])
    need(len(rows)==8 and rows[2][1:3]==[[932,-568],[0,.4999889]]and
             rows[2][-1]==-567.5 and rows[3][1]==[935,-569],'physical tie')
    return dict(src=sh(src),word=words[-1],rows=rows)
def total():
    m,r,aa,F=atlas()
    need(DT==float(read(P/'landmarks/certificate.json')['source']['unitDelta']),'new float step')
    return dict(geometry=boxes(F),table=vertical(),bound=runout(),example=probe())
if __name__=='__main__':print(total()['table'])
~~~~~~

<a id="src-check-reed-py"></a>
## check_reed.py

[回到本节](README.md)

~~~~~~python
"""Read the signatures of the full chronological scans; run grid.py to
reproduce the scans. Recheck the map, film, saved-control failures, typed
arithmetic and global prices. No online game or source of third-party input."""
from run_reed import *
import argparse,copy,grid,recheck,shaft,chamber,socket8
sys.path.insert(0,str(P/'flume'))
import sums,margin
for m,d in [(sums,P/'flume'),(margin,P/'flume'),(shaft,D),(grid,D),(recheck,D)]:
    need(Path(m.__file__).parent==d,('import',m.__file__))
cert=sums.cert
def sources():
    a=cert('flume');b=cert('baton')
    for name,k in [('flume','files'),('abutment','files'),('viaduct','local'),('baton','code'),
                    ('isthmus','impl'),('portcullis','files'),('sieve','files')]:
        need(all(sh(P/name/x)==y for x,y in cert(name)[k].items()),'changed '+name)
    for k,v in b['reused'].items():need(sh(P/'stride'/k)==v,'changed '+k)
    parents={}
    for l in (a,b):
        for n,h in l['parents'].items():
            need(sh(P/n/'certificate.json')==h,'changed parent '+n);parents[n]=h
    parents['flume']=sh(P/'flume/certificate.json')
    return parents
def lean():
    names='covered reject shaft high renew turn tier early credit clock exits detour firstSix fallback forks price report'.split()
    names+='narrow chamber expire cap needOld joined routes globalPrice'.split()
    e=ROOT/'host_port/toolchain/lean-4.24.0-windows/bin/lean.exe'
    p=subprocess.run([e,'-DwarningAsError=true',D/'Reed.lean'],capture_output=True,encoding='utf8',timeout=70)
    z=p.stdout.splitlines()
    need(p.returncode==0 and not p.stderr and 'sorryAx' not in p.stdout and
         'ofReduceBool' not in p.stdout and len(z)==len(names) and
         all(t.startswith("'Reed."+n+"'") for t,n in zip(z,names)),('lean',p.stderr,p.stdout[:400]))
    return z
def cost(rows,wname='3W',cut=None):
    old=cert('flume')['bill']
    b=cert('baton')['bill']['firstSix'];q=cert('abutment')['bill']['prices']
    need(b[2]==['3',58,96,112,111,96]and b[4]==['3b',54,92,111,111,92]and
         q==[95,104,98,89,94,112]and sum(q)==old['first6']==592,'previous prefix')
    fees=q[:]
    for j,a,w in [(2,'3A',wname),(4,'3bA','3bW')]:
        throttle=rows[w][1]
        if w=='3bW' and cut is not None:throttle=max(throttle,cut['eight'][2])
        direct=min(rows[a][1],throttle)+40
        fees[j]=min(direct,b[j][3],b[j][4])
    m=cert('portico')['fees'];p=cert('sieve')['bill']
    mid=min([old['core']]+old['alternatives'])
    first=sum(fees);nine=first+mid
    fork=[nine+m[k]for k in ('from9','from9West')]
    lengths=[min(p[k])for k in ('afterE','afterW')]
    east,west=[a+b for a,b in zip(fork,lengths,strict=True)]
    need(mid==603 and lengths==[447,568]and
         [east,west]==[old['lower']+first-592,old['west']+first-592],'wrong tail')
    inc=3 if cut is not None else 0
    need([first-inc,east-inc,west-inc]==([604,1796,1921] if wname=='3W'else [602,1794,1919]),'prices')
    return dict(prices=fees,first6=first,mid=mid,first9=nine,fork=fork,tail=lengths,
                lower=east,west=west,ms=east*17,westMs=west*17,upper=2887,gap=2887-east,optimal=False)
def challenge(art,raw,labels,b):
    from config import atlas
    refused={}
    def deny(label,fragment,f):
        try:f()
        except (AssertionError,ValueError,RuntimeError)as e:
            need(fragment in str(e),('wrong rejection',label,type(e),str(e)))
            refused[label]=str(e)
        else:raise ValueError('accepted '+label)
    F=atlas()[-1]
    deny('split pillar','wall or opening',lambda:shaft.sleeve(F-{(63,-18)}))
    deny('cut to 500','512 credit',lambda:shaft.cost(cap=500))
    deny('extra width','short runway',lambda:shaft.cost(span=30))
    deny('no boost from board','slat timing',lambda:chamber.vertical(False))
    deny('five free moves','five motions',lambda:chamber.runout(span=54))
    deny('no marker','pending multiplier',lambda:chamber.runout(limit=650))
    for name,word,frag,g in [
        ('rescan reached','3bW','challenge',lambda v:v['rescan'][0].__setitem__(5,1)),
        ('too soon','3A','chronological',lambda v:v['chron'][0].__setitem__(4,64)),
        ('cheaper inlet','3W','rows',lambda v:v['chron'][0].__setitem__(2,264480)),
        ('allow vertical cut','3bW','rows',lambda v:v['chron'][0].__setitem__(2,264480)),
        ('wrong program','3Wopen','source',lambda v:v['source'].__setitem__(0,'stale'))]:
        alt=copy.deepcopy(raw[word]);g(alt)
        deny(name,frag,lambda:grid.verify(art,word,alt))
    a=copy.deepcopy(labels);a['3bW'][1]=60
    deny('one more day','prices',lambda:cost(a))
    a=copy.deepcopy(b);a['west']=1990
    deny('unsafe signs','safety',lambda:sums.signs(a))
    return refused
def audit():
    parents=sources();theory=lean();anchors=shaft.validate();well=chamber.total()
    need(set(grid.prices)=={'3A','3W','3bA','3bW','3Wopen'},'missing lane')
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        folder=Path(tmp);a=build(folder);raw={};labels={}
        for n in grid.prices:
            v=raw[n]=read(D/(n+'.json'));labels[n]=grid.verify(a,n,v)
        need([labels[n][2]for n in grid.prices]==[['764-783'],['764-788'],['1052-1070'],['1076-1076'],['764-770']],'apertures')
        tube={}
        for n in ['eight','right']:
            cur=socket8.compile1(folder,n)
            tube[n]=socket8.validate(cur,n,read(D/(n+'.json')))
            need(cur[2][1]==a[2][1],'world tag')
        old=cost(labels);b=cost(labels,cut=tube);p=cost(labels,'3Wopen')
        need(tube['right'][2]>62 and labels['3W'][1]>66 and
             well['example']['src']==cert('baton')['controls']['actual']['splits']['3b']['source'],'necessity')
        revisions=[[h,sums.signs(h)] for h in [old,cost(labels,'3Wopen',tube)]]
        clocks=sums.signs(b);backup=sums.signs(p);extension=margin.extend()
        need(extension==cert('flume')['lateWindow'],'late window')
        bad=challenge(a,raw,labels,b)
        parts=recheck.prove(a,folder)
    need(all(parts['stamp'][z]==cert('baton')['controls']['actual'][z]for z in ('exe','start','upper','movie')),
         'film or start changed')
    files=sorted(f.name for f in D.iterdir() if f.suffix in ('.json','.lean','.py')
                 and f.name not in ('certificate.json','why.py','bridge.py'))
    return dict(files={k:sh(D/k)for k in files},parents=parents,logic=theory,
                contract=anchors,scans=labels,bill=b,clocks=clocks,fallback=p,
                well=well,independent=tube,revisions=revisions,
                fallbackSigns=backup,lateWindow=extension,
                replay=parts,mutants=bad,advancedGame=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    opt=p.parse_args()
    z=audit();f=D/'certificate.json';s=json.dumps(z,indent=1,ensure_ascii=False)+'\n'
    if opt.write:f.write_bytes(s.encode('utf8'))
    need(read(f)==json.loads(s),'not the saved certificate')
    print(z['bill'],'lean',len(z['logic']),'challenges',len(z['mutants']),
          'dead',len(z['replay']['phases']['3']['dead']))
~~~~~~

<a id="src-collar-py"></a>
## collar.py

[回到本节](README.md)

~~~~~~python
"""The straight shaft in room 2, and the last column of 4.
A larger retention only exists in the comparison model."""
def apply(sub,splice):
    sub('if(mode&4096){b.clearWall();b.saveL(240);b.saveR(240);}', '''if(mode&4096){b.clearWall();b.saveL(240);b.saveR(240);}
                if(mode&1048576){
                    if(m.room==3){b.clearWall();b.saveL(512);b.saveR(512);}
                }''')
~~~~~~

<a id="src-debit-py"></a>
## debit.py

[回到本节](README.md)

~~~~~~python
"""Additional physical refinements for the new kinematic controller."""
def apply(sub,splice):
    # No acceleration coupons across a fresh WB. While the strong
    # movement comes from the same WB and no new cast, a signed speed
    # grows only through an action that would overwrite the WB.
    sub('bool hot(int q){return q==23||q==24;}','bool hot(int q){return q==23||q==24||q==51||q==52;}')
    sub('if(p.hot)plan(x,f,23+charge,z,false);','''if(p.hot){
                    plan(x,f,49+charge,z,false); // includes -115 on the way down from a WB
                    if(m.room==2||mode&32768)plan(x,f,23+charge,z,false);
                    else{
                        auto cut=[&](A h,int v){
                            h.r=min<int>(v,h.r);h.l=min<int>(v,h.l);
                            for(uint16_t* t:{&h.sr,&h.sl,&h.sr2,&h.sl2,&h.sr3,&h.sl3,&h.sr4,&h.sl4})
                                *t=min<int>(*t,v);
                            return h;
                        };
                        if(source!=51&&source!=52)plan(x,f,23+charge,cut(z,170),false);
                        A zz=cut(z,300);zz.hot=min(6,int(zz.hot));plan(x,f,51+charge,zz,false);
                    }
                }''')
    sub('z.hot=18;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();\n            plan(x,f,23+charge,z,active);',
        '''z.hot=18;z.attack=0;z.r=z.l=170;z.grace=0;z.clearWall();
            if(!a.left&&!(mode&8))z.r=0;
            if(!a.right&&!(mode&8))z.l=0;
            plan(x,f,23+charge,z,active);''')
    # Rises at speed >60.004 always spend at least one pixel unless
    # blocked. Distinct keys for stalled active U or RU, including
    # horizontally correcting after the head was hit.
    sub('N=Y*W, Q=59','N=Y*W, Q=79')
    sub('bool normal(int q){return q<2||hot(q)||q>=35;}','''bool stuck(int q){return q>=59;}
bool normal(int q){return q<2||hot(q)||(q>=35&&q<59);}''')
    sub('bool locked(int q){return q>=35||hot(q);}', 'bool locked(int q){return (q>=35&&q<59)||hot(q);}')
    sub('q==24||(q>=35&&q%2==0)','q==24||(q>=35&&q<59&&q%2==0)')
    sub('int age(int q){return q==2?', 'int age(int q){return stuck(q)?1+(q-59)%10:q==2?')
    sub('if(locked(q)&&(at(x,z-1).stand||at(x,z).optional)){','''if((up(q)||diag(q))&&(at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,q+56),p);
        }
        if(locked(q)&&(at(x,z-1).stand||at(x,z).optional)){''')
    sub('int gain=(q==2||flat(q)?0:', 'int gain=(q==2||flat(q)||stuck(q)?0:')
    sub('if(over){','''int riseMin=up(q)?4:diag(q)?2:hot(q)?1:locked(q)&&rate(q)>=5?1:0;
            if(riseMin>0&&f-y<riseMin&&!at(x,max(0,y-1)).stand&&!a.optional&&!a.inside)continue;
            if(over){''')
    sub('bool floor=a.ground&&!locked(source);','bool floor=a.ground&&!locked(source)&&!up(source)&&!diag(source);')
    sub('if(q==2||up(q)){','if(q==2||up(q)||(stuck(q)&&q<69)){')
    sub('if(flat(q)||(diag(q)&&!a.blockedR))','if(flat(q)||stuck(q)||(diag(q)&&!a.blockedR))')
    sub('if(flat(q)||(diag(q)&&!a.blockedL))','if(flat(q)||stuck(q)||(diag(q)&&!a.blockedL))')
    sub('if(up(source))z.r=z.l=0;', 'if(up(source)||(stuck(source)&&source<69))z.r=z.l=0;')
    sub('if(diag(source))z.r=z.l=114;', 'if(diag(source)||source>=69)z.r=z.l=114;')
    sub('if(up(source))plan(x,f,49+charge,z,true);', 'if(up(source)||(stuck(source)&&source<69))plan(x,f,49+charge,z,true);')
    sub('else if(diag(source))plan(x,f,tier(6,charge),z,true);','else if(diag(source)||source>=69)plan(x,f,tier(6,charge),z,true);')
    # A stored opposite velocity cannot be fired if it is unreleased
    # while checking a wall and then the main motion goes far away.
    sub('int e=i-x;', '''int e=i-x;
            if(e < -6)v.sr=v.sr2=v.sr3=v.sr4=0;
            if(e > 6)v.sl=v.sl2=v.sl3=v.sl4=0;''')
    sub('if(a.drift)p.cred=1000;', '''int before=p.cred;
        if(a.drift)p.cred=air?1000:min(1000,before+667);''')
    sub('A v=p;v.cred=air?1000:p.cred;', '''if(!air&&before+667<1000)break;
                A v=p;v.cred=air?1000:before+667-1000;
                if(at(x,f-i).ground)v.cred=max(500,int(v.cred));''')
    sub('if((z.hits(x,y,h)||m.rock(x,y,h))&&z.hits(x,y+1,h))a.corner=2047;',
        '''if(m.rock(x,y,h)&&!m.rock(x,y+1,h)&&x>=z.x-9&&x<=z.x+z.w+9&&y>=z.y&&y<=z.y+19)
                        a.corner=2047;''')
    # Debug lift-only mode omitted. Actual diagonal wall end.
    sub('if(mode&1)v.rx=v.lx=1000;', '''if(mode&1)v.rx=v.lx=1000;
            if(tick>4&&!(mode&131072)){
                if(e<0&&!a.mayL){
                    v.sr=min<int>(205,v.sr);v.sr2=min<int>(205,v.sr2);v.sr3=min<int>(205,v.sr3);v.sr4=0;
                }
                if(e>0&&!a.mayR){
                    v.sl=min<int>(205,v.sl);v.sl2=min<int>(205,v.sl2);v.sl3=min<int>(205,v.sl3);v.sl4=0;
                }
            }''')
    # staging for an independent, non-accumulating traversal
    sub('    bool testing=false;vector<int> touched;', '    bool exact=false;bool testing=false;vector<int> touched;')
    sub('            op(x,f,q,m[i]);','            op(x,f,q,m[i]); if(exact)m[i]={};')
    sub('        for(int i=tick+1;i<=horizon&&!won;i++){','''        start.exact=prepared.exact=swept.exact=mode&262144;
        for(int i=tick+1;i<=horizon&&!won;i++){''')
    sub('int z=max(0,f);','''int z=max(0,f);
        if(m.room==4&&! (mode&128)&&(mode&256)&&tick>0&&tick<=11&&!(mode&524288)){
            // W path. Ordinary crossing of the low throat.
            int climbed=(500+1751*tick+667*min(3,tick))/1000;
            if(f<175-climbed||x>(tick<=3?60:108)||x<36)return;
            if(f==175-climbed)p.cred=min<int>(p.cred,500+1751*tick+667*min(3,tick)-1000*climbed);
        }''')
~~~~~~

<a id="src-edits-py"></a>
## edits.py

[回到本节](README.md)

~~~~~~python
def change(sub,splice):
    # Rate class k = ceil(max(-Speed.Y,0)/15.001) capped at 7.
    # k=7 split at 105.007 and 120.008. Odd code is out of stock.
    splice('bool locked(', 'int age(','''bool locked(int q){return q>=35||hot(q);}
bool stock(int q){return q==1||q==24||(q>=35&&q%2==0);}
int rate(int q){return q>=49||hot(q)?7:q>=35?7-(q-35)/2:0;}
int tier(int k,bool full){return k==0?int(full):35+2*(7-k)+int(full);}
''')
    # Commit collision at optional faces only. A fixed crumble is
    # always absent for the sweep limit, but any shape may be solid
    # locally when giving a bonus, blocker or correction.
    sub('int bar=0;', 'int bar=0; bool lip=false;')
    splice('            a.slip=m.bot(', '            // Corrections', '''            for(int s:{y-1,y})if(m.bot(x,s)||m.rock(x,s,11)){
                    for(int i=-4;i<=4;i++)if(!m.bot(x+i,s))a.slip=true;
                }
    ''')
    splice('            for(auto &z:m.crumble)', '        }\n        for(int y=0;y<Y;y++)for(int x=HI', '''            for(auto &z:m.crumble){
                for(int i=1;i<=5;i++){
                    a.left|=z.hits(x-i,y,11);
                    a.right|=z.hits(x+i,y,11);
                }
                a.wall=a.left||a.right;
                if(z.hits(x,y-1,11))a.optional=true;
                if(y==z.y&&z.hits(x,y+1,6))a.ground=a.charge=true;
                if(y<=z.y&&y>=z.y-3&&z.hits(x,z.y+1,6))a.snap=true;
                if((y==z.y||y==z.y+1)&&z.hits(x,z.y+1,6))a.slip=true;
                for(int h:{6,11}){
                    if(!z.hits(x,y,h)){
                        if(z.hits(x+1,y,h))a.mayR=a.lip=true;
                        if(z.hits(x-1,y,h))a.mayL=a.lip=true;
                    }
                    if(z.hits(x,y,h)&&!z.hits(x,y+1,h))a.corner=2047;
                    if((z.hits(x,y,h)||m.rock(x,y,h))&&z.hits(x,y+1,h))a.corner=2047;
                }
            }
''')
    sub('if(b.optional)for(int i=x-1;', 'if(b.lip)for(int i=x-1;')
    # Include a separate ceiling-stop image, as well as any
    # still-rising one. Do not convert a speed in Climb to a lock
    # that cannot be interrupted by a real ceiling collision.
    sub('if(locked(q)&&(at(x,z-1).stand||at(x,z-1).optional))q=int(stock(q));',
        '''if(locked(q)&&(at(x,z-1).stand||at(x,z).optional)){
            start.add(adr(x,z,stock(q)),p);
            if(stock(q))start.add(adr(x,z,0),p);
        }''')
    splice('        bool fastH=q>=57;', '        int u=gain+p.cred;', '''        int gain=(q==2||flat(q)?0:up(q)?4001:diag(q)?2830:
            hot(q)?(m.room==2?3084:2667):q>=49?2001:q>=35?rate(q)*250+1:0);
''')
    sub('((q<2||flat(q)||hot(q))?5:0)','((q<2||flat(q))?5:0)')
    sub('swept.add(adr(i,f,(q<2&&abs(e)>2)?q+57:q),v);','swept.add(adr(i,f,q),v);')
    # New assignment of signed rate and charge clocks.
    splice('        bool coast=', '        if((p.attack', '''        bool coast=!active||age(source)==10;
        if(coast){
            A z=c;
            if(up(source))z.r=z.l=0;
            if(diag(source))z.r=z.l=114;
            if(active){
                if(up(source))plan(x,f,49+charge,z,true);
                else if(diag(source))plan(x,f,tier(6,charge),z,true);
                else plan(x,f,charge,z,true);
            }else{
                int lastRate=rate(source);
                int from=max(0,lastRate-1);
                if(a.wall&&lastRate<=3)from=0;
                for(int k=from;k<=7;k++)plan(x,f,tier(k,charge),z,false);
                if(lastRate<=3){
                    // A climb hop sets -120 and up to 100 horizontally.
                    A h=z;h.r=h.l=130;plan(x,f,49+charge,h,false);
                }
                if(p.hot)plan(x,f,23+charge,z,false);
            }
        }
''')
    sub('plan(x,f,49+charge,z,true);\n            }','plan(x,f,tier(4,charge),z,true);\n            }')
    sub('                plan(i,f,charge,z,false);','''                for(int k=0;k<=7;k++)plan(i,f,tier(k,charge),z,false);''')
    # Climb begin can slide down, including to a lower support.
    sub('if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,(p.hot?23:0)+charge),z);',
       '''if(!at(u,f-i).inside)climb.emplace_back(adr(u,f-i,charge),z);''')
    # New probe code gives rate=0 to a ceiling stop.
    sub('if(locked(q)&&(at(x,y-1).stand||at(x,y-1).optional))q=int(stock(q));','')
    sub('A b=startval;\n            if(mode&32768)', '''A b=startval;
            if(cold&&!(mode&128)){
                if(mode&4096){b.clearWall();b.saveL(240);b.saveR(240);}
                if(mode&8192){b.clearWall();b.saveL(512);b.saveR(512);}
            }
            if(mode&32768)''')
    sub('for(int j=f-15;j<=f;j++)start.add(adr(x,j,1),b);',
        '''for(int j=f-15;j<=f;j++)for(int r=0;r<=7;r++)start.add(adr(x,j,tier(r,true)),b);''')
    sub('}else start.add(adr(x,f,1),b);','}else start.add(adr(x,f,cold?tier(7,true):1),b);')
~~~~~~

<a id="src-grid-py"></a>
## grid.py

[回到本节](README.md)

~~~~~~python
"""Recalculate rejected dates.  The first accepting level is also
computed: in particular no reverse height estimate is needed for it.
No movie, simulated timeline or named jump enters a rejecting scan."""
from run_reed import *
import argparse
prices={'3A':65,'3W':67,'3bA':62,'3bW':59,'3Wopen':63}
def flags(name):
    return (2048+(128 if name.endswith('A') else 256)
            +(1048576 if name=='3W' else 0)+(524288 if name=='3bW' else 0))
def label(a,name,how):
    i=4 if 'b' in name else 3
    d=prices[name]
    mask=flags(name)
    mod,h={'chron':(32+262144,d),'rescan':(16,d-1),'delta':(0,d)}[how]
    return [i,0,mask+mod,h]
def verify(a,name,s):
    need(s['name']==name and s['source']==a[-1],('source',name))
    d=prices[name]
    for mode in ['chron','rescan','delta']:
        expected=label(a,name,mode);r,extra=s[mode]
        need(expected==r[:4] and len(r)==12 and min(r[6:12])>0,'rows')
        if mode=='chron':
            need(r[4:6]==[d,1] and extra,('chronological',name,r))
        elif mode=='rescan':
            need(r[4:6]==[d-1,0] and extra==[],('challenge',name,r))
        else:
            need(r[4:6]==[d,1] and extra,('delta',name,r))
    return [name,d,s['chron'][1],s['chron'][0][6],s['rescan'][0][6],s['delta'][0][6]]
def run(a,name,write):
    z=dict(name=name,source=a[-1])
    for k in ['chron','rescan','delta']:
        i,_,mask,t=label(a,name,k)
        z[k]=case(a,i,t,mask)
    print(verify(a,name,z),flush=True)
    f=D/(name+'.json')
    if write:f.write_bytes((json.dumps(z,indent=1)+'\n').encode())
    need(read(f)==z,('certificate',name))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('names',nargs='*')
    opts=p.parse_args()
    with tempfile.TemporaryDirectory(dir=D)as folder:
        a=build(Path(folder))
        for name in opts.names or prices:run(a,name,opts.write)
~~~~~~

<a id="src-recheck-py"></a>
## recheck.py

[回到本节](README.md)

~~~~~~python
"""Try physical single transitions with *no* merged resources."""
from run_reed import *
import batonfilms as films
ref=films.state
dead=[]
def state(p,t,prev=None):
    a=ref(p,t,prev)
    d=p['Dashes'];vy=p['Speed'][1];q=a[3]
    late=prev is not None and (prev[-1]>0 or prev[3] in (51,52))
    if p['StateMachine.State']==2:
        late=True
        if 3<=q<=22 and vy>=0:q+=56
    else:
        if vy>=0:q=d
        elif vy<-120.008:
            if p['varJumpTimer']==.25:late=False
            q=(51 if late else 23)+d
        elif vy<-105.007:q=49+d
        else:q=35+2*(7-math.ceil(-vy/15.001))+d
    a[3]=q
    lease=max(0,round(60*p['varJumpTimer'])) if p['varJumpSpeed'] in (-105,-52.5) else 0
    a.extend([lease,0])
    if late:
        a[-1]=a[11];a[11]=0
    if ((a[4] and a[7]>205)or(a[5] and a[6]>205))and -736<p['Position'][1]<-184:
        dead.append((tuple(a[1:]),[p[k]for k in ('Speed','wallSpeedRetained','wallSpeedRetentionTimer',
                    'wallBoostTimer','wallBoostDir','moveX','hopWaitX')]))
    return a
def observations(folder):
    dead.clear()
    films.state=state
    try:out=films.collect(folder,True)
    finally:films.state=ref
    return out
def prove(a,folder):
    formula=observations(folder)
    tests={};neg={};early={};phases={}
    for room,i in [('3b',4),('3',3)]:
        f=folder/(room+'.rows')
        lines=f.read_text().splitlines()
        full=[z+(' 0 0' if len(z.split())==21 else '') for z in lines]
        need(all(len(z.split())==23 for z in full),'probe line')
        f.write_bytes(('\n'.join(full)+'\n').encode('ascii'))
        v=case(a,i,99,32,0,f).split()
        tests[room]=int(v[-1])
        need(tests[room]==formula['splits'][room]['samples'],room)
        # Stronger diagnostic, also apply the late retention screen to
        # these early examples. No such early screen in the price.
        if room=='3':
            neg['tooSoon']=mutant(a,i,16777216,f,'prev 44 173 36 now 42 170 36 after 122')
        else:need(case(a,i,99,32+16777216,0,f).split()==v,'wall histories')
        phases[room]=dated(a,i,folder,room,full,formula['splits'][room]['paid'])
        early[room]=sh(f)
        if room=='3b':neg[room]=mutant(a,i,2097152,f,'prev 85 154 2 now 85 158 25 after 295')
        else:neg[room]=mutant(a,i,4194304,f,'prev 110 104 23 now 112 102 49 after 31')
        print('probed',room,tests[room],flush=True)
    return dict(cases=tests,stamp=formula,files=early,failures=neg,phases=phases,
                hot=late(a,folder),cancellation=cancel())
def dated(art,i,d,room,full,n):
    data=[s.split() for s in full]
    need(all(int(u[0])==k for k,u in enumerate(data[:n+1])),'prefix')
    start={tuple(u[1:]):j for j,u in enumerate(data[:n])}
    need(len(start)==n,'cost not unique')
    ls=list(zip(data[:n],data[1:n+1]))
    ls+=list(zip(data[n+1::2],data[n+2::2],strict=True))
    out=[[],[]]
    for u,v in ls:
        t=start[tuple(u[1:])]
        out[int(t>=4)].extend([' '.join(['0']+u[1:]),' '.join(['1']+v[1:])])
    stamps=[];proof=[];uncut=None
    for j,chunk in enumerate(out):
        p=d/(room+'.dated'+str(j))
        p.write_bytes(('\n'.join(chunk)+'\n').encode())
        if j==1 and room=='3':
            uncut=mutant(art,i,16777216,p,'prev 124 97 41 now 122 95 35 after 841')
            for t in range(1,len(chunk),2):
                u=chunk[t].split()
                if not(int(u[4])and int(u[7])>205 or int(u[5])and int(u[6])>205):continue
                src=[b for k,b in dead if k==tuple(map(int,u[1:]))]
                need(bool(src),'no physical provenance')
                for speed,w,left,refund,sign,old,hop in src:
                    need(speed[0]*w<0 and left>0 and
                         (refund<=0 or sign!=old or sign*w<0),'still payable')
                proof.append([t//2,src])
                for a in (6,7,13,14,15,16,17,18):u[a]='0'
                chunk[t]=' '.join(u)
            p=d/(room+'.effective')
            p.write_bytes(('\n'.join(chunk)+'\n').encode())
        result=case(art,i,99,32+j*16777216,0,p).split()
        need(int(result[-1])*2==len(chunk),'dated probes')
        stamps.append([int(result[-1]),sh(p)])
    return dict(stamps=stamps,dead=proof,rawFailure=uncut)
def cancel():
    m=films.rows_from_receipt(ROOT/read(films.D/'result.json')['source'])[2]
    entry=films.sim.expand(m)[:1]+['R,J,K']
    words=[entry]+[entry+[z] for z in ['','R','L','G,J','L,X','R,Z,K','U,R,G,K']]
    _,data=films.runs([dict(state=wslpath(films.D/'3.state')),
          dict(batch=[dict(inputs=films.sim.compress(row),player=True,time=True,rows='last')for row in words])])
    stats=[]
    for row,z in zip(words,data['results'],strict=True):
        need(z['ok']and not z.get('warnings')and z['time']==170000*len(row),'prefix changed')
        p=z['player']
        stats.append([row,p['Position'],p['Speed'],p['wallSpeedRetained'],p['wallSpeedRetentionTimer'],
                      p['wallBoostTimer'],p['hopWaitX']])
    need(stats[0][1:4]==[[538,-198],[-130,-105],246.66656] and
         stats[0][4:]==[.0433333,0,0] and all(u[4]==0 for u in stats[1:]),'retention reuse')
    return stats
def mutant(a,i,b,f,message):
    try:wsl(a[0],a[1],str(i),'99',str(32+b),'0',f)
    except subprocess.CalledProcessError as e:
        need(e.returncode==5 and message in e.stderr,(message,e.stderr[:300]))
        return e.stderr.strip().splitlines()
    raise ValueError('did not detect '+message)
def late(a,p):
    # Pure control from our real chapter start. Enable the command-line
    # guard only for this 26-step probe in 2; no lane may use this EXE.
    w=read(BT/'certificate.json')['controls']['counterexample']
    stream=films.sim.expand(w['inputs'])
    calls=[dict(inputs=films.sim.compress(stream[:i]),stop_on_room=False,player=True,time=True,rows='last')
           for i in range(len(stream)-29,len(stream)+1)]
    rows=[]
    for z in films.runs(calls):
        g=z['time']//170000
        if g<196+len(rows):continue
        need(z['stop']=='done' and not z['transitioning'] and z['room']=='2' and
             not z.get('warnings') and g==196+len(rows),'Baton paired trace')
        q=z['player']
        tick=[g,z['frames'][-1][0],*[q[k] for k in w['fields'][2:]]]
        need(tick==w['ticks'][len(rows)],'Baton trace fields')
        rows.append(state(q,g-196,rows[-1]if rows else None))
    need(len(rows)==27 and rows[23][3]==0 and rows[23][-1]==4 and rows[24][3]==51,'post-dash label')
    hook=p/'hook.rows';hook.write_bytes((''.join(' '.join(map(str,b))+'\n'for b in rows)).encode())
    cpp=p/'check2.cpp';exe=p/'check2'
    s=gen()
    pre='(selected.room==3||selected.room==4)'
    need(s.count(pre)==1,'probe CLI')
    cpp.write_bytes(s.replace(pre,'(selected.room==2&&argc==7)').encode())
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',exe,capture=False)
    art=(exe,a[1],None)
    need(case(art,2,99,32,0,hook).strip()=='2 tested 26','Baton hot')
    return dict(rows=sh(hook),probe=sh(cpp),before=rows[23],after=rows[24],
                failure=mutant(art,2,65536,hook,'prev 19 150 24 now 19 150 2 after 11'))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as tmp:
        p=Path(tmp);a=build(p);prove(a,p)
~~~~~~

<a id="src-run-reed-py"></a>
## run_reed.py

[回到本节](README.md)

~~~~~~python
"""Compile the original, pinned discretization with local step refinements.
Physical geometry is rebuilt via the atlas. No bridge or TAS file access."""
from pathlib import Path
import sys,math,json,subprocess,tempfile,hashlib,time
D=Path(__file__).resolve().parent
P=D.parent;BT=P/'baton'
sys.path.insert(0,str(BT))
from batonfilms import ROOT,need,sh,read,wslpath,world
from config import wsl
def gen():
    s=(BT/'baton.cpp').read_text(encoding='utf8')
    def sub(a,b):
        nonlocal s
        need(s.count(a)==1,('patch',a))
        s=s.replace(a,b)
    def splice(a,b,value):
        nonlocal s
        i=s.index(a);j=s.index(b,i)
        s=s[:i]+value+s[j:]
    from edits import change
    change(sub,splice)
    from debit import apply
    apply(sub,splice)
    from carry import apply
    apply(sub,splice)
    from collar import apply
    apply(sub,splice)
    if '--why' in sys.argv:
        from why import add
        add(sub,splice)
    return s
def build(p):
    cpp=p/'reed.cpp';cpp.write_bytes(gen().encode())
    g=p/'world';g.write_bytes(world()[0].encode('ascii'))
    e=p/'reed'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',e,capture=False)
    return (e,g,[sh(cpp),sh(g)])
def case(art,room,t,b,reset=0,extra=None):
    st=time.monotonic()
    try:out=wsl(art[0],art[1],*(str(k) for k in (room,t,b,reset)),*([extra] if extra else []))
    except subprocess.CalledProcessError as e:
        print(e.stdout,e.stderr,flush=True)
        raise
    if extra:return out
    row=out.splitlines()[0].split()
    w=list(map(int,row[:12]))
    need(w[:4]==[room,reset,b,t]and len(w)==12 and w[4]<=t,'simulation header')
    print(room,t,b,reset,w[4:6],row[12:14],w[-2],round(time.monotonic()-st,2),flush=True)
    return [w,row[12:]]
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as p:
        a=build(Path(p))
        for j in sys.argv[1:]:
            if j=='--why':continue
            if '--why'in sys.argv:print(wsl(a[0],a[1],*j.split(',')))
            else:case(a,*map(int,j.split(',')))
~~~~~~

<a id="src-shaft-py"></a>
## shaft.py

[回到本节](README.md)

~~~~~~python
"""Validate the collar used only at the first 2->3 transfer.
No state of room 4 is assigned this bound."""
from run_reed import *
from config import atlas,box
from fractions import Fraction as Q
import rails
def validate():
    k=read(P/'landmarks/certificate.json')
    b=read(BT/'certificate.json')
    m,r,a,F=atlas()
    need(Path(rails.__file__).parent==P/'stride','wrong physical contract')
    need(rails.exact_sources(k,r,F,a,m)==b['rails']['files'] and
        rails.static_checks(r,F,k)==b['rails']['static'],'old rails')
    source=rails.KB/'Player.cs'
    s=source.read_text(encoding='utf-8-sig')
    refs={}
    for name,tags in {
        'timers':['if (wallBoostTimer > 0f)','if (moveX == wallBoostDir)',
                  'if (wallSpeedRetentionTimer > 0f)','Math.Sign(Speed.X) == -Math.Sign(wallSpeedRetained)',
                  'Speed.X = wallSpeedRetained;','if (hopWaitX != 0)'],
        'nonspring':['Speed.Y = -160f;', 'Speed.Y = Math.Min(Speed.Y, -120f);',
                   'Speed = DashDir * 160f;', 'Speed.Y *= 0.75f;'],
        'climb':['private int ClimbUpdate()', 'num = -45f;', 'num = 80f;',
             'Speed.Y = Calc.Approach(Speed.Y, num, 900f * Engine.DeltaTime);'],
        'charge':['dashCooldownTimer = 0.2f;','varJumpTimer = 0.25f;', 'Speed.X += 40f * (float)moveX;',
             'public void BeforeUpTransition()'],
        'axis':['MoveV(-40f * Engine.DeltaTime);','MoveH(Speed.X * Engine.DeltaTime, onCollideH);',
                'MoveV(Speed.Y * Engine.DeltaTime, onCollideV);']}.items():
        refs[name]=[s.count('\n',0,s.index(tag))+1 for tag in tags]
    need(refs['timers']==sorted(refs['timers']),'precheck order')
    dt=Q(str(k['source']['unitDelta']));err=Q(1,2**18)
    need(Q(1,60)<dt<=Q(166667,10**7) and
         Q(14999,1000)<900*dt-err and 900*dt+err<Q(15001,1000),'gravity')
    tiers=[]
    for h in range(1,8):
        pay=h*250+1;peak=h*Q(15001,1000)
        need(peak*dt+err<pay*Q(1,1000),'tier overflow')
        tiers.append([h,h*15001,pay])
    need(Q('60.004')*dt-err>1 and dt*240-err>4 and dt*40+err<Q(667,1000),'min integer steps')
    need(4*dt>Q(6,100) and 12*dt>Q(2,10),'clocks')
    props=world()[1]
    for key in ('3','3b'):
        d=props[key]
        need(not d['spring']and len(d['plates'])==1 and d['plates'][0][1]==168,'slat')
        need(not r[key]['triggers'] and
             all(z['type']in ('strawberry','crumbleBlock','spikesUp','jumpThru','wire',
               'spikesLeft','goldenBerry')for z in r[key]['entities']),'outside motion')
    need(k['projection']['2']==['1','3']and sorted(n for n,x in k['projection'].items() if'2'in x)==['1','3']
        and props['2']['spawns']==[[264,-24]] and props['2']['inlet']==[252,284,-9]
        and props['2']['plates']==[[8,160,40,5]]and props['2']['spring']==[[112,138,16,6]],'not an isolated sleeve')
    return dict(lines=refs,dt=str(dt),tiers=tiers,fields=props,band=sleeve(F),price=cost())
def sleeve(F):
    # f measured relative to T=-184.  Stopping at the *real* cut,
    # the possible previous 16 reads require f<=5+16*5=85.
    T=-184;check=0
    for f in range(-3,86):
        for h in (6,11):
            need(not box(512,T+f-h,32,h)&F and
                 box(504,T+f-h,8,h)<=F and box(544,T+f-h,8,h)<=F,'wall or opening in collar')
            for x in range(516,541):
                need(not box(x-4,T+f-h+1,8,h)&F,'support in collar')
                check+=1
    return dict(T=T,band=[-3,85],walls=[[504,512],[544,552]],checks=check)
def cost(cap=512,span=24):
    # Any no-collision same-sign run faster than 385 takes at
    # least six columns per moving read; one request may be immobile.
    m=385
    need(6*60<m and (m+40)*1201+1<cap*1000,'512 credit')
    cases=[]
    for mask in range(64):
        if mask.bit_count()>1:continue
        x=6*(6-mask.bit_count())
        need(x>span,'short runway')
        cases.append([mask,x])
    need(5+5*16==85 and 12+4==16 and 6>4 and 6>5,'read window')
    return dict(last=16,clock=4,freerun=[7,12],high=m,masks=cases,credit=cap)
if __name__=='__main__':print(validate()['band'])
~~~~~~

<a id="src-socket8-py"></a>
## socket8.py

[回到本节](README.md)

~~~~~~python
"""Independent price tests for the cold start at day 8, and for
a finite incoming positive record WITHOUT limiting the negative one."""
from run_reed import *
import well8,bands,argparse
S={'eight':(800,62),'right':(512,63)}
def compile1(d,n):
    return well8.build_tube(d) if n=='eight' else bands.build_band(d)
def validate(a,n,z):
    credit,day=S[n];base=526592 if n=='eight'else 534784
    need(z['source']==a[2] and z['credit']==credit and z['label']==n,'tube source')
    for k,m in [('chron',32+262144),('rescan',16),('delta',0)]:
        w,v=z[k]
        stop=int(k!='rescan');t=day-1+stop
        need(w[:6]==[4,0,base+m,t,t,stop]and len(w)==12 and min(w[6:])>0,'tube date')
        need(v==(['1076-1076'] if stop else []),'tube exit')
    return [n,credit,day,z['chron'][1],z['chron'][0][6]]
def scan(d,n,write):
    a=compile1(d,n)
    q,day=S[n]
    v=dict(source=a[2],credit=q,label=n)
    for k in ('chron','rescan','delta'):
        v[k]=(well8 if n=='eight'else bands).run(a,q,k,day-int(k=='rescan'))
    print(validate(a,n,v),flush=True)
    f=D/(n+'.json')
    if write:f.write_bytes((json.dumps(v,indent=1)+'\n').encode())
    need(read(f)==v,'tube mismatch')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true');p.add_argument('names',nargs='*')
    opts=p.parse_args()
    with tempfile.TemporaryDirectory(dir=D)as folder:
        for name in opts.names or S:scan(Path(folder),name,opts.write)
~~~~~~

<a id="src-well8-py"></a>
## well8.py

[回到本节](README.md)

~~~~~~python
"""Room 3b W, fresh frontier after eight reads. No wall to the right
of the entrance remains at f<=168 before the first square stack."""
from run_reed import *
def src():
    s=gen()
    i=s.index('        bool cold=m.room>1')
    j=s.index('        start.exact=prepared.',i)
    return s[:i]+'''        int bound=mode>>21; mode&=(1<<21)-1;
        require(m.room==4&&!fresh&&(mode&256)&&!(mode&128)&&bound<=1000,"W only");
        tick=8;
        for(int x=36;x<=108;x++)
            for(int y=159;y<=168;y++) {
                A a{};
                a.clk=9;a.lease=12;a.rx=a.lx=1000;a.cred=y==159?509:1000;
                a.r=a.l=bound*2;
                a.saveR(205);a.saveL(205);
                for(int j=0;j<=7;j++)start.add(adr(x,y,tier(j,true)),a);
            }
''' +s[j:]
def build_tube(p):
    cpp=p/'well8.cpp';cpp.write_bytes(src().encode())
    g=p/'world';g.write_bytes(world()[0].encode('ascii'));e=p/'well8'
    wsl('g++','-msse4.1','-std=c++20','-O3','-Wall','-Wextra','-Werror',cpp,'-o',e,capture=False)
    return e,g,[sh(cpp),sh(g)]
def run(a,n,how='delta',t=69):
    m=526592+dict(delta=0,rescan=16,chron=32+262144)[how]
    row=wsl(a[0],a[1],'4',str(t),str(m+(n//2)*(1<<21)),'0').split()
    z=list(map(int,row[:12]))
    need(n%2==0 and len(z)==12 and z[:4]==[4,0,m,t]and z[4]<=t and min(z[6:])>0,'row')
    print(how,n,z[4:6],row[12:14],flush=True)
    return [z,row[12:]]
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D)as foot:
        a=build_tube(Path(foot))
        for v in sys.argv[1:]:run(a,int(v))
~~~~~~

<a id="src-why-py"></a>
## why.py

[回到本节](README.md)

~~~~~~python
"""Trace first contributions (explanatory only, not the full DP, not a TAS)."""
def add(sub,splice):
    sub('struct Table{','''int root=-1;
struct Table{
    vector<int> where;
    vector<unsigned short> when;
''')
    sub('Table():m(N*Q),queued(N*Q){}','Table():where(N*Q,-1),when(N*Q),m(N*Q),queued(N*Q){}')
    sub('        if(u.grow(p)){','''        if(!u.clk){where[key]=root;when[key]=dstep;}
        if(u.grow(p)){''')
    sub('int root=-1;', 'int root=-1,dstep=0;')
    sub('            op(x,f,q,m[i]);','            root=i;op(x,f,q,m[i]);')
    sub('    Game(', '    Game(') if False else None
    sub('    bool won=false;', '''    bool won=false;
    void trace(int k){
        int c=2;
        for(int t=tick*3;t>0&&k>=0;t--){
            auto& b=(c==2?swept:c==1?prepared:start);
            auto &p=b.m.at(k);
            if(c==0||t==tick*3)cout<<b.when[k]<<" "<<k%W<<" "<<(k/W)%Y<<" "<<k/N<<" "<<p.r<<" "<<p.sr<<" "<<p.l<<" "<<p.sl<<" "<<p.clk<<" "<<int(p.hot)<<" "<<int(p.attack)<<" "<<p.grace<<endl;
            c=(c+2)%3;k=b.where.at(k);
        }
    }''')
    sub('if(z<=5){won=true;', 'if(z<=5){if(!won)trace(root);won=true;')
    sub('        tick++;','        tick++;dstep=tick;')
~~~~~~
