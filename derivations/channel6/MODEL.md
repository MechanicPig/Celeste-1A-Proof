# channel6 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Channel.lean](Channel.lean)

- [beam6.py](#src-beam6-py)
- [body6.py](#src-body6-py)
- [hull.py](#src-hull-py)
- [port6.py](#src-port6-py)
- [salary.py](#src-salary-py)
- [sealroom.py](#src-sealroom-py)
- [spout6.py](#src-spout6-py)
- [stream6.py](#src-stream6-py)
- [Terms.lean](#src-terms-lean)
- [test6.py](#src-test6-py)
- [truss.py](#src-truss-py)
- [verify_channel.py](#src-verify-channel-py)
- [wharf.py](#src-wharf-py)

<a id="src-beam6-py"></a>
## beam6.py

[回到本节](README.md)

~~~~~~python
from truss import *
def beam6(n=107,law='brake'):
    v=brace6(n,law)
    s=inject(v.source,'    terminal();\n    if(victory<0)', '''    if(day>=stopAt-1&&x<=337){
        int best=a.r;for(auto z:a.wr)best=max(best,int(z));
        if(best<=372*XS)return;
    }
    terminal();
    if(victory<0)''')
    return Scheme(v.tag,n,v.mode,s)
if __name__=='__main__':solve('beam',beam6(),'brake')
~~~~~~

<a id="src-body6-py"></a>
## body6.py

[回到本节](README.md)

~~~~~~python
from hull import *
def pressure(s):
    # Full unpaid acceleration, 1 optional old marker, every new request
    # as early as possible, magic re-payment of 5 columns on every frame.
    return inject(s,'    if(!permitted(x,y,q,a))return;', '''    int n=stopAt-day;
    if(n<=18){
        int u=max(325*XS,int(a.r));
        for(auto z:a.wr)u=max(u,int(z));
        int k=n<=12?148:179;
        if(u<HI&&(333-x-6*n)*72000LL>1LL*k*n*(2*u+246*(n+1)))return;
    }
    if(!permitted(x,y,q,a))return;''')
def make(k='D',n=108,mode=320,ampl=30000,rule=None,force=pressure):
    s=six(k,n,mode,ampl,207,rule)
    return Scheme(s.tag,s.ticks,s.mode,force(s.source))
base6=C6/'sets'
def adjust(label,sch,prior=None,gen=True,review=False):
    with tempfile.TemporaryDirectory(dir=C6)as tmp:
        return hall.ledger(base6,label,sch,base6/(prior+'.bin')if prior else None,make=gen,review=review,
                        at=None if gen else Path(tmp),certify=not gen and review,grid=sixgrid)
def solve(t,s,b=None):return adjust(t,s,b,review=True)
if __name__=='__main__':
    name,k,dd,*more=sys.argv[1:]
    solve(name,make(k,int(dd)))
~~~~~~

<a id="src-hull-py"></a>
## hull.py

[回到本节](README.md)

~~~~~~python
"""Six's body as three support stages: no required pickup or ability."""
from pathlib import Path
import sys
C6=Path(__file__).resolve().parent
sys.path.insert(0,str(C6.parent/'escapement5'))
from pinproof import *
def here(name):return (C6/name).read_text(encoding='utf8')
def sixgrid(tag=None):
    _,r,_,F=atlas()
    fg=[''.join('1' if(x,y)in F else '0'for x in range(157,207))for y in range(-158,-123)]
    sp=[[s['x']-1280,s['y']+1240-3,s['width'],3]for s in r['6']['entities']if s['type']=='spikesUp']
    return str(len(sp))+'\n'+''.join(' '.join(map(str,e))+'\n'for e in sp)+'\n'.join(fg)+'\n'
def decor(s):
    s=overlay(s,[
      ('W=320, H=208, EV=5','W=352, H=236, EV=5'),
      ('x<=316&&y>=6&&y<=195','x<=332&&y>=6&&y<=227'),
      ('constexpr int levelId=4,exitWest=80,zone=69;', 'constexpr int levelId=6,exitWest=0,zone=0;'),
      ('inline int boardAt(int x){\n   return x>=21&&x<=59?160:x>=77&&x<=99?72:280;', '''inline int boardAt(int x,int y){
   if(x>=21&&x<=51)return 200;
   if(x>=277&&x<=315)return 120;
   if(x>=229&&x<=251&&y<=154)return 128;
   if(x>=221&&x<=267)return 168;
   return 310;'''),
      ('Meta board[H+4][W];','''Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}'''),
      ('bool solid[33][46];','bool solid[35][50];'),
      ('return board[y][x];','return rooms[blank][y][x];'),
      ('    int h0=h?11:6;', '''    int h0=h?11:6;
    if(!blank&&x>260&&x<284&&y>144&&y-h0<168)return true;'''),
      ('s.size()==46','s.size()==50'),('i<46;i++','i<50;i++'),
      ('    for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){','''    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;'''),
      ('    if(day<=6)key|=K(inlet)<<63;', '''    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;'''),
      ('void nojump(){jump=half=high=kick=0;}','void nojump(){jump=half=high=0;kick&=128;}'),
      ('if(kick)kick--;','if(kick&127)kick--;'),
      ('p.jump||p.high||p.half||p.kick','p.jump||p.high||p.half||(p.kick&127)'),
      ('105*YS,160*YS,3150,185*YS','105*YS,160*YS,3150,120*YS'),
      ('n==3150?p.half:p.kick','n==3150?p.half:(p.kick&127)'),
      ('?c.half:c.kick)=count-1;', '''?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;'''),
      ('void bank(int x,int y,int q,Sky b){','void bank(int x,int y,int q,Sky b){\n    use(b);'),
      ('void horizontal(int x,int y,int q,Sky a){','void horizontal(int x,int y,int q,Sky a){\n    use(a);'),
      ('void vertical(int x,int f,int q,Sky a){','void vertical(int x,int f,int q,Sky a){\n    use(a);'),
      ('    a.zeroX();auto&t=at(x,y);', '''    a.zeroX();auto&t=at(x,y);
    if(!blank&&((x==260&&s==1)||(x==284&&s==-1))&&y>144&&y<=178){
        Sky b=a;b.vx(-s*120*XS);b.vy(120*YS);b.nojump();
        b.attack=b.i2=b.extra=b.refund=0;b.kick=128+9;
        swept(x,y,N,b);
    }''')])
    return s.replace('boardAt(x)','boardAt(x,y)')
def starts(s,k,ampl=30000,low=207):
    a=s.index('constexpr char entryType')
    b=s.index('#ifndef PROFILE',a)
    if k not in ('L','H'):
        tier='''
    for(int x=28;x<=44;x++)for(int y=LOW;y<=207;y++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();a.vy(105*YS);a.jump=11;
        if(income!='W'){
            auto c=a;c.attack=18;inlet=0;
            src->put(address(x,y,N,c,0),c,0);
        }
        if(income!='A'){
            a.refund=12;a.hop=1;a.extra=18;a.i2=18;inlet=1;
            for(int j=0;j<4;j++){
                if(x>=41)a.wr[j]=MAXU;
                if(x<=31)a.wl[j]=MAXU;
            }
            for(int h:{0,1}){
                a.mark=h;src->put(address(x,y,N,a,0),a,0);
            }
        }
    }
'''.replace('LOW',str(low)).replace('MAXU',str(ampl))
    else:
        t,z=(32,200)if k=='L'else(24,120)
        tier='''
    for(int v:{0,128}){
        Sky a{};a.tall();a.charged=1;a.zeroX();a.zeroY();a.clk=12;a.kick=v;
        src->put(address(%d,%d,N,a,0),a,0);
    }
'''%(t,z)
    return s[:a]+"constexpr char entryType='"+k+"';\nvoid launch(){\n"+tier.replace('income','entryType')+'}\n'+s[b:]
def outlet(s):
    a=s.index('    if(y>=196||')
    b=s.index('    Meta &m=at(x,y);',a)
    s=s[:a]+'''    if(x>=333){early(x,y,q,a);return;}
    if(y>=228||x<20)return;
    req(y>=6,"vertical margin");
    if(x<28&&y>212)return;
    if(x>=149&&x<=171&&y>=97&&y<=122)a.charged=1;
    if(y<19){
        auto stopped=[&](int f,int h){
            Sky w=a;w.choose(h);w.vy(0);
            settle(x,f,q==U?T:q==B?L:q,w);
        };
        if(a.leg)stopped(19,1);
        if(!a.i1)return;
        a.shortOnly();
        if(y<14){stopped(14,0);return;}
    }
''' +s[b:]
    s=overlay(s,[
      ('    if(y<=EV){','    if(false){'),
      ('int gauge[10];','''int gauge[10];
void terminal(){hit(~0u);}
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}
'''),
      ('    if(x>76)census(3,196-y);', '''    if(x>=37&&x<=99&&y>=73&&y<=130)census(3,1);'''),
      ('    if(x>140)census(4,196-y);','    if(x>=252&&y>=140)census(4,1);'),
      ('    if(x>=245&&a.charged)census(7,196-y);','    if(a.kick>=128)census(7,1);'),
      ('    if(min(y,zone)>EV+1+4*(stopAt-day+1))return;','''    if(x>=333){early(x,y,q,a);return;}
    if(x<14)return;'''),
      ('req(b>4&&b<316,"unbounded");','''if(b<12)continue;
            if(b>=333){early(333,y,q,a);continue;}'''),
      ('    int h0=!a.i1;\n    for(int j=max(x+lo,','''    int h0=!a.i1;
    if(x+hi>=333&&p.edge[h0][1]>=333)early(333,y,q,a);
    for(int j=max(x+lo,'''),
      ('min(x+hi,p.edge[h0][1])','min({332,x+hi,p.edge[h0][1]})'),
      ('    trans[0]++;','''    if(x>=333){early(x,f,q,a);return;}
    trans[0]++;''')])
    return inject(s,'hit(~0u);\n        if(victory<0)', 'terminal();\n        if(victory<0)')
def frame6(k='D',ampl=30000,low=207):
    return compact(starts(outlet(decor(early(static4()))),k,ampl,low))
def six(k='D',n=104,mode=0,ampl=30000,low=207,rule=None):
    s=frame6(k,ampl,low)
    if rule:
        h=inject(s, '    if(day<=6)key|=K(inlet)<<63;', '    if(day<=6)key|=K(inlet)<<63;')
        s=pcode(h,rule)
    return Scheme('6'+k,n,mode,s)
def scout6(tag,spec,history=False,prev=None,timeout=273):
    f=C6/(tag+'.out');need(not f.exists(),'unique')
    with tempfile.TemporaryDirectory(dir=C6)as tmp:
        p=Path(tmp);m=p/'level';m.write_bytes(sixgrid().encode())
        t=time.time()
        try:y=wsl(compile(p,spec.source),m,str(spec.ticks),str(spec.mode),str(int(history)),'-',prev or '-',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as e:
            q=C6/('run'+str(time.time_ns())+'.log')
            q.write_text(str(e.stderr)+'\n'+str(e.stdout),encoding='utf8')
            print(q,e.stderr[:250],str(e.stdout)[-130:]);raise
        f.write_bytes(y.encode())
        rows=[list(map(int,r.split()))for r in y.splitlines()if r[0].isdigit()]
        print(tag,round(time.time()-t,1),next((r for r in y.splitlines()if r.startswith('Goal')),'none'),
                [min([z[0]for z in rows if z[k]]or[0])for k in (8,9,12)],max(z[1]for z in rows),
                sum(z[1]for z in rows),flush=True)
        if history:peek(f)
if __name__=='__main__':
    k,tag,*u=sys.argv[1:]
    scout6(tag,six(k,*(map(int,u))))
~~~~~~

<a id="src-port6-py"></a>
## port6.py

[回到本节](README.md)

~~~~~~python
"""Entrance records, forced down transition and continuation hull.
Do not abbreviate the uphill state to a point from the known film."""
from beam6 import *
from sealroom import survey6
import chain

def ancestors():
    c=cert('escapement5')
    a=sh(A5/'certificate.json')
    need(a=='bdb670c420141e8587ee3a292007ae66365cd2bc7dea00ee1c653ad637ff8c66','R5 root')
    need(c['parents']==inherited.parents(),'first five')
    for files,p in ((c['files'],A5),(c['carrier'],Z),(c['closure']['pins'],B5)):
        for k,v in files.items():need(sh(p/k)==v,'seal '+k)
    parents={'escapement5':a,**c['parents'],**cert('iris1')['parents']}
    for k,v in parents.items():need(sh(P/k/'certificate.json')==v,k)
    for k in ('elbow6','siphon','tidelock','arcade6','keel8','aqueduct','tumbler'):
        need(k in parents,k)
        for f,v in cert(k)['files'].items():need(sh(P/k/f)==v,k+': '+f)
    q='isthmus'
    need(q in parents and 'viaduct'in parents and 'sieve'in parents,'corners')
    parents['adjacency']=sh(P/q/'chain.py')
    return parents
def elbow():
    _,r,A,Fd=atlas()
    def rock(x,g,h=6):
        return any((k,j) in Fd for k in range((x-4)//8,(x+3)//8+1)
                   for j in range((-g-h)//8,(-g-1)//8+1))
    v=cert('viaduct')['shape']
    need(v['bounds'][:2]==[['6',1296,-1208,320,180],['6a',1616,-1216,392,192]]
         and v['slot']==[-1146,-1120] and v['bottom']==272,'sides')
    g5=cert('landmarks')['conditionedRoof']['5']
    need(g5['survivingFootAtLeast']==-1021 and g5['upFloorXRanges']==[[1308,1324]]
         and g5['targets']==['6']and not g5['admittedExtra'],'last')
    need(cert('sieve')['slot']['bands'][0]==[1308,1324,-1021,-975,9],'lease')
    need(not any(q['y']<-900 for q in r['5']['entities']
            if q['type']in ('zipMover','jumpThru','dashBlock','spring')),'origin')
    scans=0
    for g in range(971,1028):
        for h in (6,11):
            for x in range(1307,1326):
                need(rock(x,g,h)==(x in [1307,1325]),'throat')
                scans+=1
    side={h:[g for g in range(1008,1233)if not rock(1299,g,h)] for h in (6,11)}
    need(side=={6:list(range(1120,1147))+[1232],11:list(range(1120,1142))+[1232]},'west slot and overpass')
    need(all(rock(x,1231)and not rock(x,1232)for x in range(1295,1301)) and
         1208+24-6+5<1232,'roof clearance')
    walls=sum(rock(x,g)for g in range(1112,1153)for x in range(652,665))
    need(walls==13*41,'west fence')
    shelf=cert('siphon')['geometry']
    c=[[x,-g]for x in range(1620,1699)for g in range(1119,1124)if not rock(x,g)]
    need(c==shelf['firstPositions']==[[x,-g]for x in range(1644,1693)for g in range(1119,1124)],'K')
    need(all(rock(x,g)for x in range(1597,1644)for g in range(1008,1128)),'pre K')
    d=survey6()
    need(d['crop']==1488 and d['checks']==[
       [dict(positions=p,slats=2450,align=1176,drop=300),{}]for p in (86436,85677)],'R6 tiles')
    trigger=r['6']['triggers'][0]
    need([trigger[u] for u in ('type','x','y','width','height')]==
           ['changeRespawnTrigger',1320,-1168,56,48],'high switch')
    return dict(tiles=d,survey=scans,sides=[side[h] for h in (6,11)],fence=walls,
                ready=1028+4+1,minimum=1644,slots=len(c))
def around():
    _,r,A,Fd=atlas()
    m=cert('landmarks')['projection']
    seen,doors=chain.walk(m,{'6b','s0'},chain.early)
    need(seen==cert('isthmus')['closures']['pre']and doors==[['6a','6b']],'last')
    prior,door=chain.walk(m,{'6a','s0'},chain.early)
    need(door==[['6','6a']]and prior==cert('isthmus')['closures']['first6a'],'entry')
    # Reverse inspection is stronger than first entry alone.
    reg={'6','6a','6z','6zb','7zb'}
    edges=sorted([k,t]for k in seen for t in m[k]if t in seen and(k,t)not in chain.early)
    need([q for q in edges if q[1]=='6a']==[['6','6a']],'every entry')
    need([q for q in edges if q[0]not in reg and q[1]in reg]==[['5','6']],'outer source')
    targets=[q[1]for q in edges if q[0]=='7zb']
    t=r['7zb']['y']+r['7zb']['height']
    cuts={k:r[k]['y']for k in targets}
    need(t==-1212 and targets and all(z>t for z in cuts.values()),'no side or up')
    springs={k:[v['x'] for v in r[k]['entities'] if v['type']=='spring'] for k in sorted(reg)}
    need(len(springs['7zb'])==2 and not any(springs[k]for k in reg-{'7zb'}),'return')
    for k in reg:
        need(not A[k]['space']and not A[k]['underwater']and A[k]['windPattern']=='None','calm')
        need(not any(q['type']in ('zipMover','fallingBlock','dreamBlock','wallBooster','water')
                  for q in r[k]['entities']),'static')
    prop=chain.short(m,'6','6b',6,chain.early)
    need(prop==cert('siphon')['joint']['alternatives'],'tours')
    counts=[sum(len(u)==i+1 for u in prop)for i in range(1,6)]
    need(counts==[1,0,4,4,33],'number of prefixes')
    source={p:sh(KB/(p+'.cs')) for p in ['Level','Player','DashBlock','Refill','ChangeRespawnTrigger']}
    v=(KB/'Player.cs').read_text(encoding='utf8')
    part=v[v.index('public void BeforeDownTransition()'):v.index('public void BeforeUpTransition()')]
    ev=(KB/'Level.cs').read_text(encoding='utf8')
    need(all(q in part for q in ('Speed.Y = Math.Max(0f, Speed.Y)','varJumpTimer = 0f;',
             'AutoJump = false;', 'StateMachine.State = 0;'))and
         'player.BeforeDownTransition();'in ev and ev.count('player.Bottom < (float)bounds.Bottom')>=2,'source')
    return dict(sources=source,cuts=cuts,lower=t,eligible=seen,doors=doors,claims=door,
          arrivals=counts,paths=prop,springs=springs,edges=edges)
if __name__=='__main__':
    print(len(ancestors()),around()['cuts']);print(elbow())
~~~~~~

<a id="src-salary-py"></a>
## salary.py

[回到本节](README.md)

~~~~~~python
from body6 import *
def shallow(k,n,save=False):
    name=k+'a'+str(n);p=base6/(name+'.bin')
    z=crop(base6/(k+'.bin'),n)
    if save:
        need(not p.exists(),'write new')
        p.write_bytes(z)
    need(p.read_bytes()==z,'horizon')
    return name
rules['gale']=r'''
    if(y<155){
        flags|=2;
        if(y<120||x>=137){
            flags|=1;
            if(channel>=1030)flags|=128+8;
        }
        if(channel>=1280)flags|=32;
    }
'''
def gale(n=104,tag='D',rule='gale'):
    return make(tag,n,320,rule=rule)
if __name__=='__main__':
    n=104
    b=shallow('level',n,not(base6/'levela104.bin').exists())
    solve('gale',gale(),b)
~~~~~~

<a id="src-sealroom-py"></a>
## sealroom.py

[回到本节](README.md)

~~~~~~python
"""Static six geometry shared by the coarse and coloured agendas."""
from body6 import *
from collections import Counter
from functools import lru_cache
def survey6():
    _,r,A,field=atlas()
    state=read(video.game('6'))
    m=state['solids'];room=r['6']
    need(m['origin']==[1264,-1240]and m['cellWidth']==m['cellHeight']==8,'unit')
    need(not A['6']['space']and A['6']['windPattern']=='None'and not A['6']['underwater'],'field')
    need(room['spawns']==[[1312,-1040],[1304,-1120],[1608,-1128]]and len(room['triggers'])==1 and
        room['triggers'][0]['nodes']==[[1304,-1136]],'spawns')
    need(Counter(q['type']for q in room['entities'])==dict(strawberry=1,refill=1,jumpThru=4,spikesUp=7,
         fakeWall=1,dashBlock=1,checkpoint=1),'mounted')
    need(not any(s.get('nodes')or s.get('attrs',{}).get('winged')for s in room['entities']if s['type']=='strawberry'),'seedless')
    plates=[(21,51,200),(277,315,120),(229,251,128),(221,267,168)]
    spikes=[];qs=[]
    for v in state['entities']:
        k=v['type'].split('.')[-1]
        if k not in ('Spikes','Refill','DashBlock','JumpthruPlatform'):continue
        a=v['f'];h=a['collider'];x,y=a['Position']
        need(a['Collidable']and h['$col']=='Hitbox','hitbox')
        z=[x-1280+h['pos'][0],y+1240+h['pos'][1],h['w'],h['h']]
        if k=='Spikes':spikes.append(z)
        elif k=='JumpthruPlatform':
            need(z[3]==5,'depth');qs.append((z[0]-3,z[0]+z[2]+3,z[1]))
        elif k=='Refill':need(z==[152,96,16,16],'refill')
        else:need(z==[264,144,16,24],'brick')
    grid=sixgrid().splitlines()
    need(len(grid)==43 and set(qs)==set(plates) and sorted(spikes)==sorted(
          [list(map(int,l.split()))for l in grid[1:8]]),'foreground')
    raw=0
    for j,row in enumerate(m['rows']):
        for i,w in enumerate(row):
            need((w=='1')==((158+i,-155+j)in field),'full map')
            if j+3<35:need(grid[8+3+j][i+1]==w,'crop')
            raw+=1
    @lru_cache(None)
    def wall(x,y,h):
        return any((u,j)in field for u in range((1280+x-4)//8,(1280+x+3)//8+1)
               for j in range((-1240+y-h)//8,(-1240+y-1)//8+1))
    stats=[]
    for b in (False,True):
        @lru_cache(None)
        def rock(x,y,h):return wall(x,y,h)or b and 260<x<284 and y>144 and y-h<168
        def free(x,y,h):return not rock(x,y,h)
        def rest(x,y,h):
            return rock(x,y+1,h)or any(l<=x<=r and y==t for l,r,t in plates)
        a=Counter();bad={}
        def mark(kind,x,y,h):
            a[kind]+=1;bad.setdefault(kind,[x,y,h])
        for x in range(20,333):
            for y in range(9,228):
                for h in (6,11):
                    if not free(x,y,h):continue
                    a['positions']+=1
                    if rock(x,y+1,h)!=rock(x,y+1,6):mark('floor',x,y,h)
                    if y<14 and x<44:mark('over',x,y,h)
                    if y>212 and x<28:mark('bottom',x,y,h)
                    if y<8+h and rock(x,8+h,h):mark('clamp',x,y,h)
                    for l,u,t in plates:
                        if l<=x<=u and t<y<t+5+h:
                            a['slats']+=1
                            if rock(x,y-1,h):mark('drift',x,y,h)
                            if y<=t+6:
                                a['align']+=1
                                if any(rock(x,i,h)for i in range(t,y)):mark('head',x,y,h)
                                if any(x+4>L and x-4<L+w and t>Z0 and t-11<Z0+z for L,Z0,w,z in spikes):
                                    mark('blocked',x,y,h)
                    if not rest(x,y,h):continue
                    if h==6 and not free(x,y,11):mark('prone',x,y,h)
                    for d in (-1,1):
                        for i in (1,2,3,4):
                            if rest(x+d*i,y,h):continue
                            a['drop']+=1
                            if any(rock(x+d*j,y,h)for j in range(1,i+1)):mark('slip',x,y,h)
        stats.append([dict(a),bad])
    return dict(crop=raw,board=hashlib.sha256(sixgrid().encode()).hexdigest(),checks=stats)
if __name__=='__main__':print(survey6())
~~~~~~

<a id="src-spout6-py"></a>
## spout6.py

[回到本节](README.md)

~~~~~~python
from wharf import *
# Use bits 57..61, keep 62 for the brick state.
rules['spar']=r'''
   if(y<158)flags|=1+2;
   if(x>=80&&y<=139){
       flags|=4+8+32+128;
       if(channel>=1045||x>=140)flags|=16;
       if(channel>=1440)key|=K(min(31,(channel-1430)/100))<<57;
   }else if(y<=124&&channel>=625){
       flags|=32;
       if(x<80&&channel>=910)flags|=8+128;
   }
'''
def spar(n=108):return gale(n,'D','spar')
if __name__=='__main__':adjust('spar',spar(),'jet')
~~~~~~

<a id="src-stream6-py"></a>
## stream6.py

[回到本节](README.md)

~~~~~~python
"""Contacts and released time checks. All new controls from actual inputs."""
from sealroom import *
from spout6 import *
g=video.g;sim=g.sim
import random
root6=video.game('6')
def getpose(p,open=False):
    kick=p['varJumpSpeed']==-120
    a=video.S.real({**p,'varJumpSpeed':-105}if kick else p)
    a[0]-=1280;a[1]+=1240
    if kick:a[31]=a[23];a[23]=0
    if open:a[31]+=128
    return a
def pose0():
    u=next(p for p in read(root6)['entities']if p['type']=='Celeste.Player')
    return getpose({**u['f'],'StateMachine.State':next(c['f']['state']for c in u['c']if c['type']=='Monocle.StateMachine')})
def jobs(tape,pin=True):
    return dict(inputs=sim.compress(tape),time=True,rows='last',player=True,track=['DashBlock'],stop_on_room=pin)
def dry():
    w=sim.expand(g.ROW[6])
    new=w[:90]+['D']*6+['L,D']*3+['R,D']*20+['R,X']*13+['R']*25+['R,X']*17
    full=sim.expand(g.join(g.ROW))
    at=read(root6)['frame']-read(g.START)['frame']
    r,b=g.runs([dict(inputs=sim.compress(y),time=True,track=['DashBlock'],stop_on_room=False)
              for y in (full,full[:at]+new)])
    def clock(m,j):return m['times'][at+j-1]//170000-818
    need(r['time']==2887*170000 and r['events'][-1][1:]==['cutscene','end_city']and
       r['frames'][:at]==b['frames'][:at]and clock(b,0)==clock(r,0)==0 and
       clock(r,len(w))==115 and clock(r,len(w)+40)==155,'sixth')
    need(clock(b,162)==141 and b['frames'][at+161][1:5]==[1540,-1074,-120,-120]and
      all(clock(b,j)==142 for j in range(163,167))and clock(b,167)==143,'break and freeze')
    tag='Celeste.DashBlock@6#15'
    need(b['tracked'][tag][-1][0]==read(root6)['frame']+162,'removal')
    choices=['','R','L','D','U','G','R,G','L,G','R,U,G','L,U,G','R,D','L,D','J','K',
         'J,K','J,R','J,L','G,J','R,G,K','L,G,K','L,G,J,K','R,G,J,K','X','U,X','Z','D,R,Z','L,D,X',
         'R,X','R,U,X','J,X','L,U,J,Z']
    orders=[];req=[]
    for k,source,m in ((0,w,r),(1,new,b)):
        for i,s in enumerate(source):
            t=clock(m,i+1)
            if t==clock(m,i):continue
            extra=choices if not k or (i>94 and i<160)else []
            if not k and i>=len(w)-2:extra=[]
            for j,v in enumerate(dict.fromkeys([s]+extra)):
                orders.append((k,i,t,j))
                req.append(jobs(source[:i]+[v]))
    official=[pose0()];road=[pose0()];table={}
    broken=0;charge=0;lines=0;excluded=Counter()
    for (k,i,t,j),p,n in zip(orders,req,video.bat('6',req),strict=True):
        s=road if k else official
        if n['stop']=='death':excluded['death']+=1;continue
        if n['stop']=='room':
            excluded['door']+=1
            if not j:need(t==115 and n['detail']=='6a','exit')
            continue
        need(n['stop']=='done'and n['time']==t*170000,'alignment')
        prev=s[t-1]
        open_=k==1 and t>=141
        # Removal is visible in track only after the breaking tick.
        pl=n['player']
        open_=open_ or pl['varJumpSpeed']==-120 or n['tracked'][tag][-1][0]!=n['frames'][-1][0]
        a=getpose(pl,open_)
        if not j:
            need(len(s)==t and n['frames'][-1]==(b if k else r)['frames'][at+i],'root')
            s.append(a)
        key=(t,0,*prev,*a)
        if key in table:continue
        table[key]=(k,t,p['inputs'])
        broken+=int(prev[31]<128 and a[31]>=128)
        charge+=int(not prev[29] and a[29]and 149<=a[0]<=171 and 97<=a[1]<=122)
        lines+=int(a[31]>=128)
    need(len(official)==115 and len(road)==clock(b,len(new))+1 and broken and charge and lines>broken,'coverage')
    return dict(keys=list(table.values()),values=list(map(list,table)),resetBrick=broken,recharges=charge,
           skip=excluded,open=lines,descend=sim.compress(new),official=official,brick=road[138:])
def seals():
    pre=g.join(g.ROW[:5],enter_after_last=True)
    edge=sim.expand(g.ROW[5])
    def seq(k):return sim.expand(pre)+edge[:-k]+['R,J']*k+['']*40
    heads=[seq(1),seq(2)]
    dirs=['','R','L','R,G,J','L,G,J','R,D','L,J','R,J','R,U','G']
    words=[([],d)for d in dirs]
    branch=[(k,w)for k in range(2)for w in [[]]+[['']*3+[u]*i for u in dirs for i in range(1,11)]]
    stream=g.runs([jobs(heads[k]+w,False)for k,w in branch])
    samples={};states={};roots=[]
    for (k,w),c in zip(branch,stream,strict=True):
        z=c['player'];label=k,tuple(w[3:])
        a=getpose(z)
        d=len(label[1]);need(c['time']==(818+d)*170000 and c['room']=='6','arrival')
        states[label]=a
        if d==0:
            roots.append(dict(wall=z['wallSpeedRetentionTimer'],u=z['wallSpeedRetained'],pose=a));continue
        b=states[k,tuple(w[3:-1])]
        samples.setdefault((d,1,*b,*a),[k,w])
    need(roots[0]['wall']<=0 and roots[1]['wall']==.06 and roots[1]['u']==21.666708 and
         states[0,('',)*3][:11]==states[1,('',)*3][:11]and
         states[0,('',)*4][3]==0 and states[1,('',)*4][3]>0,'early reversal')
    return dict(roots=roots,rows=list(map(list,samples)),words=list(samples.values()))
def sample(write=False,films=False):
    dest=C6/'contacts.json'
    if write or films:
        con=dict(cases=dry(),early=seals(),root=list(map(sh,(g.START,g.MOVIE,g.EXE,root6))))
        keep(dest,con,write)
    con=read(dest)
    need(con['root']==list(map(sh,(g.START,g.MOVIE,g.EXE,root6))),'snapshots')
    return con
if __name__=='__main__':
    res=sample(not(C6/'contacts.json').exists(),True);w=res['cases']
    print(len(w['values']),w['resetBrick'],w['recharges'],w['open'],w['skip'],len(res['early']['rows']))
~~~~~~

<a id="src-terms-lean"></a>
## Terms.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Channel

-- Sufficient cuts supplied by the geometry; no assumption of a fastest input.
theorem pad (start : Int) (h : start ≤ 1021+5) :
    max start (1028+4+1) = 1033 := by omega

theorem doorSlot (x d : Int) (east : x = 1324 ∨ x = 1308) (dist : -3 ≤ d ∧ d ≤ 3) :
    x+d ≥ 1321 ∨ x+d ≤ 1311 := by omega

theorem aperture (old bump : Int) (clamp : old ≤ 1226) (step : bump ≤ 5) :
    old + bump < 1232 := by omega

theorem wash (f center : Int) (onScreen : f < -1212) (h : center ≤ f) : center < -1208 := by
  omega

theorem drop (before after : Int) (h : before ≥ 1124) (m : after ≥ before - 5) (k : after ≤ 1123) :
    1119 ≤ after ∧ after ≤ 1123 := by omega

theorem runway (day g cost : Int) (a : 104 ≤ day) (b : day ≤ 107) (c : cost ≤ 107)
    (d : cost ≥ day) (e : min g 1221 ≤ 1123 + 8*(cost-day+1)) :
    g ≤ 1123 + 8*(107-day+1) ∧ g ≤ 1155 ∧ 1 ≤ cost-day+1 ∧ cost-day+1 ≤ 4 := by omega

theorem under (first last : Int) (h : first ≤ 1614+7+5)
    (k : last ≤ max first 1620 + 11 + 5) : last < 1644 := by omega

theorem edge (first : Int) (h : first ≤ 1617) : max first 1620 + 11 + 5 < 1644 := by
  omega

theorem body (x v u n : Int) (pin : x ≤ 1614)
    (recharge : v ≤ 372) (move : (u-1)*60000 ≤ 1001*v) (credit : n ≤ 5) :
    x+u+n ≤ 1626 := by omega

theorem again (v u : Int) (past : 100*v ≤ 148*(372+41+1)+100) (move : (u-1)*60000 ≤ 1001*v) :
    u ≤ 11 := by omega

theorem mul (z : Nat) : 1201^2*z*100 ≤ 148*1000^2*z ∧
    1201^3*z*100 ≤ 179*1000^3*z := by
  constructor
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right z (by decide)
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right z (by decide)

theorem series (n : Nat) :
    (n+1) * (n+2) = n*(n+1) + 2*(n+1) := by
  rw [Nat.add_comm n 2, Nat.mul_add, Nat.mul_comm (n+1) 2, Nat.mul_comm (n+1) n, Nat.add_comm]

theorem roll (hi lo fixed : Int) (a : hi ≥ 25+26+57) (b : lo ≥ 26+82) (c : fixed ≥ 108) :
    min fixed (min hi lo)+40 ≥ 148 := by omega

theorem rollback (b re : Int) (a : b ≥ 104) (r : re ≥ 26) : b+40+re ≥ 148 := by omega

theorem tours (n coin extra : Int) (h : n = 3 ∨ n = 4 ∨ n ≥ 5)
    (c : coin ≥ n*37 - 2) (e : extra ≥ 0)
    (f : n = 3 → extra ≥ 38+1) (g : n = 4 → extra ≥ 2) :
    coin+extra ≥ 148 := by omega

theorem relay (t u v : Int) (fast : t+u+min v 40 ≥ 168) :
    t+40+u+40+min (v+40+288) 368 ≥ 576 := by omega

theorem branch (delivery fromDoor : Int) (base : delivery ≥ 77) (cost : fromDoor ≥ 460) :
    delivery+40+fromDoor ≥ 577 := by omega

theorem joint (before after : Int) (h : before ≥ 148) (k : after ≥ 576) :
    before + after ≥ 724 := by omega

theorem clock (a b c d : Int) (h : a ≥ 738) (k : b ≥ 724)
    (east : c ≥ 755) (west : d ≥ 791) :
    1462 ≤ a+b ∧ 2217 ≤ a+b+min c d ∧ 2253 ≤ a+b+d := by omega

theorem finite : 2217*17 = 37689 ∧ 2253*17 = 38301 ∧ 2887-2217=670 ∧ 2253 < 2357 := by decide
~~~~~~

<a id="src-test6-py"></a>
## test6.py

[回到本节](README.md)

~~~~~~python
"""Distinguish a true horizontal event from the actor-based envelope."""
from stream6 import *
from truss import *
def breadth(sample):
    keys=[]
    for r in sample:
        x=r.copy();x[33]&=127;keys.append(x)
    y=pad(keys)
    for i,v in enumerate(y):
        v[33]|=sample[i//5][33]&128
    return y
def check(spec,cases,tag,flip=None):
    src=spec.source
    if flip:src=flip(src)
    prog=video.probe_code(src)
    prog=inject(prog,'if(w.y<=EV){','if(w.x>=333){')
    prog=inject(prog,'&&z.a.covers(w.a)','&&(z.a.kick>=128)==(w.a.kick>=128)&&z.a.covers(w.a)')
    with tempfile.TemporaryDirectory(dir=C6)as tmp:
        d=Path(tmp);m=d/'b';q=d/'p'
        m.write_bytes(sixgrid().encode())
        q.write_bytes(''.join(' '.join(map(str,[i,*x]))+'\n'for i,x in enumerate(cases)).encode())
        res=wsl(compile(d,prog),m,q,str(spec.mode),'more')
    if not res.startswith(f'tested {len(cases)} miss 0 '):
        ids=[int(v.split()[1])for v in res.splitlines()if v.startswith('miss ')]
        if flip:return [ids,res.splitlines()[-1]]
        dest=C6/('edge-'+str(time.time_ns())+'.json')
        keep(dest,dict(name=tag,ids=ids,first=[cases[i]for i in ids[:40]],report=res,program=prog),True)
        print(dest.name,len(ids),res[:340]);raise ValueError('probe')
    return res.strip()
def no_impact(s):return inject(s,'if(!blank&&((x==260','if(false&&!blank&&((x==260')
def no_crystal(s):return inject(s,'if(x>=149&&x<=171','if(false&&x>=149&&x<=171')
def check_all(films=False):
    a=sample(False,films);v=a['cases']['values']+a['early']['rows']
    z=breadth(v)
    stats={}
    for k,b in [('level',make()),('jet',jet()),('spar',spar()),('brake',brace6())]:
        stats[k]=check(b,z,k)
    bill={}
    for name,b in [('impact',no_impact),('charge',no_crystal)]:
        ins=check(make(),v,name,b)
        need(type(ins)==list and len(ins[0])>0,name)
        bill[name]=ins[0]
    return dict(pairs=len(v),coverage=stats,failed=bill,opened=a['cases']['open'],activated=a['cases']['recharges'])
if __name__=='__main__':print(check_all())
~~~~~~

<a id="src-truss-py"></a>
## truss.py

[回到本节](README.md)

~~~~~~python
from spout6 import *
rules['brake']=r'''
    if(y<=154||x>=71)flags|=1+2;
    if(y<=146&&x>=61){
        flags|=4+8+32+128;
        if(y<120&&channel>890)flags|=16;
        if(channel>=1390)key|=K(min(31,(channel-1380)/59))<<57;
        else if(a.high)key|=K(a.high)<<57;
    }
    if(y<=137&&x<61){
        flags|=4+8+128;
        if(channel>840)flags|=32;
    }
'''
def tally(s,n):
    return inject(s,'    terminal();\n    if(victory<0)', '''    if(1240-y-8*(stopAt-day+1)>1123)return;
    terminal();
    if(victory<0)''')
def brace6(n=107,law='brake'):
    v=gale(n,'D',law)
    return Scheme(v.tag,n,v.mode,tally(v.source,n))
if __name__=='__main__':
    n=107;key=shallow('spar',n,not (base6/'spara107.bin').exists())
    solve('brake',brace6(n),key)
~~~~~~

<a id="src-verify-channel-py"></a>
## verify_channel.py

[回到本节](README.md)

~~~~~~python
"""Replay receiver charges; compare independently reconstructed predecessor colours."""
from port6 import *
import test6,argparse
FILES='hull body6 salary wharf spout6 truss beam6 port6 sealroom stream6 test6 verify_channel'.split()
def lineup():
    return [('switch24',switch(),None),('quay',make('H',56),None),('lower',make('L',81),None),
          ('level',make(),None),('jet',jet(),'level'),('spar',spar(),'jet'),
          ('brake',brace6(),shallow('spar',107)),('beam',beam6(),'brake')]
def inspect_arcs(seq,l,r,san=False):
    need(0<=l<r<=len(seq),'span')
    with tempfile.TemporaryDirectory(dir=C6)as tmp:
        for k,s,b in seq[l:r]:
            prior=base6/(b+'.bin') if b else None
            a=hall.ledger(base6,k,s,prior,at=Path(tmp),grid=sixgrid,no_sanitize=not san)
            need(sh(Path(tmp)/(k+'.bin'))==sh(base6/(k+'.bin'))==a['projection'],'map')
def probes(films):
    v=test6.check_all(films)
    case=test6.sample(False,False)
    sample=test6.breadth(case['cases']['values']+case['early']['rows'])
    v['coverage']['beam']=test6.check(beam6(),sample,'beam')
    need(v['pairs']==805 and set(v['coverage'].values())=={'tested 4025 miss 0 terminal 0'}
      and v['failed']==dict(impact=[719],charge=[456,457,458,459])and v['opened']==10 and v['activated']==4,'physical')
    return v
def prices(rows):
    got=rows['first']
    need(got==[0,0,0,92,104,104,106,0]and rows['survivors'][7]==0,'calendar')
    seats=[a['entry']['data']['roots']for a in rows['data'].values()]
    need(seats==[[0,51,0],[0,2,0],[0,2,0]]+[[51,51,34]]*4+[[0,51,0]],'starts')
    need(cert('tidelock')['routes']['before'][2:]==[147,146],'short price')
    near=cert('siphon')['layers']
    need([near[u]['touch']for u in ('A','W','low')]==[38,42,40]and
      near['drop']['gate']==77 and near['drop']['n']==86,'first')
    initial={'direct':[108,40],'lower':[26,82,40],'high':[25,26,57,40],
      'rebuilt in 6a':[got[5],40,26],'three':[37*3-2,38,1],'four':[37*4-2,1,1],
      'five or more':[37*5-2]}
    first=min(map(sum,initial.values()))
    need(first==148,'port')
    k=cert('keel8')['routes'];arc=cert('arcade6')
    j=arc['movement']['joint'];v=arc['walk']['other']['minimum']
    need(k['credited']==288 and k['detours']['cut']==368 and j==168 and v==460,'rate')
    need(arc['walk']['legs'][0]==123 and arc['walk']['main'][0]==123+j+120+280,'composition')
    tail=[j+120+k['credited'],77+40+v]
    mid=first+min(tail)
    parent=cert('escapement5')['bill'];b=parent['first6']
    nine=b+mid
    east,west=parent['after9'];U=parent['upper']
    L=nine+east;W=nine+west
    need(0<L<W<cert('tumbler')['guard']==2357 and L==2217 and W==2253 and U==2887,'clock')
    return dict(first6=b,options=initial,toK=first,fromK=tail,
              conservativeSplit=[b+104+40+min(tail)+east,b+106+40+min(tail)+east],
              mid=mid,first9=nine,segment=parent['segment'],fork=[nine+z for z in parent['segment']],
              after9=parent['after9'],lower=L,west=W,ms=L*17,westMs=W*17,upper=U,gap=U-L,optimal=False)
def verify(write=False,films=False,motion=False,arcs=None,sanitize=False):
    dest=C6/'certificate.json'
    need(not write or not dest.exists(),'sealed')
    history=ancestors()
    proof=dict(ports=around(),ground=elbow(),lean=panes.proofs(False,C6,'Terms.lean','Channel'))
    seq=lineup()
    if arcs:inspect_arcs(seq,*arcs,sanitize)
    rows=validate(base6,seq)
    rows['pins']['spara107.bin']=sh(base6/'spara107.bin')
    tests=C6/'accepted.json'
    if write or films or motion:keep(tests,probes(write or films),write)
    files={i:sh(C6/i)for i in [f+'.py'for f in FILES]+['Terms.lean','Channel.lean','contacts.json',
           'accepted.json','cross-first.log','cross-second.log','lean-1797777804473542700.log']}
    bill=prices(rows)
    keep(dest,dict(parents=history,files=files,proof=proof,closure=rows,bill=bill,
           liveGameAdvanced=False,scope='first 6 to last K and first 9. Fixed map, ordinary 1A.'),write)
    print('Channel',bill['lower'],bill['west'],bill['gap'],rows['checks'],sh(dest))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('write','films','motion','sanitize'):p.add_argument('--'+k,action='store_true')
    p.add_argument('--arcs',nargs=2,type=int)
    verify(**vars(p.parse_args()))
~~~~~~

<a id="src-wharf-py"></a>
## wharf.py

[回到本节](README.md)

~~~~~~python
from salary import *
rules['jet']=r'''
    if(y<155){
        flags|=2;
        if(y<120||x>=137){
            flags|=1;
            if(channel>=940)flags|=128+8;
        }
        if(channel>=1250)flags|=32;
        if(x>=143&&y<125&&channel>=645)flags|=4;
    }
'''
def jet(n=108):
    return gale(n,'D','jet')
def switch(tag='D',n=24):
    a=make(tag,n,320)
    s=inject(a.source,'    if(x>=149&&x<=171&&y>=97&&y<=122)a.charged=1;', '''    if(x>=37&&x<=99&&y>=73&&y<=130){early(x,y,q,a);return;}
    if(x>=149&&x<=171&&y>=97&&y<=122)a.charged=1;''')
    s=inject(s,'    if(n<=18){','    if(false&&n<=18){')
    return Scheme(a.tag,a.ticks,a.mode,s)
if __name__=='__main__':
    solve('switch24',switch())
    solve('jet',jet(),'level')
~~~~~~
