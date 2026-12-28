# pinion5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Pinion.lean](Pinion.lean)

- [arm5.py](#src-arm5-py)
- [Clock5.lean](#src-clock5-lean)
- [fare.py](#src-fare-py)
- [freight.py](#src-freight-py)
- [guard5.py](#src-guard5-py)
- [harbour.py](#src-harbour-py)
- [loose5.py](#src-loose5-py)
- [measure5.py](#src-measure5-py)
- [snowgate.py](#src-snowgate-py)
- [sound5.py](#src-sound5-py)
- [verify_pin.py](#src-verify-pin-py)
- [westpin.py](#src-westpin-py)

<a id="src-arm5-py"></a>
## arm5.py

[回到本节](README.md)

~~~~~~python
"""Pin proof and a coarse diagnosis not using third-column separation."""
from guard5 import *
def strict():
    return ('anchor',margin(port()),'port')
def gentle():
    s=port()
    # cash at X=1073 is initially against a 3px gap, so any free
    # displacement has velocity at most 210. Only 2nd impact can
    # contribute an extra 40.
    c=overlay(s.source,[
       ('a.wr[i]=cl(a.wr[i],220*XS+1);','a.wr[i]=cl(a.wr[i],(i==0?250:220)*XS+1);'),
       ('a.wl[i]=cl(a.wl[i],220*XS+1);','a.wl[i]=cl(a.wl[i],(i==0?250:220)*XS+1);')])
    return ('reserve',Scheme(s.tag,s.ticks,s.mode,c),'port')
if __name__=='__main__':work([strict(),gentle()])
~~~~~~

<a id="src-clock5-lean"></a>
## Clock5.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 9000000
namespace Pinion
-- A nonzero motor phase cannot be used before the eighth pass.
theorem launch (a t i : Nat) (hit : 19 ≤ a) (pos : 0 < i)
    (paid : a + 7 + i ≤ t) : 21 ≤ t - 6 ∧ i + 20 ≤ t - 6 := by omega
theorem rebuild (a t i : Nat) (hit : 15 ≤ a) (pos : 0 < i)
    (paid : a + 7 + i ≤ t) : 14 ≤ t - 9 ∧ i + 13 ≤ t - 9 := by omega
theorem sameDay (j n x : Nat) (base : 27 ≤ j) (atMost : j ≤ n) (cost : x ≤ j) :
    (n-j=n-6-(j-6)) ∧ ((j-x)+x=j) ∧ (n-6-(j-6)+(j-6)=n-6) := by omega
theorem slid (u t : Nat) (a : 27 ≤ u) (b : u ≤ t) (c : t ≤ 93) :
    21 ≤ u-6 ∧ u-6 ≤ t-6 ∧ t-6 ≤ 87 := by omega
theorem lag (u t : Nat) (a : 23 ≤ u) (b : u ≤ t) (c : t ≤ 70) :
    14 ≤ u-9 ∧ u-9 ≤ t-9 ∧ t-9 ≤ 61 := by omega
theorem fast (n u m : Nat) (capacity : m ≤ 10*(u+1)) (place : m+u ≤ n) :
    4001*m + 3000*(n-u-m) ≤ 3000*(n-u)+1001*min (n-u) (10*u+10) := by omega
theorem reaches (target current cash : Nat) (must : target ≤ current+cash) :
    target-cash ≤ current := by omega
theorem collision (g c h a : Nat) (press : c*1000+9940 ≤ a)
    (lower : a ≤ h) (upper : h ≤ g*1000+1000) : c+8 < g := by omega
theorem gate (x t : Nat) (cost : 36+x ≤ t+1) (budget : t≤94) :
    x ≤ 59 := by omega
theorem box (r t : Nat) (a : 15 ≤ r) (b : r ≤ t)
    (later : t ≤ 70) : t-r ≤ 55 := by omega
theorem direct (d k : Nat) (cost : 87 < d-6 ∨ 94 < d) (fee : d+40 ≤ k) :
    134 ≤ k := by omega
theorem respawn (d k : Nat) (cost : 61 < d-9) (fee : d+40+28 ≤ k+2) :
    137 ≤ k := by omega
theorem detour (k d : Nat) (z : 17 < d)
   (u : d+120 ≤ k+2 ∨ 4*37 ≤ k) : 136 ≤ k := by omega
theorem room (d : Nat) (v : 134 ≤ d ∨ 137 ≤ d ∨ 136 ≤ d) : 134 ≤ d := by omega
theorem bill (p y m k : Nat) (a : 604 ≤ p) (b : 134 ≤ y) (c : 708 ≤ m)
    (d : p+y+m+755 ≤ k ∨ p+y+m+791 ≤ k) : 2201 ≤ k := by omega
~~~~~~

<a id="src-fare-py"></a>
## fare.py

[回到本节](README.md)

~~~~~~python
from westpin import *
def rim(c):
    return inject(c,'        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);','''        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        if(d>=0)b.r=cl(b.r,(Q*d+a.bx+12)/10);
        if(d<=0)b.l=cl(b.l,(Q*(-d)+a.ax+12)/10);''')
rules['band']=r'''
    flags|=7+8+128;
    if(day<=12){
        key|=K(min(7,int(a.ay)/450))<<38;
        key|=K(min(7,int(a.ax)/450))<<41;
        key|=K(a.r>0)<<44;
        key|=K(a.leg+2*a.i1)<<45;
        key|=K(min(1600,channel))<<49;
        key|=K(bool(a.refund))<<60;
        key|=K(bool(a.hop))<<61;
    }else{
        flags|=16+32;
        key|=K(min(15,int(a.ay)/240))<<49;
        key|=K(min(15,int(a.ax)/240))<<53;
        if(channel>1115)key|=K(min(62,(channel-1100)/12))<<57;
    }
'''
def prime(rule='band',n=19):
    v=port(n,rule=rule)
    return Scheme(v.tag,n,v.mode,rim(reverse_pin(v.source)))
if __name__=='__main__':
    old=focus('pitch20',19,not(Z/'ledger/pitch20q19.bin').exists())
    rehearse('band',prime(),old,review=True)
~~~~~~

<a id="src-freight-py"></a>
## freight.py

[回到本节](README.md)

~~~~~~python
from harbour import *
rules['port']=r'''
    flags|=7+8+32+128+4096;
    if(day<=12){
        if(channel>455)key|=K(min(63,(channel-430)/16))<<57;
        key|=K(min(15,int(a.ax)/230))<<49;
        key|=K(min(15,int(a.ay)/240))<<38;
    }else{
        if(channel>850)key|=K(min(63,(channel-845)/17))<<57;
        flags|=16;
    }
'''
rules['lime']=r'''
    flags|=7+8+32+128+4096;
    int pace=max(0,min(2047,channel-336));
    key|=K(pace/3)<<49;
    key|=K(min(15,int(a.ax)/240))<<59;
    if(day<=12){
        key|=K(min(15,int(a.ay)/240))<<38;
        key|=K(bool(a.refund))<<48;
    }else flags|=16;
'''
def port(t=23,kind='D',rule='port',mode=320):
    v=schedule(mode,t,kind,rule)
    if rule=='lime':
        c=inject(v.source,'flags|=7+8+32+128+4096;', 'flags|=7+8+32+128;')
        return Scheme(v.tag,t,mode,c)
    return v
def ahead(label,sch,prev):
    return conduct(label,sch,Z/'ledger'/(prev+'.bin')if prev else None,True)
if __name__=='__main__':
    label,law,old=sys.argv[1:]
    ahead(label,port(rule=law),old)
~~~~~~

<a id="src-guard5-py"></a>
## guard5.py

[回到本节](README.md)

~~~~~~python
"""Third-column high credit test. No prematurely expired deposit."""
from loose5 import *
def margin(v):
    return Scheme(v.tag,v.ticks,v.mode,overlay(v.source,[
           ('if(x>=65)a.wr[i]=HI;','if(x>=65)a.wr[i]=x==65?170*XS:HI;'),
           ('if(x<=47)a.wl[i]=HI;','if(x<=47)a.wl[i]=x==47?170*XS:HI;')]))
def give(v):
    # On a free step outward integer n>=0 the real incoming
    # remainder is bounded below by 1/2 - bx/Q. Round outwards.
    return Scheme(v.tag,v.ticks,v.mode,inject(v.source,
        '        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);','''        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        if(d>=0)b.r=cl(b.r,(Q*d+a.bx+12)/10);
        if(d<=0)b.l=cl(b.l,(Q*(-d)+a.ax+12)/10);'''))
def last():
    return ('inward',give(margin(loosen(port()))),'port')
if __name__=='__main__':work([last()])
~~~~~~

<a id="src-harbour-py"></a>
## harbour.py

[回到本节](README.md)

~~~~~~python
"""Proof search slice for first rider. Coordinates x=X-1008, y=F+928."""
from pathlib import Path
import sys
Z=Path(__file__).resolve().parent
sys.path.insert(0,str(Z.parent/'skylift4'))
from clasp import *
def book(n):return (Z/n).read_text(encoding='utf8')
def map5(tag=None,garage=True):
    _,r,_,F=atlas()
    fg=[''.join('1' if(x,y)in F else '0'for x in range(123,169))for y in range(-119,-85)]
    if garage:
        for i in (24,25):
            need(fg[i][18:22]=='0000','car')
            fg[i]=fg[i][:18]+'1111'+fg[i][22:]
    sp=[[s['x']-1008,s['y']+928-3,s['width'],3]for s in r['5']['entities']if s['type']=='spikesUp']
    return str(len(sp))+'\n'+''.join(' '.join(map(str,e))+'\n'for e in sp)+'\n'.join(fg)+'\n'
def arch(boot=False):
    a=early(static4('R')) if boot else seam(early(static4('D')))
    a=overlay(a,[
      ('constexpr int levelId=4,exitWest=80,zone=69;', 'constexpr int levelId=5,exitWest=0,zone=0;'),
      ('x>=21&&x<=59?160:x>=77&&x<=99?72:280','x>=37&&x<=75?176:280'),
      ('H=208','H=216'),('solid[33]','solid[34]'),
      ('y<=195','y<=207'),('if(y>=196||(y>180&&x<exitWest))return;', 'if(y>=208||x<20)return;'),
      ('if(inlet&&levelId==4&&day==6)','if(inlet&&day==5)'),
      ('if(x<28||x>52||y<160||y>175)','if(x<44||x>68||y<175||y>187)'),
      ('if(dash(q)&&q!=F){','if(dash(q)&&q!=F){'),
      ('req(b>4&&b<316,"unbounded");', '''if(b<12)continue;
            req(b<316,"unbounded");'''),
      ('    int up=a.ay+a.u+1,dn=a.by+a.d+1;', '''    if(x<14)return;
    int up=a.ay+a.u+1,dn=a.by+a.d+1;'''),
      ('    lastTab.put(address(x,y,q,a,2),a,parent);','''    if(x<14)return;
    if(x>=276||y<=6){early(x,y,q,a);return;}
    lastTab.put(address(x,y,q,a,2),a,parent);'''),
      ('    trans[0]++;','''    if(x>=276||y<=6){early(x,f,q,a);return;}
    trans[0]++;'''.replace('y<=6','f<=6')),
      ('    if(bouncing(x,y)&&a.d>=0){','''    if(x>=276||y<=6){early(x,y,q,a);return;}
    if(bouncing(x,y)&&a.d>=0){'''),
      ('    K key=address(x,y,q,a,0);', '    K key=address(x,y,q,a,0);'),
      ('    if(y<=EV){','    if(trip(x,y,q,a)){'),
      ('int gauge[10];','''int gauge[10];
void early(int x,int y,int q,Sky a){
    hit(~0u);
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}
bool trip(int x,int y,int,Sky){return x>=117&&x<=155&&y==168;}''')])
    if boot:a=overlay(a,[('x=40;x<=40','x=48;x<=48'),('address(x,160,N','address(x,176,N')])
    else:a=overlay(a,[('x=28;x<=52','x=44;x<=68'),('if(x>=49)a.wr','if(x>=65)a.wr'),('if(x<=31)a.wl','if(x<=47)a.wl')]).replace('address(x,175,N','address(x,187,N')
    # Large late X swept endpoints can hit the displaced edge of the working grid.
    a=overlay(a,[
      ('req(b<316,"unbounded");','''if(b>=276){early(276,y,q,a);continue;}
            req(b<316,"unbounded");'''),
      ('    int h0=!a.i1;\n    for(int j=max(x+lo,','''    int h0=!a.i1;
    if(x+hi>=276&&p.edge[h0][1]>=276)early(276,y,q,a);
    for(int j=max(x+lo,'''),
      ('min(x+hi,p.edge[h0][1])','min({275,x+hi,p.edge[h0][1]})')])
    need(a.count('hit(~0u);')==2,'two calls')
    return inject(a.replace('hit(~0u);','intakeArc();'),'void early(int x,int y,int q,Sky a){',
               'void intakeArc(){hit(~0u);}\nvoid early(int x,int y,int q,Sky a){')
def schedule(mode=320,t=23,kind='D',rule=None,src=arch):
    c=src(kind=='R')
    if rule:c=pcode(c,rule)
    return Scheme('5'+kind,t,mode,compact(c))
def conduct(label,s,prev=None,hist=False,world=map5,timeout=282):
    f=Z/(label+'.out')
    need(not f.exists(),'new data')
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        w=Path(tmp);m=w/'room'
        m.write_bytes(world().encode());tick=time.time()
        try:
            x=compile(w,s.source)
            raw=wsl(x,m,str(s.ticks),str(s.mode),str(int(hist)),'-',prev or '-',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as ex:
            bad=Z/('probe-'+str(time.time_ns())+'.log')
            bad.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(bad.name,str(ex.stderr)[:500],str(ex.stdout)[-170:]);raise
        f.write_bytes(raw.encode())
        a=[list(map(int,r.split()))for r in raw.splitlines()if r[0].isdigit()]
        print(label,round(time.time()-tick,1),next((r for r in raw.splitlines()if r.startswith('Goal')),'rejected'),
             max(v[1]for v in a),sum(v[1]for v in a),flush=True)
        if hist:peek(f)
        return a
def rehearse(label,s,prev=None,build=True,review=False):
    dst=Z/'ledger'
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        return hall.ledger(dst,label,s,dst/(prev+'.bin')if prev else None,make=build,
               review=review,at=None if build else Path(tmp),certify=review and not build,grid=map5)
if __name__=='__main__':
    args=sys.argv
    v=schedule(int(args[1]),23,args[2])
    conduct(args[3],v,hist=True)
~~~~~~

<a id="src-loose5-py"></a>
## loose5.py

[回到本节](README.md)

~~~~~~python
"""Repair: do not expire the second impact until the SIXTH check.
Room 5 leaves after FIVE. Inflate all four lanes, also give 240 to
both current directions. No incoming high cash assumptions."""
from measure5 import *
import sound5
B5=Z/'safe'
B5.mkdir(exist_ok=True)
def loosen(s):
    c=overlay(s.source,[
        ('a.r=cl(a.r,180*XS);a.l=cl(a.l,180*XS);','a.r=cl(a.r,240*XS+1);a.l=cl(a.l,240*XS+1);'),
        ('a.wr[i]=cl(a.wr[i],220*XS+1);','a.wr[i]=cl(a.wr[i],280*XS+1);'),
        ('a.wl[i]=cl(a.wl[i],220*XS+1);','a.wl[i]=cl(a.wl[i],280*XS+1);')])
    return Scheme(s.tag,s.ticks,s.mode,c)
def stages():
    return [('listen',loosen(schedule()),None),('home',schedule(kind='R',t=18),None),
       ('port',loosen(port()),'listen'),('winter94',loosen(snow(94)),None)]
def work(it,review=True):
    for k,s,prev in it:
        hall.ledger(B5,k,s,B5/(prev+'.bin')if prev else None,make=True,
               review=review,grid=scenery if k.startswith('winter')else map5)
def audit(films=False):
    p=sound5.cases(False,films)
    r=p['pairs'];h=[q for q in r if q[0]<=15];samples=stages()
    return dict(n=len(r),fixed=p['fixed'],dates=p['dates'],
         first=sound5.check(samples[0][1],r,'primary'),port=sound5.check(samples[2][1],r,'port'),
         cold=sound5.check(samples[3][1],h,'ice',True))
if __name__=='__main__':
    l=stages()
    work([l[i]for i in (0,2,3,1)])
~~~~~~

<a id="src-measure5-py"></a>
## measure5.py

[回到本节](README.md)

~~~~~~python
"""Slab endpoints, vertical pressure and coverage classes.
The argument compares durations, not a state at a different physical time."""
from snowgate import *
from collections import Counter
def scene5():
    st=read(video.game('5'));m=st['solids']
    _,r,t,F=atlas()
    a=r['5']
    need(st['level']['bounds']==[1024,-1024,320,288] and not t['5']['space']and
         t['5']['windPattern']=='None'and not t['5']['underwater'] and not a['triggers']
         and a['spawns']==[[1056,-752],[1336,-752]],'map')
    need(m['origin']==[992,-1056]and m['cellWidth']==m['cellHeight']==8 and
       [m[k]for k in ('cellsX','cellsY')]==[48,44],'dimensions')
    need(Counter(v['type']for v in a['entities'])==dict(zipMover=1,jumpThru=2,dashBlock=1,spikesUp=8,
       spikesRight=1,spring=1,strawberry=1,lightbeam=1,wire=3),'sprites')
    f=next(x for x in a['entities']if x['type']=='strawberry')
    need(not f.get('nodes')and not f.get('attrs',{}).get('winged'),'decor')
    z=next(x['f']for x in st['entities']if x['type']=='Celeste.ZipMover')
    need(z['Position']==[1128,-760] and z['collider']['w']==32 and z['collider']['h']==16
      and z['Collidable']and next(v for v in a['entities']if v['type']=='zipMover')['nodes']==[[1128,-840]],'dimensions')
    u=next(x for x in a['entities']if x['type']=='dashBlock')
    need([u[q]for q in ('x','y','width','height')]==[1328,-784,24,32],'block')
    need([(b['x'],b['y'],b['width'])for b in a['entities']if b['type']=='jumpThru']==[(1048,-752,32),(1312,-752,24)],'plates')
    c=0
    for i,row in enumerate(m['rows']):
        for j,val in enumerate(row):
            need((val=='1')==((124+j,-132+i)in F),'exact foreground');c+=1
    def rock(x,g,h=6,car=True):
        return (any(m['rows'][i][j]=='1'for i in range((1056-g-h)//8,(1055-g)//8+1)
              for j in range((x-996)//8,(x-989)//8+1)) or
               car and x>1124 and x<1164 and g<760 and g+h>744)
    def tile(x,y):
        return (x,y)in F or 141<=x<145 and -95<=y<-93
    grids={}
    # working grids include one extra left column outside the saved crop.
    for a,b in [(map5(),928),(scenery(),960)]:
        lines=a.splitlines()
        need(len(lines)==1+8+(b-928)//8+34 and lines[0]=='8','stages')
        for i,v in enumerate(lines[9:]):
            for j,w in enumerate(v):need((w=='1')==tile(j+123,i-b//8-3),'grid')
        grids[b]=hashlib.sha256(a.encode()).hexdigest()
    ab=cert('landmarks')['firstFrontiers']['5']
    need(len(ab)==1 and ab[0]['floorX']==[[1052,1076]] and ab[0]['readyFloorY']==[-741,-741],'inlet')
    s,u,drop,ducks=0,0,0,[]
    for h in (6,11):
        for g in range(741,752):
            for x in range(1048,1081):
                need(rock(x,g,h)==(not 1052<=x<=1076),'inlet shaft')
        for g in range(734,760):
            need(rock(1124,g,h)and rock(1164,g,h),'side')
        for g in range(721,956):
            need(rock(1224,g,h)or g>=872,'divider')
            for x in range(1028,1284):
                if rock(x,g,h):continue
                need(rock(x,g-1,h)==rock(x,g-1),'lower face')
                plate=1045<=x<=1083 and g==752
                if 1045<=x<=1083 and 752-5-h<g<752:
                    u+=1
                    need(not rock(x,g+1,h),'through')
                    if g>=746:
                        need(not any(rock(x,y,h)for y in range(g+1,753)),'up')
                        s+=1
                if not(rock(x,g-1,h)or plate):continue
                if h==6 and rock(x,g,11):ducks.append([x,g])
                for d in (-1,1):
                    for n in range(1,5):
                        z=x+n*d
                        if rock(z,g-1,h)or 1045<=z<=1083 and g==752:continue
                        need(not any(rock(x+k*d,g,h)for k in range(1,n+1)),'free column')
                        drop+=1
    return dict(raw=c,grids=grids,overlap=u,align=s,drop=drop,duck=ducks,inlet=ab)
def no_lift():
    # Independent recurrence: 11 = ready; 0..9 = following fast moves
    table=[0]*12;vals=[0]
    for n in range(100):
        z=[0]+[-10**8]*11
        for j in range(12):
            if j==11:z[0]=max(z[0],table[j])
            y=min(11,j+1)
            z[y]=max(z[y],table[j]+(4001 if j<10 else 3000))
        table=z
        vals.append(max(z))
    # earn forgives the one slow step between windows.  Compare it to
    # exactly that free-window automaton, preserving the strict gap
    # with the 12-age automaton at duration 14.
    paced=vals
    box=[0]*11;vals=[0]
    for i in range(100):
        box=[max(box)]+[h+4001 for h in box[:-1]]+[box[-1]+3000]
        box[10]=max(box[10],box.pop())
        vals.append(max(box))
    need(vals==[earn(i)for i in range(101)],'free timeline')
    need(all(a<=b for a,b in zip(paced,vals,strict=True))and paced[14]==52010 and vals[14]==52013,'paid age')
    D=cert('baton')['rails']['phases']['80'][1]
    base=[];bad=[]
    for t in range(27,60):
        row=[t,grade(94,t-1),D[min(30,t-26)]]
        row.append(row[1]-1000*(760+row[2]))
        base.append(row)
        bad.append([t,grade(95,t-1)-1000*(760+row[2])])
    need(min(x[-1]for x in base)==9940 and all(x[-1]>9000 for x in base),'separation')
    need(bad[0]==[27,5970],'changed horizon')
    need(761000+vals[70]==1017064 and 761000+vals[33]==884030,'rebuild')
    return dict(credit=vals,properAge=paced,pressure=base,marginal=bad[0],opening=grade(94,0))
def high_shaft():
    # East, with no launch power. Same geometry as Rack5, arbitrary
    # initial and low re-entry codes at all dates. Work in true P.
    def one(k,v):
        a,b=divmod(k,2)
        for top,s in [(v,b)]+([(min(936500,v),1)]if not b and a>=5 and v>=935500 else[]):
            h=max(top,936000 if top>=935500 else 0)
            y=h+(4001 if a<=9 else 2668)
            if y>=970500:y=max(y,971000)
            if y>=965500:y=max(y,966000)
            yield min(11,a+1)*2+s,y
            if a==11 and s:yield 0,h
    rows=[[899000]*24]
    for j in range(36):
        child=[899000]*24
        for k,v in enumerate(rows[-1]):
            for h,x in one(k,v):child[h]=max(child[h],x)
        rows.append(child)
    need(max(max(x)for x in rows[:-1])==1018017 and max(rows[-1])==1020685,'east')
    # Check one-sided path cover by a decreasing, first inadmissible
    # target, determining cuts by independent bisection in each code.
    bounds=[[1018500]*24]
    for j in range(35):
        ref=bounds[-1]
        z=[]
        for k in range(24):
            def allows(v):return v>=1018500 or any(y>=ref[h] for h,y in one(k,v))
            lo,hi=899000,1018500
            need(not allows(lo),'covered')
            while hi>lo+1:
                mid=(lo+hi)//2
                if allows(mid):hi=mid
                else:lo=mid
            need(not allows(hi-1)and allows(hi),'split')
            z.append(hi)
        bounds.append(z)
    need(all(g<k for a,b in zip(rows[:-1],bounds[::-1],strict=True)for g,k in zip(a,b)),'separation')
    return dict(receipts=rows,required=bounds[::-1])
if __name__=='__main__':
    print(no_lift()['pressure'][0],min(high_shaft()['required'][0]))
    print(str(scene5())[:560])
~~~~~~

<a id="src-snowgate-py"></a>
## snowgate.py

[回到本节](README.md)

~~~~~~python
"""Use a necessary height cone, NOT a world with a fictitious unlaunched optional car.
The no-borrow branch cannot be low enough to query a car once it is in motion."""
from freight import *
from functools import lru_cache
@lru_cache(None)
def earn(n,normal=3000):
    return max((n-u)*normal+(4001-normal)*min(n-u,10*u+10)for u in range(n+1))
def grade(n,t):
    a=1019000-earn(n-t)
    if n>=37+t:a=min(a,886000-earn(n-37-t))
    return a
def validity(n,lag):
    high=cert('baton')['rails']['phases']['80'][1]
    return min((grade(n,d-1)-1000*(760+high[min(30,d-lag)]),d) for d in range(lag+1,n+1))
def scenery(tag=None):
    _,r,_,F=atlas()
    fg=[''.join('1' if(x,y)in F else '0'for x in range(123,169))for y in range(-123,-85)]
    for i in (28,29):
        need(fg[i][18:22]=='0000','garage')
        fg[i]=fg[i][:18]+'1111'+fg[i][22:]
    sp=[[s['x']-1008,s['y']+960-3,s['width'],3]for s in r['5']['entities']if s['type']=='spikesUp']
    return str(len(sp))+'\n'+''.join(' '.join(map(str,e))+'\n'for e in sp)+'\n'.join(fg)+'\n'
def winter(n,reset=False):
    s=arch(reset)
    shifts=[
       ('y>=208','y>=240'),
       ('H=216','H=248'),('solid[34]','solid[38]'),
       ('y<=207','y<=239'),('x<=75?176','x<=75?208'),
       ('y<175||y>187','y<207||y>219'),
       ('bool trip(int x,int y,int,Sky){return x>=117&&x<=155&&y==168;}','bool trip(int,int,int,Sky){return false;}'),
       ('    if(min(y,zone)>EV+1+4*(stopAt-day))return;', '''    if(obsolete(y,day))return;'''),
       ('    if(min(y,zone)>EV+1+4*(stopAt-day+1))return;', '''    if(obsolete(y,day-1))return;'''),
       ('min(f,zone)>EV+1+4*(stopAt-day+1)||','obsolete(f,day-1)||'),
       ('int gauge[10];', 'int gauge[10];\nconstexpr int due[]={'+','.join(str(grade(n,i))for i in range(n+1))+'''};\n
inline bool obsolete(int y,int t){
    return max(761000,1000*(961-y))<due[t];
}''')]
    s=overlay(s,shifts).replace('address(x,187,N','address(x,219,N').replace('address(x,176,N','address(x,208,N')
    return s
def snow(n=93,rule=None,reset=False,mode=320):
    h=winter(n,reset)
    if rule:h=pcode(h,rule)
    return Scheme('5'+('R'if reset else'D'),n-35,mode,compact(h))
def seal(label,s,prev=None,build=True,review=False):
    dst=Z/'ledger'
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        return hall.ledger(dst,label,s,dst/(prev+'.bin')if prev else None,make=build,
               review=review,at=None if build else Path(tmp),certify=review and not build,grid=scenery)
def survey(name,n=93,rule=None,prev=None,reset=False,hist=True,mode=320):
    s=snow(n,rule,reset,mode)
    return conduct(name,s,Z/'ledger'/(prev+'.bin')if prev else None,hist,scenery)
if __name__=='__main__':
    name,n,*r=sys.argv[1:]
    print(validity(int(n),26))
    survey(name,int(n),*r)
~~~~~~

<a id="src-sound5-py"></a>
## sound5.py

[回到本节](README.md)

~~~~~~python
from snowgate import *
import random
g=video.g
sim=g.sim
start=video.game('5')
def pose(p):
    a=video.S.real(p);a[0]-=1008;a[1]+=928
    return a
def initial():
    p=next(r for r in read(start)['entities']if r['type']=='Celeste.Player')
    m=next(c['f']['state']for c in p['c']if c['type']=='Monocle.StateMachine')
    return pose({**p['f'],'StateMachine.State':m})
def assignment(tape):
    return dict(inputs=sim.compress(tape),time=True,rows='last',player=True,track=['ZipMover'])
def roll():
    off=read(start)['frame']-read(g.START)['frame']
    tag='Celeste.ZipMover@5#30'
    master,=g.runs([dict(inputs=g.join(g.ROW),time=True,stop_on_room=False,track=['ZipMover'])])
    tape=sim.expand(g.ROW[5])
    i0=master['times'][off-1]//170000
    need(i0==657 and master['time']==2887*170000 and
         master['times'][off+len(tape)-1]==778*170000 and master['times'][off+len(tape)+39]==818*170000,'fifth')
    def local(j):return master['times'][off+j-1]//170000-i0
    run=[initial()];motion={}
    rows={};names=[];menu=[]
    keys=['','R','L','R,G','L,G','R,U','R,D','L,D','U','D','G','K','J','J,K','G,J','R,J','L,J','K,L',
          'R,J,G','L,J,G','U,X','R,Z','D,R,X','R,X','L,D,X','D,G','R,U,X','L,Z,J','R,U,Z,K','L,J,G,K']
    for j,u in enumerate(tape):
        t=local(j+1)
        if t==local(j):continue
        for k,b in enumerate(dict.fromkeys([u]+(keys if t<=26 else []))):
            names.append((j,t,k))
            menu.append(assignment(tape[:j]+[b]))
    for (j,t,k),p,q in zip(names,menu,video.bat('5',menu),strict=True):
        if not k:
            need(q['frames'][-1]==master['frames'][off+j]and q['time']==t*170000,'continuation')
            old=q['player'];l=old['Position']
            mot=q['tracked'][tag][-1]
            motion[t]=[*l,*mot[1:],*old['Speed'],old['StateMachine.State'],old['Dashes'],
                  *old['currentLiftSpeed'],*old['lastLiftSpeed']]
            if t<=26:run.append(pose(old))
        if t>26 or q['stop']!='done':continue
        need(all(l[1:]==[1128,-760]for l in q['tracked'][tag]),'stationary')
        z=pose(q['player']);r=run[t-1]
        rows.setdefault(tuple([t,0,*r,*z]),p['inputs'])
    need(len(run)==27,'boot')
    fixed=len(rows)
    rng=random.Random(34657);cases={}
    for j in range(1300):
        a=tape[:rng.randint(0,19)]
        for _ in range(rng.randint(1,3)):a+=rng.randint(1,6)*[rng.choice(keys)]
        cases.setdefault(tuple(a[:25]),rng.choice(keys))
    plans=[assignment(p)for a,b in cases.items()for p in [list(a),[*a,b]]]
    it=iter(video.bat('5',plans))
    for i,r in enumerate(cases):
        t,q=next(it),next(it)
        if t['stop']!='done'or q['stop']!='done'or q['time']==t['time']:continue
        s=q['time']//170000
        need(t['time']==(s-1)*170000 and s<=26,'touch')
        need(all(l[1:]==[1128,-760]for l in q['tracked'][tag]),'static')
        u,v=pose(t['player']),pose(q['player'])
        rows.setdefault(tuple([s,0,*u,*v]),plans[2*i+1]['inputs'])
    r0=next(t for t in motion if 1124<motion[t][0]<1164 and motion[t][1]==-760)
    r1=next(t for t in motion if motion[t][2:4]!=[1128,-760])
    r2=next(t for t in motion if 1284<=motion[t][0])
    r3=next(t for t in motion if motion[t][5]==-185)
    # The body touches at X=1125 even though X+remainder is below 1125.
    need([r0,r1,r2,r3]==[21,31,79,83]and motion[21][:2]==[1125,-760]and
       run[21][7]<1800 and motion[20][0]==1121,'ordered dates')
    return dict(inputs=list(rows.values()),pairs=[list(k)for k in rows],fixed=fixed,dates=[r0,r1,r2,r3],
          record=list(motion.values()),source=list(map(sh,[g.START,start,g.MOVIE,g.EXE])))
def cases(write=False,films=False):
    f=Z/'rider.json'
    if write or films:keep(f,roll(),write)
    p=read(f)
    need(p['source']==list(map(sh,[g.START,start,g.MOVIE,g.EXE])),'sources')
    return p
def check(v,rows,tag,roof=False):
    m=pad(rows)
    for r in m:r[33]=0
    if roof:
        for r in m:
            # These samples concern early steps for which the height cut
            # does not exclude any of the original sensor controls.
            r[3]+=32;r[38]+=32
    w=video.probe_code(v.source)
    w=inject(w,'if(w.y<=EV){','if(w.y<=EV||trip(w.x,w.y,w.q,w.a)){')
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        d=Path(tmp);f=d/'b';p=d/'p'
        f.write_bytes((scenery()if roof else map5()).encode())
        p.write_bytes(''.join(' '.join(map(str,[i,*x]))+'\n'for i,x in enumerate(m)).encode())
        x=compile(d,w);z=wsl(x,f,p,str(v.mode),'extra')
    if not z.startswith(f'tested {len(m)} miss 0 '):
        ids=[int(q.split()[1])for q in z.splitlines()if q.startswith('miss')]
        f=Z/('fail-'+str(time.time_ns())+'.json')
        keep(f,dict(program=w,tag=tag,rows=[m[i]for i in ids[:100]],report=z),True)
        print(f.name,z[:250],z.splitlines()[-1]);raise ValueError('coverage')
    return z.strip()
def audit(source=False,write=False):
    p=cases(write,source)
    r=p['pairs']
    h=[q for q in r if q[0]<=15]
    return dict(n=len(r),fixed=p['fixed'],dates=p['dates'],
         first=check(schedule(),r,'primary'),port=check(port(),r,'port'),
         cold=check(snow(94),h,'ice',True))
if __name__=='__main__':print(audit(True,not (Z/'rider.json').exists()))
~~~~~~

<a id="src-verify-pin-py"></a>
## verify_pin.py

[回到本节](README.md)

~~~~~~python
"""Offline verifier. Primary cabinet includes no proposals of uncertain merit."""
from measure5 import *
import sound5
import argparse
FILES='''harbour.py freight.py snowgate.py measure5.py sound5.py verify_pin.py
Clock5.lean Pinion.lean rider.json film-initial.log map-initial.log hook-first.txt reset-first.txt
lean-1797774774763627900.log'''.split()
def parents():
    c=cert('skylift4')
    need(sh(R/'certificate.json')=='f4d726a92a95e8ce26c75591620b0edb8c53dac1aac39d9addfb873beda08b88','Skylift')
    for k,v in c['files'].items():need(sh(R/k)==v,'file '+k)
    for k,v in c['closure']['pins'].items():need(sh(R/'orders'/k)==v,'phase '+k)
    iris=cert('iris1')['parents']
    need(iris['stair5']=='0f508f83bb809155caab1ee80b15d85b696a9f65fa7769e910569bd9c0caa94f','Stair')
    for f in ('stair5','rack5','pulley5'):
        for u,v in cert(f)['files'].items():need(sh(P/f/u)==v,'ancestry '+u)
    need(cert('helix3')['parent']==precert(),'Bore')
    ans={'skylift4':sh(R/'certificate.json'),**c['parents']}
    ans['prism2']=cert('helix3')['parent']
    ans['iris1']='cbf724e08915c5b33ef2131284f85b6c5ff5d6af2f793f823cb9b3a1cd931879'
    for k in ('stair5','pulley5','rack5','winch','abutment','sieve'):
        ans[k]=iris[k]
    for k,v in ans.items():need(sh(P/k/'certificate.json')==v,'ancestor '+k)
    return ans
def stages():
    return [('listen',schedule(),None),('home',schedule(kind='R',t=18),None),
       ('port',port(),'listen'),('winter94',snow(94),None)]
def recheck(l,a,b,sanitizer=False):
    need(0<=a<b<=len(l),'range')
    vault=Z/'ledger'
    with tempfile.TemporaryDirectory(dir=Z)as tmp:
        p=Path(tmp)
        for k,s,prev in l[a:b]:
            inc=vault/(prev+'.bin')if prev else None
            r=hall.ledger(vault,k,s,inc,at=p,no_sanitize=not sanitizer,grid=scenery if k=='winter94'else map5)
            need(sh(p/(k+'.bin'))==sh(vault/(k+'.bin'))==r['projection'],'projection')
def align(dates):
    parent=cert('stair5')
    q=parent['profiles'];m=parent['orders'];b=parent['side']
    need(sum(q['counts'])==4535 and len(q['left'])==101 and len(q['pages'])==13 and
         m['checked']==3514 and m['margins']==[253,1,949]and not m['unresolved'],'joint')
    need(b['noGrip']['late'][1][0]<1019000 and b['ride']['hot']<1019000 and
         b['spring']['late'][1][0]<1019000 and b['rebuild']['motion'][1][0]==1017008,'branches')
    need(dates==[16,15,19,0],'first')
    certs=[]
    # New last powered contact j maps to an old one, preserving all
    # relative charge dates. The original proof allowed every prefix.
    for arm,limit,origin,allowed in [(dates[2],93,13,87),(dates[1],70,6,61)]:
        shift=arm-origin;count=0;cases=[]
        for j in range(arm+8,limit+1):
            k=j-shift
            need(origin+8<=k<=allowed and limit-j==allowed-k,'price')
            for i in range(1,min(30,j-arm-7)+1):
                need(1<=i<=min(30,k-origin-7),'motion')
                for l in range(0,13):
                    for s in range(max(i-2,0),i+1):
                        # Total phase difference allowance of an old
                        # pointer, shifted in the same clock.
                        def cap(a,t,h):return min(30,i+h,t+min(h-1,12-l)-a-7,s+min(13,14-l))
                        need(cap(arm,j,limit-j+1)==cap(origin,k,allowed-k+1),'carry')
                        count+=1
            if j>=arm+8+30+30:
                need(allow_late(limit,j),'return phase')
            cases.append([j,k,limit-j+1])
        certs.append(dict(moved=shift,dates=cases,cases=count))
    return certs
def allow_late(limit,j):
    return 855+17+5*(limit-j+1)<1019
def sidetrack():
    x=cert('pulley5')['detour'];D=cert('baton')['rails']['phases']['80'][1]
    need(x['routes']==[['5','3b','5','6'],['5','5a','5','6'],['5','5z','5','6'],['5','6']],'cycles')
    # Allow an extra iterate before the first reading.
    k=17;cap=k-7
    need(D[cap]==11 and D==sorted(D)and 903+2*D[cap]+5+5*k==1015,'loose order')
    return [3*40+18-2,4*37]
def price(table,step):
    p=cert('skylift4')['bill']
    need(p['items']==[120,266,105,113,128] and p['first5']==604 and p['lower']==2195 and
         p['mid']==708 and p['after9']==[755,791]and p['west']==2231 and p['upper']==2887,'first legs')
    terms=p['items'].copy()
    parts=[min(88+step[0]['moved'],95)+40,min(62+step[1]['moved'],71)+26+40,*sidetrack()]
    need(parts==[134,137,136,148] and table['first'][-1]==0,'sale')
    terms[4]=min(parts)
    six=sum(terms);nine=six+p['mid']
    east,west=[nine+q for q in p['after9']]
    need((six,nine,east,west)==(738,1446,2201,2237)and west<cert('tumbler')['guard'],'composition')
    return dict(items=terms,five=parts,first4=p['first4'],first5=p['first5'],
          first6=six,mid=p['mid'],first9=nine,segment=p['segment'],fork=[nine+t for t in p['segment']],
          after9=p['after9'],lower=east,west=west,upper=p['upper'],ms=17*east,westMs=17*west,
          gap=p['upper']-east,optimal=False)
def verify(write=False,films=False,motion=False,arcs=None,sanitize=False):
    target=Z/'certificate.json'
    need(not write or not target.exists(),'sealed')
    p=parents();files={k:sh(Z/k)for k in FILES}
    a=stages()
    if arcs:recheck(a,*arcs,sanitizer=sanitize)
    t=validate(Z/'ledger',a)
    need([t['data'][k]['entry']['data']['roots']for k,_,_ in a]==
           [[75,75,50],[1,1,1],[75,75,50],[0,75,0]],'sources')
    step=align(t['first'])
    logic=dict(map=scene5(),shaft=high_shaft(),static=no_lift(),
         lean=panes.proofs(False,Z,'Clock5.lean','Pinion'))
    f=Z/'checked.json'
    if films or motion or write:keep(f,sound5.audit(films or write),write)
    files[f.name]=sh(f)
    bill=price(t,step)
    keep(target,dict(parents=p,files=files,logic=logic,closure=t,shift=step,bill=bill,
         liveGameAdvanced=False,scope='From first room 5 to first room 6. Last-lift charges, no-vehicle height cone.'),write)
    print('Pinion',bill['lower'],bill['west'],bill['gap'],t['checks'],sh(target))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for x in ['write','films','motion','sanitize']:parser.add_argument('--'+x,action='store_true')
    parser.add_argument('--arcs',type=int,nargs=2)
    verify(**vars(parser.parse_args()))
~~~~~~

<a id="src-westpin-py"></a>
## westpin.py

[回到本节](README.md)

~~~~~~python
from freight import *
def focus(k,n,save=False):
    folder=Z/'ledger'
    key=k+'q'+str(n);q=folder/(key+'.bin')
    b=crop(folder/(k+'.bin'),n)
    if save:
        need(not q.exists(),'exists')
        q.write_bytes(b)
    need(q.read_bytes()==b,'prefix slice')
    return key
def reverse_pin(s):
    return overlay(s,[
          ('if(x>=65)a.wr[i]=HI;','if(x>=65)a.wr[i]=x==65?170*XS:HI;'),
          ('if(x<=47)a.wl[i]=HI;','if(x<=47)a.wl[i]=x==47?170*XS:HI;')])
def pin(k='lime',n=20):
    a=port(t=n,rule=k)
    return Scheme(a.tag,n,a.mode,reverse_pin(a.source))
rules['pitch']=r'''
    flags|=7+8+128;
    if(day<=12){
        key|=K(min(301,max(0,channel/5)))<<38;
        key|=K(min(19,int(a.ax)/180))<<49;
        key|=K(min(19,int(a.ay)/180))<<54;
        key|=K(a.leg+a.i1*2)<<59;
        key|=K(bool(a.refund))<<61;
        key|=K(a.high!=0)<<62;
    }else{
        flags|=16+32;
        key|=K(min(15,int(a.ay)/240))<<49;
        key|=K(min(15,int(a.ax)/240))<<53;
        if(channel>1115)key|=K(min(62,(channel-1100)/12))<<57;
    }
'''
if __name__=='__main__':
    k='lime'
    if len(sys.argv)>1:k=sys.argv[1]
    n=20
    old=focus('lime',n,not(Z/'ledger/limeq20.bin').exists())
    ahead(k+'pin',pin(k,n),old)
~~~~~~
