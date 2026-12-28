# tunnel6a · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Tunnel.lean](Tunnel.lean)

- [burr.py](#src-burr-py)
- [burr_test.py](#src-burr-test-py)
- [checks.py](#src-checks-py)
- [collar.py](#src-collar-py)
- [extra.py](#src-extra-py)
- [firsthigh.py](#src-firsthigh-py)
- [inspecta.py](#src-inspecta-py)
- [lever.py](#src-lever-py)
- [margin.py](#src-margin-py)
- [Port.lean](#src-port-lean)
- [shunt.py](#src-shunt-py)
- [sparka.py](#src-sparka-py)
- [taps.py](#src-taps-py)
- [through.py](#src-through-py)
- [vault.py](#src-vault-py)
- [verify_tunnel.py](#src-verify-tunnel-py)
- [view.py](#src-view-py)

<a id="src-burr-py"></a>
## burr.py

[回到本节](README.md)

~~~~~~python
"""Post-review family. Never use a pre-burr mask to reject a prefix."""
from vault import *
def amend(sc):
    s=inject(sc.source,'        if(!overlay(x,f,h)){', '''        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);
        if(!overlay(x,f,h)){''')
    s=inject(s,'            if((q==F||q==R)&&y>py&&y<=py+6){', '''            if((q==F||q==R)&&y>py&&y<=py+6&&py!=168){''')
    return Scheme(sc.tag,sc.ticks,sc.mode,s)
def fixed_plan():
    return [(k,amend(s),p)for k,s,p in [
       ('bb',duo(105),None),('cc',chamfer(),'bb'),('hh',tohigh(),'cc'),('vv',vault(),'hh')]]
def runjob(k,mode='both'):
    u=next(z for z in fixed_plan()if z[0]==k)
    return survey(*u,make=mode!='audit',review=mode!='generate')
if __name__=='__main__':runjob(*sys.argv[1:])
~~~~~~

<a id="src-burr-test-py"></a>
## burr_test.py

[回到本节](README.md)

~~~~~~python
"""Actual missing prefixes for the two distinct LedgeBlocker predicates."""
from taps import *
from burr import *
import taps
def marks2():
    w=g.sim.expand(g.ROW[7])[:37]+['D','R,X']+['R']*15
    a=read(video.game('6a'))['frame']-read(g.START)['frame']
    v=g.sim.expand(g.join(g.ROW))[:a]+w
    con=g.runs([dict(inputs=g.sim.compress(v),time=True,stop_on_room=False)])[0]
    req=[dict(inputs=g.sim.compress(w[:i]),rows='last',player=True,time=True)for i in range(37,len(w)+1)]
    terms=[];pairs=[]
    for j,r in enumerate(video.bat('6a',req),37):
        need(r['stop']=='done'and r['frames'][-1]==con['frames'][a+j-1]
          and r['time']==con['times'][a+j-1]-973*170000,'film')
        d=r['time']//170000;pos=pose(r['player'])
        if terms and d>terms[-1][1]:pairs.append([d-20,0,*terms[-1][2],*pos])
        terms.append([j,d,pos])
    need([row[2][:3]for row in terms[6:14]]==[[63+i*4,174,5]for i in range(8)],'underlip')
    return dict(inputs=g.sim.compress(w),dates=terms,pairs=pairs)
def geometry():
    _,r,A,Fd=atlas()
    data={}
    for k in ('1','2','3','4','3b','5','6','6a','6b'):
        s=read(video.game(k));t=[];sp=[]
        for z in s['entities']:
            part=z['type'].split('.')[-1]
            if part not in ('JumpthruPlatform','Spikes'):continue
            n=z['f'];c=n['collider']
            need(c['$col']=='Hitbox','body')
            rect=[n['Position'][i]+c['pos'][i]for i in(0,1)]+[c['w'],c['h']]
            (t if part=='JumpthruPlatform'else sp).append(rect)
        n=sum(q['type']=='jumpThru'for q in r[k]['entities'])
        m=sum(q['type'].startswith('spikes')for q in r[k]['entities'])
        need([n,m]==[len(t),len(sp)],'count '+k)
        def hits(x,y,h):
            return any(x+4>X and x-4<X+w and y>Y and y-h<Y+H for X,Y,w,H in sp)
        row=Counter()
        for X,Y,w,H in t:
            need(H==5,'board')
            for h in (6,11):
                for x in range(X-3,X+w+4):
                    for y in range(Y+1,Y+h+H):
                        row['overlap']+=1
                        if hits(x,y-2,h):row['blockDrift']+=1
                        if y<=Y+6 and hits(x,Y-2,h-2):row['blockAlign']+=1
        data[k]=dict(grid=sh(video.game(k)),counts=row)
    src={k:sh(KB/(k+'.cs'))for k in ('Player','Spikes','LedgeBlocker','CameraTargetTrigger')}
    return dict(layers=data,source=src)
def effects(v):
    s=duo(105)
    a=amend(s)
    d1=inject(s.source,'        if(!overlay(x,f,h)){','''        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);
        if(!overlay(x,f,h)){''')
    d2=inject(s.source,'&&y<=py+6){','&&y<=py+6&&py!=168){')
    variants=[('old',s),('onlyDrift',Scheme(s.tag,105,64,d1)),('onlyAlign',Scheme(s.tag,105,64,d2)),('both',a)]
    ans={k:taps.local(t,v,'')for k,t in variants}
    need(all(ans[k]['ids']for k,t in variants[:-1])and not ans['both']['ids'],'discrimination')
    return ans
if __name__=='__main__':
    geo=geometry()
    print([(k,v['counts'])for k,v in geo['layers'].items()],flush=True)
    y=marks2()
    print(y['dates'][7],len(y['pairs']),flush=True)
    ans=effects(y['pairs'])
    print(ans)
    p=T6/'underlip.json'
    keep(p,dict(geo=geo,shadow=y,failures=ans),not p.exists())
~~~~~~

<a id="src-checks-py"></a>
## checks.py

[回到本节](README.md)

~~~~~~python
"""Source, film and projection guard for the revised K transfer."""
import burr_test as bt
from burr_test import *
import verify_channel as up

def certify_parent():
    old=cert('channel6')
    need(sh(C6/'certificate.json')=='44aa203dedaab53bd07c861ed0342670413e9c151d4cf92204e7e3582a66a42f','channel')
    need(old['parents']==up.ancestors(),'channel sources')
    for d,v in ((C6,old['files']),(up.base6,old['closure']['pins'])):
        for k,h in v.items():need(sh(d/k)==h,k)
    need(old['proof']['ports']==up.around()and old['proof']['ground']==up.elbow(),'6')
    need(old['bill']==up.prices(old['closure']),'history')
    return dict(channel6=sh(C6/'certificate.json'),**old['parents'])
def inspect_guide():
    cells=bt.field()
    need(cells['covered']==1824 and not cells['violations']and cells['total']==dict(free=115277,overlay=2400,
             snap=1152,needle=384,beyond=190,overD=10,slip=140),'six A')
    _,r,A,Fg=atlas()
    def rock(x,g,h):
        return any((k,t)in Fg for k in range((x-4)//8,(x+3)//8+1)
               for t in range((-g-h)//8,(-g-1)//8+1))
    n=0;contacts=0
    for x in range(2000,2009):
        for h in (6,11):
            for g in range(1006,1128):
                need(rock(x,g,h),'continuous east')
                n+=1
    for x in range(1699,1704):
        for g in range(1059,1240):
            need(rock(x,g,6),'D')
            contacts+=1
    # Enumerate all vanilla objects in these rooms that can carry a LedgeBlocker.
    uses=sorted(q.name for q in KB.glob('*.cs')if 'new LedgeBlocker'in q.read_text(encoding='utf8'))
    need(uses==['CrystalStaticSpinner.cs','DustStaticSpinner.cs','Spikes.cs','TriggerSpikes.cs'],'actors')
    chk=read(T6/'underlip.json')['geo']
    need(chk==bt.geometry(),'mounted')
    for k,item in chk['layers'].items():
        ndrift,nalign=(741,468)if k=='6a'else(0,0)
        con=item['counts']
        need(con.get('blockDrift',0)==ndrift and con.get('blockAlign',0)==nalign,'possibilities')
        need(not any('spinner'in q['type'].lower()or 'triggerspikes'in q['type'].lower()
                 for q in r[k]['entities']),'kinds')
    return dict(grid=cells,lip=chk,throat=contacts,east=n,blockers=uses)
def check_motion(films=False):
    co=read(T6/'underlip.json')
    if films:need(co['shadow']==marks2(),'shadow films')
    fails=effects(co['shadow']['pairs']);need(co['failures']==fails,'rejected model')
    need(all(v['ids']==list(range(3,13))for k,v in fails.items()if k!='both'),'both required')
    source=taps.standard(films)+co['shadow']['pairs']
    widened=test6.pad(source)
    rows={}
    # Probes only test per-step physical containment; these real steps
    # may be late, so do not test rejection by the arrival-price filter.
    seq=fixed_plan()
    for tag,sc,_ in seq:
        if tag in ('hh','vv'):
            sc=Scheme(sc.tag,sc.ticks,sc.mode,inject(sc.source,
                  '    if(day>=101 && y>37+5*(107-day))return;',''))
        rows[tag]=taps.local(sc,widened,'repaired '+tag)['report']
    controls={k:taps.local(taps.mutate(seq[0][1],k),source,'')['ids']for k in ('refill','shelf','probe5')}
    need(set(rows.values())=={'tested 2700 miss 0 terminal 10'}and controls==dict(refill=[266,267],
        shelf=[300,301,302,303,308,309,314,315],probe5=[199]),'motion')
    return dict(failures=fails,rows=rows,controls=controls)
def broad():
    x=read(P/'arcade6'/'extra.json');z=read(T6/'wide.json')
    need(x['src']==z['src'] and x['rows']==z['rows'][:123] and
      z['head']==[136,20090,20090]and len(z['rows'])==136,'long extension')
    for i,v in enumerate(z['rows'],1):
        need(len(v)==12 and i==v[0] and v[5]<=2023 and v[6]<=1210 and v[7]<=872 and v[8]<=1123,'long')
        if i>1:need(all(a<=b for a,b in zip(z['rows'][i-2][1:9],v[1:9])),'monotone')
    need(z['rows'][-1][5:9]==[2023,1210,872,1123],'tail')
    return dict(envelope=z['rows'][-1],ages=z['head'][0],code=z['src'])
def review(i,j,san=False):
    seq=fixed_plan();need(0<=i<j<=len(seq),'range')
    with tempfile.TemporaryDirectory(dir=T6)as tmp:
        root=Path(tmp)
        for key,sc,p in seq[i:j]:
            prior=basea/(p+'.bin')if p else None
            b=hall.ledger(basea,key,sc,prior,at=root,grid=across,no_sanitize=not san)
            need(sh(root/(key+'.bin'))==sh(basea/(key+'.bin'))==b['projection'],'labels')
if __name__=='__main__':
    print(len(certify_parent()),broad()['envelope'],inspect_guide()['throat'])
    print(validate(basea,fixed_plan())['checks'])
~~~~~~

<a id="src-collar-py"></a>
## collar.py

[回到本节](README.md)

~~~~~~python
"""Refine only opportunities on the right step, not all kinetic states upstream."""
from shunt import *
rules['chamfer']=r'''
    if(x>=195&&y<=119){
        flags|=2;
        if(y>=85&&x<=305){
            if(channel>1160)flags|=32;
            if(a.clk>=10)key|=K(1)<<59;
        }
    }
'''
def chamfer(n=105,law='chamfer'):
    return duo(n,64,law)
if __name__=='__main__':survey('chamfer',chamfer(),'weir',review=True)
~~~~~~

<a id="src-extra-py"></a>
## extra.py

[回到本节](README.md)

~~~~~~python
"""Check the long east envelope by dominated-day reuse. Note that this is
not an arrival-time table. Exact per-day obligations use the local coloured DP."""
import sys,time,json,hashlib,tempfile
from pathlib import Path
L=Path(__file__).resolve().parent
sys.path.insert(0,str(L.parent/'arcade6'))
import bridge8 as b
def verify(n=136):
    with tempfile.TemporaryDirectory(dir=L)as p:
        t=Path(p)
        a,g,s=b.build(t,b.source(),b.landscape(),b.wrap())
        begin=time.monotonic()
        v=b.wsl(a,g,str(n),t/'unused',timeout=268)
        h,*rows=[list(map(int,z.split()))for z in v.splitlines()]
        print('wide',h,rows[-1],round(time.monotonic()-begin),flush=True)
    x=b.read(b.PATH/'extra.json')
    b.need(x['rows']==rows[:123]and x['src']==s and h==[n,20090,20090],'dominance')
    return dict(head=h,rows=rows,src=s)
if __name__=='__main__':
    path=L/'wide.json'
    save='--write'in sys.argv
    b.need(not save or not path.exists(),'unique')
    b.record(path,verify(),save)
~~~~~~

<a id="src-firsthigh-py"></a>
## firsthigh.py

[回到本节](README.md)

~~~~~~python
"""Query the clock on reaching height 1211 rather than a short side reach alone."""
from collar import *
rules['firsthigh']='''
    if(y<=137&&x>=119){
        flags|=2;
        if(channel>=1170){
            flags|=32;
            if(x>=226&&y>=86)flags|=16;
        }
        if(x>=224)flags|=8+128;
    }
'''
def tohigh(n=105,needX=101,k=107,rule='firsthigh'):
    z=chamfer(n,rule)
    cost='    terminal();\n    if(victory<0)'
    s=inject(z.source,cost,'''    if(day>=%d && y>37+5*(%d-day))return;
'''%(needX,k)+cost)
    return Scheme(z.tag,n,z.mode,s)
if __name__=='__main__':survey('crest',tohigh(),'chamfer',review=True)
~~~~~~

<a id="src-inspecta-py"></a>
## inspecta.py

[回到本节](README.md)

~~~~~~python
from sparka import *
def peak(sc,n):
    s=inject(sc.source,'        if(history)record();','''        int mx=0,g=0;
        for(auto& node:src->z)if(node.a.r>=mx&&Y(node.id)<=185)mx=node.a.r;
        for(auto& node:src->z)if(node.a.r==mx&&Y(node.id)<=185){
            if(++g<=2){cout<<"P "<<day-1<<" ";print(node.id,node.a);cout<<endl;}
        }
        if(history)record();''')
    s=inject(s,'    if(x>=99)census(0,x);','''    if(x>=99)census(0,x);
    if(day>=7&&a.r==HI&&x>=99)early(x,y,q,a);''')
    return Scheme('6a',n,sc.mode,s)
if __name__=='__main__':
    for t,v in [('first',Ktable()),('second',spark())]:
        k='look'+t
        scout(k,peak(v,19),False)
        y=(T6/(k+'.out')).read_text().splitlines();print([x for x in y if x.startswith(('P 10 ','P 13 ','P 15 '))][:6])
~~~~~~

<a id="src-lever-py"></a>
## lever.py

[回到本节](README.md)

~~~~~~python
"""Refocus at the bend and after the tower, not in the deep region."""
from shunt import *
rules['lever']='''
    if(x>=88)flags|=1+2;
    if(channel>=1100&&x>=111)flags|=32;
    if(channel>=850&&y<=143&&x>=100)flags|=8+128;
    if(x>=198&&channel>=1470)flags|=4;
'''
def lever(n=105,law='lever'):
    return duo(n,64,law)
if __name__=='__main__':survey('lever',lever(),'weir',review=True)
~~~~~~

<a id="src-margin-py"></a>
## margin.py

[回到本节](README.md)

~~~~~~python
"""Long entrance envelope with the original dated clock.
Separate process to avoid sharing import names with the other verifier."""
from pathlib import Path
import sys
LOCAL=Path(__file__).resolve().parent
sys.path.insert(0,str(LOCAL.parent/'tidelock'))
import tide as td
import time,tempfile,json,hashlib,struct,collections,os
def carry(limit=132):
    with tempfile.TemporaryDirectory(dir=LOCAL)as tmp:
        t=Path(tmp)
        wall=td.change(td.driver(),'n<=115','n<=132')
        exe,room,hashes=td.build(t,td.source(),td.landscape(),wall)
        now=time.time()
        film=t/'K'
        s=td.wsl(exe,room,str(limit),film,timeout=289)
        head,*rows=[list(map(int,k.split()))for k in s.splitlines()]
        print('output',round(time.time()-now,1),head,rows[-1],flush=True)
        raw=film.read_bytes()
    td.need(head==[limit,20090,20090]and len(rows)==limit,'agenda')
    ref=td.read(LOCAL.parent/'arcade6'/'east108.json')
    td.need(rows[:108]==ref['rows']and hashlib.sha256(raw[:ref['bytes']]).hexdigest()==ref['trace'],'common')
    result=[];i=0
    for t,x in enumerate(rows,1):
        n,=struct.unpack_from('<i',raw,i);i+=4
        td.need(n==x[1]and t==x[0],'day')
        a=0;charge=0;U=0;B=0;e=0;g=0
        coll=collections.defaultdict(lambda:[0,0,0])
        for j in range(n):
            z=struct.unpack_from('<I4H',raw,i)
            u=struct.unpack_from('<8H',raw,i+20)
            w,h=(z[0]//(300*256))+2012,(z[0]//256%300)+1000
            q=z[0]%256//3
            prev=max(z[1:5]+u[:6])
            U=max(U,prev);B=max(B,*z[1:5]);e=max(e,w);g=max(g,h)
            td.need(2012<=w<=2035 and 1123<=h<=1210 and q<=78,'shape')
            a+=int(q>=2 and not (35<=q<=58 or q in (23,24)))
            cut=h//4
            p=coll[cut];p[0]=max(p[0],h);p[1]=max(p[1],w);p[2]=max(p[2],prev)
            i+=52
        td.need((e,g,B)==(x[5],x[6],x[8]),'summary')
        result.append(dict(day=t,pos=e,top=g,U=U,active=a,classes=[coll[h]for h in sorted(coll)]))
    td.need(i==len(raw),'end')
    return dict(kernels=hashes,head=head,rows=rows,delivery=result,end=hashlib.sha256(raw).hexdigest(),bytes=i)
if __name__=='__main__':
    out=LOCAL/'margin.json'
    fresh='--write'in sys.argv
    td.need(not fresh or not out.exists(),'fresh')
    v=carry()
    print('bounds',[max(u[k]for u in v['delivery'])for k in ('pos','top','U')])
    td.record(out,v,fresh)
~~~~~~

<a id="src-port-lean"></a>
## Port.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Tunnel

theorem lip (h : Int) (a : h = 6 ∨ h = 11) : -2 > (-3 : Int) ∧ -h < 0 := by omega

theorem downward (h p after : Int) (above : h ≥ 1124)
    (gate : p ≥ h ∨ p ≥ 1128) (exit : after ≤ 1123) : after < p := by omega

theorem roof (h : Int) (base : h ≤ 1216+24-6) (motion : Int) (rate : motion ≤ 5) :
    h+motion < 1240 := by omega

theorem earlyD (n g : Int) (h : n ≤ 14) (motion : g ≤ (1058+5+1)*1000+4001*n) :
    g < 1121000 := by omega

theorem costD (n gap : Int) (need : gap > 121+3*8+5*n) : 1248-gap+5*n+16 < 1121 := by omega

theorem terminal (day y : Int)
    (none : day ≤ 105 → day ≥ 101 ∧ y > 37+5*(107-day)) :
    day ≥ 101 ∧ (day ≥ 106 ∨ (day-1 ≥ 100 ∧ 1248-y < 1211-5*(107-day))) := by
  by_cases h' : day ≤ 105
  · have z := none h'
    exact ⟨z.1, Or.inr (by omega)⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

theorem approach (t x n : Int) (already : t ≥ 101)
    (expected : x < 1211-5*(107-t)) (speed : n ≤ 106) :
    max x 1136 + 5*(n-t+1) < 1211 := by omega

theorem landing (t n : Int) (atDoor : t ≥ 106) (gain : n ≥ t+1) : n ≥ 107 := by omega

theorem complete (h : Int) (probe : h ≥ 1211) (pre : h ≤ 1210+5) : h ≤ 1215 := by omega

theorem train (x u : Int) (p : x ≤ 2023) (d : u ≤ 4)
    (endX : Int) (m : endX ≤ x + u*(32+6)) : endX < 2212 := by omega

theorem move (i : Nat) (n : i ≤ 4) : 148*(1124+41*i)*1001 < 32*60*1000*100 := by omega

theorem motor (d cost : Int) (b : cost = max 93 (91+d)) :
    max 106 (104+d) - cost ≥ 13 ∧ cost ≥ 93 := by omega

theorem vertical (d s : Int) (lamp : 168 ≤ max 93 (91+d) + s) :
    181 ≤ max 106 (104+d) + s := by omega

theorem late (t q : Int) (b : t ≥ 137) (c : q ≥ 59) : t+q ≥ 196 := by omega

theorem restart (t q : Int) (b : t ≥ 101) (c : q ≥ 70) : t+26+q ≥ 197 := by omega

theorem shore (s w high : Int) (start : s ≥ 107) (release : w ≥ s)
    (height : high ≤ 1215+5*(w-s)) : w ≥ 110 ∨ high ≤ 1225 := by omega

theorem cold (s : Int) (early : s ≥ 107) : min (s+67) (110+64) ≥ 174 := by omega

theorem bypass (s : Int) (age : s ≥ 101) : s+40+min (185+259+8) 460 ≥ 593 := by omega

theorem close (t u v : Int) (n : t+u+min v 40 ≥ 174) :
    t+u+80+min 368 (v+328) ≥ 582 := by omega

theorem total (a b c d e : Int) (first : a ≥ 738) (between : b ≥ 148)
    (t : c ≥ 582) (east : d ≥ 755) (west : e ≥ 791) :
    1468 ≤ a+b+c ∧ 2223 ≤ a+b+c+min d e ∧ 2259 ≤ a+b+c+e := by omega

theorem values : 2223*17=37791 ∧ 2259*17=38403 ∧ 2887-2223=664 ∧ 2259<2357 := by decide
~~~~~~

<a id="src-shunt-py"></a>
## shunt.py

[回到本节](README.md)

~~~~~~python
"""Split large paid momentum; a full backward crossing cannot carry a loan through a crash."""
from sparka import *
def clip(s):
    return inject(s,'            Sky v=a;\n            if(p.edge[0][k]', '''            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]''')
def right(s):
    # The poison strip is 3 pixels tall, and both hurtboxes terminate at F-2.
    return inject(s,'if(m.poison){if(a.u<=0)', 'if(m.poison||(x>=61&&x<=99&&y>=169&&y<=170)){if(a.u<=0)')
def lift(s):
    loc='    int n=stopAt-day;'
    return inject(s,loc,loc+'''
    if(x<99&&n<16)return;
    // generously allow an extra sweep past each of three support bands
    if(y>121+3*8+5*n)return;
''')
def split(s):
    return inject(s,'    if(day<=6)key|=K(inlet)<<63;', '''    if(ph==1&&day<=28)key|=K(bool(a.wr[0]||a.wl[0]))<<57;
    if(day<=6)key|=K(inlet)<<63;''')
def duo(n=90,mode=64,key=None,custom=split):
    s=Ktable(n,mode,key)
    return Scheme('6a',n,mode,custom(lift(clip(right(correction(s.source))))))
if __name__=='__main__':scout('fork',duo(),True)
~~~~~~

<a id="src-sparka-py"></a>
## sparka.py

[回到本节](README.md)

~~~~~~python
"""Pilot K-origin clocks, with the vertical requirement after the throat."""
from through import *
def correction(s):
    # B dash upward can have 169.706 or 170, and can lose vertical speed.
    s=inject(s,'            b.vy(170*YS);','            b.u=170*YS;b.d=0;')
    # Include N conditions only after descending, but do not require positive Vy.
    s=inject(s,'        a.u=a.d=240*YS;','        a.u=0;a.d=240*YS;')
    return s
rules['joint']='''
    if(ph!=1){
        if(a.r>1680)key|=K(1)<<57;
        if(a.l>1680)key|=K(1)<<58;
    }
    if(ph==1&&channel>2100)flags|=2;
'''
def vertical(s):
    h='    int n=stopAt-day;'
    s=inject(s,h,h+'''
    // Any ascent through X>=2005 first reaches 1128. The 1136 slat
    // cannot pull up a foot below 1128. The spiked 1080 board is granted
    // in full where it might be used. If x<99 there is still another D.
    if(x<99&&n<16)return;
    if(y>121+5*n)return;
''')
    return s
def spark(n=86,mode=320,rule='joint',rewrite=None):
    q=Ktable(n,mode,rule)
    s=vertical(correction(q.source))
    if rewrite:s=rewrite(s)
    return Scheme('6a',n,mode,s)
if __name__=='__main__':scout('joint',spark(),True)
~~~~~~

<a id="src-taps-py"></a>
## taps.py

[回到本节](README.md)

~~~~~~python
"""Post-K physical checks over independent expanded single steps."""
from view import *
def local(spec,samples,key):
    prog=video.probe_code(spec.source)
    prog=inject(prog,'if(w.y<=EV){','if(w.x>=405){')
    with tempfile.TemporaryDirectory(dir=T6)as tmp:
        t=Path(tmp);b=t/'grid';f=t/'words'
        b.write_bytes(across().encode())
        f.write_bytes(''.join(' '.join(map(str,[i,*x]))+'\n'for i,x in enumerate(samples)).encode())
        out=wsl(compile(t,prog),b,f,str(spec.mode),'inspect')
    ids=[int(y.split()[1])for y in out.splitlines() if y.startswith('miss ')]
    if ids and key:
        p=T6/('probe-'+str(time.time_ns())+'.json')
        keep(p,dict(key=key,ids=ids,obligations=[samples[i]for i in ids[:32]],report=out,program=prog),True)
        print(p.name,out[:480]);raise ValueError('missing')
    return dict(ids=ids,report=out.strip().splitlines()[-1])
def mutate(sc,k):
    if k=='refill':s=inject(sc.source,'if(x>=157&&x<=179&&y>=97&&y<=122)a.charged=1;',
                                         'if(false&&x>=157&&x<=179&&y>=97&&y<=122)a.charged=1;')
    if k=='shelf':s=inject(sc.source,'if(x>=213&&x<=259)return 112;','if(false)return 112;')
    if k=='probe5':s=inject(sc.source,'if(abs(d)==5&&!dash(q)','if(abs(d)==5)return; if(abs(d)==5&&!dash(q)').replace('return; if(abs(d)==5','return;\n            if(abs(d)==5')
    if k=='brake':s=inject(sc.source,'if(day>4&&abs(b-x)>6)v.drop(k?-1:1);','if(false)v.drop(k?-1:1);')
    return Scheme('6a',sc.ticks,sc.mode,s)
def standard(films=False):
    x=T6/'postk.json'
    if films:keep(x,marks(),False)
    data=read(x)
    need(data['source']==[sh(z)for z in (g.EXE,g.MOVIE,g.START,video.game('6a'))],'fixture')
    pairs=data['pairs']
    need(len(pairs)==526 and data['root'][:3]==[68,125,0],'number')
    return pairs
def probe(sets,films=False,controls=True):
    v=standard(films)
    widened=test6.pad(v)
    r={}
    for name,s in sets:r[name]=local(s,widened,name)
    a={}
    if controls:
        for k in ('refill','shelf','probe5'):
            a[k]=local(mutate(duo(105),k),v,'')
    return dict(coverage=r,mutants=a)
if __name__=='__main__':print(probe([('weir',duo(105)),('lever',lever())]))
~~~~~~

<a id="src-through-py"></a>
## through.py

[回到本节](README.md)

~~~~~~python
"""Initial experiment: transfer the last western sublevel crossing on 6a."""
from pathlib import Path
import sys
T6=Path(__file__).resolve().parent
sys.path.insert(0,str(T6.parent/'channel6'))
from verify_channel import *
def across(tag=None):
    _,r,_,F=atlas()
    fg=[''.join('1' if(i,j)in F else '0'for i in range(197,259))for j in range(-159,-120)]
    return '1\n64 165 32 3\n'+'\n'.join(fg)+'\n'
def contour():
    s=frame6('D')
    a=s.index('inline int boardAt(')
    z=s.index('inline bool lip(',a)
    s=s[:a]+'''inline int boardAt(int x,int y){
    if(x>=37&&x<=67&&y<=149)return 120;
    if(x>=61&&x<=99)return 168;
    if(x>=213&&x<=259)return 112;
    return 310;
}
'''+s[z:]
    a=s.index('    if(!blank&&((x==260')
    b=s.index('    // A real obstruction',a)
    s=s[:a]+s[b:]
    a=s.index('    if(y>=228')
    b=s.index('    if(y<19)',a)
    s=s[:a]+'''    if(y>=240||x<20)return;
    req(y>=6,"vertical margin");
    if(x<99&&y<=124)return;
    if(x>=157&&x<=179&&y>=97&&y<=122)a.charged=1;
'''+s[b:]
    a=s.index('    if(y<=128)census')
    b=s.index('    trans[2]++;',a)
    s=s[:a]+'''    if(x>=99)census(0,x);
    if(x>=99)census(1,248-y);
    if(x>=99&&a.charged)census(2,248-y);
    if(x>=157&&x<=179&&y>=97&&y<=122)census(3,1);
    if(x>=213&&y<=128)census(4,1);
    if(x>244)census(5,248-y);
    if(x>=141&&a.charged)census(6,248-y);
    if(x>=253)census(7,a.r);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
'''+s[b:]
    s=overlay(s,[
        ('W=352, H=236','W=432, H=244'),
        ('bool solid[35][50]','bool solid[39][62]'),
        ('s.size()==50','s.size()==62'),('i<50;i++','i<62;i++'),
        ('x<=332&&y>=6&&y<=227','x<=404&&y>=6&&y<=239'),
        ('    if(!blank&&x>260&&x<284&&y>144&&y-h0<168)return true;',''),
        ('(a.u+899)/900:0','min(15,(a.u+899)/900):0')])
    s=s.replace('333','405').replace('min({332','min({404')
    a=s.index('constexpr char entryType')
    z=s.index('#ifndef PROFILE',a)
    return s[:a]+ENTRY+s[z:]
ENTRY='''constexpr char entryType='K';
void launch(){
    for(int x=44;x<=92;x++)for(int y=125;y<=129;y++){
        Sky a{};a.either();a.charged=1;a.freeX();a.freeY();
        a.fresh(HI);a.grace=5;
        for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;
        a.refund=12;a.attack=a.extra=a.i2=18;a.hop=1;
        a.clk=12;a.jump=a.half=11;a.high=14;a.kick=9;
        a.u=a.d=240*YS;
        a.mark=0;
        src->put(address(x,y,N,a,0),a,0);
        a.mark=1;
        src->put(address(x,y,N,a,0),a,0);
        src->put(address(x,y,C,a,0),a,0);
        a.mark=0;
        src->put(address(x,y,C,a,0),a,0);
        a.clk=0;a.vy(0);
        src->put(address(x,y,F,a,0),a,0);
        for(int age=1;age<=10;age++){
            auto b=a;b.clk=age;
            src->put(address(x,y,R,b,0),b,0);
            src->put(address(x,y,L,b,0),b,0);
            b.vy(170*YS);
            src->put(address(x,y,B,b,0),b,0);
            b.u=0;b.d=170*YS;b.mark=1;
            src->put(address(x,y,S,b,0),b,0);
            b.mark=0;b.vx(0);b.zap();
            b.d=240*YS;
            src->put(address(x,y,D,b,0),b,0);
            b.vy(240*YS);src->put(address(x,y,U,b,0),b,0);
            b.vy(0);src->put(address(x,y,T,b,0),b,0);
        }
    }
}
'''
def Ktable(n=105,mode=320,rule=None):
    s=pressure(contour()).replace('333-x-6*n','405-x-6*n')
    if rule:s=pcode(s,rule)
    return Scheme('6a',n,mode,s)
def scout(tag,sc,history=False,prev=None,timeout=282):
    f=T6/(tag+'.out');need(not f.exists(),'unique')
    with tempfile.TemporaryDirectory(dir=T6)as tmp:
        p=Path(tmp);m=p/'level';m.write_bytes(across().encode())
        t=time.time()
        try:y=wsl(compile(p,sc.source),m,str(sc.ticks),str(sc.mode),str(int(history)),'-',prev or '-',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as e:
            path=T6/('trial'+str(time.time_ns())+'.log')
            path.write_text(str(e.stderr)+'\n'+str(e.stdout),encoding='utf8')
            print(path,str(e.stderr)[:220],str(e.stdout)[-250:]);raise
        f.write_bytes(y.encode())
        r=[list(map(int,z.split()))for z in y.splitlines()if z[0].isdigit()]
        print(tag,round(time.time()-t,2),next((z for z in y.splitlines()if z.startswith('Goal')),'none'),
              [min([z[0]for z in r if z[k]]or[0]) for k in(5,8,9,12)],max(z[1]for z in r),
              sum(z[1]for z in r),flush=True)
        if history:peek(f)
basea=T6/'sets'
def survey(tag,sc,prior=None,make=True,review=False):
    with tempfile.TemporaryDirectory(dir=T6)as tmp:
        b=basea/(prior+'.bin')if prior else None
        return hall.ledger(basea,tag,sc,b,make=make,review=review,at=None if make else Path(tmp),
                          certify=not make and review,grid=across)
if __name__=='__main__':scout('broad',Ktable(),True)
~~~~~~

<a id="src-vault-py"></a>
## vault.py

[回到本节](README.md)

~~~~~~python
from firsthigh import *
rules['vault']=r'''
    if(x>=83)flags|=1+2;
    if(x>=90&&channel>=730){
        flags|=8+32+128;
        if(x>=144&&y<157)flags|=16+4;
        if(x>=235)flags|=256;
    }
    if(x<132&&y>=169&&a.d>0){
        flags|=4;
        if(channel>680)flags|=32;
    }
'''
def vault():
    return tohigh(rule='vault')
if __name__=='__main__':survey('vault',vault(),'crest',review=True)
~~~~~~

<a id="src-verify-tunnel-py"></a>
## verify_tunnel.py

[回到本节](README.md)

~~~~~~python
"""Charge a height/date gate and certify no use of the retired colours."""
from checks import *
import argparse
NAMES='through sparka shunt collar firsthigh vault burr view taps burr_test extra checks verify_tunnel'.split()
EXTRA=['Port.lean','Tunnel.lean','physical.json','postk.json','underlip.json','wide.json','pre.log',
       'trial1797778326576240800.log','ground-first.log','ground-second.log','ground-third.log',
       'canary-first.log','canary-second.log','lean-1797827290920767800.log','margin-first.log']
def inspect_charge():
    p=cert('arcade6');a=p['movement'];parts=a['profiles']
    cold=parts['inlet']['cost'];clamp=parts['pier']['cost']
    need((cold,clamp)==(67,64),'inventory')
    speed=1123;start=2023
    v=1.48*(speed+1+4*41)
    budget=[start+i*38 for i in range(5)]
    need(v*0.016667<32 and budget[-1]<2212,'pre-vertical')
    # still 6a/timing only. Does not bring the player closer on an earlier date.
    old=93;now=101+5;vertical=[]
    for day,n in enumerate(a['lift'],1):
        need(n['day']==day and n['fee']==max(93,91+day)and
           n['total']==min(b['min']for b in n['rows'])and
           all(b['min']==min(b['price'])for b in n['rows']),'rider')
        vertical.append(n['total']-n['fee']+max(now,now-2+day))
    need(len(vertical)==29 and min(vertical)==181,'motor')
    need(a['totals']['load']==77+26+70 and a['totals']['lateLoad']==109+59,'new room')
    direct=dict(cold=107+cold,west=110+clamp,vertical=min(vertical),load=101+26+70,
                late=137+59)
    need(min(direct.values())==174,'price')
    w=p['walk']['other']
    # replace old extra 16 for s0 by just the first eight, before any motion is needed.
    bypass=[]
    for z,k,c in w['rows']:
        if k=='wall':
            need(c is None,'discarded')
            continue
        m=c-8 if k=='s0' and len(z) in (3,5)else c
        bypass.append([z,k,m])
    cost=min([w['far']]+[t[2]for t in bypass])
    need(cost==452 and cert('keel8')['routes']['detours']['cut']==368,'detours')
    return dict(credit=budget,arrival=101,earlyHigh=107,vertical=vertical,
               envelope=direct,bypass=bypass,other=cost)
def price(p):
    old=cert('channel6')['bill'];x=old['first6']
    own=old['toK'];via=[min(p['envelope'].values())+408,p['arrival']+40+p['other']]
    need([x,own,via]==[738,148,[582,593]],'columns')
    mid=own+min(via)
    nine=x+mid
    e,w=old['after9'];U=old['upper']
    L=nine+e;W=nine+w
    need((L,W,U)==(2223,2259,2887)and W<cert('tumbler')['guard']==2357,'total')
    return dict(first6=x,toK=own,fromK=via,mid=mid,first9=nine,segment=old['segment'],
                fork=[nine+n for n in old['segment']],after9=[e,w],
                lower=L,west=W,ms=17*L,westMs=17*W,upper=U,gap=U-L,optimal=False)
def verify(write=False,films=False,motion=False,arcs=None,sanitize=False):
    dest=T6/'certificate.json'
    need(not write or not dest.exists(),'existing')
    par=certify_parent();mapcheck=inspect_guide();long=broad()
    if arcs:review(*arcs,sanitize)
    orders=fixed_plan()
    for k,s,b in orders:
        need(k in ('bb','cc','hh','vv') and s.ticks==105 and s.mode==64 and
             'y<=py+6&&py!=168' in s.source and 'f<=183)settleSnap' in s.source,'retired code')
        if k in ('hh','vv'):need('day>=101 && y>37+5*(107-day)' in s.source,'high')
    tab=validate(basea,orders)
    need(tab['first']==[93,96,99,0] and tab['survivors'][-1]==0,'not excluded')
    need([q['entry']['data']['roots']for q in tab['data'].values()]==[[14939,18375,14939]]*3+[[0,18375,0]],'roots')
    if films or motion:keep(T6/'physical.json',check_motion(films),False)
    lean=panes.proofs(False,T6,'Port.lean','Tunnel')
    cuts=inspect_charge();bill=price(cuts)
    files={k:sh(T6/k)for k in [x+'.py'for x in NAMES]+EXTRA}
    keep(dest,dict(parents=par,files=files,scope='last K before first 6b to first 9. Active masks: bb cc hh vv only.',
             geometry=mapcheck,margins=long,closure=tab,lean=lean,cuts=cuts,bill=bill,liveGameAdvanced=False),write)
    print('Tunnel',bill['lower'],bill['west'],bill['gap'],tab['checks'],sh(dest))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('write','films','motion','sanitize'):p.add_argument('--'+k,action='store_true')
    p.add_argument('--arcs',nargs=2,type=int)
    verify(**vars(p.parse_args()))
~~~~~~

<a id="src-view-py"></a>
## view.py

[回到本节](README.md)

~~~~~~python
"""Independent map enumeration and concrete post-K probes."""
from lever import *
from collections import Counter
import collections
g=test6.g
def field():
    _,r,A,F=atlas()
    snap=read(video.game('6a'));grid=snap['solids']
    need(grid['origin']==[1584,-1248] and grid['cellWidth']==grid['cellHeight']==8,'grid')
    need(A['6a']['windPattern']=='None'and not A['6a']['space'] and not A['6a']['underwater'],'static')
    need(r['6a']['triggers']==[dict(type='cameraTargetTrigger',id=0,x=1616,y=-1264,width=392,height=240,
        nodes=[[1816,-1024]],attrs=dict(lerpStrength=1,positionMode='NoEffect',xOnly=False,yOnly=True))],'camera')
    walls=across().splitlines()
    need(walls[:2]==['1','64 165 32 3'] and len(walls)==41 and all(len(h)==62 for h in walls[2:]),'shape')
    count=0
    for j,row in enumerate(grid['rows']):
        for i,w in enumerate(row):
            need((w=='1')==((198+i,-156+j)in F)and walls[j+5][i+1]==w,'generation')
            count+=1
    objects=collections.defaultdict(list)
    for p in snap['entities']:
        k=p['type'].split('.')[-1]
        if k not in ('Refill','Spikes','JumpthruPlatform'):continue
        t=p['f'];c=t['collider'];x,y=t['Position']
        need(c['$col']=='Hitbox'and t['Collidable'],'box')
        objects[k].append([x-1600+c['pos'][0],1248+y+c['pos'][1],c['w'],c['h']])
    need(objects==dict(Refill=[[160,96,16,16]],Spikes=[[64,165,32,3],[136,32,3,56]],
        JumpthruPlatform=[[40,120,24,5],[64,168,32,5],[216,112,40,5]]),'static objects')
    @lru_cache(None)
    def solid(x,y,h=6):
        return any((k,i)in F for k in range((x+1596)//8,(x+1603)//8+1)
                     for i in range((y-1248-h)//8,(y-1249)//8+1))
    plates=[(x-3,x+w+3,y)for x,y,w,_ in objects['JumpthruPlatform']]
    def rest(x,y,h):
        return solid(x,y+1,h)or any(l<=x<=r and y==t for l,r,t in plates)
    # Enumerate the physically free strip, including all pre- and post-correction centres.
    n=Counter();fails={};examples=[]
    def bump(tag,x,y,h):
        n[tag]+=1;fails.setdefault(tag,[x,y,h])
    for x in range(20,405):
      for y in range(8,240):
       for h in (6,11):
        if solid(x,y,h):continue
        n['free']+=1
        if y==8:
            if solid(x,8+h,h):n['beyond']+=1
            if 99<=x<=103:n['overD']+=1
            continue
        if not any(l<=x<=r and t<y<t+5+h for l,r,t in plates)and y<14 and solid(x,8+h,h):bump('top',x,y,h)
        if y<8+h and solid(x,8+h,h):bump('clamp',x,y,h)
        if solid(x,y+1,h)!=solid(x,y+1,6):bump('ground',x,y,h)
        if x<44 and y>=125:bump('west',x,y,h)
        if 99<=x<=103 and y<190:bump('curtain',x,y,h)
        if 400<=x and y>120:bump('sill',x,y,h)
        for l,u,t in plates:
            if not(l<=x<=u and t<y<t+5+h):continue
            n['overlay']+=1
            if solid(x,y-1,h):bump('roof',x,y,h)
            if y<=t+6:
                n['snap']+=1
                if any(solid(x,i,h)for i in range(t,y)):bump('rise',x,y,h)
                if 61<=x<=99 and t==168:n['needle']+=1
        if not rest(x,y,h):continue
        if h==6 and solid(x,y,11):bump('flat',x,y,h)
        for d in (-1,1):
            for j in range(1,5):
                if rest(x+d*j,y,h):continue
                n['slip']+=1
                if any(solid(x+d*i,y,h)for i in range(1,j+1)):bump('cross',x,y,h)
    need(1216+24-6+5==1239 and 1248-1239==9 and n['beyond']==190 and n['overD']==10,'overpass')
    return dict(covered=count,features=objects,total=n,violations=fails)
def pose(pl):
    s=test6.getpose(pl)
    s[0]-=320;s[1]+=8
    return s
def marks():
    plan=g.sim.expand(g.ROW[7])
    ep=read(video.game('6a'))['frame']-read(g.START)['frame']
    ss=g.sim.expand(g.join(g.ROW))
    need(plan==ss[ep:ep+len(plan)],'plan')
    film=g.runs([dict(inputs=g.sim.compress(ss),time=True,stop_on_room=False)])[0]
    need(film['time']==2887*170000 and film['events'][-1][1:]==['cutscene','end_city'],'record')
    dates=[u//170000-973 for u in film['times'][ep-1:ep+len(plan)]]
    need(dates[0]==0 and dates[-1]==146,'clock')
    actions=['','R','L','D','U','R,D','L,D','G','R,G','L,G','R,G,U','L,G,U','R,G,J','L,G,J',
        'R,J','L,J','J','L,K','R,K','K,G','K,L,G','R,K,G','R,U,X','L,D,X','R,D,X','R,X','L,X',
        'U,X','U,Z','R,Z','R,J,Z','R,G,J,Z','L,J,G,Z','R,D,J,K','L,D,J,K']
    req=[];order=[]
    for j,d in enumerate(dates[1:]):
        if dates[j]==d or d<19:continue
        for a,v in enumerate(dict.fromkeys([plan[j]]+(actions if d>20 else []))):
            order.append((d,j,a))
            req.append(dict(inputs=g.sim.compress(plan[:j]+[v]),rows='last',player=True,time=True))
    roots={};tapes=[];paid={};snips=Counter()
    for key,act,out in zip(order,req,video.bat('6a',req),strict=True):
        d,j,a=key
        if out['stop']=='death':
            need(a>0,'tape death');snips['death']+=1;continue
        need(out['stop']in('done','room') and out['time']==d*170000,'clock parity')
        if not a:need(out['frames'][-1]==film['frames'][ep+j],'probe parent')
        if out['stop']=='room':
            need(out['detail']=='6b','east')
            snips['door']+=1
            if not out.get('player'):continue
        p=pose(out['player'])
        if a==0:roots[d]=p
        if d<=20:continue
        if p[0]<99 and p[1]<=124:snips['laterK']+=1;continue
        key=(d-20,0,*roots[d-1],*p)
        paid.setdefault(key,act['inputs'])
    need(roots[19][1]<=124 and roots[20][1]>=125 and 44<=roots[20][0]<=92,'K')
    return dict(cuts=snips,root=roots[20],trace=list(roots.values()),pairs=list(map(list,paid)),witness=list(paid.values()),
      source=[sh(x)for x in (g.EXE,g.MOVIE,g.START,video.game('6a'))])
if __name__=='__main__':print(field())
~~~~~~
