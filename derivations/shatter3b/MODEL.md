# shatter3b · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Shatter.lean](Shatter.lean)

- [anvil.py](#src-anvil-py)
- [Boards.lean](#src-boards-lean)
- [case.py](#src-case-py)
- [catch.py](#src-catch-py)
- [choice.cc](#src-choice-cc)
- [forge.py](#src-forge-py)
- [hall.py](#src-hall-py)
- [hoist.py](#src-hoist-py)
- [inspect_deck.py](#src-inspect-deck-py)
- [ladder.py](#src-ladder-py)
- [panel.py](#src-panel-py)
- [play.py](#src-play-py)
- [shoe.py](#src-shoe-py)
- [tempo.py](#src-tempo-py)
- [three.cc](#src-three-cc)
- [tilt.py](#src-tilt-py)
- [verify_shatter.py](#src-verify-shatter-py)

<a id="src-anvil-py"></a>
## anvil.py

[回到本节](README.md)

~~~~~~python

"""Static and dynamic premises for room 3b; use original saved scene and map."""
from tempo import *
from functools import lru_cache
from collections import Counter
def gates():
    b=cert('beam3');r=cert('reed');a=cert('landmarks')
    need(a['projection']['3b']==['4','5']and a['conditionedRoof']['3b']['targets']==['5']
         and a['conditionedRoof']['3b']['ok'],'graph')
    need(a['firstFrontiers']['3b']==[dict(source='4',dest='3b',mode='U',floorX=[[908,932]],
             readyFloorY=[-561,-561],integerProvedBeforeThisFirstGate=True)],'inlet')
    need(r['well']['bound']==dict(lastNarrow=3,firstWide=4,last=8,expiry=12,cap=650,rounded=800),'well')
    need(b['geometry']['slabs']==[[*v,8]for v in blocks()],'crumble geometry')
    c={}
    for n in ['bA','bW']:
        t=b['static'][n]['phase']
        # Beam's height-pruned "check" does not promise to observe
        # off-path triggers. Pin BOTH arrays using their own contract;
        # use only the full chronological row for trigger dates.
        q=b['static']['check'+n]
        constant=[29,34,41,54,29,33,35,46,0,0,0,1]if n=='bA'else[21,26,32,46,20,23,26,38,0,0,0,0]
        behind=[29,34,41,0,29,34,35,46,0,0,0,1]if n=='bA'else constant
        need(t==constant and q['phase']==behind and q['n']==b['static'][n]['n'],'two scans')
        c[n]=[min(a+12,b+59)for a,b in zip(t[:4],t[4:8],strict=True)]
    d=list(map(min,zip(c['bA'],c['bW'])))
    need(d==[33,38,44,58]and 'int dates[4]={33,38,44,58};'in load('choice.cc'),'alive')
    return dict(inlet=r['well']['bound'],onsets=c,earliest=d,edges=a['projection']['3b'])
def front():
    r=room()
    cards=blocks()
    lv=atlas()[2]['3b']
    a=read(ROOT/'fork1/race_resume/3b.state')
    need(r['spawns']==[[928,-568]] and a['level']['bounds']==[872,-736,320,180]
      and r['triggers']==[]and lv['windPattern']=='None' and not any(lv[k]for k in ['disableDownTransition','space','underwater']),'room')
    e=r['entities']
    need(Counter(p['type'] for p in e)==dict(crumbleBlock=4,jumpThru=1,strawberry=1),'actors')
    need([(p['x'],p['y'],p['width'])for p in e if p['type']=='jumpThru']==[(904,-568,32)],'slat')
    bricks=[k['f']for k in a['entities']if k['type']=='Celeste.CrumblePlatform']
    need(len(bricks)==len(cards),'count')
    for p,(x,y,w)in zip(bricks,cards,strict=True):
        c=p['collider']
        need(p['Position']==[x+872,y-736] and p['Collidable'] and p['LiftSpeed']==[0,0]and
           [c[q] for q in ('$col','w','h','pos')]==['Hitbox',w,8,[0,0]],'shapes')
    f=a['solids'];t=f['rows']
    need(f['origin']==[840,-768]and f['cellsX']==48 and f['cellsY']==31 and
        f['cellWidth']==f['cellHeight']==8 and grid(15).splitlines()[1:31]==[v[1:-1]for v in t[1:]],'tile state')
    @lru_cache(None)
    def rock(x,y,h):
        return any(t[j][k]!='0'for j in range((y-h+32)//8,(y-1+32)//8+1)
                   for k in range((x-4+32)//8,(x+3+32)//8+1))
    @lru_cache(None)
    def dyn(x,y,h):
        return sum(1<<i for i,(a,b,w)in enumerate(cards)if x+4>a and x-4<a+w and y>b and y-h<b+8)
    def hits(x,y,h,m):return rock(x,y,h)or(dyn(x,y,h)&~m)!=0
    for k in range(16):
        board=grid(k).splitlines()[1:31]
        for j,line in enumerate(board):
            for col,v in enumerate(line):
                need(hits(col*8-20,j*8-16,6,k)==(v=='1'),'panel')
    down=0;support=0;rises=0;edge=0;heights=[]
    for h in [6,11]:
        for y in range(1,196):
            for x in range(4,317):
                if rock(x,y,h):continue
                if y>180 and x<184:
                    need(0<=y-184+12-h/2<180 and not rock(x,y+4,h),'open to 4')
                    down+=1
                else:need(12<=x<=308,'outer wall')
                slat=28<x<68 and y==168
                if 28<x<68 and 168<y<173+h:
                    rises+=1
                    need(not rock(x,y-1,h) and not dyn(x,y-1,h),'drift')
                    if y<=174:need(not any(rock(x,u,h)for u in range(168,y)),'align')
                if y%8 or not(slat or hits(x,y+1,h,0)):continue
                for m in range(16):
                    if hits(x,y,h,m)or not(slat or hits(x,y+1,h,m)):continue
                    support+=1
                    need(hits(x,y+1,6,m)==hits(x,y+1,h,m),'support')
                    if h==6 and hits(x,y,11,m):heights.append([m,x,y])
                    for d in [-1,1]:
                        for n in range(1,5):
                            j=x+n*d
                            if (28<j<68 and y==168)or hits(j,y+1,h,m):continue
                            need(all(not hits(x+d*b,y,h,m)for b in range(1,n+1)),'delivery')
                            edge+=1
    need(min(support,edge,down,rises)>0,'scan')
    return dict(rows=16*30*46,support=support,edge=edge,down=down,rise=rises,shorts=len(heights),
         grid=hashlib.sha256(paper().encode()).hexdigest())
if __name__=='__main__':print(gates());print(front())
~~~~~~

<a id="src-boards-lean"></a>
## Boards.lean

[回到本节](README.md)

~~~~~~lean

import Init
set_option maxHeartbeats 8000000
namespace Shatter
-- H free travel below the per-board threshold; four-column body + side check.
theorem localH (x q p : Int) (d : x-11 ≤ q ∧ q ≤ x+11)
    (body : q-5 ≤ p ∧ p ≤ q+5) : x-16 ≤ p ∧ p ≤ x+16 := by omega
-- All preparations and vertical moves fit even if a collision performs
-- its additional built-in positional correction in this stage.
theorem localV (f c z : Int) (probe : f-10 ≤ c ∧ c ≤ f+9)
    (body : c-11 ≤ z ∧ z ≤ c+1) : f-22 ≤ z ∧ z ≤ f+10 := by omega
theorem discharge (A W d t : Nat) (e : min A W ≤ d) (hr : d ≤ t) :
    min A W ≤ t := by omega
theorem onsets :
    [min (min (29+12) (29+59)) (min (21+12) (20+59)),
     min (min (34+12) (33+59)) (min (26+12) (23+59)),
     min (min (41+12) (35+59)) (min (32+12) (26+59)),
     min (min (54+12) (46+59)) (min (46+12) (38+59))] = [33,38,44,58] := by decide
theorem right (x : Int) (close : x+6 ≥ 196) : x-136 ≥ 54 := by omega
theorem left (x : Int) (close : x-6 ≤ 172) : x-136 ≤ 42 := by omega
theorem late (n : Nat) (d : 57000 ≤ 4001*n) : 15 ≤ n := by omega
theorem leave (n : Nat) (p : 154*10000 ≤ 10000+40001*n) : 39 ≤ n := by omega
theorem different {d t p : Nat} (e : d ≤ 88)
  (route : (d ≤ t ∧ t+40 ≤ p) ∨ (61 < t ∧ 28+t+40 ≤ p+2) ∨
           (39 ≤ t ∧ 3*37+t ≤ p+2)) :
   d+40 ≤ p := by omega
theorem whole {d x y z a b : Nat}
    (opening : 386 ≤ x) (ride : 95 ≤ y) (drop : d+40 ≤ z)
    (rest : 128 ≤ a) (middle : 708 ≤ b) :
    1357+d ≤ x+y+z+a+b := by omega
theorem finalE {d g t : Nat} (h : 1357+d ≤ g) (e : g+755 ≤ t) :
    2112+d ≤ t := by omega
theorem finalW {d g t : Nat} (h : 1357+d ≤ g) (e : g+791 ≤ t) :
    2148+d ≤ t := by omega
~~~~~~

<a id="src-case-py"></a>
## case.py

[回到本节](README.md)

~~~~~~python

from hoist import *
rules['coil']=r'''
    if(day<=10){
        flags|=55+4096;
        if(channel>=1090)key|=K(min(63,(channel-1080)/44))<<57;
    }
    if(day>10&&y>121){
        flags|=3;
        if(channel>1300){
            flags|=4+8+32;
            if(x<209)key|=K(min(63,(channel-1250)/48))<<57;
        }
    }else if(y<=121){
        key|=K(a.attack)<<49;
        flags|=15+128+32;
        if(x>=186){
            flags|=16+4096;
            if(a.high)key|=K(a.high)<<57;
            else if(a.jump)key|=K(16+a.jump)<<57;
            else key|=K(32+min(31,(int(a.ay)+65)/119))<<57;
        }else{
            if(a.high)key|=K(a.high)<<57;
            else key|=K(16+min(47,max(0,int(a.r)+1000)/45))<<57;
        }
    }
'''
if __name__=='__main__':turn('h75',run('coil'),'g75')
~~~~~~

<a id="src-catch-py"></a>
## catch.py

[回到本节](README.md)

~~~~~~python

from tilt import *
from lens import peek
def capped(s,price=300,side=False):
    hi='x>=54?'if side else ''
    end=':0;'if side else ';'
    if side or price!=5000:s=inject(s,'a.wr[i]=HI;','a.wr[i]='+hi+str(price*6)+end)
    if side:s=inject(s,'a.wl[i]=HI;','a.wl[i]=x<=42?HI:0;')
    return s
def upper(price,n=80,rule=None,origin='M',side=False):
    a=compile_spec(origin,rule,n)
    return Scheme(a.tag,n,320,capped(a.source,price,side))
def potential(price,rule=None,side=False,n=80,mask='b80'):
    name=('side'if side else 'raw')+str(price)+'-'+str(rule)
    spec=upper(int(price),n,rule,side=side)
    r=probe(spec,name,bounds/(mask+'.bin'))
    peek(S/(name+'.out'),0,23)
if __name__=='__main__':
    for x in sys.argv[1:]:
        potential(int(x))
~~~~~~

<a id="src-choice-cc"></a>
## choice.cc

[回到本节](README.md)

~~~~~~cpp

bool phaseMask=true;
// Bit b means the b-th platform is ABSENT.  At an abstract stage, all
// non-local plates may be forced present: no reads in that stage can tell.
int dates[4]={33,38,44,58};
uint8_t wide[2][H+4][W];
uint8_t allowed[201];
void make_board(ifstream &f){
    for(scene=0;scene<16;scene++)make_panel(f);
    f>>ws;req(f.eof(),"geometry");
    scene=0;
    constexpr int px0[4]={232,272,224,240};
    constexpr int py0[4]={152,128,104,64};
    for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        for(int k=0;k<4;k++){
            int L=px0[k],T=py0[k];
            if(y+10<T||y-22>T+7)continue;
            wide[1][y][x]|=1<<k;
            if(x+16>=L&&x-16<=L+23)wide[0][y][x]|=1<<k;
        }
    }
    for(int d=0;d<=200;d++)for(int j=0;j<4;j++)
        if(!phaseMask||d>=dates[j])allowed[d]|=1<<j;
}
~~~~~~

<a id="src-forge-py"></a>
## forge.py

[回到本节](README.md)

~~~~~~python

"""Crumble chamber. Tables are outer supports over collidable subsets.
Everything here is offline, reading original map and saved observation only."""
from pathlib import Path
import sys,struct,time,subprocess,tempfile,gzip,hashlib
S=Path(__file__).resolve().parent
P=S.parent;E=P/'prism2';I=P/'iris1';H=P/'helix3'
sys.path.insert(0,str(H))
from phase import *
def load(n):return (S/n).read_text(encoding='utf8')
def room():return atlas()[1]['3b']
def blocks():
    a=room()
    b=[(w['x']-872,w['y']+736,w['width'])for w in a['entities'] if w['type']=='crumbleBlock']
    need(b==[(232,152,24),(272,128,24),(224,104,24),(240,64,24)],'blocks')
    return b
def grid(mask):
    lines=world('3b').splitlines()
    need(lines[0]=='0' and len(lines)==34,'base')
    a=[list(z)for z in lines[1:]]
    for j,(x,y,w)in enumerate(blocks()):
        if (mask>>j)&1:continue
        for i in range(x,x+w,8):
            r=a[3+y//8];q=3+i//8
            need(r[q]=='0','clear')
            r[q]='1'
    return '0\n'+'\n'.join(''.join(z)for z in a)+'\n'
MATERIAL=None
def paper(tag='3b'):
    global MATERIAL
    if MATERIAL is None:MATERIAL=''.join(grid(j)for j in range(16))
    return MATERIAL
def definitions():
    return overlay(defs(3),[('levelId=3,px=16,py=168,pw=32,exitWest=64','levelId=33,px=32,py=168,pw=32,exitWest=184')])
def stage():
    s=overlay(scope(3),[
        (defs(3),definitions()),
        ('Meta board[H+4][W];','struct Panel{ Meta cell[H+4][W];bool wall[33][46];};\nPanel book[16];\nint scene=0;'),
        ('bool solid[33][46];int room;', 'int room;'),
        ('return board[y][x];','return book[scene].cell[y][x];'),
        ('if(solid[b][a])','if(book[scene].wall[b][a])'),
        ('void make_board(ifstream &f){','void make_panel(ifstream &f){auto &solid=book[scene].wall;'),
    ])
    return s+'\n'+load('choice.cc')
def drive(tag):
    need(tag in ('M','A','W','R'),'entrance')
    j=driver('3'+('D' if tag=='M'else tag))
    old=entry('3'+('D'if tag=='M'else tag))
    z=overlay(old,[
        (('x=32;x<=32' if tag=='R'else 'x=20;x<=44'),('x=56;x<=56'if tag=='R'else 'x=36;x<=60')),
        ('if(x>='+('26' if tag=='R' else '38')+'||levelId==3)a.wr[i]=HI;', 'a.wr[i]=HI;'),
        ('if(x<='+('38' if tag=='R' else '26')+'||levelId==3)a.wl[i]=HI;', 'a.wl[i]=HI;')])
    return inject(j,old,z)
def compose(tag='M',effect=lambda s:s):
    raw='\n'.join([stage(),motion(),physics(),drive(tag)])
    s=bound(raw)
    s=overlay(s,[
        ('if(day<=6)key|=K(inlet)', 'if(day<=8)key|=K(inlet)'),
        ('if(inlet&&levelId==2&&day==6)', 'if(inlet&&levelId==33&&day==8)'),
        ('if(x<12||x>44||y<160||y>175)return;', 'if(x<36||x>108||y<159||y>168)return;'),
        ('a.r=cl(a.r,240*XS+1);a.l=cl(a.l,240*XS+1);','a.r=cl(a.r,650*XS+1);a.l=cl(a.l,650*XS+1);'),
        ('a.wr[i]=cl(a.wr[i],280*XS+1);','a.wr[i]=cl(a.wr[i],205*XS+1);'),
        ('a.wl[i]=cl(a.wl[i],280*XS+1);','a.wl[i]=cl(a.wl[i],205*XS+1);'),
    ])
    s=effect(s)
    for p,n in enumerate(('bank','horizontal','vertical')):
        decl='void '+n+'(int'
        s=inject(s,decl,'void one_'+n+'(int')
    return inject(s,'void drive(){',load('three.cc')+'\nvoid drive(){')
def single(s,tag='M'):
    awake='0' if tag=='R'else '1'
    return inject(s,'bool phaseMask=true;', 'bool phaseMask='+awake+';')
def compile_spec(tag='M',rule=None,n=87,mode=320,add=lambda s:s):
    def extra(s):
        if rule:
            t=inject(s,'if(day<=8)key|=K(inlet)','if(day<=6)key|=K(inlet)')
            t=pcode(t,rule)
            s=inject(t,'if(day<=6)key|=K(inlet)','if(day<=8)key|=K(inlet)')
        return s
    return Scheme('3b'+tag,n,mode,add(compact(direction(single(compose(tag,extra),tag)))))
def probe(args,lab,mask=None,hist=True,hold=False,timeout=273):
    m=mask or '-'
    with tempfile.TemporaryDirectory(dir=S)as tmp:
        p=Path(tmp);f=p/'board'
        data=p/'sink' if hold else '-'
        f.write_bytes(paper().encode())
        t=time.time()
        try:
            x=compile(p,args.source)
            res=wsl(x,f,str(args.ticks),str(args.mode),str(int(hist and not hold)),data,m,timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as ex:
            bad=S/('fail-'+str(time.time_ns())+'.txt')
            bad.write_text(str(ex.stderr)+'\n'+str(ex.stdout),encoding='utf8')
            print(bad.name,str(ex.stderr)[:450],str(ex.stdout)[-140:]);raise
        need(not(S/(lab+'.out')).exists(),'new record')
        (S/(lab+'.out')).write_bytes(res.encode())
        if hold:(S/(lab+'.bin')).write_bytes(data.read_bytes())
        rows=[list(map(int,q.split()))for q in res.splitlines()if q[0].isdigit()]
        wins=[int(u.split()[1])for u in res.splitlines()if u.startswith('Goal')]
        print(lab,'sec',round(time.time()-t,1),'first',min(wins,default=0),'peak',max(z[1]for z in rows),
              'n',sum(r[1]for r in rows),flush=True)
        return res
if __name__=='__main__':
    n,tag,lab=sys.argv[1:]
    probe(compile_spec(tag,n=int(n)),lab,hist=False)
~~~~~~

<a id="src-hall-py"></a>
## hall.py

[回到本节](README.md)

~~~~~~python
"""Certificate ledger for one or many entrances.
Every invocation rebuilds from those entrances; no floating point
checkpoint projections or time caches cross a run boundary."""
from forge import *
import ledger as old
import gzip,json
from dataclasses import dataclass
@dataclass(frozen=True)
class Scheme:
    tag:str
    ticks:int
    mode:int
    source:str
def reviewer(s):
    a=old.reference(s)
    launch=s[s.index('constexpr char entryType'):s.index('#ifndef PROFILE')]
    a=a[:a.index('void launch(){')]+launch+a[a.index('int main(int argc'):]
    return overlay(a,[
      ('req(route[1].open.n==1,"entrance");','req(route[1].open.n>0,"entrance");'),
      ('req(stopAt==79,"deadline");','req(stopAt>0&&stopAt<=200,"deadline");'),
      ('cout<<"checked "<<route[1].open.live(0)<<" "<<audited', '''unsigned open=0;
    for(uint32_t i=0;i<route[1].open.n;i++)open+=route[1].open.live(i);
    cout<<"checked "<<open<<" "<<route[1].open.n<<" "<<audited'''),
      ('parent=i;\n        if(accepted)', 'parent=i;inlet=k>>63;\n        if(accepted)'),
      ('        horizontal(X(k)','        inlet=k>>63;horizontal(X(k)'),
      ('        vertical(X(k)','        inlet=k>>63;vertical(X(k)'),
    ])
def lens(y,n,checking=False):
    lines=y.splitlines()
    rows=[list(map(int,a.split()))for a in lines if a[0].isdigit()]
    core=[r[:5]for r in rows];b=lines[-1].split()
    need(len(rows)==n and [q[0]for q in core]==list(range(1,n+1))and all(x[4]==z[1]for x,z in zip(rows,rows[1:])),'calendar')
    if checking:
        need(b[0]=='checked'and len(b)==6,'check')
        goals=[r[0]for r in rows if r[-1]]
        counts=[r[5]for r in rows]
        bill=list(map(int,b[3:]))
        need(bill==rows[-1][6:],'bill')
    else:
        need(b[0]=='root'and len(b)==3,'root')
        goals=[int(a.split()[1])for a in lines if a.startswith('Goal')]
        labels=[list(map(int,t[2:].split()))for t in lines if t.startswith('V ')][::-1]
        need(len(labels)==n and all(q[0]+1==r[0]and q[1]==r[1]for q,r in zip(labels,rows)),'layer')
        counts=[q[2]for q in labels]
        bill=None
    op,total=map(int,b[1:3])
    need(total==rows[0][1]and 0<=op<=total and bool(op)==bool(goals),'source')
    need(bool(counts[0])==bool(op) and counts[0]<=op,'first plane')
    return dict(first=min(goals)if goals else 0,roots=[op,total,counts[0]],slots=sum(counts[1:]),peak=max(z[1]for z in rows),
                count=[sum(q[j]for q in rows)for j in [1,2,3]],fields=old.shrows(counts),sizes=old.shrows(core)),bill
def header(s):
    return dict(scenario=[s.tag,s.ticks,s.mode],production=old.bodyhash(old.original(s.source)),
                review=old.bodyhash(reviewer(s.source)),program=old.bodyhash(s.source))
def ledger(folder,title,s,before=None,make=False,review=True,no_sanitize=True,at=None,timeout=286,certify=False,grid=paper):
    folder.mkdir(exist_ok=True)
    out=folder if at is None else at
    table=folder/(title+'.entry.json'); bits=folder/(title+'.gz')
    proj=out/(title+'.bin');chart=folder/(title+'.out')
    meta={**header(s),'incoming':sh(before)if before else None}
    a=read(table) if table.is_file()else{}
    before=before if before else '-'
    def run(path,snippet,inp,params,opts):
        t0=time.perf_counter()
        try:
            exe=compile(path,snippet,opts)
            ans=wsl(exe,inp,*params,timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            log=S/f'reject-{time.time_ns()}.log'
            log.write_text(str(err.stderr)+'\n'+str(err.stdout)+'\n'+str(err),encoding='utf8')
            print(log,str(err.stderr)[:660],str(err.stdout)[-180:],flush=True);raise
        return ans,round(time.perf_counter()-t0,1)
    with tempfile.TemporaryDirectory(dir=S)as tmp:
        v=Path(tmp);p=v/'tint';r=v/'map';r.write_bytes(grid(s.tag).encode())
        if make:
            need(at is None and not table.exists(),'new')
            params=[str(s.ticks),str(s.mode),'0',proj,before,p]
            y,t=run(v,old.original(s.source),r,params,())
            chart.write_bytes(y.encode())
            info,_=lens(y,s.ticks)
            b=p.read_bytes()
            bits.write_bytes(gzip.compress(b,compresslevel=2,mtime=0))
            a=dict(**meta,producer=sh(chart),bits=sh(bits),plain=hashlib.sha256(b).hexdigest(),projection=sh(proj),data=info)
            keep(table,a,True)
            print(title,'generate',t,info['first'],info['slots'],info['peak'],flush=True)
        if review:
            need(all(a.get(u)==w for u,w in meta.items())and a['bits']==sh(bits)and a['producer']==sh(chart),'package')
            p.write_bytes(gzip.decompress(bits.read_bytes()))
            need(sh(p)==a['plain'],'payload')
            fresh=v/'project';opts=()if no_sanitize else ('-O2','-fsanitize=undefined','-fno-sanitize-recover=all')
            y,t=run(v,reviewer(s.source),r,[str(s.ticks),str(s.mode),fresh,before,p],opts)
            info,cost=lens(y,s.ticks,True)
            need(sh(fresh)==a['projection']and info==a['data']and lens(chart.read_text(),s.ticks)[0]==info,'derivation')
            if not make:
                need(at is not None,'read-only')
                proj.write_bytes(fresh.read_bytes())
            print(title,'audit',t,info['first'],info['slots'],cost,flush=True)
            paper=folder/(title+'.checked.json')
            if certify:need(not paper.exists(),'already recorded')
            keep(paper,dict(hash=old.bodyhash(y),checks=cost),make or certify)
    return a
~~~~~~

<a id="src-hoist-py"></a>
## hoist.py

[回到本节](README.md)

~~~~~~python

from ladder import *
rules['chain']=r'''
    if(day<=10){
       flags|=47+4096;
       if(channel>=820)key|=K(min(63,max(0,channel-800)/50))<<57;
    }
    if(day>10&&y>=129&&channel>=1110){
       flags|=7+8+32;
       if(x<201&&channel>1580)key|=K(min(63,(channel-1570)/39))<<57;
    }
    if(x>=193&&y<153){
       flags|=7+128+8;
       if(y<130){
          key|=K(a.high?a.high:15+int(a.attack))<<57;
          flags|=16+4096;
       }
    }
    if(x<193&&y<129){
       flags|=7+128+1024;
       if(x>=103&&x<=176){
          flags|=8+32;
          if(a.high)key|=K(a.high)<<57;
          else if(a.r<0)key|=K(min(47,int(-a.r)/24)+16)<<57;
          else key|=K(min(47,int(a.r)/33)+16)<<57;
       }
    }
'''
if __name__=='__main__':turn('g75',run('chain'),'f75')
~~~~~~

<a id="src-inspect-deck-py"></a>
## inspect_deck.py

[回到本节](README.md)

~~~~~~python

from panel import *
from anvil import gates,front
def bad(rows,z):
    with tempfile.TemporaryDirectory(dir=S) as d:
        p=Path(d);w=p/'w';f=p/'map'
        f.write_bytes(paper().encode())
        w.write_bytes(''.join(' '.join(map(str,[i,*u]))+'\n'for i,u in enumerate(rows)).encode())
        answer={}
        for name,count in [('forced',0),('absent',15)]:
            law=inject(z.source,'scene=sub;auto&t=at(x,y);','scene='+str(count)+';auto&t=at(x,y);')
            x=compile(p,video.probe_code(law))
            raw=wsl(x,f,w,str(z.mode))
            ids=[int(s.split()[1])for s in raw.splitlines()if s.startswith('miss ')]
            need(ids and raw.splitlines()[-1].startswith(f'tested {len(rows)} miss {len(ids)} '),'detect '+name)
            answer[name]=dict(lost=ids,day=[rows[i][0]for i in ids],first=rows[ids[0]])
    return answer
def order():
    facts=gates()
    prior=atlas()[1]['4'];maps=world('4').splitlines()[-33:]
    o=read(ROOT/'fork1/race_resume/4.state')['solids']
    need((prior['x'],prior['y'])==(736,-552)and maps[:30]==[v[1:-1]for v in o['rows'][1:]],'4 grid')
    calls=0
    for x in range(166,203):
        for y in range(-5,14):
            for h in (6,11):
                side=any(maps[j][k]=='1' for j in range((y-h+24)//8,(y-1+24)//8+1)
                         for k in range((x-4+24)//8,(x+3+24)//8+1))
                need(side== (not 172<=x<=196),'top')
                calls+=1
    need(325*dt+panes.Q(51,100)<7 and 15*40001>=57*10000>14*40001,'corner')
    facts['tube']=calls
    facts['scan']=front()
    facts['source']={p:sh(KB/(p+'.cs'))for p in ['CrumblePlatform','Strawberry','ZipMover','Solid','Platform']}
    return facts
def proof_calibration(z,films):
    u,rows,sign=stress(films=films)
    need(len(rows)==2424 and u['stops']=={'gate':37} and u['pairs']==1558 and
         sign['on_plate']==51 and len(sign['reversal'])==4,'samples')
    all_cases=pad(rows)
    need(len(all_cases)==12120,'population')
    broader=inject(z.source,'int options=wide[band][y][x]&allowed[day];','int options=(band+1)>0?allowed[day]:0;')
    run=test(all_cases,dict(main=initial(),active=z,locality=Scheme(z.tag,z.ticks,z.mode,broader)))
    need(all(r=='tested 12120 miss 0 terminal 20'for r in run.values()),'coverage')
    return dict(tags=u,checks=sign,stats=run,fail=bad(rows[1558:1609],initial()))
if __name__=='__main__':
    from case import run
    print(order(),flush=True)
    z=proof_calibration(run('coil'),'films'in sys.argv)
    print(z['stats'],[(k,r['day'])for k,r in z['fail'].items()])
~~~~~~

<a id="src-ladder-py"></a>
## ladder.py

[回到本节](README.md)

~~~~~~python

"""Middle sky lane and rebound controls.
The pending climb hop cannot wait for a wall when neither side is blocked."""
from shoe import *
rules['upland']=r'''
   if(day<=10){
       flags|=63+4096;
       key|=K(min(63,max(0,channel-623)/40))<<57;
   }else if(y>=123&&x<211&&channel>1070){
       flags|=15+32;
       if(x<131&&channel>1700)key|=K(min(63,max(0,channel-1700)/46))<<57;
   }
   if(y<=130&&x<173&&x>71){
       flags|=7+128+1024;
       if(y<=111)flags|=8+32;
       if(a.high)key|=K(a.high)<<57;
       else if(y<=85&&x>110)key|=K(min(47,max(0,int(a.r)/40))+16)<<57;
       if(x>124&&y<57)flags|=16;
   }
   if(x>=173&&y<86){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def resolve(s):
    return inject(s,'if(b.hop)b.reverse(100*XS);', '''if(b.hop){
         b.reverse(100*XS);
         if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }''')
def run(name,n=75):
    return suit(name,n,f=lambda s:resolve(calf(s)))
if __name__=='__main__':turn('f75',run('upland'),'e75')
~~~~~~

<a id="src-panel-py"></a>
## panel.py

[回到本节](README.md)

~~~~~~python

"""Use two authentic, one-read-apart Beam control films. Try other jumps from
the same real input prefix, both sides of the crumble deadline."""
from play import *
from prismtests import pad
from pathlib import Path
def prefix():
    return sim.expand(movie)[:22]+['R']*21+['R,J']*6+['R']*10
def sample_control():
    pre=prefix()
    jobs=[];cases=[]
    for n in (10,11):
        x=pre+['']*n+['J']+['D,X']*15
        cases.append(x)
        jobs+=[dict(inputs=sim.compress(x[:i]),time=True,rows='last',player=True,
                       stop_on_room=False)for i in range(57,len(x)+1)]
    raw=iter(video.bat('3b',jobs))
    whole=sim.expand(g.join(g.ROW));ix=read(root)['frame']-read(g.START)['frame']
    films=g.runs([dict(inputs=sim.compress(whole[:ix]+v),time=True,stop_on_room=False) for v in cases])
    evidence=[];rows=[]
    for num,x in enumerate(cases):
        seen={};old=None
        full=films[num]
        need(full['stop']=='done','film')
        for i in range(57,len(x)+1):
            r=next(raw)
            need(r['frames'][-1]==full['frames'][ix+i-1] and r['stop']=='done'
                and r['time']==full['times'][ix+i-1]-529*170000,'joined replay')
            t=r['time']//170000
            if t in seen:continue
            p=r['player'];seen[t]=[t,*p['Position'],*p['Speed'],p['Dashes'],*p['movementCounter']]
            u=pose(p)
            if old:rows.append([t,1,*old,*u])
            old=u
        need(seen[56][1:3]==[1105,-584]and seen[69][1]==1113,'place')
        if num==0:need(seen[69][2]==-584 and seen[70][4]==0,'early')
        else:need(seen[69][2]==-586 and seen[70][2]==-582 and seen[70][4]==240,'late')
        evidence.append(dict(inputs=sim.compress(x),trace=list(seen.values())))
    need(len(rows)==51 and next(raw,None)is None,'count')
    return rows,evidence
def extra(n=130):
    # Buy two more destinations from the same lower plate. The experiments
    # do not assume the plates are still there; the game decides.
    pre=prefix();marked={};cards=blocks()
    variants={}
    choices=['R,J','L,J','J','R,D','L,D','U','L','R','R,U,G','R,G,J,K','L,G,J,K','R,D,X','R,U,Z','U,Z']
    rng=random.Random(63377)
    for date in (0,5,10,11,25):
        for k in ['R,J','L,J','J']:
            for n0 in (1,5,9,15):
                for b in ('R','L','R,U,X','L,U,X','U,Z'):
                    for end in (10,18,24):
                        p=pre+['']*date+[k]*n0+[b]*end
                        variants[tuple(p)]=rng.choice(choices)
    for _ in range(n):
        s=pre+['']*rng.randint(0,19)
        for _ in range(rng.randint(1,4)):s+=[rng.choice(choices)]*rng.randint(1,13)
        variants[tuple(s)]=rng.choice(choices)
    q=[dict(inputs=sim.compress(v),time=True,player=True,stop_on_room=False,rows='last')
          for p,b in variants.items()for v in (list(p),list(p)+[b])]
    it=iter(video.bat('3b',q));rows=[];spans=Counter()
    for i in range(len(variants)):
        a=next(it);b=next(it)
        if any(w['stop']!='done'or w['room']!='3b'or w['transitioning']for w in (a,b)):continue
        if a['time']==b['time']:continue
        need(a['time']+170000==b['time'],'one')
        pose0=pose(a['player']);row=pose0+pose(b['player'])
        marked.setdefault(tuple(row),[b['time']//170000,q[2*i+1]['inputs']])
    for r,(t,inp)in marked.items():
        need(t<158,'time')
        rows.append([t,1,*r])
        for x,y,w in cards:
            if x-6<=r[0]<=x+w+6 and y-1<=r[1]<=y+19:spans[str(x)]+=1
    return rows,dict(coverage=dict(spans),candidates=len(variants),probes=list(marked.values()))
def stress(write=False,films=False):
    fname=S/'panel.json';ff=S/'extra.json'
    if write or films:
        b,a=sample_control();keep(fname,[b,a],write)
        z=extra();keep(ff,z,write)
    b,a=read(fname);d,v=read(ff)
    u,v0=open_set(fresh=films or write)
    return u,v0+b+d,dict(engine=a,reversal=v['coverage'],actions=v['candidates'],on_plate=len(b),variants=len(d))
if __name__=='__main__':
    u,rows,sign=stress('make'in sys.argv,'films'in sys.argv)
    print(len(rows),sign['reversal'],sign['variants'])
    print(test(pad(rows),{'a':initial()}))
~~~~~~

<a id="src-play-py"></a>
## play.py

[回到本节](README.md)

~~~~~~python

"""Third-b reference checks. All original engine inputs are plain buttons.
A corridor alternate set deliberately aims for the lower right."""
from tempo import *
from collections import Counter
import random
import numpy as np
g=video.g;sim=g.sim;movie=g.ROW[4]
root=video.game('3b')
def pose(p):
    q=video.S.real(p)
    q[0]-=872;q[1]+=736
    return q
def initial_pose():
    p=next(v for v in read(root)['entities']if v['type']=='Celeste.Player')
    f={**p['f'],'StateMachine.State':next(c['f']['state']for c in p['c']if c['type']=='Monocle.StateMachine')}
    return pose(f)
def sample(scale=500):
    def job(w):return dict(inputs=sim.compress(w),stop_on_room=False,time=True,rows='last',player=True)
    seq=sim.expand(movie)
    ref,=g.runs([dict(inputs=g.join(g.ROW),stop_on_room=False,time=True)])
    rs=read(g.START)['frame'];now=read(root)['frame'];dr=now-rs
    end=dr+len(seq)
    need(ref['time']==2887*170000 and [now,'entered','3b']in ref['events']and
        [end+rs,'room','5']in ref['events']and [end+rs+40,'entered','5']in ref['events'] and
        [ref['times'][i-1]//170000 for i in (dr,end,end+40)]==[529,617,657],'prices')
    q=['','R','L','U','D','G','J','K','X','Z','G,J,K','R,G','L,G','R,J,K','L,J,K','U,J,K','R,G,J,K','L,G,J,K',
       'D,R,X','U,R,Z','U,L,X','U,X','R,D,Z','U,L,Z,J','L,D,X,J','R,Z,J','R,X','L,X','R,J','L,J','L,U,G','R,U,G','R,D,G','L,D,G','R,D,J,K','L,D,J,K']
    queue=[]
    for i,x in enumerate(seq):
        t=ref['times'][dr+i]//170000-529
        if ref['times'][dr+i]==ref['times'][dr+i-1]:continue
        for j,b in enumerate(dict.fromkeys([x]+q)):queue.append((i,t,j,job(seq[:i]+[b])))
    tr=[initial_pose()];cmp=Counter();done={}
    for r,(i,t,j,job0) in zip(video.bat('3b',[v[-1]for v in queue]),queue,strict=True):
        if j==0:need(r['frames'][-1]==ref['frames'][dr+i],'joined')
        if r['stop']=='death':cmp['death']+=1;continue
        need(r['time']==170000*t,'fee')
        new=pose(r['player'])
        if r['transitioning']:
            cmp['gate']+=1
            need(new[1]<=5,'ceiling')
        else:need(r['stop']=='done','normal')
        if j==0:
            need(len(tr)==t,'date')
            tr.append(new)
        done.setdefault(tuple(tr[t-1]+new),(t,i,j,job0['inputs']))
    rng=random.Random(320750)
    trials={}
    for i in range(scale):
        p=seq[:rng.randrange(len(seq))]
        for z in range(rng.randint(1,3)):
            p+=[rng.choice(q)]*rng.randint(1,18)
        trials.setdefault(tuple(p),rng.choice(q))
    # At the pillar's bottom, move along the bare floor instead.
    for i in [0,8,10,12,16,18,20,22,25,28,32,36,42]:
        for h in ('R','R,D','R,G','R,J','R,D,J','R,D,X','U,R,Z','D,R,Z','R,X','R,G,J'):
            for n in [16,24,28,34,38,44,52,65,78]:
                p=seq[:i]+[h]*n
                trials.setdefault(tuple(p),rng.choice(q))
    it=iter(video.bat('3b',[j for p,q in trials.items()for j in (job(list(p)),job(list(p)+[q]))]))
    for p,x in trials.items():
        a=next(it);b=next(it)
        if a['time']==b['time'] or any(j['room']!='3b' or j['transitioning']or j['stop']!='done' for j in (a,b)):continue
        need(b['time']==a['time']+170000,'calendar')
        done.setdefault(tuple(pose(a['player'])+pose(b['player'])),(b['time']//170000,-1,0,sim.compress(list(p)+[x])))
    need(next(it,None)is None,'exhaustive')
    m,b,lab=video.S.summarize(done,len(queue)+len(trials),cmp)
    m.update(state=sh(root),trace=tr,dated=[dr,end,end+40])
    counter=Counter();deck=blocks()
    for pair in done:
        for x,y,w in deck:
            if x-5<=pair[0]<=x+w+5 and y-1<=pair[1]<=y+20:counter[str(x)]+=1
    m['crumble']=dict(counter)
    return m,b,lab
def save(answer):
    m,b,lab=answer
    need(not(S/'pairs.json').exists(),'new')
    keep(S/'pairs.json',[m,lab],True)
    (S/'pairs.rows').write_bytes(b)
def open_set(fresh=False):
    m,lab=read(S/'pairs.json')
    b=(S/'pairs.rows').read_bytes()
    need(m['hash']==hashlib.sha256(b).hexdigest() and m['state']==sh(root) and
        m['source']==list(map(sh,[g.START,g.EXE,g.MOVIE])),'inputs')
    if fresh:
        u,d,w=sample()
        need(b==d and json.loads(json.dumps([u,w]))==[m,lab],'replay')
    a=np.fromstring(b.decode(),sep=' ',dtype=np.int32).reshape(-1,71)
    rows=[[r[0],1,*v[1:].tolist()]for r,v in zip(lab,a,strict=True)]
    need(max(x[0] for x in rows)<158,'ages')
    return m,rows
def test(rows,src,grid=paper):
    results={}
    with tempfile.TemporaryDirectory(dir=S)as tmp:
        p=Path(tmp);f=p/'board';q=p/'states'
        f.write_bytes(grid().encode())
        q.write_bytes(''.join(' '.join(map(str,[i,*x]))+'\n'for i,x in enumerate(rows)).encode())
        for name,z in src.items():
            exe=compile(p,video.probe_code(z.source))
            r=wsl(exe,f,q,str(z.mode),'extra')
            if not r.startswith(f'tested {len(rows)} miss 0 '):
                ids=[int(t.split()[1])for t in r.splitlines()if t.startswith('miss ')]
                log=S/('gap-'+str(time.time_ns())+'.json')
                keep(log,dict(source=z.source,name=name,ids=ids,rows=[rows[i]for i in ids[:22]],detail=r),True)
                print(name,log.name,len(ids),r[:460]);raise ValueError('transfer gap')
            results[name]=r.strip()
    return results
if __name__=='__main__':
    if 'make'in sys.argv:save(sample())
    obs,rows=open_set()
    print(len(rows),obs['paths'],obs['crumble'],obs['stops'],len(obs['trace']),flush=True)
    print(test(rows,dict(standard=initial())))
~~~~~~

<a id="src-shoe-py"></a>
## shoe.py

[回到本节](README.md)

~~~~~~python

"""Split the two inherited loans while they are still relevant."""
from importlib import import_module
from tilt import *
capped=import_module('catch').capped
rules['screen']=r'''
   if(day<=11){
       flags|=55+4096;
       if(channel>570)key|=K(min(63,max(0,channel-530)/52))<<57;
   }else if(channel>930&&y>=90&&x<203)flags|=7+32;
   if(y<=101&&x<181){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
   if(y<101&&x>=181)flags|=3+8+128;
'''
rules['razor']=r'''
   if(day<=10){
       flags|=63+4096;
       key|=K(min(63,max(0,channel-690)/43))<<57;
   }else if(x<196&&y>=90&&channel>1100){
       flags|=15+32;
   }
   if(y<118){
       flags|=3+128;
       if(x<194){
          flags|=4+8;
          key|=K(a.high?a.high:15+int(a.attack))<<57;
          if(y<68)flags|=16;
       }
   }
'''
def calf(s):
    # Disjoint LO and HI inlets. No plate motion at y<=10 in previous room.
    return capped(s,5000,True)
def suit(name,n=80,f=calf,mask=320):
    a=compile_spec('M',name,n,mask)
    return Scheme(a.tag,n,mask,f(a.source))
def go(key,rule,prev,n):
    turn(key,suit(rule,n),prev)
if __name__=='__main__':
    prior=slim('b80',75,True)
    go('e75','screen',prior,75)
~~~~~~

<a id="src-tempo-py"></a>
## tempo.py

[回到本节](README.md)

~~~~~~python

"""Every tariff has its own root and necessary-cut dependency."""
from forge import *
import hall
bounds=S/'courts'
rules['sap']=r'''
   if(day<=9){
       flags|=63+4096;
       if(channel>710)key|=K(min(63,(channel-710)/53))<<57;
   }
   if(x>104&&channel>900)flags|=2;
   if(y<80&&channel>630)flags|=1;
'''
rules['wrist']=r'''
   if(day<=10){
       flags|=63+4096;
       if(channel>700)key|=K(min(63,(channel-700)/31))<<57;
   }else if(y>=112&&x<191){
       flags|=7+128;
       if(channel>=960)flags|=32;
   }
   if(y<105){
       flags|=2+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
def turn(key,spec,older=None,new=True,verify=False):
    parent=bounds/(older+'.bin')if older else None
    with tempfile.TemporaryDirectory(dir=S)as tmp:
        return hall.ledger(bounds,key,spec,parent,make=new,review=verify,
                   at=None if new else Path(tmp),certify=not new and verify)
def reset(n=61):return compile_spec('R',n=n)
def initial(n=80):return compile_spec('M',n=n)
if __name__=='__main__':
    key,n=sys.argv[1:3];n=int(n)
    if key=='reset':
        turn('reset',reset(n),verify=True)
    else:turn(key,initial(n))
~~~~~~

<a id="src-three-cc"></a>
## three.cc

[回到本节](README.md)

~~~~~~cpp

template<int mode,void(*step)(int,int,int,Sky)>
inline void apply_choices(int x,int y,int q,Sky a){
    int band=(mode && !belted(q) && q!=F && (a.r>3600||a.l>3600));
    int options=wide[band][y][x]&allowed[day];
    for(int sub=options;;sub=(sub-1)&options){
        scene=sub;auto&t=at(x,y);
        if(!t.in[0]){
            Sky b=a;
            if(t.in[1])b.leg=0;
            if(b.leg||b.i1)step(x,y,q,b);
        }
        if(!sub)break;
    }
}
void bank(int x,int y,int q,Sky a){apply_choices<0,one_bank>(x,y,q,a);}
void horizontal(int x,int y,int q,Sky a){apply_choices<1,one_horizontal>(x,y,q,a);}
void vertical(int x,int y,int q,Sky a){apply_choices<0,one_vertical>(x,y,q,a);}
~~~~~~

<a id="src-tilt-py"></a>
## tilt.py

[回到本节](README.md)

~~~~~~python

from tempo import *
rules['deck']=r'''
   if(day<=8){
      flags|=55+4096;
      key|=K(min(63,max(0,channel-780)/50))<<57;
   }else if(y>113&&x<174&&channel>1170){
      flags|=1+2+32+128;
      if(x<117&&channel>=1550)key|=K(min(63,max(0,channel-1560)/45))<<57;
   }
   if(x>=110&&x<171&&y>56&&y<=118){
      flags|=7+8+128;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }else if(x>=205&&y<152){
      flags|=2+128;
      if(y<=108)flags|=5;
   }
   if(y<=61){
      flags|=15+128;
      key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
'''
rules['grip']=r'''
   if(day<=9){
      flags|=55+4096;
      key|=K(min(63,max(0,channel-620)/57))<<57;
   }else if(y>126&&x<213&&channel>1250)flags|=7+32;
   if(y<91){
      flags|=7+128;
      if(x<194)key|=K(a.high?a.high:15+int(a.attack))<<57;
   }else if(y<142&&x<170&&x>=105){
      flags|=7+128;
      if(day>18&&channel>860)flags|=8;
   }
'''
def slim(before,n,write=False):
    key=before+'q'+str(n)
    b=crop(bounds/(before+'.bin'),n)
    p=bounds/(key+'.bin')
    if write:
        need(not p.exists(),'new depth')
        p.write_bytes(b)
    need(p.read_bytes()==b,'slice')
    return key
if __name__=='__main__':
    key,rule,prior,n=sys.argv[1:5];n=int(n)
    if len(sys.argv)>5:prior=slim(prior,n,True)
    turn(key,compile_spec('M',rule,n),prior)
~~~~~~

<a id="src-verify-shatter-py"></a>
## verify_shatter.py

[回到本节](README.md)

~~~~~~python

"""Standalone price for the crumbles between the R4 and R5 movers."""
from inspect_deck import *
from hoist import *
import argparse
import evidence
import raster
FILES='''forge.py choice.cc three.cc hall.py tempo.py tilt.py catch.py shoe.py ladder.py hoist.py
anvil.py inspect_deck.py play.py panel.py verify_shatter.py Boards.lean Shatter.lean
anvil-first.txt initial-reset.log verify-first.log panel.json pairs.json pairs.rows extra.json'''.split()
def parents():
    f=H/'certificate.json';z=cert('helix3')
    need(sh(f)=='b18832be2ff89b99ccea6b22311182c48cc159bc5c93363b32b6988a7d45d73a','Helix')
    for name,h in z['files'].items():need(sh(H/name)==h,'inherit '+name)
    need(z['parent']==precert(),'beam ancestry')
    need(Path(hall.__file__).resolve()==S/'hall.py','table')
    s=(E/'table.py').read_text(encoding='utf8')
    t=overlay(s,[("from optics import *","from forge import *"),
      ("timeout=289,certify=False):","timeout=286,certify=False,grid=paper):"),
      ("r.write_bytes(world(int(s.tag[0])).encode())","r.write_bytes(grid(s.tag).encode())"),
      ("dir=D","dir=S"),("log=D/", "log=S/")])
    need(t==load('hall.py'),'independent checker')
    src={k:sh(P/k/'certificate.json')for k in ['stride','beam3','reed','helix3','tumbler']}
    for k,h in src.items():
        if k!='helix3':need(cert('iris1')['parents'][k]==h,'antecedent')
    return src
def stages():
    cut=slim('b80',75)
    return [('reset',reset(),None),('a80',initial(80),None),('b80',compile_spec('M','wrist',80),'a80'),
            ('e75',suit('screen',75),cut),('f75',run('upland'),'e75'),('g75',run('chain'),'f75')]
def recheck(l,a,b,sanitizer=False):
    need(0<=a<b<=len(l),'range')
    with tempfile.TemporaryDirectory(dir=S)as tmp:
        p=Path(tmp)
        for k,s,prev in l[a:b]:
            inc=bounds/(prev+'.bin')if prev else None
            r=hall.ledger(bounds,k,s,inc,at=p,no_sanitize=not sanitizer)
            need(sh(p/(k+'.bin'))==sh(bounds/(k+'.bin'))==r['projection'],'joint projection')
def breakage(s):
    k,sch,_=s
    src=(bounds/(k+'.gz')).read_bytes()
    data=gzip.decompress(src)
    n=layers(data,sch.ticks)[-1]
    need(n[2]==75 and data[n[0]]==255,'colour')
    q=bytearray(data);q[n[0]]&=254
    tests=[('colour leak',q),('bits',data[:-1]),('extra bytes',data+b'\1')]
    out={}
    with tempfile.TemporaryDirectory(dir=S)as tmp:
        p=Path(tmp);f=p/'board';g=p/'bit'
        f.write_bytes(paper().encode())
        exe=compile(p,hall.reviewer(sch.source))
        for reason,z in tests:
            g.write_bytes(z)
            try:wsl(exe,f,str(sch.ticks),str(sch.mode),p/'t','-',g)
            except subprocess.CalledProcessError as ex:
                need(ex.returncode==4 and ex.stderr.strip()==reason,'colour check: '+ex.stderr[:56])
                out[reason]=ex.returncode
            else:raise ValueError('accepted '+reason)
    return out
def price(ink):
    p=cert('helix3')['bill']
    need(p['items']==[120,266,95,105,128]and p['first4']==386 and p['mid']==708 and
        p['lower']==2177 and p['west']==2213 and p['after9']==[755,791]and p['upper']==2887,'previous')
    need(ink['first']==[0,68,70,70,71,73],'calendars')
    direct=max(ink['first'])+40
    rec=62+28-2+40
    via=39+3*37-2
    terms=p['items'].copy();terms[3]=min(direct,rec,via)
    six=sum(terms);nine=six+p['mid']
    east,west=[nine+q for q in p['after9']]
    need((direct,rec,via,six,nine,east,west)==(113,128,148,722,1430,2185,2221)and
         west<cert('tumbler')['guard'],'composition')
    return dict(items=terms,thirdB=[direct,rec,via],first4=p['first4'],first5=sum(terms[:4]),
          first6=six,mid=p['mid'],first9=nine,segment=p['segment'],fork=[nine+t for t in p['segment']],
          after9=p['after9'],lower=east,west=west,upper=p['upper'],ms=17*east,westMs=17*west,
          gap=p['upper']-east,optimal=False)
def verify(write=False,films=False,motion=False,arcs=None,sanitize=False):
    par=parents()
    files={p:sh(S/p)for p in FILES}
    a=stages()
    files['courts/b80q75.bin']=sh(bounds/'b80q75.bin')
    if arcs:recheck(a,*arcs,sanitizer=sanitize)
    table=validate(bounds,a)
    for k,s,p in a:
        need(table['data'][k]['entry']['data']['roots']==([0,1,0]if k=='reset'else[75,75,50]),'roots')
    pro=dict(geometry=order(),lean=panes.proofs(False,S,'Boards.lean','Shatter'),faults=breakage(a[1]))
    control=S/'checked.json'
    if films or motion or write:keep(control,proof_calibration(a[-1][1],films or write),write)
    files[control.name]=sh(control)
    c=read(control)
    # 43 was the TOTAL, not the number failing on a permanently absent
    # plate. Identify the affected steps by the actual measured body.
    witness=read(S/'panel.json')[0]
    gone=[j for j,r in enumerate(witness)if 229<=r[37]<=259 and r[38]==152]
    solid=[j for j,r in enumerate(witness)if 229<=r[37]<=259 and r[38]>152 and r[3]<=170]
    need(len(gone)==37 and len(gone)+len(solid)==43 and
         c['fail']['absent']['lost']==gone and c['fail']['forced']['lost']==solid and
         c['fail']['forced']['day']==list(range(70,76)),'contrast')
    bill=price(table)
    y=S/'certificate.json'
    keep(y,dict(parents=par,files=files,logic=pro,closure=table,control=files['checked.json'],bill=bill,
         liveGameAdvanced=False,scope='3b only. Early equal calendar labels are not native witnesses.'),write)
    print('Shatter',bill['lower'],bill['west'],bill['gap'],table['checks'],table['survivors'],sh(y))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for x in ['films','write','motion','sanitize']:a.add_argument('--'+x,action='store_true')
    a.add_argument('--arcs',nargs=2,type=int)
    verify(**vars(a.parse_args()))
~~~~~~
