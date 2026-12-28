# summit6b · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Summit.lean](Summit.lean)

- [Cold.lean](#src-cold-lean)
- [liftgate.py](#src-liftgate-py)
- [lipB.py](#src-lipb-py)
- [pilot.py](#src-pilot-py)
- [rangeB.py](#src-rangeb-py)
- [stamps.py](#src-stamps-py)
- [verify_summit.py](#src-verify-summit-py)
- [wires.py](#src-wires-py)

<a id="src-cold-lean"></a>
## Cold.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Summit

theorem split (s w : Int) (start : s ≥ 107) (height : w ≥ s)
    (h : w ≤ s+2 → s+67 < 181) (k : w ≥ s+3 → w+64 < 181) :
    s ≤ 113 ∧ w ≤ 116 := by omega

theorem signed (t s w : Int) (a : t ≥ 101) (b : s ≥ t) (c : w ≥ s)
    (d : w ≤ 116) : 0 ≤ s-t ∧ s-t ≤ 15 ∧ w-t ≤ 15 := by omega

theorem cap (u n : Int) (v : u ≤ 1124) (m : n ≤ 16) :
    179 * (u+41*n) < 3200*100 := by omega

theorem noCar (r up : Int) (contact : r ≥ 101) (cold : up ≥ r+15) :
    up+67 ≥ 183 := by omega

theorem strip (n x : Int) (a : n ≤ 9) (z : x*1000 ≤ 1216000+4001*n) :
    x ≤ 1216+4*n ∧ x ≤ 1252 := by omega

theorem gift (n g : Int) (a : 0 ≤ n) (h : n ≤ 9)
    (b : 1211 ≤ g) (c : g ≤ 1216+4*n) :
    ∃ j : Int, 0 ≤ j ∧ j ≤ n ∧ j ≤ 9 ∧
      ((j = 0 ∧ g ≤ 1216) ∨ (0 < j ∧ 1217+4*(j-1) ≤ g ∧ g ≤ 1216+4*j)) := by
  by_cases l : g ≤ 1216
  · exact ⟨0, by omega⟩
  · exact ⟨(g-1213)/4, by omega⟩

theorem noLedge (days h : Int) (s : days ≤ 9) (p : h ≤ 1216+4*days) :
    h+11 < 1264 ∧ h < 1269 := by omega

theorem extra (t h : Int) (h0 : t ≥ 0)
    (move : Int) (w : move ≤ 240) (k : (h-t-1)*60000 ≤ 1001*move) :
    h ≤ t+5 ∧ 0 ≤ t := by omega

theorem upper (h : Int) (q : h ≤ 1376) : h+5 ≤ 1381 := by omega

theorem column (x y : Int) (atLeast : 341 ≤ x) (probe : x ≤ 650)
    (low : 1299 ≤ y) (high : y ≤ 1375) :
    2328 ≤ 1984+x+8 ∧ 1984+x+8 < 2648 ∧
    1276*2 < 2*y+6 ∧ 2*y+11 < 1456*2 := by omega

theorem dated (t u v j : Int) (start : t ≥ 107+j) (cost : j+u+min v 40 ≥ 74) :
    t+u+min v 40 ≥ 181 := by omega

theorem late (u v : Int) (h : u ≥ 54) (c : v ≥ 20) :
    u+min v 40 ≥ 74 := by omega

theorem combined (t u v : Int) (n : t+u+min v 40 ≥ 181) :
    t+u+80+min (v+328) 368 ≥ 589 := by omega

theorem pre (a b c : Int) (h : a ≥ 738) (k : b ≥ 148)
    (j : c ≥ min 589 593) : 1475 ≤ a+b+c := by omega

theorem chapter (n : Int) (h : n ≥ 1475) :
    n+755 ≥ 2230 ∧ n+791 ≥ 2266 := by omega

theorem fixed : 2230*17=37910 ∧ 2266*17=38522 ∧ 2887-2230=657 ∧ 2266<2357 := by decide
~~~~~~

<a id="src-liftgate-py"></a>
## liftgate.py

[回到本节](README.md)

~~~~~~python
"""Cold 6b beyond the last ascent to 1211. Supply late west releases on their own calendar."""
from pilot import *
import re
def insertClock(s,direct=True,west=True):
    # Reuse the former Rebound lease byte: no Rebound in this segment.
    s=overlay(s,[
      ('kick&=128;', ''),('if(kick&127)kick--;',''),
      ('185*YS);b.nojump();b.kick=11','185*YS);b.nojump();b.kick=11'),
      ('p.jump||p.high||p.half||(p.kick&127)', 'p.jump||p.high||p.half'),
      ('n==3150?p.half:(p.kick&127);','n==3150?p.half:0;'),
      ('for(int n:{105*YS,160*YS,3150,120*YS})','for(int n:{105*YS,160*YS,3150})'),
      ('            c.kick|=p.kick&128;','            c.kick=p.kick;'),
      ('a.high=14;a.kick=9;', 'a.high=14;a.kick=4;'),
      ('    if(y>205||x<28)return;', '''    if(y>205||x<28)return;
    if(a.kick)a.kick--;'''),
      ('day>4&&(levelId!=2', '!a.kick&&(levelId!=2'),
      ('day>4&&abs(b-x)>6', '!a.kick&&abs(b-x)>6'),
    ])
    # Let the retained upper bound be no narrower than the maximum lease.
    if not west:return s
    lo=s.index('void launch(){');end=s.index('#ifndef PROFILE',lo)
    launch=s[lo:end]
    if not direct:launch='void launch(){\n}\n'
    launch=inject(launch,'void launch(){','''void launch(){
    Sky extra{};extra.either();
    src->put(address(6,160,N,extra,0),extra,0);''')
    w=s[s.index('        Sky a{};a.either();',lo):end].rsplit('    }\n}',1)[0]
    w=re.sub(r'src->put\(address\(x,y,(\w),(\w),0\),\w,0\);',r'gift(\1,\2);',w)
    need(w.count('gift(')==12,'bands')
    # Delayed west records: offer both a complete update and a post-plan suffix.
    late='''
void westGift(){
    int j=day-1;
    if(j>11)return;
    int bottom=j?1217+4*(j-1):1211,top=min(1258,1216+4*j);
    for(int x=28;x<=33;x++)for(int h=bottom;h<=top;h++){
        int y=1416-h;
        if(rock(x,y))continue;
        auto gift=[&](int mode,Sky p){
            bank(x,y,mode,p);
            pose(x,y,mode,p);
            p.ground=1;pose(x,y,mode,p);
        };
'''+w+'''
    }
}
'''
    s=s[:lo]+launch+s[end:]
    s=inject(s,'void bank(int x,int y,int q,Sky b){','''void westGift();
void bank(int x,int y,int q,Sky b){
    if(x==6){
        if(day<=11)firstTab.put(address(x,y,q,b,1),b,parent);
        westGift();return;
    }''')
    s=inject(s,'void drive(){',late+'\nvoid drive(){')
    s=inject(s,'void horizontal(int x,int y,int q,Sky a){', '''void horizontal(int x,int y,int q,Sky a){
    if(x==6){lastTab.put(address(x,y,q,a,2),a,parent);return;}''')
    s=inject(s,'void vertical(int x,int f,int q,Sky a){', '''void vertical(int x,int f,int q,Sky a){
    if(x==6){if(permitted(x,f,q,a))dst->put(address(x,f,q,a,0),a,parent);return;}''')
    return s
def demand(n):
    # Largest j for which the quoted cold remainder is enough; 0 if none.
    clock=cert('arcade6')['movement']['clock']
    def price(h):
        dry=next(i for i,q in enumerate(clock)if q>=1000*(1451-h))
        return min(dry,34+int(h<=1322),40)
    return [max([j for j in range(1277,1379)if price(j)>=n-t]or[0])for t in range(n-20)]
def tariff(s,n,tar=None):
    table=demand(n) if tar is None else tar
    s=inject(s,'    terminal();\n    if(victory<0)', '''    static constexpr int cut[]={'''+','.join(map(str,table))+'''};
    int g=1416-y+5;
    gauge[8]=max(gauge[8],g);
    if(g<=cut[day])return;
    terminal();
    if(victory<0)''')
    s=inject(s,'    if(a.charged||m.floor)census(8,x);','')
    # If overshooting the target room is possible, abort rather than assign its price.
    s=inject(s,'    if(x+hi>=341&&p.edge[h0][1]>=341)early(341,y,q,a);', '''    if(x+hi>=341&&p.edge[h0][1]>=341){
        req(x+hi+5<=650,"possible overshoot");
        early(341,y,q,a);
    }''')
    return s
def bell(amount=74,kind='west',mode=64,key=None):
    sc=cold(amount-21,'direct',mode,key)
    s=insertClock(sc.source,kind!='west',kind!='main')
    return Scheme('6b-'+kind,sc.ticks,sc.mode,tariff(s,amount))
if __name__=='__main__':
    for kind in sys.argv[1:]:test('bill'+kind,bell(kind=kind))
~~~~~~

<a id="src-lipb-py"></a>
## lipB.py

[回到本节](README.md)

~~~~~~python
from rangeB import *
rules['priceB']=r'''
    if(x>=215||y<182){
        flags|=1+2+8+128+256;
        if(channel>1020)flags|=32;
        if(a.high)key|=K(a.high)<<58;
        if(day>12)flags|=16;
    }
'''
def priceB():
    return rangeB(rule='priceB')
if __name__=='__main__':storeB('lip',priceB(),'port',review=True)
~~~~~~

<a id="src-pilot-py"></a>
## pilot.py

[回到本节](README.md)

~~~~~~python
"""The last cold upward crossing of 1211 in 6b. No assumption on X speed."""
from pathlib import Path
import sys
COLD=Path(__file__).resolve().parent
sys.path.insert(0,str(COLD.parent/'tunnel6a'))
from vault import *
def coldGrid(tag=None):
    _,r,A,F=atlas()
    return '0\n'+'\n'.join(''.join('1' if (i,j)in F else '0'for i in range(245,307))
                         for j in range(-180,-141))+'\n'
def coldBody():
    s=contour().replace('405','341').replace('404','340')
    i=s.index('   if(x>=37&&x<=67')
    j=s.index('   return 310;',i)
    s=s[:i]+'''   if(x>=37&&x<=59)return 128;
    if(x>=173&&x<=195&&y<=110)return 88;
    if(x>=165&&x<=187)return 128;
 '''+s[j:]
    i=s.index('    if(y>=240||x<20)')
    j=s.index('    if(y<19)',i)
    s=s[:i]+'''    if(y>205||x<28)return;
    req(y>=6,"vertical margin");
'''+s[j:]
    a=s.index('    if(x>=99)census')
    b=s.index('    trans[2]++;',a)
    s=s[:a]+'''    if(x>=216)census(0,216-y);
    if(x>=232)census(1,216-y);
    if(x>=260)census(2,216-y);
    census(3,x);
    census(4,216-y);
    if(x>=224)census(5,x);
    if(x>=208&&a.charged)census(6,x);
    if(x>=218)census(7,a.r);
    if(a.charged||m.floor)census(8,x);
    census(9,int(a.r));
'''+s[b:]
    s=overlay(s,[
     ('if(x<14)return;', 'if(x<22)return;'), ('if(b<12)continue;', 'if(b<21)continue;'),
     ('if(x>=341){early(x,f,q,a);return;}', 'if(x>=341){early(x,f,q,a);return;}')])
    return s
def root(s,branch):
    g0,g1,x0,x1,prep={'direct':(1211,1215,2012,2324,False),'all':(1211,1258,2012,2017,True),
        'near':(1211,1225,2012,2017,True),'rim':(1211,1235,2012,2017,True)}[branch]
    s=inject(s,'    for(int x=44;x<=92;x++)for(int y=125;y<=129;y++){',
        f'''    for(int x={x0-1984};x<={x1-1984};x++)for(int y={1416-g1};y<={1416-g0};y++){{
        if(rock(x,y))continue;''')
    s=inject(s,'            b.vy(170*YS);','            b.u=170*YS;b.d=0;')
    if prep:
        s=inject(s,'    use(b);\n    auto &t=at(x,y);','''    use(b);
    if(day==1){
        pose(x,y,q,b);auto c=b;c.ground=1;pose(x,y,q,c);
    }
    auto &t=at(x,y);''')
    return s
def cold(n,kind='direct',mode=64,key=None):
    s=pressure(root(coldBody(),kind)).replace('333-x-6*n','341-x-6*n')
    s=clip(s)
    if key:s=pcode(s,key)
    return Scheme('6b-'+kind,n,mode,s)
coldset=COLD/'sets'
def storeB(tag,sc,past=None,gen=True,review=False):
    with tempfile.TemporaryDirectory(dir=COLD)as tmp:
        mask=coldset/(past+'.bin')if past else None
        return hall.ledger(coldset,tag,sc,mask,make=gen,review=review,at=None if gen else Path(tmp),
            certify=not gen and review,grid=coldGrid)
def test(tag,sc,past=None,history=True):
    f=COLD/(tag+'.out');need(not f.exists(),'unique')
    with tempfile.TemporaryDirectory(dir=COLD)as tmp:
        p=Path(tmp);m=p/'map';m.write_bytes(coldGrid().encode())
        t=time.time()
        try:y=wsl(compile(p,sc.source),m,str(sc.ticks),str(sc.mode),str(int(history)),'-',past or '-',timeout=265)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as e:
            log=COLD/('error'+str(time.time_ns())+'.log')
            log.write_text(str(e.stderr)+'\n'+str(e.stdout)+'\n'+str(e),encoding='utf8')
            print(log,str(e.stderr)[:230],str(e.stdout)[-123:]);raise
        f.write_bytes(y.encode())
        rows=[list(map(int,z.split()))for z in y.splitlines()if z[0].isdigit()]
        print(tag,round(time.time()-t,2),next((z for z in y.splitlines()if z.startswith('Goal')),'none'),rows[-1][:15],sum(z[1]for z in rows),flush=True)
        if history:peek(f)
if __name__=='__main__':
    for k in sys.argv[1:]:test(k,cold(47,k))
~~~~~~

<a id="src-rangeb-py"></a>
## rangeB.py

[回到本节](README.md)

~~~~~~python
"""A common grant for the real time interval on which the cold term can still be critical."""
from liftgate import *
def ports(sc,peak=3200):
    s=sc.source
    if 'void westGift()'in s:
        s=overlay(s,[
         ('if(j>11)return;', 'if(j>9)return;'),
         ('top=min(1258,1216+4*j)','top=min(1252,1216+4*j)'),
         ('for(int x=28;x<=33;x++)for(int h=bottom;','for(int x=28;x<=28;x++)for(int h=bottom;'),
         ('if(day<=11)firstTab.put(address(x,y,q,b,1)','if(day<=9)firstTab.put(address(x,y,q,b,1)'),
         ('            pose(x,y,mode,p);\n            p.ground=1;pose(x,y,mode,p);','')])
    s=s.replace('a.fresh(HI);a.grace=5;',f'a.fresh({peak}*XS);a.grace=5;')
    s=s.replace('a.wr[i]=a.wl[i]=HI;',f'a.wr[i]=a.wl[i]={peak}*XS;')
    return Scheme(sc.tag,sc.ticks,sc.mode,s)
def rangeB(n=74,kind='both',rule=None):
    return ports(bell(n,kind,key=rule))
if __name__=='__main__':test('corridor',rangeB())
~~~~~~

<a id="src-stamps-py"></a>
## stamps.py

[回到本节](README.md)

~~~~~~python
from wires import *
import taps
g=video.g
def loc(p):
    a=video.S.real(p);a[0]-=1984;a[1]+=1416
    return a
def films():
    w=g.sim.expand(g.ROW[8])
    start=read(video.game('6b'))['frame']-read(g.START)['frame']
    flow=g.sim.expand(g.join(g.ROW))
    need(w==flow[start:start+len(w)],'from opening')
    film=g.runs([dict(inputs=g.sim.compress(flow),time=True,stop_on_room=False,track=['ZipMover'])])[0]
    need(film['time']==2887*170000 and film['events'][-1][1:]==['cutscene','end_city'],'through')
    marks={k:(v[0],v[-1],any(p[1:]!=v[0][1:]for p in v)) for k,v in film['tracked'].items() if '@6b#'in k}
    need(len(marks)==2 and not any(u[2]for u in marks.values()),'no cars')
    times=[u//170000-1159 for u in film['times'][start-1:start+len(w)]]
    need(times[0]==0 and times[-1]==98,'time')
    choices=['','L','R','U','D','G','R,G','L,G','R,D','L,D','J','K','L,J','R,J','K,G','G,R,K','G,L,K','L,J,G',
          'R,G,J','J,K','L,X','R,Z','U,X','R,X','R,D,X','R,U,X','L,D,X','L,U,Z','R,J,X','R,J,Z','J,R,K,G']
    req=[];meta=[]
    for i,d in enumerate(times[1:]):
        if times[i]==d or d<3:continue
        for j,key in enumerate(dict.fromkeys([w[i]]+(choices if d>4 else []))):
            req.append(dict(inputs=g.sim.compress(w[:i]+[key]),player=True,rows='last',time=True))
            meta.append([i,d,j])
    rows={};block={};money=Counter();turns=[]
    for (i,d,j),task,q in zip(meta,req,video.bat('6b',req),strict=True):
        if q['stop']=='death':
            need(j>0,'death');money['death']+=1;continue
        need(q['stop']in ('room','done')and q['time']==d*170000,'timer')
        if q['stop']=='room':
            need(q['detail']=='6c','side')
            money['exit']+=1
        a=loc(q['player'])
        if not j:
            need(q['frames'][-1]==film['frames'][start+i],'simulation')
            rows[d]=a
        if d<=4:continue
        if a[1]>205:money['renew']+=1;continue
        if a[0]==28 and a[3]==a[4]==0 and a[1]>=158:
            money['westSuspect']+=1
            turns.append([i,d,j])
        signature=(d-4,0,*rows[d-1],*a)
        block.setdefault(signature,task['inputs'])
    need(rows[3][1]>205 and rows[4][1]<=205 and
          all(z[1]<=205 and z[0]>=28 for i,z in rows.items()if i>=4),'real frontier')
    return dict(full=list(rows.values()),pairs=list(map(list,block)),tapes=list(block.values()),hits=money,west=turns,
       marks=marks,anchors=[sh(p)for p in (g.EXE,g.MOVIE,g.START,video.game('6b'))])
def measure(sc,pairs,case,experiment='real'):
    # Check all physical ages. Never index demand[day] for a step past the price horizon.
    s=sc.source
    i=s.index('    static constexpr int cut[]')
    j=s.index('    terminal();',i)
    s=s[:i]+s[j:]
    p=video.probe_code(s)
    p=inject(p,'if(w.y<=EV){','if(w.x>=341){')
    if experiment=='mark':
        p=inject(p,'using namespace std;', 'using namespace std;\nunsigned long long excessive=0;')
        p=inject(p,'req(x+hi+5<=650,"possible overshoot");','if(x+hi+5>650)excessive++;')
        p=inject(p,'req(n>0&&file.eof(),"length");','req(n>0&&file.eof(),"length");cout<<"wide "<<excessive<<endl;')
    with tempfile.TemporaryDirectory(dir=COLD)as tmp:
        d=Path(tmp);m=d/'board';v=d/'posts'
        m.write_bytes(coldGrid().encode())
        v.write_bytes(''.join(' '.join(map(str,[i,*row]))+'\n'for i,row in enumerate(pairs)).encode())
        try:k=wsl(compile(d,p),m,v,str(sc.mode),'more')
        except subprocess.CalledProcessError as err:
            if experiment=='negative':
                need(err.returncode==4 and err.stderr.strip()=='possible overshoot','wrong reason')
                return dict(exit=err.returncode,reason=err.stderr.strip())
            path=COLD/('stop-'+str(time.time_ns())+'.json')
            keep(path,dict(name=case,source=p,status=err.returncode,output=err.stdout,error=err.stderr),True)
            print(path.name,err.stderr[:240]);raise
    need(experiment!='negative','must reject')
    ids=[int(x.split()[1])for x in k.splitlines() if x.startswith('miss ')]
    if case and ids:
        dest=COLD/('omit'+str(time.time_ns())+'.json')
        keep(dest,dict(name=case,rows=[pairs[i]for i in ids[:36]],ids=ids,report=k,src=p),True)
        print(dest.name,k[:366]);raise ValueError('unaccounted successor')
    if experiment=='mark':
        total=int(k.strip().splitlines()[-2].split()[1]);need(total>0,'negative evidence')
    else:total=0
    return dict(ids=ids,result=k.strip().splitlines()[-1],excess=total)
def enrich(rows):
    a=pad(rows)
    for i,p in enumerate(a):
        # 'kick' here is a grace counter for price cuts, not a physical boost.
        p[33]=max(0,5-p[0])
    return a
def package(play=False):
    stem=COLD/'upper.json'
    if play:keep(stem,films(),not stem.is_file())
    q=read(stem)
    need(q['anchors']==[sh(p)for p in (g.EXE,g.MOVIE,g.START,video.game('6b'))],'binding')
    p=enrich(q['pairs']);v={}
    v['negative']=measure(priceB(),p,'','negative')
    for label,sc in [('port',rangeB()),('lip',priceB())]:
        v[label]=measure(sc,p[::5],label)
        v[label+'Unbounded']=measure(sc,p,label+'-wide','mark')
    return dict(rows=len(q['pairs']),checks=v,hits=q['hits'])
if __name__=='__main__':print(package('--play'in sys.argv))
~~~~~~

<a id="src-verify-summit-py"></a>
## verify_summit.py

[回到本节](README.md)

~~~~~~python
"""Verify the warm-up cone and join it with the cold 6c price."""
from stamps import *
import argparse
def bond():
    b=cert('tunnel6a')
    p=sh(T6/'certificate.json')
    need(p=='2e981727cc5e53a0fa659348d65759741333a739a58747d2f50db2babcbae3a6','Tunnel')
    need(upstream.certify_parent()==b['parents'],'prior')
    for folder,v in ((T6,b['files']),(basea,b['closure']['pins'])):
        for k,u in v.items():need(sh(folder/k)==u,k)
    need(upstream.inspect_charge()==b['cuts']and upstream.broad()==b['margins'],'charges')
    return dict(tunnel6a=p,**b['parents'])
def chainB():return [('port',rangeB(),None),('lip',priceB(),'port')]
def clock_test():
    a=cert('arcade6');q=a['movement']['clock']
    z=[0]*12;seen=[]
    for i in range(len(q)):
        seen.append(max(z))
        z=[z[11],*[u+4001 for u in z[:10]],max(z[10],z[11])+3170]
    need(seen==q,'vertical array')
    # Invert independently for all possible actual heights.
    dry={}
    for j in range(1277,1379):
        t=next(i for i,u in enumerate(q)if u+j*1000>=1451000)
        dry[j]=min(t,34 if j>=1323 else 35)
    need(min(dry.values())==20 and max(dry.values())==35,'remainder')
    line=demand(74)
    for t,k in enumerate(line):
        for h,b in dry.items():need((b+t>=74)==(h<=k),'inverse')
    maxv=1124
    sample=[]
    for n in range(17):
        factor=148 if n<=12 else 179
        w=(factor*(maxv+41*n)+99)//100
        need(w<=3200,'range')
        sample.append(w)
    origins=[]
    for j in range(10):
        hi=1216+4*j
        need((1216000+4001*j)//1000==hi and hi<=1252,'height band')
        for h in range(1211,hi+1):
            k=next(s for s in range(10)if h<=1216+4*s)
            need(k<=j and (k==0 or h>=1217+4*(k-1)),'time advance')
            origins.append([j,h,k])
    return dict(heights=list(dry.values()),demand=line,velocity=sample,dates=origins)
def receipts():
    t=cert('tunnel6a');v=t['cuts']
    need(min(v['vertical'])==181 and v['arrival']==101 and v['earlyHigh']==107,'previous')
    terms=dict(future=v['envelope']['late'],reset=v['envelope']['load'],hot=min(v['vertical']),
                mover=101+15+67,lateCross=114+67,lateClamp=117+64,shifted=107+74)
    warm=min(terms.values())
    need(warm==181,'joint')
    paths=[warm+408,t['bill']['fromK'][1]]
    mid=t['bill']['toK']+min(paths);r=t['bill']['first6'];first=r+mid
    e,w=t['bill']['after9'];U=t['bill']['upper']
    L=first+e;W=first+w
    need((L,W,U)==(2230,2266,2887) and W<cert('tumbler')['guard']==2357,'guard')
    return dict(first6=r,toK=t['bill']['toK'],terms=terms,joint=warm,fromK=paths,mid=mid,first9=first,
        segment=t['bill']['segment'],fork=[first+l for l in t['bill']['segment']],
        after9=t['bill']['after9'],lower=L,west=W,upper=U,ms=17*L,westMs=17*W,gap=U-L,optimal=False)
def loadB(films):
    p=package(films)
    need(p['rows']==377 and p['hits']==dict(exit=21)and p['checks']['negative']==dict(
           exit=4,reason='possible overshoot'),'control')
    for tag,ex in [('port',350),('lip',441)]:
        v=p['checks']
        need(v[tag]==dict(ids=[],result='tested 377 miss 0 terminal 4',excess=0)and
          v[tag+'Unbounded']==dict(ids=[],result='tested 1885 miss 0 terminal 20',excess=ex),'probe')
    return p
def reviewB(l,r,san=False):
    need(0<=l<r<=2,'index')
    with tempfile.TemporaryDirectory(dir=COLD)as tmp:
        d=Path(tmp)
        for k,sc,prev in chainB()[l:r]:
            q=hall.ledger(coldset,k,sc,coldset/(prev+'.bin')if prev else None,
                         at=d,no_sanitize=not san,grid=coldGrid)
            need(q['projection']==sh(coldset/(k+'.bin'))==sh(d/(k+'.bin')),'transfer')
def verify(write=False,films=False,motion=False,arcs=None,sanitize=False):
    dest=COLD/'certificate.json';need(not write or not dest.exists(),'sealed')
    par=bond();geo=terrain()
    need(not geo['bad']and geo['sweep']==dict(free=68692,aboveWall=5320,entry=1085,
       overlap=850,snap=408,side=220)and geo['grid']==2112,'widths')
    n=clock_test()
    seq=chainB()
    for k,sc,b in seq:
        need(sc.ticks==53 and sc.mode==64 and
         ','.join(map(str,n['demand'])) in sc.source and
         'req(x+hi+5<=650,"possible overshoot");'in sc.source,'composition')
    if arcs:reviewB(*arcs,sanitize)
    tab=validate(coldset,seq)
    need(tab['first']==[37,0]and tab['survivors']==[1172541,0] and
        [z['entry']['data']['roots'][1]for z in tab['data'].values()]==[1085*75+1]*2,'clock end')
    if write or motion or films:keep(COLD/'support.json',loadB(write or films),write)
    logs=panes.proofs(False,COLD,'Cold.lean','Summit')
    files={k:sh(COLD/k)for k in ('pilot.py','liftgate.py','rangeB.py','lipB.py','stamps.py','wires.py',
        'verify_summit.py','Cold.lean','Summit.lean','upper.json','support.json','sample-first.log',
        'sample-second.log','width-first.json','wires-first.log')}
    bill=receipts()
    keep(dest,dict(parents=par,files=files,clock=n,geometry=geo,closure=tab,lean=logs,bill=bill,
         scope='K to first 9; cold last rise into 6b entry 1211 and west re-entry with payment.',liveGameAdvanced=False),write)
    print('Summit',bill['lower'],bill['west'],bill['gap'],tab['checks'],sh(dest))
if __name__=='__main__':
    q=argparse.ArgumentParser()
    for k in ('write','films','motion','sanitize'):q.add_argument('--'+k,action='store_true')
    q.add_argument('--arcs',type=int,nargs=2)
    verify(**vars(q.parse_args()))
~~~~~~

<a id="src-wires-py"></a>
## wires.py

[回到本节](README.md)

~~~~~~python
"""Checks independent of the 6b controller. Positive west coverage and geometric exit requirements."""
from lipB import *
import verify_tunnel as upstream
def terrain():
    _,r,A,Fg=atlas()
    room=r['6b']
    s=read(video.game('6b'))
    need(not room['triggers'] and not A['6b']['space'] and not A['6b']['underwater']and A['6b']['windPattern']=='None','room')
    need([room[q]for q in ('x','y','width','height')]==[2008,-1384,320,288],'bounds')
    e=s['solids'];grid=coldGrid().splitlines()
    need(e['origin']==[1976,-1416]and len(grid)==40 and len(grid[1])==62,'origin')
    count=0
    for j,row in enumerate(e['rows']):
        for i,val in enumerate(row):
            need((val=='1')==((i+247,-177+j)in Fg),'layout')
            if j<36:need(grid[j+4][i+2]==val,'cell')
            count+=1
    @lru_cache(None)
    def rock(x,g,h=6):
        return any((i,j)in Fg for i in range((x-4)//8,(x+3)//8+1)
                  for j in range((-g-h)//8,(-g-1)//8+1))
    actors={}
    for z in s['entities']:
        k=z['type'].split('.')[-1]
        if k not in ('ZipMover','JumpthruPlatform','Spikes'):continue
        v=z['f'];c=v['collider']
        need(v['Collidable'] and c['$col']=='Hitbox','posture')
        x,y=v['Position'];actors.setdefault(k,[]).append((x+c['pos'][0],-y-c['pos'][1],c['w'],c['h']))
    need(actors['JumpthruPlatform']==[(2032,1128,32,5),(2160,1328,16,5),(2152,1288,16,5),(2024,1288,16,5)],'ledges')
    need(actors['ZipMover']==[(2096,1152,32,16),(2216,1160,40,16)]and
         max(a[1]for a in actors['Spikes'])==1195,'low mechanisms')
    plates=[(x-3,x+w+3,t)for x,t,w,_ in actors['JumpthruPlatform'][1:]]
    def floor(x,g,h):
        return rock(x,g-1,h)or any(l<=x<=u and t==g for l,u,t in plates)
    n=Counter();bad={}
    def fail(k):
        n[k]+=1;bad.setdefault(k,[x,g,h])
    for x in range(2012,2325):
      for g in range(1211,1408):
       for h in (6,11):
        if rock(x,g,h):continue
        n['free']+=1
        if g<=1215 and h==6:n['entry']+=1
        if g>1370:
            if g<1392:fail('barrier')
            else:n['aboveWall']+=1
        if rock(x,g-1,h)!=rock(x,g-1,6):fail('base')
        if h==6 and floor(x,g,h)and rock(x,g,11):fail('duck')
        for l,u,t in plates:
            if not(l<=x<=u and t>g>t-5-h):continue
            n['overlap']+=1
            if rock(x,g+1,h):fail('boost')
            if g>=t-6:
                n['snap']+=1
                if any(rock(x,j,h)for j in range(g,t+1)):fail('align')
        if not floor(x,g,h):continue
        for d in (-1,1):
            for m in range(1,5):
                if floor(x+d*m,g,h):continue
                n['side']+=1
                if any(rock(x+d*i,g,h)for i in range(1,m+1)):fail('lip')
    west=[]
    for g in range(1211,1254):
        need(not rock(2012,g,11),'west')
        west.append(g)
    for x in range(2320,2330):
        for h in (6,11):
            v=[g for g in range(1206,1407)if not rock(x,g,h)]
            need(v==list(range(1304,1377-h)),'east')
    return dict(grid=count,actors=actors,sweep=n,bad=bad,release=[min(west),max(west)],game=sh(video.game('6b')))
if __name__=='__main__':print(terrain())
~~~~~~
