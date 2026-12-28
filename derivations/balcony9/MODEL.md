# balcony9 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Balcony.lean](Balcony.lean)

- [bal_attack.py](#src-bal-attack-py)
- [bal_await.py](#src-bal-await-py)
- [bal_collar.py](#src-bal-collar-py)
- [bal_complete.py](#src-bal-complete-py)
- [bal_core.py](#src-bal-core-py)
- [bal_eaves.py](#src-bal-eaves-py)
- [bal_edges.py](#src-bal-edges-py)
- [bal_fair.py](#src-bal-fair-py)
- [bal_gauge.py](#src-bal-gauge-py)
- [bal_hours.py](#src-bal-hours-py)
- [bal_keys.py](#src-bal-keys-py)
- [bal_low.py](#src-bal-low-py)
- [bal_mix.py](#src-bal-mix-py)
- [bal_over.py](#src-bal-over-py)
- [bal_price.py](#src-bal-price-py)
- [bal_rail.py](#src-bal-rail-py)
- [bal_recall.py](#src-bal-recall-py)
- [bal_register.py](#src-bal-register-py)
- [bal_rhythm.py](#src-bal-rhythm-py)
- [bal_rope.py](#src-bal-rope-py)
- [bal_stats.py](#src-bal-stats-py)
- [bal_submit.py](#src-bal-submit-py)
- [bal_table.py](#src-bal-table-py)
- [bal_trim.py](#src-bal-trim-py)
- [bal_twins.py](#src-bal-twins-py)
- [bal_weight.py](#src-bal-weight-py)
- [balcony.py](#src-balcony-py)
- [Steps.lean](#src-steps-lean)
- [verify_balcony.py](#src-verify-balcony-py)

<a id="src-bal-attack-py"></a>
## bal_attack.py

[回到本节](README.md)

~~~~~~python
"""Falsification controls for the numerical argument, not an alternative way
of generating a lower bound. The correct branch accepts without a target."""
from bal_twins import *
def attackB():
    def fault(exe,args):
        wire=args[4].read_bytes()
        rows=list(pagesH(wire));n,l,r=rows[-2]
        need(n>0 and len(rows)==46,'mask page')
        key=struct.unpack_from('<I',wire,l+4)[0]
        inv=exe.parent/'drop'
        inv.write_bytes(wire[:l]+struct.pack('<I',n-1)+wire[l+8:])
        args[4]=inv
        try:wsl(exe,*args,timeout=185)
        except subprocess.CalledProcessError as ex:
            need(ex.returncode==5 and ex.stderr.startswith('failed clearance 46 1 '),'mismatched rejection')
            return dict(job='f22',day=45,omitted=[key&511,key>>9&255,key>>17],labels=n,exit=5,stderr=ex.stderr.strip())
        raise ValueError('lost tail not detected')
    return receiptB('f22',callback=fault,recipe=programB)
def multiplyB(k):
    n,m,s,w,p=mixingB('x18'+k+'h.41.0.3588.1800.0.2059')
    code=redH(s)
    src=gzip.decompress((BA/(p+'.arm.gz')).read_bytes())
    rows=list(struct.iter_unpack('<iQ16h16B',src))
    need(max(x[2]for x in rows)==10360 and max(x[24]for x in rows)==10,'actual extremes')
    with tempfile.TemporaryDirectory(dir=BP)as dr:
        d=Path(dr);z=d/'grid';z.write_bytes(w.encode());(d/'grid.arm').write_bytes(src)
        exe=chan.hall.compile(d,code)
        try:wsl(exe,z,str(n),str(m),'0','-','-',timeout=200)
        except subprocess.CalledProcessError as ex:
            day={'V':41,'H':40}[k]
            need(ex.returncode==5 and ex.stderr.strip()==f'failed clearance {day} 0 1','control '+k)
            need(str(ex.stdout).startswith('Seeds 21802 '),'same transfer bank')
            return dict(day=day,stderr=ex.stderr.strip(),exit=5,code=digestH(code.encode()),labels=len(rows))
        raise ValueError('failed to reproduce lost correlation')
def ablationB(write=False):
    k=BAL/'probes.json'
    a=dict(player=twinsB(),remove=attackB(),mixed={x:multiplyB(x)for x in ('V','H')})
    keep(k,a,write)
    print(sh(k),a['remove'],a['mixed'])
    return a
if __name__=='__main__':ablationB('--write'in sys.argv)
~~~~~~

<a id="src-bal-await-py"></a>
## bal_await.py

[回到本节](README.md)

~~~~~~python
"""After the proven tail deadline, even a passenger holding a ClimbHop
reference may be translated. Give that motion to every surviving body;
a horizontal rope isn't a vertical impulse."""
from bal_weight import *
def waitB(s,n,limit):
    s=chan.inject(s,'    bool pocket=(chip||rider);',f'''    bool pocket=(rider&&day<={limit})||(chip&&day<=21&&g==2136)
                    ||(chip&&day<=18);
    if(chip)census(8,1+day);
    if(rider)census(9,1+day);''')
    s=chan.inject(s,'    census(8,x);census(9,max<int>(a.r,0));','')
    s=chan.inject(s,'        bank(X(k),Y(k),phase(k),b);',r'''        int x=X(k),y=Y(k);
        bank(x,y,phase(k),b);
        if(day>=RELATIVE){
            req(y<=90,"below the high price");
            b.moved=at(x,y).floor?7:1;
            b.freeX();
            for(int u=x+1;u<=min(x+4,at(x,y).edge[!b.i1][1]);u++){
                auto a=b;
                if(u>at(x,y).edge[1][1])a.leg=0;
                if(a.i1||a.leg)bank(u,y,phase(k),a);
            }
        }'''.replace('RELATIVE',str(limit+12)))
    return s
def awaitB(arg):
    q,n,m,x,v,f,h=arg.split('.')
    a,b,s,w,_=portB(arg)
    return a,b,waitB(s,a,int(q[1:3])),w,None
if __name__=='__main__':
    for t in sys.argv[1:]:testBB(t,awaitB)
~~~~~~

<a id="src-bal-collar-py"></a>
## bal_collar.py

[回到本节](README.md)

~~~~~~python
"""Conserve the vertical remainder when following the front. Unlike
MotionY, a direct MoveHExact or the extra carry is not permission to
reset that remainder. Clip surface checks only where local cells certify it."""
from bal_rope import *
def collarB(s):
    s=chan.inject(s,'    if(hit||poke)p.freeY();',r'''    bool down=poke&&p.r>0&&q!=F;
    if((hit&&y<=74)||down)p.freeY();
    if(!down&&(!hit||y>74))hi=y;''')
    # A real horizontal obstruction may reset the remainder, not produce
    # arbitrary fractional progress.
    s=chan.inject(s,'    if(hit||tow)p.freeX();',r'''    if(hit||tow){
        p.ax=max<int>(p.ax,Q/2);p.bx=max<int>(p.bx,Q/2);
    }''')
    return s
def tightenB(s):
    # fresh C: until the sixth subsequent player action vertical command
    # cannot accelerate upward/downward; release retains velocity.
    s=chan.inject(s,'heat,fuel,peg,moved,stub[12]','heat,fuel,peg,moved,grip,stub[11]')
    s=chan.inject(s,'    s.u=45*YS+2;s.d=80*YS+1;',r'''    s.grip=min(6,int(s.grip)+1);
    int accel=901;
    s.u=min(45*YS+2,max(0,int(v.u))+accel);
    s.d=min(80*YS+1,max(0,int(v.d))+accel);
    if(s.grip<6){
        s.u=min<int>(s.u,max(0,int(v.u)));
        // SlipCheck can still request +30 before the delay expires.
        s.d=min<int>(s.d,max(30*YS+1,int(v.d)));
    }''')
    s=chan.inject(s,'            prepare(pos,y-i,C,w);','            w.grip=0;prepare(pos,y-i,C,w);')
    s=chan.inject(s,'inlet=0;z.peg=0;','inlet=0;z.peg=0;z.grip=6;')
    return s
def smallB(arg):
    n,m,s,w,a=unitsB(arg)
    return n,m,tightenB(collarB(s)),w,a
def closerB(k):
    testBB(k,smallB)
if __name__=='__main__':
    for k in sys.argv[1:]:closerB(k)
~~~~~~

<a id="src-bal-complete-py"></a>
## bal_complete.py

[回到本节](README.md)

~~~~~~python
from bal_mix import *
def dropB():
    s=coldB('D','I')
    s=chan.inject(s,'if(x>=333||(false)){early(x,y,q,a);return;}', 'if(g<1908||x>=333){early(x,y,q,a);return;}')
    s=chan.inject(s,'    if(g+7+6*n<2040)return;','    (void)n;')
    return 11,0,s,tilesB(),None,None,None
def programB(k):
    if k=='down':return dropB()
    if k=='equal':return 33,0,screenUpperB(1),tilesB(),None,None,None
    if k=='sale':return (*registryB()[:4],None,None,None)
    if k=='head':
        n,m,s,w,a=realB('x18h.41.0.3588.1800.0.2059')
        return n,m,s,w,None,None,a
    return sourceB(k)
def jobsB():return [*lanesB(),'sale','head','down','equal']
if __name__=='__main__':executeB(sys.argv[1:],programB)
~~~~~~

<a id="src-bal-core-py"></a>
## bal_core.py

[回到本节](README.md)

~~~~~~python
"""One finite proof job per price or predecessor support.
The address order of the cold receipt is not a premise: sort by the
complete wire image (day, key and payload), never by visible position."""
from bal_hours import *
BA=BAL/'audit'
import functools
@functools.cache
def lanesB():
    # (fresh reachability, clamped mast, gate finance)
    tests={}
    def put(name,z,mask=None,prev=None,a=None):
        n,m,s,w,_=z
        tests[name]=(n,m,s,w,mask,prev,a)
    for a,n in [('I',58),('R',45)]:
        put('cold'+a,(n,0,slideB(coldB('C',a)),tilesB(),None))
    for j,q in enumerate(('static68','flank68','frame68')):
        put(q,unitsB(f'I.68.{j}.0.0.0'), q if j!=2 else None, (None,'static68','flank68')[j])
    for l,u in [(22,24),(25,27),(28,30),(31,34),(35,39),(40,46),(47,56),(57,58)]:
        b='I.68.0.0.'+str(l)+'.'+str(u)
        q='z'+str(l)
        put(q,unitsB(b),q if l<35 else None,None,'coldI')
        if l<35:
            g=b.replace('.0.0.','.1.0.')
            p='l'+str(l);w='f'+str(l)
            put(p,unitsB(g),p,q,'coldI')
            put(w,smallB(g),w,p,'coldI')
            t=g.replace('.1.0.','.2.0.')
            z=fairB(t)
            if l in (22,28):
                # first elapsed day to which the broad arm is liable is r=l+1.
                # Run through the whole support, but accept a relative price
                # of 68-l. The earliest starts require a separate obligation.
                b0=chan.inject(z[2],'if(x>=333||(false)){early(x,y,q,a);return;}',
                           'if(x>=333){if(day<stopAt)early(x,y,q,a);return;}')
                b0=chan.inject(b0,'if(t<origin||t>latest)continue;','if(t<=origin||t>latest)continue;')
                z=z[:2]+(b0,)+z[3:]
                put('focus'+str(l),fairB(t.rsplit('.',1)[0]+'.'+str(l)),None,w,'coldI')
            put('j'+str(l),z,None,w,'coldI')
    put('reset50',unitsB('R.50.0.0.0.0'))
    for l,u in [(17,24),(25,33),(34,40)]:
        put('r'+str(l),unitsB(f'R.50.0.0.{l}.{u}'),None,None,'coldR')
    for k,s in [('gauge',screenUpperB(1)),('pulse',highTollB(1))]:
        put(k,(31,0,s,tilesB(),None))
    return tests
def sourceB(q):
    return lanesB()[q]
def coldarchiveB(f):
    a=f.read_bytes()
    need(len(a)>0 and not len(a)%60,'wire')
    return b''.join(sorted(a[i:i+60] for i in range(0,len(a),60)))
def receiptB(q,write=False,compute=True,callback=None,seconds=511,recipe=sourceB):
    t0=time.monotonic()
    n,m,src,grid,tag,prev,arm=recipe(q)
    key=BA/(q+'.entry.json');BA.mkdir(exist_ok=True)
    need(not(write and key.exists()),'sealed '+q)
    code=redH(src)
    depositH(BA/(q+'.cpp'),code.encode(),write)
    locks={};dest=BA/(q+'.out')
    with tempfile.TemporaryDirectory(dir=BP)as temp:
        d=Path(temp);g=d/'grid';g.write_bytes(grid.encode())
        def unpack(k):
            if not k:return '-'
            p=BA/(k+'.gz');tmp=d/(k+'.mask')
            if write and k==q and not p.exists():
                p.write_bytes(gzip.compress((BP/(tag+'.bin')).read_bytes(),compresslevel=4,mtime=0))
            b=gzip.decompress(p.read_bytes());tmp.write_bytes(b)
            rows=list(pagesH(b))
            need(len(rows)==n and rows[-1][0]==0,'link '+k)
            locks[k]=[sh(p),sh(tmp),sum(t for t,_,_ in rows)]
            return tmp
        args=[g,str(n),str(m),'0',unpack(q if tag else None),unpack(prev)]
        feed=d/'grid.arm';wire=None
        if arm:
            b=gzip.decompress((BA/(arm+'.arm.gz')).read_bytes())
            feed.write_bytes(b);wire=[arm,len(b)//60,sh(feed)]
            need(wire==read(BA/(arm+'.entry.json'))['wire'],'seed match')
        try:
            if compute:
                a=chan.hall.compile(d,code)
                if callback:return callback(a,args)
                out=wsl(a,*args,timeout=seconds)
            else:out=dest.read_bytes().decode()
            if q in ('coldI','coldR','sale'):
                p=BA/(q+'.arm.gz')
                if compute:
                    b=coldarchiveB(feed)
                    if write and not p.exists():p.write_bytes(gzip.compress(b,compresslevel=5,mtime=0))
                    need(gzip.decompress(p.read_bytes())==b,'arm '+q)
                else:b=gzip.decompress(p.read_bytes())
                if write:
                    other='sale.arm'if q=='sale'else'coldC'+q[-1]+f'.{n}.0.arm'
                    need(coldarchiveB(BP/other)==b,'reversed roster')
                wire=[q,len(b)//60,digestH(b)]
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            f=BP/('reject-'+q+'-'+str(time.time_ns())+'.log')
            f.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(f.name,str(exc.stderr)[:252],str(exc.stdout)[-136:]);raise
    entry=decodeP(q,n,src,m,prev,locks,code,grid,out,bool(tag))
    if write and tag:
        old=stripH(tag,(BP/(tag+'.out')).read_text())
        need(old==stripH(q,out),'forward, reverse visit mismatch '+q)
    entry['wire']=wire
    depositH(dest,out.encode(),write)
    keep(key,entry,write)
    if compute:print(q,round(time.monotonic()-t0,2),entry['summary'],wire[:2] if wire else '',flush=True)
    return entry
def executeB(argv,recipe):
    task,*keys=argv
    need(task in ['test','mark','check']and keys,'arguments')
    for q in keys:receiptB(q,task=='mark',task!='check',recipe=recipe)
if __name__=='__main__':executeB(sys.argv[1:],sourceB)
~~~~~~

<a id="src-bal-eaves-py"></a>
## bal_eaves.py

[回到本节](README.md)

~~~~~~python
"""9b is static for ALL useful prefixes until an event in a small
western pocket. A path may use any amount of the motor and crumble on
the other side of this cut: we check only a necessary altitude on the
remainder, and ask if the cut itself could be early."""
from bal_submit import *
def screenB(s):
    s=between(s,'inline int boardAt','inline bool lip(',r'''inline int boardAt(int x,int y){
    if(x>=77&&x<=107)return 184;
    if(x>=117&&x<=147)return 136;
    if(x>=301&&x<=315&&y>=91)return 120;
    if(x>=277&&x<=307)return 64;
    if(x>=317&&x<=339&&y<=118)return 96;
    if(x>=317&&x<=331)return 136;
    return 310;
}
''')
    s=between(s,'inline bool sensor(','void settle(int x,int y,int q,Sky a){',
          'constexpr int roofB[]={'+','.join(map(str,cert('cam9')['barrier']['need']))+'};\n')
    # Stop on all final pocket contacts, including a dormant motor, not
    # when the predicted start time of its first actual displacement occurs.
    s=between(s,'    if(x>=405){early(x,y,q,a);return;}\n    if(y>=230)return;', '    trans[2]++;',r'''    if(x<36||x>348||y>233)return;
    int g=2224-y;
    int n=stopAt-day;
    int hi=x<=84?min(g+1,2126):g+1;
    if(n<=32&&max(hi,2041)<roofB[n])return;
    req(y>=6,"slab");
    auto&t=at(x,y);
    if(t.in[0])return;
    if(t.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(t.poison){if(a.u<=0)return;a.d=min(0,int(a.d));}
    bool event=g>=2187&&x>=284&&x<=300;
    bool pocket=g>=2088&&x<=84;
    if(event)census(0,g);
    if(pocket)census(1,g);
    if(x>=124&&g>=2075)census(2,g);
    if(x<=84&&g>=2088)census(3,x);
    if(x>=147&&x<=308&&g>=2110)census(4,g);
    if(x>=284&&x<=300&&g>=2150)census(5,g);
    if(x>=284&&x<=300&&g>=2160&&a.charged)census(6,g);
    if(x>=86)census(7,g);
    census(8,x);census(9,max<int>(a.r,0));
    if(event||pocket){early(x,y,q,a);return;}
    if(!permitted(x,y,q,a))return;
    K key=address(x,y,q,a,0);
''')
    s=su.overlay(s,[
     ('bool blank;int motor=88;','bool blank;int motor=48;'),
     ('    if(x>motor-4&&x<motor+28&&y>72&&y<112+h0)return true;',
      '    if((x>44&&x<76&&y>104&&y<136+h0)||(x>68&&x<84&&y>88&&y<96+h0))return true;'),
     ('        if(x>motor-4&&x<motor+28&&y==72)a.poison=true;','        if(x>44&&x<76&&y==104)a.poison=true;'),
     ('    req(x+lo>=9||p.edge[h0][0]>=9,"west frame");',''),
     ('if(k?b>=x+hi:b<=x+lo)continue;','if(k?b>=x+hi:b<=x+lo)continue;'),
     ('req(x>=10,"west sweep");','if(x<30||x>354)return;'),
     ('req(b>=10,"west collision");','if(b<30||b>354)continue;'),
     ('if(b>=405){early(405,y,q,a);continue;}',''),
     ('if(x+hi>=405&&p.edge[h0][1]>=405)early(405,y,q,a);',''),
     ('if(x>=405){early(x,y,q,a);return;}',''),
     ('if(x>=405){early(x,f,q,a);return;}',''),
     ('        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);',r'''        parent=i;inlet=k>>63;
        auto b=z.a;
        if(!b.fuel)b.heat=0;else b.fuel--;
        bank(X(k),Y(k),phase(k),b);''')])
    return s
def foreB(bound,capR,heat,port=2063,glo=2012):
    b=headsP('S',capR)
    b=chan.inject(b,'for(int c:{0,1}){','for(int c:{1}){')
    b=chan.inject(b,'for(int x=52;x<=364;x++)for(int y=145;y<=149;y++){',
      f'for(int x=36;x<={bound-3528};x++)for(int y={2224-port};y<={2224-glo};y++){{')
    b=chan.inject(b,'a.freeX();a.freeY();','a.zeroX();a.zeroY();')
    b=chan.inject(b,'a.grace=5;',f'a.grace=0;a.heat={250 if heat else 0};a.fuel={heat};')
    b=chan.inject(b,'a.kick=0;','a.kick=11;')
    b=chan.inject(b,'        src->put(address(x,y,F,a,0),a,0);','        if(x<=47)src->put(address(x,y,F,a,0),a,0);')
    b=chan.inject(b,'            b.mark=0;b.vx(0);b.zap();','            if(x>47)continue;\n            b.mark=0;b.vx(0);b.zap();')
    return b
def eavesB(bound=3610,capR=1500,heat=10,port=2063,glo=2012):
    b=foreB(bound,capR,heat,port,glo)
    s=screenB(heatB(coldB('D','R')))
    return between(s,'constexpr char entryType=','#ifndef PROFILE',b)
def eeB(arg):
    q,n,m,x,v,f,h=arg.split('.')
    n,m,x,v,f,h=map(int,(n,m,x,v,f,h))
    return n,m,eavesB(x,v,f,h),tile(3528,2224),None
def tryBB(task):
    k,arg,*label=task.split(':')
    return offerB(k,arg,*label,recipe=eeB)
if __name__=='__main__':
    for q in sys.argv[1:]:tryBB(q)
~~~~~~

<a id="src-bal-edges-py"></a>
## bal_edges.py

[回到本节](README.md)

~~~~~~python
"""Check the ranges, day conventions and scope of each attachment.
Recomputable proof runs in audit/. A digest never supplies a missing edge."""
from bal_table import *
def receiptsB():
    bag={i:receiptB(i,False,False,recipe=programB)for i in jobsB()}
    need(len(bag)==37,'complete set')
    deps={'flank68':'static68','frame68':'flank68'}
    for i in ('22','25','28','31'):
        deps['l'+i]='z'+i;deps['f'+i]='l'+i;deps['j'+i]='f'+i
    for i in ['22','28']:deps['focus'+i]='f'+i
    for name,r in bag.items():
        old=r['prior'];d=r['summary']
        need(deps.get(name)==old,'order '+name)
        if old:
            need(r['masks'][old]==bag[old]['masks'][old]and bag[old]['n']==r['n'],'previous tape')
        active=name in deps.values()
        need(active==bool(d['terminal'])==bool(d['support'])==bool(d['tainted'])==bool(d['red']),'membership '+name)
        need(d['terminal']<d['Cleared']and d['red']<=d['Cleared'],'integrity')
    return dict(rows=bag,total={p:sum(v['summary'][p]for v in bag.values())for p in bag['coldI']['summary']})
def dailyB(k):return stripH(k,(BA/(k+'.out')).read_text())
def daysB():
    def earliest(k,slot):
        return min(r[0]for r in dailyB(k)if r[slot+5])
    cover={}
    for root,bounds,targ,count,first,stop in [
        ('coldI',[(22,24),(25,27),(28,30),(31,34),(35,39),(40,46),(47,56),(57,58)],'z',101919,22,68),
        ('coldR',[(17,24),(25,33),(34,40)],'r',41217,17,50)]:
        mem=gzip.decompress((BA/(root+'.arm.gz')).read_bytes())
        rows=collections.Counter()
        for t,k,*a in struct.iter_unpack('<iQ16h16B',mem):
            x=k&511;y=k>>9&255;q=k>>17&15
            need((x in(84,116)and 72<y<=122 and(q==1 or q==0 and a[28]>=128)) or
                (84<x<116 and y==72),'row is at the body')
            rows[t]+=1
        need(earliest(root,0)==min(rows)==first and sum(rows.values())==count,'earliest')
        book=[]
        for a,b in bounds:
            name=targ+str(a)
            n=stop-a
            need(len(dailyB(name))==n and n<64 and sum(rows[t]for t in range(a,b+1))>0,'slots')
            book.append([a,b,n,earliest(name,4)+a if root=='coldI'else 0])
        need([i for l,h in bounds for i in range(l,h+1)]==list(range(first,stop-9)),'active range')
        need(max(rows)>=stop-10 and stop-10<=len(dailyB(root)),'last pressure')
        cover[root]=dict(observations=count,first=first,last=max(rows),cases=book)
    earliest0=earliest('coldI',4)
    active=[row[-1]for row in cover['coldI']['cases']]
    need(earliest0==43 and min(active)>=43,'last slot')
    # Low labels may be removed. Check the conditional assertion with
    # a separate monotone maximum, including intermediate board snaps.
    n0=n1=n2=0
    for a in range(1859,2075):
        g=a
        def passes(delay):
            return (a+7+6*delay>=2040 and max(a,1930)+10+5*delay>=2040
                    and (max(a,1930)>=2009 or delay>=6))
        for n in range(69):
            if g>=1966:
                need(a+7+6*n>=1966,'activation not lost')
                n0+=1
            if g>=2040:
                need(passes(n),'door not lost')
                n1+=1
            if n<=41 and g>=2019:
                need(a+7+6*(16+n)>=1966 and passes(26+n),'earliest slice retained')
                n2+=1
            g=max(g,2016 if g>=2014 else g)
            for h in (1928,2048):
                if g>=h-6:g=max(g,h)
            g+=5
    need(1859+7+6*26<2040 and all((n0,n1,n2)),'invalid absolute shortcut')
    need(len(dailyB('down'))==11 and len(dailyB('reset50'))==50 and len(dailyB('static68'))==68,'no double counting')
    return dict(arms=cover,firstGate=earliest0,cases=[n0,n1,n2])
def feesB():
    ring=dailyB('sale')
    def ceiling(rows):return [max(r[i]for r in rows)for i in range(5,15)]
    need(len(ring)==33 and ring==dailyB('equal'),'same deadline all layers')
    short=dailyB('gauge')
    need(len(short)==31 and ring[:28]==short[:28]and
        all(a[5:15]==b[5:15]for a,b in zip(ring,short)),'two deadlines')
    need([a[4]-b[4]for a,b in zip(ring[28:31],short[28:])]==[3023,20697,47121],
         'dated reserve, unconsumed horizon')
    z=ceiling(ring);early=ceiling(ring[:28]);middle=ceiling(ring[:31])
    need(z==[364,2059,11427,0,0,0,1,334,1,48]and middle[2]==10999,'boundary')
    need(min(r[0]for r in ring if r[5])==12,'lift expiration')
    for r in ring:
        if r[5]:
            need(r[5]+3224<=3588 and r[6]<=2059 and r[8:11]==[0,0,0] and
                r[12]+3224<=3575 and 2088-r[14]>=2040,'handoff limits')
    # Even the pre-paid contact multiplier on the rounded X leaves margin.
    need((middle[2]+3)*1201 < 2297*6000 and 3224+middle[0]<=3604,'exchange')
    tag=BA/'sale.arm.gz'
    book=gzip.decompress(tag.read_bytes());packets=list(struct.iter_unpack('<iQ16h16B',book))
    need(len(packets)==21802 and len({a[1] for a in packets})==len(packets),'cohorts')
    counts=[0]*10
    for d,k,*a in packets:
        x=k&511;y=k>>9&255;q=k>>17&15
        need(12<=d<=28 and 36<=x<=60 and 165<=y<=184 and q<10,'grid')
        need(a[4:8]==[1800]*4 and a[8:16]==[0]*8 and a[17]==0 and a[26]==1,'restoration')
        need(a[0]<=10360 and a[6+16]<=10 and a[2]<=14400 and a[3]<=14400,'classes')
        need(a[16]<=12 and a[16]==k>>38&15 and a[18]==k>>28&1,'clock and mark')
        need((a[28]&127)==0 and a[19]<=4 and (q!=0 or a[22]<=4),'rider predicates')
        counts[q]+=1
    need(counts==[7953,0,6,0,841,8178,3873,86,0,865],'movement classes')
    head=dailyB('head');br=cert('cam9')['barrier']['need']
    need(len(head)==41 and all(r[5]==r[6]==0 for r in head),'target and timely exposure')
    cheap=min(r[0]for r in head if r[14])
    need(cheap>18 and min((r[0]for r in head if r[13]),default=42)>21,'rider and chip clocks')
    need(cheap+10>=29 and min(br[:13])>=2135 and min(br[:10])>=2147,'release')
    need(all(br[i]>=br[i+1]for i in range(32))and max(2126,2133+1)<min(br[:13]),'horizontal phase opening')
    need([72-43,74-43,76-43]==[29,31,33],'coverage')
    # Cam's ceilings use outgoing N / all; these cases are all-control.
    direct=[[a,42 if a<=71 else 39 if a<=74 else 36]for a in range(69,77)]
    need(min(p+q for p,q in direct)==111 and all(
      p-43<=(28 if q==42 else 31 if q==39 else 33) for p,q in direct),'combined')
    return dict(saved=[early,middle,z],controller=counts,receipts=len(packets),first=cheap,direct=direct,
        high=ceiling(dailyB('pulse')),targets=[41,18,21])
if __name__=='__main__':print(receiptsB()['total']);print(daysB());print(feesB())
~~~~~~

<a id="src-bal-fair-py"></a>
## bal_fair.py

[回到本节](README.md)

~~~~~~python
"""Take a smaller chronological receipt without changing the support
that earlier, cheaper labels had to license."""
from bal_collar import *
def freshB(s):
    # First pressure at a side far from the roof can only have just
    # entered Climb. Static car and no earlier ClimbHop displacement.
    return chan.inject(s,'z.peg=0;z.grip=6;','z.peg=0;z.grip=(q==C&&y>=86)?0:6;')
def growB(s,t):
    if t<=1:return s
    return chan.inject(s,'    if(day<=6)key|=',r'''    if(y<=69&&x>=196){
        key|=K(a.heat>0)<<58;
        key|=K(a.peg>0)<<59;
        key|=K(bool(a.jump||a.half))<<60;
        key|=K(bool(a.refund))<<61;
    }
    if(day<=6)key|=''')
def fairB(arg):
    n,m,s,w,a=smallB(arg)
    t=int(arg.split('.')[2])
    return n,m,growB(freshB(s),t),w,a
def runItB(k):
    testBB(k,fairB)
if __name__=='__main__':
    for k in sys.argv[1:]:runItB(k)
~~~~~~

<a id="src-bal-gauge-py"></a>
## bal_gauge.py

[回到本节](README.md)

~~~~~~python
"""Geometry can remove the thermal resource itself. Start the clock on
the last rise into the east chimney, with unlimited old launch/deposits.
Where is the body at the first door?"""
from bal_recall import *
def sealB(s):
    # Track a raw deposit potentially trimmed in the current sweep until
    # the transition. The signed-bank reduction only licenses the next
    # wall-speed check in this room.
    old='for(auto &z:b.wr)z=min<int>(z,520*XS);'
    s=chan.inject(s,old,'''b.stub[0]=uint8_t((int(b.wr[0])+119)/120);'''+old)
    s=chan.inject(s,'    b.kick&=127;',r'''    b.stub[0]=0;
    b.kick&=127;''')
    return s
def dialB(s):
    return between(s,'    if(sensor(x,y,q,a))census(0,x);','    if(!permitted',r'''    K key=address(x,y,q,a,0);
    if(x>=333){
        census(0,x);
        census(1,g);
        census(2,max(int(a.r),int(a.l)));
        census(3,max(int(a.wr[0]),120*a.stub[0]));
        census(4,a.wl[0]);
        census(5,a.fuel+(a.heat>0));
        census(6,a.peg);
        if(q==F||belted(q))census(7,x);
        census(8,int(q!=N));
        census(9,2088-g);
        return;
    }
''')
def screenUpperB(style=0):
    s=dialB(sealB(decayB(echoesB(overB(dx=7,grip=13)))))
    if style==1:s=slimB(s)
    return s
def meterB(name,days,m,j):
    raw=trialsH(name,days,m,screenUpperB(j),hist=True,folder=BP,footprint=tilesB())
    a=[list(map(int,t.split()))for t in raw.splitlines()if t[:1].isdigit()]
    for d in [19,25,29,31,33,36,40]:
        if d<=days:print(d,[max(r[k]for r in a[:d])for k in range(5,15)])
if __name__=='__main__':
    for z in sys.argv[1:]:
        d,k,j=map(int,z.split('.'));meterB('meter'+z,d,k,j)
~~~~~~

<a id="src-bal-hours-py"></a>
## bal_hours.py

[回到本节](README.md)

~~~~~~python
"""No upper normal jump has a fourteen-read lease at this seam. Do not
hand its cost to every other phase on the same side."""
from bal_price import *
def hoursB(arg):
    n,m,s,w,_=awaitB(arg)
    s=chan.inject(s,'a.clk=12;a.jump=a.half=11;a.high=14;a.kick=11;',
                      'a.clk=12;a.jump=a.half=11;a.high=4;a.kick=0;a.attack=4;')
    s=chan.inject(s,'        a.clk=0;a.vy(0);','        a.high=10;a.clk=0;a.vy(0);')
    s=chan.inject(s,'        src->put(address(x,y,C,a,0),a,0);\n        a.mark=0;',
        '        a.high=10;src->put(address(x,y,C,a,0),a,0);\n        a.mark=0;')
    return n,m,s,w,None
if __name__=='__main__':
    for t in sys.argv[1:]:testBB(t,hoursB)
~~~~~~

<a id="src-bal-keys-py"></a>
## bal_keys.py

[回到本节](README.md)

~~~~~~python
"""What pays for handing a live wallbounce through the top of 8b?
First measure the two transfer languages separately."""
from bal_low import *
def shoulderB(s,atk):
    # R=any late, B=no pure U, K=fresh pure U. Mixed label X deliberately grants both.
    return chan.inject(s,'            a.mark=1;\n            src->put',dict(
      K='''            a.zap();a.refund=a.hop=0;
            a.mark=1;
            src->put''',
      B='''            a.attack=0;
            a.mark=1;
            src->put''',
      I='''            a.mark=1;
            src->put''')[atk])
def priceB(s,a):
    if a=='X':return s
    return shoulderB(s,a)
def dataB(arg):
    a,n,m=arg.split('.');k,r=a[:2];p=a[2:]
    s=coldB(k,'I'if r not in ('I','R')else r)
    if r!='R':s=priceB(s,r)
    return trialsH('keys'+arg,int(n),int(m),s,arms=k=='C',lens='b'in p,hist='h'in p,folder=BP,footprint=tilesB())
if __name__=='__main__':
    for t in sys.argv[1:]:dataB(t)
~~~~~~

<a id="src-bal-low-py"></a>
## bal_low.py

[回到本节](README.md)

~~~~~~python
"""The low shaft is not a source of arbitrary power on an early day.
At each body boundary where rider detection may fire, capture BOTH velocity
directions and all four storage ages BEFORE any asset is projected away."""
from balcony import *
import functools
@functools.cache
def tilesB():
    return tile(3224,2088,[(104,165,24,3),(128,173,48,3),(176,165,40,3),(216,173,24,3),(96,141,8,3)])
def doorsB(s):
    s=between(s,'inline int boardAt','inline bool lip(',r'''inline int boardAt(int x,int){
    if(x>=45&&x<=83)return 160;
    if(x>=197&&x<=227)return 40;
    return 310;
}
''')
    s=su.overlay(s,[('&&py!=168',''),
      ('        if(x>=61&&x<=99&&f>168&&f<=183)settleSnap(x,f,q,m);',''),
      ('m.poison||(x>=61&&x<=99&&y>=169&&y<=170)','m.poison'),
      ('if(x<14)return;','req(x>=10,"west sweep");'),('if(b<12)continue;','req(b>=10,"west collision");'),
      ('    int h0=h?11:6;', '''    int h0=h?11:6;
    if(x>motor-4&&x<motor+28&&y>72&&y<112+h0)return true;'''),
      ('bool blank;', 'bool blank;int motor=88;'),
      ('        a.floor=rock(x,y+1)||lip(x,y);','''        a.floor=rock(x,y+1)||lip(x,y);
        if(x>motor-4&&x<motor+28&&y==72)a.poison=true;''')])
    s=chan.inject(s,'    if(x+hi>=405','    req(x+lo>=9||p.edge[h0][0]>=9,"west frame");\n    if(x+hi>=405')
    s=between(s,'    if(y>=240||x<20)return;','    Meta &m=at(x,y);',r'''    if(y>=230)return;
    req(y>=6,"vertical margin");
    int g=2088-y;
''')
    s=chan.inject(nudgeP(s),'            if(abs(d)==5&&(s.r<-1||s.l<-1))continue;',r'''            if(s.u<=0)continue;
            if(abs(d)==5&&(s.r<-1||s.l<-1))continue;''')
    return freeP(s)
def launchB(s,recipe):
    s=between(s,"constexpr char entryType=","#ifndef PROFILE",r'''constexpr char entryType='RECIPE';
void launch(){
    bool v=entryType=='I';
    int y=v?175:160;
    for(int x=v?52:56;x<=(v?76:56);x++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        a.vx(0);a.clk=v?0:12;
        a.vy(v?105*YS:0);
        if(v){
            a.refund=12;a.hop=1;a.attack=a.extra=a.i2=18;
            a.jump=11;
            for(int i=0;i<4;i++)a.wr[i]=a.wl[i]=HI;
            a.mark=1;
            src->put(address(x,y,N,a,0),a,0);
            a.mark=0;
        }else{
            a.freeX();a.freeY();a.u=105*YS;a.d=240*YS;
            a.grace=5;a.jump=11;
        }
        src->put(address(x,y,N,a,0),a,0);
    }
}
'''.replace("RECIPE",recipe))
    s=chan.inject(s,'    b.refund=dec(b.refund);','''    b.refund=dec(b.refund);''')
    return s
def settleB(s,kind,recipe):
    s=chan.inject(s,'    if(b.refund)b.reverse(130*XS);',r'''    b.kick&=127;
    if((t.can1[0]||t.can1[1])&&b.d>=0&&!t.in[1]&&q==N)b.kick|=128;
    if(b.refund)b.reverse(130*XS);''')
    s=chan.inject(s,'void settle(int x,int y,int q,Sky a){',r'''inline bool sensor(int x,int y,int q,Sky a){
    bool side=q==C||(a.kick&128);
    return (side&&(x==84||x==116)&&y>72&&y<=122)||(y==72&&x>84&&x<116);
}
void settle(int x,int y,int q,Sky a){''')
    s=between(s,'    K key=address(x,y,q,a,0);','    trans[2]++;',r'''    if(SHAFT&&day==6){
        a.r=min<int>(a.r,240*XS+1);a.l=min<int>(a.l,240*XS+1);
        for(int j=0;j<4;j++){
            a.wr[j]=min<int>(a.wr[j],280*XS+2);
            a.wl[j]=min<int>(a.wl[j],280*XS+2);
        }
    }
    if(sensor(x,y,q,a))census(0,x);
    if(x>=77)census(1,x);
    if(x>=77&&a.charged)census(2,x);
    if(x>=196)census(3,g);
    if(x>=196&&g>=2019)census(4,x);
    if(x>220&&g>=2048)census(5,x);
    if(x>=196&&g>=2019&&a.charged)census(6,x);
    census(7,g);census(8,x);census(9,max<int>(a.r,0));
    K key=address(x,y,q,a,0);
    if(x>=333||(EVENT)){early(x,y,q,a);return;}
    if(!permitted(x,y,q,a))return;
    int n=stopAt-day;
    if(g+7+6*n<LEVEL)return;
'''.replace('EVENT',dict(M='sensor(x,y,q,a)',J='x>=196&&g>=2019',C='false',D='false')[kind]).replace('LEVEL',str(dict(M=1966,D=2040,C=1966,J=2019)[kind])).replace('SHAFT','true'if recipe=='I'else 'false'))
    return s
def sensorsB(s):
    # q may not be Normal after a slide. Trigger survives to actor slot.
    s=activationH(s)
    return chan.inject(s,'if(!((x>=325&&y==136)||(x==324&&y>136&&y<=178&&q<=C)))continue;','if(!sensor(x,y,q,z.a))continue;')
def coldB(k,recipe='I'):
    src=settleB(launchB(doorsB(stream().source),recipe),k,recipe)
    return sensorsB(src)if k=='C'else src
def testB(arg):
    a,n,m=arg.split('.');k,r=a[:2];p=a[2:]
    s=coldB(k,r)
    return trialsH('dry'+arg,int(n),int(m),s,arms=k=='C',lens='b'in p,hist='h'in p,folder=BP,footprint=tilesB())
if __name__=='__main__':
    for t in sys.argv[1:]:testB(t)
~~~~~~

<a id="src-bal-mix-py"></a>
## bal_mix.py

[回到本节](README.md)

~~~~~~python
"""Ablation: one booking or a Cartesian product? The table and camera
are identical. Change only the indicated resource on the receiving side."""
from bal_register import *
def mixingB(arg):
    n,m,s,w,p=realB(arg)
    clause=arg.split('.')[0].split('x')[1][2:-1]
    extra={
      'V':'z.r=10360;',
      'X':'z.r=10360;z.l=1953;',
      'O':'z.r=10360;z.l=10360;',
      'U':'z.u=max<int>(z.u,10213);z.d=14400;',
      'A':'z.r=10360;z.l=1953;z.u=max<int>(z.u,10213);z.d=14400;',
      'M':'z.r=10360;z.l=1953;z.high=10;z.attack=4;z.jump=11;z.half=11;z.refund=12;z.hop=1;',
      'H':'z.high=10;',
      'B':'z.r=10360;z.high=10;',
    }[clause]
    s=chan.inject(s,'inlet=0;\n        src->put','inlet=0;'+extra+'\n        src->put')
    return n,m,s,w,p
if __name__=='__main__':
    for a in sys.argv[1:]:
        testBB('mixed'+a+':x18'+a+'h.41.0.3588.1800.0.2059',mixingB)
~~~~~~

<a id="src-bal-over-py"></a>
## bal_over.py

[回到本节](README.md)

~~~~~~python
"""Last crossing of the 24-column shaft. It is NOT necessary to
enumerate prefixes, nor to know their X velocity for this calculation."""
from bal_trim import *
def overB(dx=0,charged=1,limit=5000,heat=250,grip=12,adv=5,wsr=5000):
    s=heatB(coldB('D','R'))
    s=chan.inject(s,'    if(y>=230)return;','    if(y>69||x<196)return;')
    b=headsP('S',limit)
    b=chan.inject(b,'for(int c:{0,1}){',f'for(int c:{{{charged}}}){{')
    b=chan.inject(b,'for(int x=52;x<=364;x++)for(int y=145;y<=149;y++){',
        f'for(int x=196;x<=220;x++)for(int y={70-adv};y<=69;y++){{')
    b=chan.inject(b,f'a.wr[i]=a.wl[i]={limit*6};',f'a.wr[i]=a.wl[i]={wsr*6};')
    b=chan.inject(b,'a.mark=0;\n        src->put(address(x,y,N',f'''a.mark=0;
        a.heat={heat};a.fuel=10;a.peg={grip};
        a.kick=11;
        src->put(address(x,y,N''')
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',b)
    s=chan.inject(s,'void drive(){',r'''void service(int x,int y,int q,Sky p){
    if(!p.fuel)p.heat=0;else p.fuel--;
    int d=p.peg?PEGVALUE:0;
    p.peg=dec(p.peg);p.moved=0;
    use(p);
    if(!d){bank(x,y,q,p);return;}
    bool gr=at(x,y).floor;
    p.freeX();p.moved=gr?7:1;
    for(int b=x;b<=min(x+d,at(x,y).edge[!p.i1][1]);b++){
        if(rock(b,y))break;
        Sky w=p;
        if(b>at(x,y).edge[1][1])w.leg=0;
        if(w.i1||w.leg)bank(b,y,q,w);
    }
}
void drive(){'''.replace('PEGVALUE',str(dx)))
    return chan.inject(s,'bank(X(k),Y(k),phase(k),','service(X(k),Y(k),phase(k),')
def tuneB(k):
    h,g,d,c,v,p,z=k.split('.')
    s=overB(int(d),int(c),int(v),int(p),12,5,int(v))
    if 'w' in h:s=decayB(s)
    if 'j' in h:s=upperB(s)
    return trialsH('over'+k,int(g),int(z),s,hist='h'in h,lens='b'in h,folder=BP,footprint=tilesB())
if __name__=='__main__':
    for a in sys.argv[1:]:tuneB(a)
~~~~~~

<a id="src-bal-price-py"></a>
## bal_price.py

[回到本节](README.md)

~~~~~~python
"""Instead of optimizing one stage alone, price the remaining days of
the high lease delivered to the next stock. The chronology is shared."""
from bal_await import *
def highTollB(style=1):
    s=screenUpperB(style)
    return between(s,'        census(0,x);','        return;\n    }\n    if(!permitted',r'''        census(0,x);
        census(1,a.high);
        if(q==N)census(2,a.high);
        if(a.high>3)census(3,max(int(a.r),int(a.l)));
        if(q<=C){
            census(4,a.jump);census(5,a.half);census(6,a.kick&127);
            if(a.high)census(7,max(int(a.r),int(a.l)));
        }
        census(8,a.attack);
        census(9,a.u);
''')
def relB():
    raw=trialsH('high31',31,0,highTollB(),hist=False,folder=BP,footprint=tilesB())
    print([l.split()[5:]for l in raw.splitlines()if l.startswith('22 ')])
def repackB(s):
    # Initial boosters: expose the high jump in its own valuation.
    s=chan.inject(s,'a.clk=12;a.jump=a.half=11;a.high=14;a.kick=11;',
       '''a.clk=12;a.jump=a.half=11;a.high=0;a.kick=0;''')
    s=chan.inject(s,'        a.mark=0;\n        src->put(address(x,y,N',r'''        {
            Sky p=a;
            p.fresh(910*XS);
            for(int j=0;j<4;j++)p.wr[j]=p.wl[j]=910*XS;
            p.high=14;
            for(int b:{N,C})for(int m:{0,1}){
                p.mark=m;src->put(address(x,y,b,p,0),p,0);
            }
        }
        a.mark=0;
        src->put(address(x,y,N''')
    # Need not have used a jump in any old dash. Leave it available.
    s=chan.inject(s,'        a.clk=0;a.vy(0);','        a.high=14;a.clk=0;a.vy(0);')
    return s
def previousB(arg):
    n,m,s,w,_=awaitB(arg)
    return n,m,repackB(s),w,None
if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='hero':relB()
        else:testBB(a,previousB)
~~~~~~

<a id="src-bal-rail-py"></a>
## bal_rail.py

[回到本节](README.md)

~~~~~~python
"""S_r observes the first rider AFTER P_r. The H mover is represented
as a solid on every slot, not a union of possible obstacles."""
from bal_keys import *
def railB(s,start,last):
    c=cert('switch9')['calendar']
    r=','.join(map(str,c['distance']))
    v=','.join(map(str,c['lift']))
    s=chan.inject(s,'bool blank;int motor=88;',f'''bool blank;int motor=88,former=88,press=0;
constexpr int origin={start},latest={last},pathB[]={{{r}}},ratesB[]={{{v}}};''')
    s=chan.inject(s,'    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){',r'''}
void updateRail(int d){
    req(d<=64,"no return trip");
    int age=clamp(d-8,0,30);
    former=motor; motor=88+pathB[age];
    press=d>38?0:ratesB[age];
    if(d>0&&motor==former)return;
    for(bool b:{false,true})for(int y=(d?64:0);y<=(d?131:H);y++)for(int x=4;x<W-3;x++){''')
    s=chan.inject(s,'        Meta &a=at(x,y);','        Meta &a=at(x,y);a=Meta{};')
    s=chan.inject(s,'    Tank u,v;src=&u;dst=&v;launch();','    updateRail(0);Tank u,v;src=&u;dst=&v;launch(string(argv[1])+".arm");')
    s=chan.inject(s,'        drive();','        updateRail(day);drive();')
    return s
def heatB(s):
    s=su.overlay(s,[('    void vx(int n)',r'''    uint8_t heat,fuel,peg,moved,stub[12];
    void vx(int n)'''),
        ('struct Triple{__m128i a,b,c;};','struct Triple{__m128i a,b,c,d;};'),
        ('_mm_max_epu8(v.c,w.c)}','_mm_max_epu8(v.c,w.c),_mm_max_epu8(v.d,w.d)}'),
        ('sizeof(Sky)==48','sizeof(Sky)==64'),('sizeof(Spot)==64','sizeof(Spot)==80'),
        ('void after(int x,int y,Sky p,int i,bool fromGrip=false){',r'''inline void thrust(Sky &a,bool hyper=false){
    if(a.heat)a.r=cap(a.r+(a.heat*XS*(hyper?5:4)+3)/4+1);
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    thrust(p,i==1);'''),
        ('        w.vy(0);w.zap();prepare(x,y,F,w);','        w.vy(0);w.zap();thrust(w);prepare(x,y,F,w);'),
        ('    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);',r'''    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    thrust(s);'''),
        ('    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;',r'''    s.u=120*YS;s.d=-120*YS;s.fresh(100*XS);s.hop=1;
    if((x==motor-4||x==motor+28)&&y>72&&y<=78)s.peg=13;''')])
    s=s.replace('array<uint64_t,6>','array<uint64_t,8>')
    need(s.count('z.vy(105*YS);z.jump=11;')==2,'neutral pair')
    s=s.replace('z.vy(105*YS);z.jump=11;','z.vy(105*YS);z.jump=11;thrust(z);')
    # Ground read before secondary carry. In case of carry select either
    # branch and preserve a possible grace/recharge at the old position.
    s=su.overlay(s,[
     ('    b.kick&=127;', '    b.kick&=127;'),
     ('            if(!t.floor||a.d<0||t.poison)continue;',r'''            if((!t.floor&&!a.moved)||a.d<0)continue;'''),
     ('            if(!t.poison&&b.clk>=6)a.charged=1;',r'''            if((!t.poison||a.moved)&&b.clk>=6)a.charged=1;'''),
     ('            if(t.floor&&a.u<=0)continue;','            if(t.floor&&a.u<=0&&!a.moved)continue;')])
    return s
def warmB(s):
    return between(s,'constexpr char entryType=','#ifndef PROFILE',r'''void launch(string path){
    ifstream f(path,ios::binary);req(f.good(),"priming");
    unsigned count=0;
    int t;K key;Sky z{};
    while(f.read((char*)&t,4)){
        f.read((char*)&key,8);f.read((char*)&z,48);req(f.good(),"wire");
        if(t<origin||t>latest)continue;
        int x=X(key),y=Y(key),q=phase(key);
        req(sensor(x,y,q,z),"pressure");
        use(z);req(!rock(x,y),"pose");
        inlet=0;z.peg=13;
        src->put(address(x,y,q,z,0),z,0);count++;
    }
    req(f.eof()&&count,"nonempty arm");
    cout<<"Seeds "<<count<<" "<<src->z.size()<<endl;
}
''')
def transportB(s):
    s=chan.inject(s,'void drive(){',r'''void service(int x,int y,int q,Sky p){
    use(p);
    if(!p.fuel)p.heat=0;else p.fuel--;
    bool tow=p.peg;p.peg=dec(p.peg);p.moved=0;
    int dx=motor-former;
    bool slide=q==C||(p.kick&128);
    bool hit=dx>0&&y>=72&&y<=122&&(
        (x>=former+28&&x<=motor+28)||
        (y==72&&x>former-4&&x<former+28)||
        (x==former-4&&slide));
    bool poke=dx>0&&x>motor-4&&x<motor+28&&y>=72&&y<=122;
    if(!hit&&!poke&&!(tow&&dx)){
        if(rock(x,y))return;
        if(rock(x,y,1))p.leg=0;
        if(p.i1||p.leg)bank(x,y,q,p);
        return;
    }
    if(hit){p.heat=max<int>(p.heat,press);p.fuel=9;}
    int direct=hit?dx:0;
    int lo=(hit&&y<=74)?72:y;
    int hi=y+(poke?2:0)+(hit&&y<=74?2:0);
    if(hit||poke)p.freeY();
    if(hit||tow)p.freeX();
    if(hit&&y<=74)p.i1=1;
    for(int t=lo;t<=hi;t++)for(int j=x;j<=x+direct+(tow?dx:0);j++){
        if(rock(j,t))continue;
        Sky a=p;
        if(rock(j,t,1))a.leg=0;
        if(!a.leg&&!a.i1)continue;
        if(tow&&dx&&j>x)a.moved=1;
        bank(j,t,q,a);
    }
}
void drive(){''')
    return chan.inject(s,'bank(X(k),Y(k),phase(k),','service(X(k),Y(k),phase(k),')
def dynamicB(start,last):
    s=coldB('D','R')
    return transportB(warmB(heatB(railB(s,start,last))))
def pricingB(arg,parser=dynamicB,prefix='rail',file=None):
    import shutil
    opts,n,m,k,l=arg.split('.');k,l,n,m=map(int,(k,l,n,m))
    dat=file or BP/('dryC'+('I.56'if opts[0]=='I'else 'R.45')+'.0.arm')
    def copy(t):
        shutil.copyfile(dat,t/'grid.arm')
    return trialsH(prefix+arg,n-k,m,parser(k,l),lens='b'in opts,hist='h'in opts,folder=BP,footprint=tilesB(),extra=copy)
if __name__=='__main__':
    for a in sys.argv[1:]:pricingB(a)
~~~~~~

<a id="src-bal-recall-py"></a>
## bal_recall.py

[回到本节](README.md)

~~~~~~python
"""Integrate the directional deposit guard into the hero line.
The cut pays at the end of the HORIZONTAL sweep; no claim that a
stored speed is spatial displacement if the wall blocks that sweep."""
from bal_fair import *
from bal_over import overB
def echoesB(s):
    # Don't cross the portal with a bank inherited from the opposite
    # strong main heading. This happens BEFORE the vertical grant.
    s=chan.inject(s, '        if((mode&8192)&&d&&!a.refund){', r'''        if(d<-6)b.drop(1);
        if(d>11)b.drop(-1);
        if((mode&8192)&&d&&!a.refund){''')
    # A blocked ray with large displacement has the same lower
    # speed bound, including the pixel ran into (but not consumed).
    return chan.inject(s,'            if(day>500&&abs(b-x)>6)v.drop(k?-1:1);',r'''            if(!k&&b-x< -6)v.drop(1);
            if(k&&b-x>11)v.drop(-1);''')
def slimB(s):
    # Split sign class in the last shaft. Every interval retains BOTH
    # small and large active ages, attack, inventory and grace.
    return chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(day<=6)key|=K(inlet)<<63;
    if(x>=196){
        key|=K(bool(a.wr[0]))<<32;
        key|=K(bool(a.wl[0]))<<33;
        key|=K(bool(a.r>=1500))<<34;
        key|=K(a.r<0?2:a.l<0?1:0)<<30;
        key|=K(a.d>=0&&a.u>0)<<47;
    }''')
def runoverB(v):
    h,n,m,d,c,t=v.split('.')
    s=echoesB(overB(dx=int(d),charged=int(c),heat=int(t)))
    if 'w'in h:s=decayB(s)
    if 's'in h:s=slimB(s)
    if 'x'in h:s=chan.inject(s,'if(x>=333||(false)){early(x,y,q,a);return;}',r'''if(x>=333){
        census(0,x);
        if(x>387||a.r>=HI||a.wr[0]>=HI||a.l>=HI||a.wl[0]>=HI)early(x,y,q,a);
        return;
    }''')
    return trialsH('rec'+v,int(n),int(m),s,hist=True,folder=BP,footprint=tilesB())
if __name__=='__main__':
    for k in sys.argv[1:]:runoverB(k)
~~~~~~

<a id="src-bal-register-py"></a>
## bal_register.py

[回到本节](README.md)

~~~~~~python
"""A price-labelled interface. We do not give every input a synthetic
1700 speed while in a shallow upward diagonal. One row must cover the
complete bundle delivered in one sweep, including angle and age."""
from bal_rhythm import *
def catalogB(src,cut):
    s=chan.inject(src,'void settle(int x,int y,int q,Sky a){',r'''struct TabB{int day;Sky cap;};
unordered_map<K,TabB> books;
void sendB(string path){
    ofstream file(path,ios::binary);
    for(auto &p:books){
        auto& a=p.second;
        file.write((char*)&a.day,4);
        file.write((char*)&p.first,8);
        file.write((char*)&a.cap,48);
    }
    req(!books.empty()&&file.good(),"books");
}
void postB(int x,int y,int q,Sky a){
    if(day>HANDLED)return;
    req(!a.heat&&!a.stub[0]&&!a.wr[0]&&!a.wl[0],"expired");
    req(x>=333&&x<=375&&y>=25&&y<=60,"portal");
    req(a.r<HI&&a.l<HI&&a.u<=14400,"finite");
    x=max(36,x-304);
    y+=136;
    a.r=cap(a.r+3);a.l=cap(a.l+3);
    a.u=min<int>(14400,a.u+30);a.d=min<int>(14400,a.d+30);
    a.zeroX();a.zeroY();a.either();a.zap();
    a.kick&=127;a.charged=1;a.grace=0;
    K k=address(x,y,q,a,0)|(K(a.high)<<58)|(K(a.clk)<<38)|(K(a.attack>0)<<48);
    auto [it,b]=books.emplace(k,TabB{day,a});
    if(!b){
        req(it->second.day<=day,"day order");
        auto &z=it->second.cap;
        req(z.mark==a.mark&&z.clk==a.clk,"fixed age");
        z.join(a);
    }
}
void settle(int x,int y,int q,Sky a){'''.replace('HANDLED',str(cut)))
    s=chan.inject(s,'        census(0,x);','        postB(x,y,q,a);census(0,x);')
    s=chan.inject(s,'    if(recordArcs)finishArcs','    sendB(string(argv[1])+".arm");\n    if(recordArcs)finishArcs')
    if '#include <unordered_map>'not in s:s='#include <unordered_map>\n'+s
    return s
def registryB(days=33,cut=28):
    return days,0,catalogB(screenUpperB(1),cut),tilesB(),None
def priceTrialB():
    n,m,s,w,_=registryB()
    return trialsH('sale',n,m,s,arms=True,hist=False,folder=BP,footprint=w)
def readPageB(s):
    # A fresh lever is supplied by the transition. Every X,Y remainder
    # is zero, but a booked direction cannot be silently replaced.
    s=between(s,'constexpr char entryType=','#ifndef PROFILE',r'''void launch(string path){
    ifstream f(path,ios::binary);req(f.good(),"priming");
    unsigned count=0;
    int t;K key;Sky z{};
    while(f.read((char*)&t,4)){
        f.read((char*)&key,8);f.read((char*)&z,48);req(f.good(),"wire");
        req(t>=1&&t<=28&&z.charged&&z.ax==1800&&z.ay==1800,"ticket");
        int x=X(key),y=Y(key),q=phase(key);
        req(x>=36&&x<=71&&y>=161&&y<=196,"reservation");
        use(z);req(!rock(x,y),"terrain");
        inlet=0;
        src->put(address(x,y,q,z,0),z,0);count++;
    }
    req(f.eof()&&count,"passengers");
    cout<<"Seeds "<<count<<" "<<src->z.size()<<endl;
}
''')
    return chan.inject(s,'Tank u,v;src=&u;dst=&v;launch();','Tank u,v;src=&u;dst=&v;launch(string(argv[1])+".arm");')
def realB(arg):
    n,m,s,w,_=rhythmB(arg)
    return n,m,readPageB(s),w,'sale'
if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='source':priceTrialB()
        else:testBB(a,realB)
~~~~~~

<a id="src-bal-rhythm-py"></a>
## bal_rhythm.py

[回到本节](README.md)

~~~~~~python
"""A wallbounce opportunity cannot renew the length of a fast motion
which originated a quite different way."""
from bal_core import *
def rhythmB(arg):
    q=arg.split('.')[0]
    n,m,s,w,a=hoursB(arg)
    s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    key|=K(a.high)<<58;
    if(day<=6)key|=K(inlet)<<63;''')
    if 'v'in q:
        s=chan.inject(s,'    key|=K(a.high)<<58;', r'''    key|=K(a.high)<<58;
    if(y<=158){
        key|=K(bool(a.attack))<<48;
        key|=K(min(6,(a.clk+1)/2))<<49;
        key|=K(a.d>=0&&a.u>0)<<47;
    }''')
    return n,m,s,w,a
if __name__=='__main__':
    for z in sys.argv[1:]:testBB(z,rhythmB)
~~~~~~

<a id="src-bal-rope-py"></a>
## bal_rope.py

[回到本节](README.md)

~~~~~~python
"""Candidate first-contact obligation in 9b. Restrict the buyer to a
genuine pressure opportunity instead of flagging the entire western area."""
from bal_eaves import *
def facesB(s):
    return chan.inject(s,'    bool pocket=g>=2088&&x<=84;',r'''    bool wall=q==C||(q==N&&(a.kick&128));
    bool rider=(x>44&&x<76&&g==2120)||(wall&&(x==44||x==76)&&g>=2078&&g<2120);
    bool chip=(x>68&&x<84&&g==2136)||(x>=68&&x<=84&&g>=2118&&g<=2136&&q==C);
    bool pocket=(chip||rider);''')
def portB(arg):
    q,n,m,x,v,f,h=arg.split('.');more='s'in q
    n,m,x,v,f,h=map(int,(n,m,x,v,f,h))
    s=facesB(eavesB(x,v,f,h))
    if more:s=tierB(s,1)
    return n,m,s,tile(3528,2224),None
def testBB(task,fn=portB):
    k,arg,*label=task.split(':')
    return offerB(k,arg,*label,recipe=fn)
if __name__=='__main__':
    for q in sys.argv[1:]:testBB(q)
~~~~~~

<a id="src-bal-stats-py"></a>
## bal_stats.py

[回到本节](README.md)

~~~~~~python
from bal_trim import *
import struct,collections
def bookB(file):
    g=collections.defaultdict(list)
    for t,k,*r in struct.iter_unpack('<iQ16h16B',file.read_bytes()):
        g[t].append((k&511,k>>9&255,k>>17&15,(k>>21)&1,*r))
    return g
def marksB(rows):
    return [min(x[1]for x in rows),max(x[4]for x in rows)//6,max(x[12]for x in rows)//6,len(rows)]if rows else []
def scansB(f):
    for d,q in list(bookB(f).items())[:21]:
        print(d,*(marksB([r for r in q if r[0]==x and r[3]==c])for x in [84,116]for c in [0,1]),min([r[0]for r in q if 84<r[0]<116] or [0]))
if __name__=='__main__':scansB(BP/'coldCI.56.0.arm')
~~~~~~

<a id="src-bal-submit-py"></a>
## bal_submit.py

[回到本节](README.md)

~~~~~~python
"""Price each danger directly. The first candidate masks are generated via full
backwards provenance, but no mask is trusted as a proof on its own."""
from bal_stats import *
import shutil
def firstpressB(s):
    s=chan.inject(s,'inlet=0;z.peg=13;','inlet=0;z.peg=0;')
    return s
def tierB(s,depth=0):
    # cap code would not be justified at an arbitrary stage; the first
    # tier retains the literal red-clipping convention only on a free sweep
    v=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',r'''    if(day<=6)key|=K(inlet)<<63;
    if(LAY>=1&&y<=90){
        key|=K(a.d>=0)<<47;
        key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
        key|=K(a.r<0?2:a.l<0?1:0)<<30;
    }
    if(LAY>=2){
        key|=K(min(11,int(a.clk)))<<38;
        key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
        key|=K(a.i1+2*a.leg)<<55;
    }'''.replace('LAY',str(depth)))
    return v
def targetB(s,passage=0):
    if passage:s=chan.inject(s,'    if(x>=333||(false)){early(x,y,q,a);return;}',f'''    if(x>=333){{
        if(day<={passage}||x>{passage+400})early(x,y,q,a);
        return;
    }}''')
    return s
def flightB(k,r,idx=0):
    z=firstpressB(squeezeB(dynamicB(k,r),True))
    return tierB(orderB(z,10),idx)
def unitsB(arg):
    v,n,i,m,l,u=arg.split('.')
    i,n,m,l,u=map(int,(i,n,m,l,u))
    a=v[0]
    if l==0:
        t=slideB(coldB('D',a))
        t=chan.inject(decayB(t),'if(d<0&&!rock(j-1,y,!(!b.leg)))','if(day>10&&d<0&&!rock(j-1,y,!(!b.leg)))')
        s=tierB(orderB(t,10),i)
    else:s=flightB(l,u,i)
    return n-l,m,s,tilesB(),('coldC'+('I.56.0'if a=='I'else 'R.45.0') if l else None)
def offerB(tag,arg,prev=None,recipe=unitsB,flags=()):
    n,m,s,w,a=recipe(arg)
    def copy(t):
        if a:shutil.copyfile(BP/(a+'.arm'),t/'grid.arm')
    return trialsH(tag,n,m,s,lens=arg.split('.')[0].endswith('b'),hist=arg.split('.')[0].endswith('h'),
            prior=BP/(prev+'.bin')if prev else None,folder=BP,footprint=w,extra=copy,flags=flags)
def billB(x):
    tag,arg,*prev=x.split(':')
    offerB(tag,arg,*prev)
if __name__=='__main__':
    for q in sys.argv[1:]:billB(q)
~~~~~~

<a id="src-bal-table-py"></a>
## bal_table.py

[回到本节](README.md)

~~~~~~python
"""The price paid by a state is a lower bound, not its displayed date.
All these checks are independent of the proposed specific winning film."""
from bal_attack import *
def headB():
    need(sh(PORT/'certificate.json')=='c02c0d124d878620b173325086370f7c288313bc69e688080b6d926cc6b68c08','Portico predecessor')
    p=cert('portico6')
    need(p['bill']==totalsP()['bill']and p['bill']['lower']==2408,'lineage')
    return p
def parentB():
    p=headB();c=cert('cam9')
    for j,v in p['files'].items():need(sh(PORT/j)==v,'predecessor drift '+j)
    a=cert('shuttle10')
    need(sh(P/'cam9'/'certificate.json')=='2e95f7d237d4336be221d9448889d21639cd8edcfe2b9bab5518ee0484a2c271','Cam')
    need(sh(P/'shuttle10'/'certificate.json')=='ff695717fecdf4232914d07a39dccb3963936e978c8a92ad08ffec20dbaa0523','Shuttle')
    need(a['gates']==first9(),'unchanged paths')
    labels=['switch9','alcove9','lock12','gantry','bubblegate','spindle','hem']
    refs={}
    for k in labels:
        x=sh(P/k/'certificate.json')
        need(c['parents'][k]==x,k)
        refs[k]=x
    for k in ['switch9','alcove9','cam9']:
        for j,h in cert(k)['files'].items():need(sh(P/k/j)==h,'chapter '+k+' '+j)
    for k in ['switch9','cam9']:
        for n,v,*j in cert(k)['sources']:
            need(sh(KB/(n+'.cs'))==v,'source '+n)
    prior=sh(P/'flintlock'/'certificate.json')
    need(prior=='170c3872399bf962db40c3d366d9ad517088171bafe07de6bf689edac5b80633'and cert('flintlock')['goal']==2886,'horizon')
    for k in ('cam9','shuttle10','portico6','gantry12a','flintlock'):refs[k]=sh(P/k/'certificate.json')
    return refs
def spaceB():
    # Static body fit, not a test of reachability.
    need(border('9')==(3244,3556,1908,2088)and border('9b')==(3564,3876,2012,2192),'chambers')
    def rows(key):
        return [[u['type'],u['x'],-u['y'],u.get('width'),u.get('height')]for u in city[key]['entities']]
    need(rows('9')==[
      ['jumpThru',3272,1928,32,None],['spikesUp',3328,1920,24,None],
      ['spikesUp',3352,1912,48,None],['zipMover',3312,2016,24,40],
      ['spikesUp',3312,2016,24,None],['spikesUp',3400,1920,40,None],
      ['jumpThru',3424,2048,24,None],['spikesUp',3440,1912,24,None],
      ['strawberry',3488,1984,None,None],['spikesUp',3320,1944,8,None]],'chamber 9')
    r=rows('9b')
    need(sorted(j[1:4]for j in r if j[0]=='jumpThru')==sorted([[3608,2040,24],[3648,2088,24],[3832,2104,8],
      [3808,2160,24],[3848,2128,16],[3848,2088,8]]),'supports')
    need(len(r)==12 and sorted(x[0] for x in r if x[0]!='jumpThru')==
      ['checkpoint','crumbleBlock','spikesLeft','spikesUp','strawberry','zipMover']and
      ['zipMover',3576,2120,24,32]in r and ['crumbleBlock',3600,2136,8,None]in r,'chamber 9b')
    for k,d in [('9',[3448,-2016]),('9b',[3640,-2120])]:
        need(case(k,'zipMover')[0]['nodes']==[d],'path')
    need(not city['9']['triggers'] and [u['type'] for u in city['9b']['triggers']]==['changeRespawnTrigger']*2,'events')
    need(city['9b']['spawns']==[[3608,-2040],[3608,-2176],[3824,-2160],[3872,-2128]],'respawn')
    for v in (6,11):
        for h in range(2019,2024):
            need([x for x in range(3420,3557)if atW(x,h,v)]==list(range(3420,3445)),'first slice')
    need(not any(atW(x,h) for h in range(2019,2089) for x in range(3389,3420)),'divider')
    need(not any(atW(x,h) for h in range(2089,2101)for x in range(3244,3557)),'lid')
    need(all(not atW(x,g)for x in range(3244,3557)for g in range(2075,2089)),'outer roof')
    # If a C is in contact with the lower flank it could not have been
    # climbing an adjacent static wall in the same column.
    need(all(atW(x,g,11)for x in [3307,3308,3309,3339,3340,3341]for g in range(1963,2004)),'isolated sides')
    for x,sup in ((3243,range(1860,2089)),(3557,range(1875,2089))):
        f=[y for y in sup if atW(x,y)]
        if x<3300:need(not f,'west clay')
        else:need(f==list(range(2040,2059)),'exit')
    sx=cert('switch9')['calendar']
    deltas=[0]+[i-b for i,b in zip(sx['distance'][1:],sx['distance'])]
    need(deltas[23]==6 and sx['increment'][23]==7 and max(deltas)==7,'actual car')
    need(len(sx['placements'])==85 and [max(deltas[:i+1])for i in range(31)]==sx['increment'] and
       max(sx['increment'])==7 and sx['distance'][:3]==[0,0,1],'calendar')
    top=cert('cam9')['timing']['motion']
    m=[p[1]for p in top];need(len(top)==31 and all(t[1]==t[2]for t in top)and m[:4]==[0,0,0,1]and m[30]==64
       and max(v-u for u,v in zip(m,m[1:]))==4,'side calendar')
    return dict(shaft=[3420,3444,2019,2023],act=sx['distance'],secondary=m,peg=len(sx['placements']),
                rideGrid=digestH(tilesB().encode()),targetGrid=digestH(tile(3528,2224).encode()))
def pathB():
    # Always preserve the prices of route words, including every way to
    # reach 11z early. No two independent segment records are concatenated.
    x=headB()
    b=x['bill'];initial=b['first9']
    pri=cert('cam9')['receivers']
    need([pri[i][:5]for i in [4,6]]==[[38,3604,2059,2300,293],[35,3868,2063,32767,3109]],'older receiver')
    a=cert('shuttle10');orders=a['gates']
    need(orders==first9()and a['firstEntry']==a['allReturns']==199,'guarded E')
    # T capped at the last case of each interval.
    tick9,rest=69,51
    raw=[tick9+42,72+39,75+36]
    bReset=[tick9+26+18,tick9+3+26+14,77+26+8]
    left=[26+rest+36-2,52+rest+8]
    rate=min(raw+bReset+left)
    need(min(raw)==111 and min(bReset)==111 and min(left)==111 and rate==111,'tariffs')
    sides=min(tick9,rest+26)-2
    charges=[rate+80,181+12-2,40+sides+111,40+sides+111,40+sides+148,222]
    paths=[v+(199 if k in ('direct','cold') else 174)for v,(k,_) in zip(charges,orders['charges'],strict=True)]
    need(paths==[390,390,392,392,429,396],'graph')
    need([v-u for u,v in zip(a['through11'],paths)]==[14,10,14,14,14,0],'no double credit')
    table=[q.copy()for q in x['arms']]
    need(table[0]==[849,925,1030,1048,1050,1229,1032]and
        [v-376 for v in table[0][:3]]==[473,549,654],'first arm')
    table[0][:3]=[v+min(paths)-376 for v in table[0][:3]]
    after=[min(k)for k in table]
    lo,west=[initial+v for v in after]
    need([initial,lo,west]==[1559,2422,2490]and west<=2886,'cost domain')
    new=[[u,v,p+14*int(u=='9'),t,h-14*int(u=='9')]for u,v,p,t,h in x['official']]
    need([sum(a[i]for a in new)for i in (2,3,4)]==[lo,2887,465],'aligned')
    fees=[min(charges),b['segment'][1]]
    bill=dict(b,segment=fees,fork=[initial+v for v in fees],after9=after,lower=lo,west=west,ms=17*lo,westMs=17*west,gap=b['upper']-lo)
    return dict(raw=raw,resetB=bReset,reset9=left,local=rate,word=orders,prices=charges,through11=paths,
             arms=table,bill=bill,official=new)
if __name__=='__main__':
    print(parentB());print(spaceB());print(pathB()['bill'])
~~~~~~

<a id="src-bal-trim-py"></a>
## bal_trim.py

[回到本节](README.md)

~~~~~~python
"""Keep the actual support check at its old location. A horizontal
translation via the ClimbHop reference isn't on its own a ground."""
from bal_rail import *
def pegB(s):
    c=cert('switch9')['calendar']; L=[]
    for d in c['distance']:
        choices=sorted((x-3224,y+2088)for p,b,x,y,h in c['placements'] if d==p)
        if choices:L.append('(motor=='+str(88+d)+'&&('+'||'.join('(x==%d&&y==%d)'%(x,f)for x,f in choices)+'))')
    s=chan.inject(s,'if((x==motor-4||x==motor+28)&&y>72&&y<=78)s.peg=13;',
        'if((x==motor-4||x==motor+28)&&('+'||'.join(L)+'))s.peg=13;')
    s=chan.inject(s,'if(tow&&dx&&j>x)a.moved=1;',r'''if(tow&&dx&&j>x){
            a.moved=1;
            for(int t0=x;t0<=min(j,x+direct);t0++){
                if(!at(t0,t).floor)continue;
                a.moved|=2;
                if(!at(t0,t).poison)a.moved|=4;
            }
        }''')
    s=su.overlay(s,[('(!t.floor&&!a.moved)','(!t.floor&&!(a.moved&2))'),('(!t.poison||a.moved)','(!t.poison||(a.moved&4))'),
      ('if(rock(x,y,1))p.leg=0;', 'if(rock(x,y,1))p.leg=0;')])
    return s
def slideB(s):
    return chan.inject(s,'bool side=q==C||(a.kick&128);','bool side=q==C||(q==N&&(a.kick&128));')
def decayB(s,raw=False):
    phrase='        swept(j,y,q,b);'
    return chan.inject(s,phrase, r'''        if(d<0&&!rock(j-1,y,!(!b.leg))){
            for(auto &z:b.wr)z=min<int>(z,520*XS);
        }
'''+phrase)
def upperB(s):
    # A surviving super-wall-jump lease keeps its own velocity ceiling.
    return chan.inject(s,'    if(sensor(x,y,q,a))census(0,x);',r'''    if(a.high>0&&q==N){
        a.r=min<int>(a.r,900*XS);
        a.l=min<int>(a.l,900*XS);
    }
    if(sensor(x,y,q,a))census(0,x);''')
def squeezeB(s,hot):
    if hot:s=pegB(s)
    return slideB(decayB(s))
def orderB(s,limit=7):
    return chan.inject(s,'    if(g+7+6*n<2040)return;',r'''    if(x<221){
        // first ascent to a supported band. Overhead up to 6 for
        // headroom and secondary motion.
        int ceiling=max(g,1930);
        if(ceiling<2009 && n<6)return;
        if(ceiling+ALLOWANCE+5*n<2040)return;
    }
    if(g+7+6*n<2040)return;'''.replace('ALLOWANCE',str(limit)))
def pilotB(arg):
    opt,n,m,*ij=arg.split('.')
    armd='I.56.0'if opt[0]=='I'else 'R.45.0'
    if not ij:
        return trialsH('coldC'+arg,int(n),int(m),slideB(coldB('C',opt)),arms=True,folder=BP,footprint=tilesB())
    return pricingB(arg,lambda i,j:orderB(squeezeB(dynamicB(i,j),True),10),'trim',BP/('coldC'+armd+'.arm'))
if __name__=='__main__':
    for a in sys.argv[1:]:pilotB(a)
~~~~~~

<a id="src-bal-twins-py"></a>
## bal_twins.py

[回到本节](README.md)

~~~~~~python
"""Negative control for state quotienting. Real button words from the
same actual recorded chapter-start state, including a strict fee variant."""
from bal_complete import *
def twinsB():
    h=g.join(g.ROW[:13],enter_after_last=True)
    p=len(g.sim.expand(h))
    w=g.ROW[13]
    need(p==1981 and w[11]=='18,L,G,J','reference prefix')
    e=w[:11]+['1,L,G,D,J'];a=w[:11]+['1,L,G,J']
    b=w[:5]+['1,P,N','1,C','9']+a[5:]
    q=['8,L,G,K']
    s=['3,L,G,K','6,L,G']+w[12:]+['5,R,Z','2,R,J','19,R']
    u=['17,L,G,J']+w[12:]
    labels=[('early',e),('control',a),('delayed',b)]
    asks=[v for _,v in labels]
    asks.extend(v+q for _,v in labels)
    asks.extend(v+q+s for _,v in labels)
    asks.extend([e+q+s+['8,R'],e+u,w,g.ROW[13]+['40,R']+g.ROW[14]])
    records=g.runs([dict(inputs=h+v,time=True,player=True,stop_on_room=False,track=['ZipMover'])for v in asks])
    local=list(m.bat('9',[dict(inputs=v,time=True,player=True,track=['ZipMover'])for v in asks[:-1]]))
    need(len(records)==13 and len(local)==12,'all probes')
    def fee(t):return t['times'][-1]//170000
    def seat(r):return r['tracked']['Celeste.ZipMover@9#4']
    for i,t in enumerate(records):
        need(t['ok'] and t['stop']=='done' and t['times'][p-1]==1837*170000,'continuous motion')
        need(len(t['frames'])==p+len(g.sim.expand(asks[i])),'raw budget')
        if i!=12:
            need(t['frames'][p:]==local[i]['frames']and
              t['times'][p:]==[j+1837*170000 for j in local[i]['times']],'same suffix at genuine checkpoint')
            need(seat(t)[40:]==seat(local[i]),'same mover')
        need(not any(x[1] in ['death','restart','unsupported']for x in t['events']),'no trick')
    need([r['player']['climbTriggerDir'] for r in records[:3]]==[0,-1,-1],'trigger already observed')
    need(records[0]['frames']==records[1]['frames']and
      records[3]['frames']==records[4]['frames'] and
      [r['frames'][-1] [1:]for r in records[3:6]].count(records[3]['frames'][-1][1:])==3,'body copy')
    need(len(records[3]['player'])==143 and
       records[3]['player']==records[4]['player']==records[5]['player'],'entire player view')
    players=records[3]['player'];pose=records[3]['frames'][-1][1:]
    need(all(y[1:]==[3312,-2016] for r in records[3:6] for y in seat(r)),'parked in both')
    need([fee(t) for t in records[3:6]]==[1886,1886,1897],'fee')
    need([z[1]for z in records[5]['events'][-2:]]==['pause','unpause'],'real pause word')
    z,r,d=records[6:9]
    need([fee(j)for j in [z,r,d,records[9]]]==[1954,1951,1962,1962],'different freezes')
    def change(z):return next(i+1 for i,v in enumerate(seat(z)[40:])if v[1]!=3312)
    need([change(j)for j in [z,r,d]]==[79,53,64],'movement schedule')
    def crossed(z):
        return bool(z['transitioning']and z['events'][-1][1:]==['room','9b'])
    need(not crossed(z)and crossed(r)and crossed(d)and not crossed(records[9])
        and not crossed(records[10])and crossed(records[11]),'contrast')
    need(all(records[j]['room']=='9'and not records[j]['transitioning']for j in (6,9,10)),'no early exit')
    true=records[12]
    need(h+asks[-1]==g.join(g.ROW[:15])and fee(true)==2032 and true['events'][-1][1:]==['room','10a'],'official')
    entry=true['frames'][p+136][1:]
    need(entry==[3564,-2044,654,90,'Normal',1,0],'side rounding')
    r0,_=traceT('9b')
    need(true['frames'][p+137:]==r0['frames']and r0['time']==64*170000,'new chamber')
    trip=cert('switch9')['calendar']['distance']
    rr=local[11]
    ax=seat(rr)
    # Trigger at 41, displacement at 50. Compare the integer curve on
    # the first of the actual player action frames at every cost.
    z0=[]
    for j,(t,line)in enumerate(zip(rr['times'],ax,strict=True)):
        a0=t//170000
        if t==0 or j and rr['times'][j-1]==t:continue
        need(line[1:]==[3312+trip[max(0,min(30,a0-48))],-2016],f'price phase {a0}')
        z0.append(line[1])
    need(len(z0)==91,'all first actor slots')
    need([v['stop']for v in local[6:]]==['done','room','room','done','done','room'],'independent stop')
    k=p+52
    need(r['frames'][:k]==z['frames'][:k] and z['frames'][k]!=r['frames'][k],'first observation difference')
    return dict(initial=sh(Path(g.START)),commonRaw=p,word=h,labels=labels,afterTrigger=q,post=s,
        official=[entry,z0],alternate=u,extra=['8,R'],rawAfterSeal=len(g.sim.expand(s)),plate=pose,stamina=players['Stamina'],
        fullCount=len(players),actorHash=digestH(json.dumps(players,sort_keys=True,separators=(',',':')).encode()),
        equal=[fee(t)for t in records[3:6]],triggers=[0,-1,-1],firstPhysical=[change(t)for t in [z,r,d]],
        endpoints=[[fee(t),crossed(t),t['frames'][-1][1:]]for t in records[6:12]],
        east=[v[1:]for v in r['frames'][k:k+3]],west=[v[1:]for v in z['frames'][k:k+3]])
if __name__=='__main__':
    z=twinsB();print(z['fullCount'],z['actorHash'],z['endpoints'][:4])
~~~~~~

<a id="src-bal-weight-py"></a>
## bal_weight.py

[回到本节](README.md)

~~~~~~python
"""We do not require that the actor never touches the suspended car
or the chip, only that it cannot be changed in time to matter."""
from bal_gauge import *
def calendarB(s,limit):
    s=chan.inject(s,'    bool pocket=(chip||rider);',r'''    bool hook=q==C&&(x==44||x==76)&&g>=2115&&g<=2119;
    bool pocket=((chip||rider)&&day<=LIMIT)||(hook&&n>=15);
    if(chip||rider)census(8,1+day);
    if(hook)census(9,1+day);'''.replace('LIMIT',str(limit)))
    return chan.inject(s,'    census(8,x);census(9,max<int>(a.r,0));','')
def obligationB(arg):
    q,n,m,x,v,f,h=arg.split('.')
    a,b,s,w,_=portB(arg)
    k=int(q[1:3])
    return a,b,calendarB(s,k),w,None
if __name__=='__main__':
    for t in sys.argv[1:]:testBB(t,obligationB)
~~~~~~

<a id="src-balcony-py"></a>
## balcony.py

[回到本节](README.md)

~~~~~~python
from pathlib import Path
import sys
BAL=Path(__file__).resolve().parent
# Import long predecessor chains in stages. No recursion-limit change.
sys.path.insert(0,str(BAL.parent/'wash6b'))
import verify_wash
sys.path.insert(0,str(BAL.parent/'portico6'))
from verify_portico import *
BP=BAL/'tmp'
BP.mkdir(exist_ok=True)
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 2000000
namespace Balcony

/- Sufficient inequality on an abstract cut. Coverage and terminal
   acceptance are hypotheses: these lemmas are not a C# semantics. -/
theorem handover {X : Type} (eligible : X → Nat → Prop)
    (endings : X → Nat → Prop) (T : Nat)
    (covers : ∀ x t, eligible x t → ∃ d, d ≤ t ∧ ∀ n, endings x n → T ≤ d+n)
    (x : X) (t n : Nat) (p : eligible x t) (f : endings x n) : T ≤ t+n := by
  obtain ⟨d,b,c⟩ := covers x t p
  exact Nat.le_trans (c n f) (Nat.add_le_add_right b n)
theorem sameCompleteState {X : Type} (suffixes : X → Nat → Prop) (x y : X)
    {a b t : Nat} (c : a ≤ b) (e : x=y) (p : suffixes y t) :
    ∃ u, suffixes x u ∧ a+u ≤ b+t := by
  subst y
  exact ⟨t,p,Nat.add_le_add_right c t⟩
theorem distinguish {X V U : Type} (obs : X → V) (run : X → U → Prop)
    (x y : X) (w : U) (eq : obs x=obs y) (hit : run x w) (miss : ¬run y w) :
    ¬ (∀ a b, obs a=obs b → ∀ s, run a s → run b s) := by
  intro H
  exact miss (H x y eq w hit)

-- Every accepting continuation may use its own witness. One sticky bit
-- is enough to challenge a support on all the vertices of each such path.
inductive Trail {X : Type} (edge : X → X → Prop) (finish : X → Prop) : X → List X → Prop
  | done (a : X) (h : finish a) : Trail edge finish a [a]
  | step (a b : X) (v : List X) (e : edge a b) (h : Trail edge finish b v) :
    Trail edge finish a (a :: v)
theorem quarantine {X : Type} (edge : X → X → Prop) (finish hot : X → Prop)
    (spread : ∀ a b, edge a b → hot a → hot b)
    (clean : ∀ a, hot a → ¬finish a)
    {a v} (ok : Trail edge finish a v) : ¬hot a := by
  induction ok with
  | done x h => exact fun b => clean x b h
  | step x y _ e _ ih => exact fun b => ih (spread x y e b)
theorem audit {X : Type} (edge : X → X → Prop) (finish hot keep : X → Prop)
    (infect : ∀ a, ¬keep a → hot a) (spread : ∀ a b, edge a b → hot a → hot b)
    (clean : ∀ a, hot a → ¬finish a)
    {a v} (ok : Trail edge finish a v) : ∀ x ∈ v, keep x := by
  have root : ∀ c t, Trail edge finish c t → keep c := by
    intro c t h
    exact Classical.byContradiction (fun lost => quarantine edge finish hot spread clean h (infect c lost))
  induction ok with
  | done x h =>
    simpa using root x _ (.done x h)
  | step x y t e h ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact root _ _ (.step _ _ _ e h)
    · exact ih b hb

theorem joins (p q x : Nat) (h : x ≤ p ∨ x ≤ q) : x ≤ max p q := by omega
theorem clockClass (t r n l : Nat) (h : l ≤ r) (d : l+n≤t) (z : r+n≤t) :
    t-(l+n) ≥ t-(r+n) ∧ l+n ≤ t := by omega
theorem grouped (r k first T : Nat) (a : first ≤ r)
    (early : r=first → T < first+k)
    (late : first < r → T ≤ first+k) : T < r+k := by
  by_cases c : first=r
  · have := early c.symm; omega
  · have := late (by omega); omega
theorem lipRise (start finish : Int) (last : start ≤ 2018)
    (paid : finish ≤ max start 2016 + 5)
    (escaped : 2019 ≤ finish) : 2019 ≤ finish ∧ finish ≤ 2023 := by omega
theorem shortCase (t k : Nat) (a : 43 ≤ k) (b : t≤71) : t-k≤28 := by omega
theorem broadCase (t k : Nat) (a : 43 ≤ k) (b : t≤74) : t-k≤31 := by omega
theorem resetCase (t k : Nat) (a : 43 ≤ k) (b : t≤76) : t-k≤33 := by omega
theorem expired (tick : Nat) (h : 12 ≤ tick) : 10 < tick := by omega
theorem noSprint (start dx : Nat) (a : start ≤ 220) (b : dx ≤ 11) :
    start + dx < 333 := by omega
theorem hotCeil (v : Nat) (h : v ≤ 10999) : (v+3)*1201 < 2297*6000 := by omega
theorem stair (t n : Nat) (x : 69 ≤ t)
    (a : t ≤ 71 → 42 ≤ n) (b : t ≤ 74 → 39 ≤ n) (c : 36 ≤ n) :
    111 ≤ t+n := by omega
theorem lateExposure (r : Nat) (h : 19 ≤ r) : 29 ≤ r+10 ∧ 30 ≤ r+11 := by omega
theorem finalTwelve (p : Nat) (h : 29 ≤ p) : 41-p ≤ 12 := by omega
theorem blindPocket (g : Nat) (hm : 2135 ≤ min (g+1) 2126) : False := by omega
theorem above (g : Nat) (hm : 2135 ≤ g+1) : 2120+13 < g := by omega
theorem chip (r : Nat) (h : 22 ≤ r) : 34 ≤ r+12 := by omega
theorem aboveChip (g : Nat) (h : 2147 ≤ g+1) : 2136+9 < g := by omega
theorem resetBand (t s : Nat) (h : t ≥ 69)
    (late : 77 ≤ t → 8 ≤ s)
    (early : t ≤ 76 → 18 ≤ s ∨ 3+14 ≤ s) : 111 ≤ t+26+s := by omega
theorem resetFirst (t : Nat) (h : t ≥ 51) :
    111 ≤ 26+t+36-2 ∧ 111 ≤ 52+t+8 := by omega
theorem fourCold (d : Nat) (h : 12 ≤ d) : 191 ≤ 181+d-2 := by omega
theorem fourOther (t : Nat) (h : 69 ≤ t) : 218 ≤ 40+t-2+3*37 := by omega
theorem six (n : Nat) (h : 6 ≤ n) : 222 ≤ n*37 := by omega
theorem through (c : Nat) (h : 191+199 ≤ c ∨ 218+174 ≤ c ∨ 222+174 ≤ c) : 390 ≤ c := by omega
theorem early (c d : Nat) (h : 390 ≤ c) (p : 473 ≤ d) : 863 ≤ c+d := by omega
theorem east (k : Nat) (h : 863 ≤ k ∨ 925 ≤ k ∨ 1030 ≤ k ∨ 1048 ≤ k ∨
    1050 ≤ k ∨ 1229 ≤ k ∨ 1032 ≤ k) : 2422 ≤ 1559+k := by omega
theorem west (k : Nat) (h : 931 ≤ k) : 2490 ≤ 1559+k := by omega
theorem claim (t : Nat) (h : 2422 ≤ t ∨ 2490 ≤ t) :
    41174 ≤ t*17 := by omega
theorem gap : 2887-2422=465 ∧ 2887*17=49079 := by decide
~~~~~~

<a id="src-verify-balcony-py"></a>
## verify_balcony.py

[回到本节](README.md)

~~~~~~python
"""Trust boundary: signed enclosure and geometry reviewed against C#;
this standalone check does not assume a candidate support cut is exact.
--job ID recomputes that numeric scope, --probe reruns genuine inputs,
one-stamp deletion and both ablations. No live control."""
from bal_edges import *
def verifyB(write=False,probe=False):
    f=BAL/'certificate.json'
    need(not write or not f.exists(),'do not overwrite the certificate')
    if probe:ablationB(False)
    note=read(BAL/'probes.json')
    need(sh(BAL/'probes.json')=='555a8c46ddaa29ee4656f39ba479bbda2b11c7727b5ea68c4e95019af1d40079','canary')
    need(note['player']['fullCount']==143 and note['player']['equal']==[1886,1886,1897]and
         [note['mixed'][w]['day']for w in 'VH']==[41,40]and note['remove']['exit']==5,'negative coverage')
    lean=chan.panes.proofs(False,BAL,'Steps.lean','Balcony')
    need(len(lean)==33,'logic')
    refs=parentB();rooms=spaceB();axes=daysB();bill=pathB()
    shots=receiptsB();fee=feesB()
    files={f.name:sh(f)for f in sorted(BAL.iterdir())if f.suffix in ['.py','.lean']or f.name=='probes.json'}
    body=dict(files=files,parents=refs,geometry=rooms,obligations=axes,scans=shots,exposure=fee,logic=lean,
              tests=note,**bill,gameAdvanced=False)
    keep(f,body,write)
    print(sh(f),len(lean),len(shots['rows']),shots['total'])
    print(bill['bill'])
    return body
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--job')
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--probe',action='store_true')
    arg=parser.parse_args()
    if arg.job:
        need(not arg.write and not arg.probe and arg.job in jobsB(),'one job')
        receiptB(arg.job,recipe=programB)
    else:verifyB(arg.write,arg.probe)
~~~~~~
