# slalom12 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[LowStone.lean](LowStone.lean) · [Slalom.lean](Slalom.lean)

- [adjSL.py](#src-adjsl-py)
- [arcsSL.py](#src-arcssl-py)
- [auditSL.py](#src-auditsl-py)
- [bankSL.py](#src-banksl-py)
- [billows.py](#src-billows-py)
- [borrow.py](#src-borrow-py)
- [carrySL.py](#src-carrysl-py)
- [dripSL.py](#src-dripsl-py)
- [fastlaneSL.py](#src-fastlanesl-py)
- [jamSL.py](#src-jamsl-py)
- [ledger.hpp](#src-ledger-hpp)
- [LedgerSL.lean](#src-ledgersl-lean)
- [levySL.py](#src-levysl-py)
- [porter.py](#src-porter-py)
- [rangeSL.py](#src-rangesl-py)
- [sealSL.py](#src-sealsl-py)
- [shale.py](#src-shale-py)
- [Shock.lean](#src-shock-lean)
- [shockSL.py](#src-shocksl-py)
- [slabSL.py](#src-slabsl-py)
- [slalom.py](#src-slalom-py)
- [spineSL.py](#src-spinesl-py)
- [telescope.py](#src-telescope-py)
- [tight.py](#src-tight-py)
- [tiled.py](#src-tiled-py)
- [tiles.hpp](#src-tiles-hpp)
- [trialSL.py](#src-trialsl-py)
- [verify_slalom.py](#src-verify-slalom-py)
- [water.py](#src-water-py)

<a id="src-adjsl-py"></a>
## adjSL.py

[回到本节](README.md)

~~~~~~python
"""Pilot only: propose a live set backwards from the three endpoint tests.
All proposed cuts require separate forward verification without this code."""
from tiled import *
def adjSL(s):
    s=tileSL(s);c=chan.inject
    need('phase56' not in s,'static or sampled clock only')
    s=c(s,'void put(K key,const Sky &a,unsigned prev){\n        req(a.r', 'unsigned put(K key,const Sky &a,unsigned prev){\n        req(a.r')
    s=c(s,'b.prev|=prev;b.a.join(a);tally(prev);return;', 'b.prev|=prev;b.a.join(a);tally(prev);return head[i]-1;')
    s=c(s,'head[i]=z.size();order.push_back(i);','head[i]=z.size();order.push_back(i);return head[i]-1;')
    s=c(s,'struct alignas(64) Box{',(SL/'ledger.hpp').read_text()+'\nstruct alignas(64) Box{')
    s=c(s,'for(auto &p:v)strip.put(p.id,p.a,p.prev);',r'''for(auto &p:v){
                auto nr=strip.put(p.id,p.a,0);
                if(watch)rows[p.prev].arc.at(p.score)=idAt(tileOf(p.id),nr);
            }''')
    s=c(s,'if(sending<0||sending==i)to.strip.put(key,a,prev);\n        else to.box[who].mail.push_back({key,prev,0,a});',r'''if(sending<0||sending==i){
            auto idx=to.strip.put(key,a,prev);
            if(sending>=0&&watch)rows[sending].arc.push_back(idAt(i,idx));
        }else{
            int off=0;
            if(watch){auto &v=rows[sending].arc;req(v.size()<(1u<<30),"index range");off=v.size();v.push_back(NO);}
            to.box[who].mail.push_back({key,unsigned(sending),off,a});
        }''')
    s=c(s,'for(size_t k=v.size();k-->0;)call(v[k]);', r'''for(auto &p:v){
                call(p);
                if(watch)rows[i].ends.push_back(rows[i].arc.size());
            }''')
    s=c(s,'for(int i=0;i<BN;i++)to.g[i].fold();\n    }',r'''for(int i=0;i<BN;i++)to.g[i].fold();
        if(watch){
            #pragma omp for schedule(dynamic,1)
            for(int i=0;i<BN;i++)writeRoll(sheets.at(day*3+pass),i,from.g[i].strip.z,pass);
        }
    }
    pass++;''')
    s=between(s,'void terminal(){','void early(',r'''void terminal(){
    exits++;req(sending>=0&&watch,"graph entry");
    rows[sending].arc.push_back(HOLE);
}
''')
    hold='bool held=false;'in s
    s=c(s,'    daystart();','    daystart();watch='+('!held' if hold else 'true')+';pass=0;')
    s=c(s,'    Tank u,v;src=', '    sheets.resize((stopAt+1)*3);\n    Tank u,v;src=')
    s=c(s,'    closeBooks();','    array<unsigned,BN> last{}; for(int i=0;i<BN;i++)last[i]=src->g[i].strip.z.size();\n    runReverse(argv[7],'+('12' if hold else '0')+',last);\n    closeBooks();')
    return s
def inspectSL(s):
    return [int(x.split()[2])for x in s.splitlines()if x.startswith('V ')]
def landSL(plan):
    n,m,s,g=narrowSL(plan)
    return n,m,yl.redH(s),g
def slrun(tag,plan,prior=None,make=landSL,threads=9,how='pilot',timeout=509):
    n,m,s,g=make(plan)
    k=TSL/(tag+'.bin')
    old=TSL/(prior+'.bin')if prior else '-'
    need(not k.exists()and (not prior or old.exists()),'input')
    if how=='pilot':
        s=adjSL(s)
        out=liveSL(tag,s,n,m,g,['-',old,k],threads,timeout)
        a=inspectSL(out)
        need(len(a)==n and a[-1],'trace')
        print(tag, sum(a[:-1]), 'end',next((j for j,r in enumerate(a)if r),0),flush=True)
        return a
    raise KeyError(how)
def passport(tag,plan,prior,ref):
    import gzip
    problem=lambda k:vc.stationsC()[k](k)[:4]
    old=None
    if prior:
        old='borrow'+prior
        path=TSL/(old+'.bin')
        if not path.exists():path.write_bytes(gzip.decompress((CC/(prior+'.gz')).read_bytes()))
    slrun(tag,plan,old,make=problem)
    data=(TSL/(tag+'.bin')).read_bytes()
    orig=gzip.decompress((CC/(ref+'.gz')).read_bytes())
    if data!=orig:
        L=list(yl.pagesH(data));R=list(yl.pagesH(orig))
        need(len(L)==len(R),'length')
        print([(i+1,a[0],b[0])for i,(a,b)in enumerate(zip(L,R))if a!=b][:20],flush=True)
        need(False,'pilot disagreement')
if __name__=='__main__':
    for x in sys.argv[1:]:
        a=x.split(':')
        if len(a)==4:passport(*a)
        else:slrun(*a)
~~~~~~

<a id="src-arcssl-py"></a>
## arcsSL.py

[回到本节](README.md)

~~~~~~python
"""The certificate has one topology. Positive marks are not routes."""
from porter import *
from functools import lru_cache
import numpy as np
def entriesSL():
    rows={}
    def add(k,plan,old='',active=False):
        need(k not in rows and (not old or old in rows),'topology')
        rows[k]=(plan,old,active)
    for i,(k,u,v) in enumerate(zip(
          'di1b di2b paper3b paper4 paper5 s6 s7 s8 s9 s10 dwon'.split(),
          (0,1,2,3,11,27,63,63,63,63,63),
          (1,1,1,1,1,1,3,87,1247,6143,16383),strict=True)):
        add(k,f'S{u}.{max(124-2*i,120)}.{v}',list(rows)[-1]if i else'',k!='dwon')
    for i in range(3):add('w'+str(i),f'W{i}.120.15','w'+str(i-1) if i else '',True)
    prev='w2'
    for k,v in zip(['u0','u1','u2'],(31,255,89343)):
        add(k,f'Q9.120.{v}',prev,k!='u2')
        prev=k
    prev='w2'
    for k,v in zip(['tee','tee2','tee3'],(31,255,89343)):
        add(k,f'T.120.{v}',prev,True)
        prev=k
    for i in (1,2,3):add(f'to{i}',f'T{i}.120.255','tee3')
    add('right','B.120.191')
    add('early','J.120.2239')
    add('late','J.120.4287')
    return rows
def zippedSL(tag,raw,init):
    p=CSL/(tag+'.slm')
    if not p.exists()and init:
        d=np.frombuffer(raw.read_bytes(),dtype='<u4')
        # One delta per word, including packet boundaries. Only storage.
        p.write_bytes(gzip.compress(np.diff(d,prepend=np.array([0],dtype='<u4')).tobytes(),compresslevel=3,mtime=0))
    a=gzip.decompress(p.read_bytes())
    return np.frombuffer(a,dtype='<u4').cumsum(dtype='<u4').tobytes()
def lensSL(tag,init,save=None):
    if not tag:return
    b=TSL/(tag+'.bin');p=CSL/(tag+'.slm')
    data=zippedSL(tag,b,init)
    if init:need(b.exists()and sh(b)==yl.digestH(data),'lossless')
    if save:save.write_bytes(data)
    pages=list(yl.pagesH(data))
    need(pages and pages[-1][0]==0,'final day')
    f=np.frombuffer(data,dtype='<u4')
    for n,i,j in pages:
        x=f[i//4+1:j//4]
        need(len(x)==n<8_000_000 and (not n or int(x[-1])<1<<24 and bool(np.all(x[1:]>x[:-1]))),'sorted')
    n,i,j=pages[11]
    key=40+(224<<9)
    return dict(wire=yl.digestH(data),source=sh(p),days=len(pages),marks=sum(k for k,i,j in pages),
                max=max(k for k,i,j in pages),plate=bool(np.any(f[i//4+1:j//4]==key)))
def installSL(names):
    import time
    for k in (names or list(entriesSL())):
        if not entriesSL()[k][2]:continue
        x=lensSL(k,True)
        print(k,x['days'],x['marks'],x['plate'],(CSL/(k+'.slm')).stat().st_size,flush=True)
def cashSL(folder,s,n,m,grid,paths,tag,th,tm=510):
    p=folder/'world';p.write_bytes(grid.encode())
    try:
        a=chan.hall.compile(folder,s,flags=(*TFLAGS,'-DLANES='+str(th)))
        return wsl('/usr/bin/prlimit','--as=15900000000','--','/usr/bin/env','MALLOC_ARENA_MAX=6',
                 a,p,str(n),str(m),'0',*paths,timeout=tm)
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
        bad=TSL/f'pay-{tag}-{time.time_ns()}.log'
        bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
        print(bad.name,str(exc.stderr)[:191],str(exc.stdout)[-188:]);raise
def paidSL(tag,action='read',th=9):
    fresh=action=='seal';compute=action!='read'
    path=CSL/(tag+'.json');out=CSL/(tag+'.out');src=CSL/(tag+'.cpp')
    need(not fresh or not path.exists(),'no overwrite '+tag)
    plan,old,active=entriesSL()[tag]
    n,m,s,g=recompSL(plan)
    need(m in (64,69) and not any(x in s for x in ('watch=true','runReverse','chronoSL','fopen(','monitorSL','ofstream f(')),'no proposals')
    own=tag if active else ''
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(dir=TSL)as d:
        d=Path(d);files=[d/k if k else '-'for k in [own,old]]
        a,b=(lensSL(k,False,q if compute else None)for k,q in zip([own,old],files))
        if a:need(a['days']==n and a['marks']>0,'coverage')
        if b:need(b['days']>=n,'input length')
        if compute:
            data=cashSL(d,s,n,m,g,files,tag,th)
        else:data=out.read_bytes().decode()
    rows=yl.stripH(tag,data)
    need(len(rows)==n and all(u[4]==v[1]for u,v in zip(rows,rows[1:])),'day count '+tag)
    label=data.splitlines()[-1].split()
    need(label[::2]==['Cleared','red','tainted','support','terminal']and len(label)==10,'counters')
    p=dict(zip(label[::2],map(int,label[1::2])))
    need(p['Cleared']>0 and p['support']==(a['marks']if a else 0)
        and active==(p['terminal']>0)and (not active or p['red']>0)
        and (active or not p['red'] and not p['tainted']),'obstruction '+tag)
    home=[list(map(int,x.split()[1:]))for x in data.splitlines()if x.startswith('Home ')]
    if plan.startswith('S'):
        need(len(home)==1 and len(home[0])==4,'plate')
        day,count,red,wr=home[0]
        if b and not b['plate']:need(count==0,'already closed')
        else:
            need(day==12 and count>0 and not wr,'subsumption')
            need(red==(count if a and not a['plate'] else 0),'flow')
    else:need(not home,'scope')
    record=dict(code=yl.digestH(s.encode()),report=yl.digestH(data.encode()),world=yl.digestH(g.encode()),
        n=n,mode=m,plan=plan,prev=old,cut=a,basis=b,census=p,peak=max(max(x[1:5])for x in rows),home=home)
    yl.depositH(src,s.encode(),fresh)
    yl.depositH(out,data.encode(),fresh)
    yl.keep(path,record,fresh)
    if compute:print(tag,n,p['Cleared'],p['terminal'],round(time.monotonic()-t0,2),flush=True)
    return record
if __name__=='__main__':
    act,*args=sys.argv[1:]
    if act=='pack':installSL(args)
    elif act=='list':print(' '.join(entriesSL()))
    else:
        need(act in ('read','verify','seal')and args,'option')
        for k in args:paidSL(k,act)
~~~~~~

<a id="src-auditsl-py"></a>
## auditSL.py

[回到本节](README.md)

~~~~~~python
"""Controls for detector, transport and old interrupted pilots. Never bills a path."""
from slalom import *
from carrySL import *
aborts=['run-lad0-1798371644703404700.log','run-di3b-1798371995341621600.log',
        'run-stb-1798372008406766200.log','run-stb-1798372158209065900.log',
        'run-sAlight-1798375204715328100.log']
examples=aborts+['lad0.data','lad1.data','tB.data','d11.data']
def matchSL():
    def rows(q):
        raw=q.read_text(encoding='utf8').replace('\\n','\n')
        return [[int(i)for i in l.split()]for l in raw.splitlines()if l and l[0].isdigit()and len(l.split())==20]
    a,b,ld,c,f=[rows(TSL/k)for k in aborts]
    need(a==rows(TSL/'lad0.data')==rows(TSL/'lad1.data') and len(a)==48,'decode recovery')
    old=gzip.decompress((CC/'L0.gz').read_bytes())
    dig=yl.digestH(old)
    for k in ('lad0.bin','lad1.bin'):
        if (TSL/k).exists():need((TSL/k).read_bytes()==old,'reverse check')
    need('relocation truncated to fit'in (TSL/aborts[2]).read_text()and not ld,'link evidence')
    need(len(c)==48 and c==rows(TSL/'tB.data')[:len(c)],'traffic')
    need(len(b)==108 and b==rows(CSL/'paper3b.out')[:len(b)],'early stop')
    p=rows(CSL/'left1.out');z=rows(CSL/'left2.out')
    for r in z:
        for j in range(15,20):r[j]+=p[-1][j]
    need(len(f)==58 and f==(p+z)[:len(f)],'split totals')
    return dict(reference=dig,rows=[len(z)for z in [a,b,c,f]],counts=20)
def pressureSL(compute):
    # This counterfactual is not part of the implication. The one-worker
    # query records every fired hook under exactly one loosened guard.
    tag='dwon'
    plan,prior,_=entriesSL()[tag]
    n,m,s,g=recompSL(plan)
    k='    if(143-1-l<=20&&height<=2744&&u<=325)lift=false;'
    need(s.count(k)==1 and prior=='s10','one term')
    s=s.replace(k,'')
    s=between(s,'void terminal(){','void early(',r'''void terminal(){++exits;}
''')
    s=chan.inject(s,'    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}',r'''    cout<<"Bid "<<l<<" "<<height<<" "<<u<<" "<<left<<" "<<neck<<" "<<lift<<" ";
    print(address(x,y,q,a,0),a);
    cout<<" "<<int(a.d)<<" "<<int(a.leg)<<" "<<int(a.i1)<<" "<<int(a.extra)<<endl;''')
    s=s.replace('thread_local int victory=-1;', '[[maybe_unused]] thread_local int victory=-1;')
    def alarm(out):
        return sorted([list(map(int,l.split()[1:])) for l in out.splitlines()if l.startswith('Bid ')])
    old=(TSL/'d11.data').read_text()
    asks=alarm(old)
    need(yl.stripH('alarm',old)==yl.stripH('closed',(CSL/'dwon.out').read_text()),'unchanged forward sizes')
    need(len(asks)==128 and all(r[0]==122 and r[1]in (2723,2724)and r[2]in(300,302)and
        r[3:6]==[0,0,1]and r[8]==6 for r in asks),'exercise')
    hist=collections.Counter(tuple(v[:3])for v in asks)
    if compute:
        with tempfile.TemporaryDirectory(dir=TSL)as d:
            d=Path(d);lensSL(prior,False,d/'prior')
            out=cashSL(d,s,n,m,g,['-',d/'prior'],'loosen',1)
        need(alarm(out)==asks and yl.stripH('',old)==yl.stripH('',out),'actual trigger set')
    return dict(shadow=yl.digestH(s.encode()),trips=[[*k,hist[k]]for k in sorted(hist)])
if __name__=='__main__':
    print(matchSL())
    print(pressureSL(True))
~~~~~~

<a id="src-banksl-py"></a>
## bankSL.py

[回到本节](README.md)

~~~~~~python
"""Specific support obligations, in local X, Y=2920−g."""
from arcsSL import *
from rangeSL import *
from shale import *
def reachSL():
    bills={'Q9':[],'T1':[],'T2':[]}
    for u in vc.observations():
        t,j,count,g,vy,d,v,l,rB,lB,cd,gr,hot,jump,strong,mark=u
        cn=j>=2
        before=g+(0 if cn else 3)
        need(not gr and not rB and not strong and count>0 and t<=48,'pressure')
        if t<38:
            row='Q9'
            need(j%2==0 and not hot and not mark and not jump and before<=2767,'spent bandwidth')
            if not cn:
                need(max(l,lB,780)+241<=250*6 and d+901<=160*60,'turn and fall')
        elif j%2:
            row='T1'
            need(not hot and not jump and before<=2769,'paid bandwidth')
            if not cn:
                need(max(l,lB,780)+241<=265*6 and d+901<=180*60,'limit')
        else:
            row='T2'
            if cn:need(not jump,'attached')
        bills[row].append((t,j,count,before))
    out={}
    for k,a in bills.items():
        need(a,'class '+k)
        out[k]=[min(w[0]for w in a),max(w[0]for w in a),sum(w[2]for w in a),max(w[3]for w in a)]
    need(out['Q9'][:2]==[28,37]and out['T1'][0]==38 and out['T2'][0]==38,'first')
    return out
def centralSL(t):
    moving=shapesSL(t)
    warm=qbase.case('12','spikesUp')
    top=next(v for v in warm if v['id']==26)
    y=top['y']+2920;x=top['x']-3400
    need([x,y,top['width']]==[192,72,24],'whole-width teeth')
    # The one-pixel test on each individual candidate, not on the union.
    def under(p):
        origin=p[0]+4,p[1]-4
        return x<origin[1]and origin[0]<x+24 and p[2]==y
    need([i for i,w in enumerate(moving)if under(w)]==[2],'spike donor')
    need(all(not (x<r-3+8 and l+3<x+24 and y-3<b+5 and b<y+1) for l,r,b in vc.boards),'no plate')
    need(all(vc.grid()[(y-1+24)//8][(u+24)//8]=='1'for u in range(192,216)),'static at rest')
    states=0
    for X in range(189,220):
        for q in range(49,203):
            if vc.tile(X,q,6):continue
            need(not vc.tile(X,q+1,6)and not vc.lip(X,q),'empty vertical column')
            states+=1
    # Explicit contact witness: the upper edge cannot overtake
    # a body below it. Covered from the instant of each downward move.
    a,b,f,w,m=moving[2]
    overlap=0
    for h in (6,11):
        for shift in range(m+1):
            for X in range(a+1,b):
                need(X+4>x and X-4<x+24,'lateral hurtbox')
                new=f+shift
                need(new-2>new-3 and new-h<new,'vertical')
                for size in range(0,min(3,shift)+1):
                    old=new-size
                    need(old+w+h>new,'not from below')
                    overlap+=1
    need(55-6>48 and f+m+w+11<=220,'band')
    return dict(contacts=overlap,empty=states,cap=m,holder=26)
if __name__=='__main__':
    print(reachSL(),centralSL(120))
~~~~~~

<a id="src-billows-py"></a>
## billows.py

[回到本节](README.md)

~~~~~~python
"""Charged or in motion is not the same as riding. Recalculate the
non-negative fall threshold with the per-air segment register."""
from shale import *
from trialSL import monitorSL
def fallSL(s):
    # Unknown i2 class is paid generously by admitting a 5th nudge
    # without checking visibility of the other dash attacks.
    c=chan.inject
    s=c(s,'if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;', '')
    for a,b in [('s.extra=s.i2=0;','s.extra=0;'),('a.extra=a.i2=0;','a.extra=0;'),('p.extra=p.i2=p.grace=0;','p.extra=p.grace=0;'),
                ('z.extra=z.i2=0;','z.extra=0;'),('z.i2=17;',''),('v.i2=17;',''),('v.mark=v.i2=0;','v.mark=0;'),
                ('b.i2=dec(b.i2);',''),('a.attack=a.extra=a.i2=18;','a.attack=a.extra=18;a.i2=16;')]:
        need(a in s,a);s=s.replace(a,b)
    s=c(s,'b.d=min(240*YS,int(p.d)+901);','''b.d=min({240*YS,int(p.d)+901,
            max((160+5*int(p.i2))*YS+1,int(p.d)-899)});''')
    s=c(s,'    if(a.d>=0&&a.leg){','''    a.i2=(a.d>=160*YS)?min(16,int(a.i2)+1):max(0,int(a.i2)-1);
    if(a.d>=0&&a.leg){''')
    s=c(s,'w.tall();w.ageJump();w.zap();w.refund=w.hop=0;','w.tall();w.ageJump();w.zap();w.refund=w.hop=w.i2=0;')
    return s
def cabinSL(s,x):
    c=chan.inject
    s=c(s,'            if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;',r'''            if(optional&&(x<92||(x>148&&x<188)||x>220))continue;
            if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;''')
    if x&1:
        s=c(s,'    auto &t=at(x,y);\n    if(b.refund)b.reverse(130*XS);',r'''    auto &t=at(x,y);
    if(optional&&(x<92||(x>148&&x<188)||x>220)){
        b.r=min<int>(b.r,325*XS);b.l=min<int>(b.l,325*XS);
        for(auto &v:b.wr)v=min<int>(v,325*XS);
        for(auto &v:b.wl)v=min<int>(v,325*XS);
        if(b.r+b.l<0)return;
    }
    if(b.refund)b.reverse(130*XS);''')
    return s
def highSL(plan):
    k,t,aux=plan.split('.')
    t=int(t);aux=int(aux)
    tag={'A':'spr1','B':'blue1','J':'wisp1'}[k]
    b={'A':64,'B':69,'J':72}[k]
    s=retimeSL(wrapSL(ck(tag),t,k),b,t)
    if aux&1:s=signedSL(s)
    if aux&2:s=cabinSL(s,aux>>2)
    if aux&8:s=fallSL(s)
    from slabSL import pinSL
    s=pinSL(s,k,t,aux)
    if aux&(2048+4096):
        need(k=='J','squeeze')
        from jamSL import jamSL
        s,b=jamSL(s,t,aux)
    return t+20-b,64,s,yp.t.geom12()
def pilotHighSL(name,plan,workers=9,fn=highSL):
    n,m,s,g=fn(plan);t=int(plan.split('.')[1])
    s=tileSL(s)
    s=monitorSL(s,t)
    s=s.replace('int bids[48][3];int lower[3]','int bids[48][3];int lower[3]').replace('    for(int pt=112;', '    #pragma omp critical\n    for(int pt=112;')
    out=liveSL(name,s,n,m,g,threads=workers)
    for line in out.splitlines():
        if line.startswith('Cheap ')or line.startswith('All '):print(line,flush=True)
if __name__=='__main__':
    for q in sys.argv[1:]:
        a,v=q.split(':');pilotHighSL(a,v)
~~~~~~

<a id="src-borrow-py"></a>
## borrow.py

[回到本节](README.md)

~~~~~~python
"""Is the physically fresh rebirth already enclosed in the forward law?"""
from tiled import *
def checkHome(s,t=26,start=7,loose=0):
    new='''        if(day>=START0&&day<=END0){
            int count0=0,count1=0,count2=0;
            Sky ask{};ask.either();ask.charged=1;ask.zeroX();ask.zeroY();ask.clk=12;
            for(auto& f:dst->z)if(X(f.id)==40&&Y(f.id)==224&&phase(f.id)==N&&!f.a.mark){
                if(f.a.covers(ask))count0++;
                Sky b=ask;b.kick=16;
                if(f.a.covers(b))count1++;
                if(f.a.leg&&f.a.clk==12&&f.a.charged)count2++;
            }
            if(count2||count0)cout<<"Home "<<day<<" "<<count0<<" "<<count1<<" "<<count2<<endl;
        }
        if(day==END0)return 0;
        swap(src,dst);'''.replace('START0',str(start)).replace('END0',str(t))
    return chan.inject(s,'        swap(src,dst);',new)
def compareHomes(label,loose):
    k=vc.stationsC()
    for q in ['slip','fold','rise','walk','pull','lock','last']:
        n,m,s,g,_,p=k[q](q)
        s=checkHome(s)
        old='-'
        if p:
            import gzip
            old=TSL/('home.'+p)
            old.write_bytes(gzip.decompress((CC/(p+'.gz')).read_bytes()))
        out=liveSL(label+q,s,n,m,g,foot=['-',old],threads=1)
        if p:old.unlink()
        a=[l for l in out.splitlines()if l.startswith('Home ')]
        print(q,a[:1],a[-1:],flush=True)
if __name__=='__main__':compareHomes(sys.argv[1],0)
~~~~~~

<a id="src-carrysl-py"></a>
## carrySL.py

[回到本节](README.md)

~~~~~~python
"""Bounded, canonical, lossless transfer between two large upper questions."""
from slalom import *
from arcsSL import *
def wideSL(plan):
    n,m,s,g=recompSL(plan)
    need(s.count('int open=1,close=stopAt;')==1 and 'void supply(int slot)' in s,'upper actor')
    c=chan.inject
    s=c(s,'    int open=1,close=stopAt;',r'''    static_assert(sizeof(Spot)==64 && has_unique_object_representations_v<Spot>);
    req(argc==11&&src->size()==0&&support.empty()&&liveMask.empty(),"empty intake");
    int open=atoi(argv[7]),close=atoi(argv[8]);
    req(1<=open&&open<=close&&close<=stopAt,"span");
    if(open>1){
        ifstream f(argv[9],ios::binary);
        uint32_t t=0;f.read((char*)&t,4);req(f.good()&&t+1==unsigned(open),"timing");
        for(int i=0;i<BN;i++){
            uint32_t u=0;f.read((char*)&u,4);
            req(f.good()&&u<10000000,"header");
            auto &v=src->g[i].strip.z;
            v.resize(u);if(u)f.read((char*)v.data(),sizeof(Spot)*u);
            req(f.good(),"body");
            for(size_t r=0;r<v.size();r++){
                auto &p=v[r];
                req(p.prev==0&&p.score==0&&tileOf(p.id)==i&&(!r||p.id>v[r-1].id),"order");
            }
        }
        req(f.peek()==EOF,"suffix");
    }''')
    s=c(s,'    closeBooks();',r'''    if(close<stopAt){
        ofstream f(argv[10],ios::binary);
        uint32_t t=close;f.write((char*)&t,4);
        for(auto &g:src->g){
            auto &v=g.strip.z;
            uint32_t u=v.size();
            req(u==v.size()&&u<10000000,"width");
            f.write((char*)&u,4);
            // score never enters the forward relation.
            sort(v.begin(),v.end(),[](const Spot &a,const Spot &b){return a.id<b.id;});
            for(auto &p:v){p.score=0;req(p.prev==0,"initial");}
            if(u)f.write((char*)v.data(),sizeof(Spot)*u);
        }
        f.close();req(f.good(),"end");
    }
    closeBooks();''')
    return n,m,s,g
def joinSL(tag,plan,key,lo,hi,prior,action,th=9):
    fresh=action=='seal';run=action!='read'
    p=CSL/(tag+'.json')
    need(not fresh or not p.exists(),'single entry')
    n,m,s,g=wideSL(plan)
    ch=CSL/(tag+'.out')
    if prior:
        old=TSL/(prior+'.sweep')
        before=read(CSL/(prior+'.json'))
        need(before['last']+1==lo and before['plan']==plan,'clock')
        if old.exists()or run:need(sh(old)==before['outgoing'],'input')
    else:need(lo==1,'first')
    need(n>=hi,'second')
    end=TSL/(tag+'.sweep')
    if run:
        with tempfile.TemporaryDirectory(dir=TSL)as d:
            d=Path(d)
            tick=time.monotonic()
            out=cashSL(d,s,n,m,g,['-','-',str(lo),str(hi),old if prior else '-',d/'end'],tag,th)
            if hi<n:
                if end.exists():need(sh(end)==sh(d/'end'),'fixed transfer')
                else:(d/'end').rename(end)
            print(tag,round(time.monotonic()-tick,2),out.splitlines()[-1],flush=True)
    else:out=ch.read_bytes().decode()
    lab=out.splitlines()[-1].split()
    need(lab[::2]==['Cleared','red','tainted','support','terminal'] and all(int(x)==0 for x in lab[3::2]),'no alarms')
    rows=[list(map(int,l.split()))for l in out.splitlines()[:-1]]
    need([x[0]for x in rows]==list(range(lo,hi+1)) and all(len(x)==20 for x in rows),'interval')
    for a,b in zip(rows,rows[1:]):need(a[4]==b[1],'roll')
    need(rows[0][1]==(before['size']if prior else 0),'matching count')
    if hi<n:
        if end.exists()or run:
            digest=sh(end);need(end.stat().st_size==4*(512+1)+64*rows[-1][4],'all rows')
        else:digest=read(p)['outgoing']
    else:digest=None
    record=dict(plan=plan,code=yl.digestH(s.encode()),report=yl.digestH(out.encode()),world=yl.digestH(g.encode()),
        first=lo,last=hi,limit=n,prior=prior,incoming=before['outgoing']if prior else None,outgoing=digest,
        size=rows[-1][4],peak=max(max(x[1:5])for x in rows),hits=int(lab[1]))
    if key:
        raw=(TSL/key).read_text().replace('\\n','\n')
        ref=[list(map(int,l.split()))for l in raw.splitlines()if l and l[0].isdigit() and len(l.split())==20]
        # The stop limit was applied at day 58. Do not infer later stages.
        b=[w for w in ref if lo<=w[0]<=hi]
        need([a[:15]for a in rows[:len(b)]]==[a[:15]for a in b],'same interrupted run')
    yl.depositH(CSL/(tag+'.cpp'),s.encode(),fresh)
    yl.depositH(ch,out.encode(),fresh);yl.keep(p,record,fresh)
    return record
def amberSL(tag,action):
    lo,hi,prior={'left1':(1,48,None),'left2':(49,76,'left1')}[tag]
    return joinSL(tag,'A.120.1727','run-sAlight-1798375204715328100.log',lo,hi,prior,action)
if __name__=='__main__':
    for k in sys.argv[2:]:amberSL(k,sys.argv[1])
~~~~~~

<a id="src-dripsl-py"></a>
## dripSL.py

[回到本节](README.md)

~~~~~~python
"""Re-run A2 with the directions of every upstream inequality printed.
Old watch recorded only one end of the altitude window."""
from arcsSL import *
def remakeSL():
    n,m,s,g,tag,prev=vc.stationsC()['A2']('A2')
    need(not tag and prev=='A1','chain')
    s=tightSL(tileSL(s))
    s=chan.inject(s,'int alarmC[100][8][6];','int alarmC[100][8][13];')
    s=chan.inject(s,'        auto &line=alarmC',r'''        #pragma omp critical(inputport)
        {
        auto &line=alarmC''')
    s=chan.inject(s,'line[5]=max(line[5],y);',r'''line[5]=max(line[5],y);
        line[6]=max(line[6],256-y);
        line[7]=max(line[7],int(a.attack));
        line[8]=max(line[8],int(a.mark));
        line[9]=max(line[9],int(a.high));
        line[10]=max(line[10],int(a.jump));
        line[11]=max(line[11],int(a.wr[0]));
        line[12]=max(line[12],int(a.clk));
        }''')
    s=chan.inject(s,'        swap(src,dst);',r'''        for(int key=0;key<8;key++)if(int* v=alarmC[day][key];v[0]){
            cout<<"Watch "<<day<<" "<<key;
            for(int i=0;i<13;i++)cout<<" "<<v[i];
            cout<<endl;
        }
        swap(src,dst);''')
    return n,m,s,g
def views(rows):
    return [[int(p) for p in l.split()[1:]]for l in rows.splitlines()if l.startswith('Watch ')]
def measureSL(action):
    n,m,s,g=remakeSL()
    receipt=CSL/'drip.data';code=CSL/'drip.cpp'
    write=action=='seal'
    need(not write or not receipt.exists(),'no overlap')
    path=CC/'A1.gz'
    if action=='read':out=receipt.read_bytes().decode()
    else:
        with tempfile.TemporaryDirectory(dir=TSL)as temper:
            p=Path(temper)
            q=p/'mask';q.write_bytes(gzip.decompress(path.read_bytes()))
            out=cashSL(p,s,n,m,g,['-',q],'drip',8)
    initial=(CC/'A2.out').read_bytes().decode()
    need(yl.stripH('drip',out)==yl.stripH('A2',initial)and out.splitlines()[-1]==initial.splitlines()[-1],'same layers')
    rows=views(out)
    need([x[:8]for x in rows]==views(initial),'same observations')
    yl.depositH(receipt,out.encode(),write);yl.depositH(code,s.encode(),write)
    return [r[:2]+[256-r[8],r[7]]+r[9:14]for r in rows if r[1]<4]
if __name__=='__main__':
    for r in measureSL(sys.argv[1]):print(*r)
~~~~~~

<a id="src-fastlanesl-py"></a>
## fastlaneSL.py

[回到本节](README.md)

~~~~~~python
from porter import *
def reportW(tag,plan,maxd=43,prev=False,th=8):
    n,m,s,g=getSL(plan)
    s=tightSL(tileSL(s))
    s=chan.inject(s,'        report(*src,firstTab,lastTab,*dst);',r'''        report(*src,firstTab,lastTab,*dst);
        Spot *groups[5]={};
        dst->each([&](Spot&p){
            int x=X(p.id),f=Y(p.id);
            int id=x<150?0:x<185?1:x<221?2:x<=268?3:4;
            if(id==3&&f<184)return;
            auto &a=groups[id];
            if(!a||max(p.a.r,p.a.wr[0])>max(a->a.r,a->a.wr[0]))a=&p;
        });
        for(int i=0;i<5;i++)if(auto q=groups[i]){
            cout<<"Fast "<<day<<" "<<i<<" ";
            print(q->id,q->a);cout<<" "<<int(q->a.kick)<<" "<<int(q->a.refund)<<endl;
        }
        if(day==STOPME)return 0;'''.replace('STOPME',str(maxd)))
    s=between(s,'void terminal(){','void early(','''void terminal(){exits++;}
''')
    out=liveSL(tag,s,n,m,g,['-',TSL/(prev+'.bin')if prev else '-'],threads=th)
    need(len(yl.stripH(tag,out))==int(maxd),'length')
if __name__=='__main__':
    reportW(*sys.argv[1:])
~~~~~~

<a id="src-jamsl-py"></a>
## jamSL.py

[回到本节](README.md)

~~~~~~python
"""After the last real floor squeeze permit the previously unpaid
ground branch, and synchronize upper stone availability with the drop."""
from slalom import *
def jamSL(s,t,aux):
    c=chan.inject
    pre=73 if aux&2048 else 83
    s=c(s,'(!optional&&t.poison)', '(!optional&&t.poison&&day!=1)')
    s=c(s,'int l=day+72;',f'int l=day+{pre};')
    d=t+6-72
    s=c(s,f'if(day>={d}){{',f'if(day>={d+72-pre}){{')
    for a in (d,d+16):s=c(s,f'({a}-day)',f'({a+72-pre}-day)')
    # Each actual #21 placement from the terminal squeeze onwards
    # is in this band. This is a separate clock from farAt(1/2).
    need(s.count('for(int s=i?0:64;s<=d;s++){')==1,'lower choices')
    # Keeping d=72 at all lower reads still supplies each individual offset
    # through this narrowed chart table. The first four may still move.
    s=c(s,'(i||day<=6)&&width','(i||day<=4)&&width')
    if pre==73:
        n=t+5-64
        s=c(s,f'return ages[{n}];',f'return ages[max(0,min({n},day-1-19))];')
        s=c(s,'int shift=direct+(b.kick?3:0);','int shift=direct+((day<=4||day>=35)&&b.kick?3:0);')
    return s,pre
def brakeSL(last=82):
    L=yp.tw.shift_table(65,0)
    need(L[44:49]==[61,64,66,69,72],'squeeze dates')
    cases=[]
    for first,y in [(64,82),(69,114)]:
        for s in range(73,last+1):
            for r in range(first,s+1):
                path=[y]
                for i in range(r+1,s+1):
                    ceiling=path[-1]
                    if ceiling>=200-3*(s-i+2)-5:ceiling+=6
                    if i-1-r>=15:ceiling+=6
                    # No snap on empty bands. Values smaller than the band
                    # are always allowed to take the larger update.
                    if i-1-r<15 and (81<=ceiling<=108 or 115<=ceiling<=132):ceiling+=5
                    else:ceiling+=8
                    path.append(ceiling)
                cases.append([path[-1],s,r,first,path])
    # Validate each row of every fixed support, including extended boundaries.
    rows={}
    for y in range(10,234):
        candidates=[x for x in range(12,421)if not vc.tile(x,y,6)and (vc.tile(x,y+1,6)or vc.lip(x,y))]
        if candidates:rows[str(y)]=qbase.rangesW(candidates)
    need(not any(str(y)in rows for j,k in [(79,111),(113,135)]for y in range(j,k+1)),'air')
    rise=[2688]
    for _ in range(19):
        u=rise[-1];high=u
        for y in (2696,2712,2808):
            if u>=y-6:high=max(high,y)
            elif u>=y-18:high=max(high,u+1)
        rise.append(high+5)
    return dict(earliest=73,drop=max(cases),rows=rows,gain=rise)
if __name__=='__main__':
    for last in (82,83):
        a=brakeSL(last);print(last,a['drop'],a['gain'][-1])
~~~~~~

<a id="src-ledger-hpp"></a>
## ledger.hpp

[回到本节](README.md)

~~~~~~cpp
// This helper only proposes cuts, not proofs. In replay all incoming
// sources outside a proposal are tagged, joined with OR, and propagated.
// A single tagged exit invalidates the proposal.
constexpr unsigned HOLE=~0u,NO=~1u;
using Bytes=vector<uint8_t>;
struct Row{
    vector<unsigned> ends,arc;
};
struct Roll{
    Bytes coded;vector<uint16_t> stamps;
};
using Sheet=array<Roll,BN>;
Row rows[BN];
vector<Sheet> sheets;
bool watch;
int pass;
using Live=array<Bytes,BN>;
inline void pack(Bytes &v,unsigned n){
    while(n>=128){v.push_back(128+(n&127));n>>=7;}v.push_back(n);
}
inline unsigned nextCode(const Bytes &v,size_t &i){
    unsigned n=0,c=0;
    do{
        req(i<v.size()&&c<=28,"meaning");
        unsigned b=v[i++];n|=(b&127)<<c;c+=7;
        if(b<128)return n;
    }while(true);
}
constexpr unsigned imax=1u<<22;
unsigned idAt(int tile,unsigned i){
    req(i<imax&&tile>=0&&tile<BN,"index");
    return (i<<9)+tile;
}
void writeRoll(Sheet &sheet,int i,const vector<Spot> &src0,int phaseId){
    auto &row=rows[i];auto &r=sheet[i];
    auto &v=r.coded;
    req(v.empty()&&row.ends.size()==src0.size(),"empty page");
    v.reserve(row.arc.size()+row.ends.size());
    if(!phaseId)r.stamps.reserve(src0.size());
    unsigned z=0;
    int h[BN]={};
    for(unsigned j=0;j<src0.size();j++){
        if(!phaseId){
            const auto &p=src0[j];unsigned a=stamp(X(p.id),Y(p.id),phase(p.id),p.a);
            req(tileOf(a)==i,"sector");
            r.stamps.push_back((a&15)+((a>>5)&240)+((a>>17)<<8));
        }
        unsigned e=row.ends[j];
        req(z<=e&&e<=row.arc.size(),"ledger");
        unsigned end=z;
        for(unsigned p=z;p<e;p++){
            unsigned x=row.arc[p];
            req(x!=NO,"pending");
            if(x==HOLE){end=z;row.arc[end++]=HOLE;break;}
            if(end==z||row.arc[end-1]!=x)row.arc[end++]=x;
        }
        pack(v,end-z);
        for(unsigned p=z;p<end;p++){
            unsigned ae=row.arc[p];
            if(ae==HOLE){pack(v,1);pack(v,BN);continue;}
            unsigned address=ae&511;
            int nr=ae>>9,delta=nr-h[address];h[address]=nr;
            unsigned zig=delta<0?-2*delta-1:2*delta;
            pack(v,2*zig+(address!=unsigned(i)));
            if(address!=unsigned(i))pack(v,address);
        }
        z=e;
    }
    req(z==row.arc.size(),"page");
    row.ends.clear();row.arc.clear();v.shrink_to_fit();
}
void readRoll(const Sheet &sheet,int i,const Live &next,Live &prior,vector<unsigned> &marks,int phaseId){
    auto &r=sheet[i];auto &v=r.coded;
    auto &b=prior[i];b.clear();size_t j=0;
    int h[BN]={};
    while(j<v.size()){
        unsigned len=nextCode(v,j);
        bool q=false;
        while(len--){
            unsigned p=nextCode(v,j);
            unsigned addr=(p&1)?nextCode(v,j):unsigned(i);
            if(addr==BN){q=true;continue;}
            req(addr<BN,"address");
            int zig=p>>1;
            h[addr]+=(zig&1)?-1-zig/2:zig/2;
            req(h[addr]>=0&&unsigned(h[addr])<next[addr].size(),"preimage");q|=next[addr][h[addr]];
        }
        if(q&&!phaseId){
            unsigned k=r.stamps.at(b.size());
            marks.push_back((i%32)*TW+(k&15)+(((i/32)*TH+((k>>4)&15))<<9)+((k>>8)<<17));
        }
        b.push_back(q);
    }
    req(phaseId||b.size()==r.stamps.size(),"inverted");
}
void runReverse(const char *path,int cut,const array<unsigned,BN>&last){
    vector<vector<unsigned>> out(stopAt+1);Live a,b;
    auto prev=&a,yes=&b;
    for(int i=0;i<BN;i++)(*yes)[i].resize(last[i],0);
    for(int t=stopAt;t>=1;t--){
        for(int s=2;s>=0;s--){
            Sheet &sheet=sheets[t*3+s];vector<unsigned> by[BN];
            #pragma omp parallel for num_threads(LANES) schedule(dynamic,1)
            for(int i=0;i<BN;i++)readRoll(sheet,i,*yes,*prev,by[i],s);
            if(!s){
                auto &o=out[t-1];
                for(int i=0;i<BN;i++){
                    if(t<=cut){
                        for(unsigned k:sheet[i].stamps)
                            o.push_back((i%32)*TW+(k&15)+(((i/32)*TH+((k>>4)&15))<<9)+((k>>8)<<17));
                    }else o.insert(o.end(),by[i].begin(),by[i].end());
                }
                sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());
                cout<<"V "<<t-1<<" "<<o.size()<<endl;
            }
            for(auto &r:sheet){Bytes().swap(r.coded);vector<uint16_t>().swap(r.stamps);}
            swap(prev,yes);
        }
    }
    ofstream f(path,ios::binary);
    for(int j=1;j<=stopAt;j++){
        uint32_t n=out[j].size();
        f.write((char*)&n,4);if(n)f.write((char*)out[j].data(),4*n);
    }
    f.close();req(f.good(),"write lens");
}
~~~~~~

<a id="src-ledgersl-lean"></a>
## LedgerSL.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace Slalom

-- A retained region is a necessary condition for a cheap completion.
-- Replacing a prefix does not require equality of two optimal continuations.
theorem refine {W : Type} (cheap cut inner : W → Prop)
    (enter : ∀ w, cheap w → cut w)
    (step : ∀ w, cut w → cheap w → inner w) :
    ∀ w, cheap w → inner w :=
  fun w h => step w (enter w h) h

theorem finish {W : Type} (cheap region : W → Prop)
    (enter : ∀ w, cheap w → region w)
    (closed : ∀ w, region w → ¬ cheap w) :
    ∀ w, ¬ cheap w := fun w h => closed w (enter w h) h

theorem alternatives {A B C : Prop} (cases : A ∨ B)
    (left : A → C) (right : B → C) : C :=
  Or.elim cases left right

theorem tagReceipt {x y : Bool} (a : (x || y) = false) : x = false ∧ y = false := by
  cases x <;> cases y <;> simp_all

theorem passage {n j : Nat} (rest : Nat → Prop)
    (now : rest j) (hn : j ≤ n)
    (move : ∀ i, j ≤ i → i < n → rest i → rest (i+1)) : rest n := by
  induction n with
  | zero => have h : j = 0 := by omega
            exact h ▸ now
  | succ n ih =>
    by_cases h : j = n+1
    · exact h ▸ now
    · have aux : j ≤ n := by omega
      exact move n aux (by omega) (ih aux (fun i l r => move i l (by omega)))

theorem domination {history : Type} (limit tariff : Nat) (bucket : history → Prop)
    (cost : history → Nat) (cover : ∀ x, cost x ≤ limit → ∃ y, bucket y ∧ tariff ≤ cost x ∧ cost y + tariff ≤ cost x)
    (wall : ∀ y, bucket y → limit < cost y + tariff) : ∀ x, limit < cost x := by
  intro x
  by_cases h : cost x ≤ limit
  · obtain ⟨y,hb,_,hy⟩ := cover x h
    have := wall y hb
    omega
  · omega

theorem firstReset {p r : Nat} (hr : 26 ≤ r) : 12 + p + 14 ≤ r + p := by omega
theorem beforeAttack {i : Nat} (h : i < 7) : i ≤ 6 := by omega

-- Separate first service from first possible visibility.
theorem lowWindows {t : Nat} (p : 28 ≤ t) :
  (28 ≤ t ∧ t ≤ 37) ∨ (38 ≤ t ∧ t ≤ 48) ∨ 49 ≤ t := by omega
theorem lowN {g d l : Nat} (h : g ≤ 2764) (fall : d ≤ 7661) (west : l ≤ 1182) :
  g+3 ≤ 2767 ∧ d+901 ≤ 160*60 ∧ l+241 ≤ 250*6 := by omega
theorem nextN {g d l : Nat} (h : g ≤ 2766) (fall : d ≤ 9003) (west : l ≤ 1294) :
  g+3 ≤ 2769 ∧ d+901 ≤ 180*60 ∧ l+241 ≤ 265*6 := by omega
theorem upperWindows {t : Nat} (p : 64 ≤ t) :
  (64 ≤ t ∧ t ≤ 69) ∨ (70 ≤ t ∧ t ≤ 75) ∨ (76 ≤ t ∧ t ≤ 80) ∨ 81 ≤ t := by omega
theorem upperHeight {g c : Nat} (p : g+3 ≤ 2920-c) (h : c ≤ 2920) : c ≤ 2920-(g+3) := by omega
theorem firstUpper {t : Nat} (h : t ≤ 126) : t-1-64 ≤ 61 ∧ t-1-69 ≤ 56 := by omega
theorem lateSqueeze {p : Nat} (h : p ≥ 73) : (p ≤ 82 ∧ 73 ≤ p) ∨ 83 ≤ p := by omega
theorem unreachablePressure {y u h : Nat} (prior : y ≤ 229) (gap : u+h ≤ y) :
  u+3+h ≤ 232 := by omega
theorem noEarlyMotion {a s : Nat} (onset : a ≥ s+19) : a+15+1 ≥ s+35 := by omega

theorem transferHorizon {l d k a : Nat} (order : d ≤ l)
    (he : d+15 ≤ l+k) (ve : d+16 ≤ l+a) (hk : k ≥ 2) (ha : a ≥ 2)
    (escape : l < 120 ∨ l+k < 135 ∨ l+a < 143) : l ≤ 140 ∧ d ≤ 126 := by omega
theorem liftGuard : 2745000 + 9*4001 < 2782000 ∧
    2745000 + 21*4001 < 2840000 ∧
    4094341 < 4095000 ∧ 4094837 < 4095000 := by omega
theorem slit : 2731000 + 16 * 4001 < 2798000 ∧
    2737000 + 15 * 4001 < 2798000 ∧ 2744000 + 52690 < 2797000 := by omega
theorem radius : 3412 ≥ 3088+302+8 ∧ 3820+302+8 < 4144 := by omega

theorem noCar {l r k : Nat} (p : l ≥ 120) (q : l+k ≥ 135)
    (cold : r ≤ 104 → r ≤ k+89 → False) : l+r ≥ 225 := by
  by_cases h : l+r < 225
  · exact False.elim (cold (by omega) (by omega))
  · omega
theorem car {l r k a : Nat} (p : l ≥ 120) (q : l+k ≥ 135) (s : l+a ≥ 143)
    (priced : r ≤ 104 → r ≤ k+89 → r ≤ a+81 → False) : l+r ≥ 225 := by
  by_cases h : l+r < 225
  · exact False.elim (priced (by omega) (by omega) (by omega))
  · omega
theorem tariff {v : Nat} (choice : (225+80 ≤ v) ∨ (120+131+80 ≤ v) ∨ (337 ≤ v)) :
    305 ≤ v := by omega
theorem increase {east west : Nat}
    (a : east ≥ 936+8 ∨ east ≥ 1118 ∨ east ≥ 1071 ∨ east ≥ 1124+8 ∨ east ≥ 1232 ∨ east ≥ 1259 ∨ east ≥ 1122)
    (b : west ≥ 981+8 ∨ west ≥ 1163 ∨ west ≥ 1116 ∨ west ≥ 1034+8 ∨ west ≥ 1142 ∨ west ≥ 1169 ∨ west ≥ 1032) :
    1694 + east ≥ 2638 ∧ 1694 + west ≥ 2683 := by omega
theorem ticks : 2638*17=44846 ∧ 2683*17=45611 ∧ 2887-2638=249 := by omega
~~~~~~

<a id="src-levysl-py"></a>
## levySL.py

[回到本节](README.md)

~~~~~~python
"""Scope-aware tariffs. This file does not launch the game."""
from slalom import *
from bankSL import *
from jamSL import *
from dripSL import *
from shockSL import checkShock,checkClaim
def leftSL(mode='read'):
    rows=measureSL(mode);billing={}
    for lo,hi,m0,m1 in [(64,69,74,78),(70,75,59,67),(76,80,49,55)]:
        for paid,cap in enumerate((m0,m1)):
            entries=[r for r in rows if lo<=r[0]<=hi and r[1]%2==paid]
            first=min(r[0]for r in entries)
            by={k:min((r[0]for r in entries if r[1]//2==k),default=99)for k in (0,1)}
            if lo==64:need(by=={0:66+3*paid,1:64+3*paid},'intake')
            def projected(r):return r[2]-3*int(r[1]<2)
            need(min(projected(r)for r in entries)==cap,'exposure')
            for t,key,l,r,att,mark,strong,jump,borrow in entries:
                need(borrow==strong==jump==0,'no transit')
                if paid or lo==64:need(att==mark==0,'spent')
            billing[str(lo)+'-'+str(paid)]=[first,cap,len(entries)]
    need(len(rows)==sum(v[2]for v in billing.values()),'timetable')
    return billing
def recoilSL():
    rows=brakeSL()
    near=brakeSL(83)
    need(rows['drop'][0]==229 and near['drop'][0]>=230,'bounded dates')
    need(len(rows['gain'])==20 and max(rows['gain'])<2806,'no high by 19')
    return dict(early=rows,loose=near['drop'])
def closeSL(t=120):
    p=priorSL()
    need(p['ceilings']==[297,323,337]and p['reset']['absolute']==131,'other words')
    q=cert('needle12a')
    need(q['loops']['straight']==297,'tail')
    # The first two outputs are a fee for ALL histories in this scope.
    # The third only applies if the V date exists on this history.
    left,k,a=t,t+15,t+23
    inf=left+105
    need([inf-i for i in (left,k,a)]==[105,90,82],'joint demand')
    direct=80+inf;rebuild=80+left+p['reset']['absolute']
    after=min(direct,rebuild,p['ceilings'][2])
    gain=after-297
    arms=[[v+(gain if i in (0,3)else 0)for i,v in enumerate(row)]for row in p['arms']]
    bill=p['bill'].copy()
    bill['after9']=list(map(min,arms))
    x,y=[bill['first9']+w for w in bill['after9']]
    need(x<=y and (x,y)==(2638,2683),'both forks')
    bill.update(lower=x,west=y,ms=x*17,westMs=y*17,gap=2887-x,optimal=False)
    official=[v.copy()for v in p['official']]
    need(official[-2]==['12','end',297,350,53]and sum(w[2]for w in official)==2630,'comparable')
    official[-2][2]+=gain;official[-2][4]-=gain
    need(sum(w[2]for w in official)==x and sum(w[3]for w in official)==2887 and
        sum(w[4]for w in official)==2887-x,'coverage')
    filmed=ROOT/'fork1/race_resume/result.json'
    need(sh(filmed)==p['recorded']and read(filmed)['paid_game_ticks']==2887,'original clock')
    pressures=[]
    for delta in range(62):
        amount=min(direct+delta,rebuild,337)
        two=min(direct+delta,rebuild+delta,337)
        pressures.append([delta,amount-direct,two-direct])
    return dict(conditions=[left,k,a],direct=[inf,direct],rebuild=rebuild,
        longer=p['ceilings'][2],gain=gain,offer=after,arms=arms,sensitivity=pressures,
        previous=p['bill'],bill=bill,official=official,joint=p['joint'],recorded=p['recorded'],gameAdvanced=False)
def lowCoverageSL():
    r=cert('cleft12')
    need(vc.observations()==r['measured']['firstLow'],'impact')
    need(vc.stockC()==r['measured']['map']['triggers'],'upper')
    need(vc.towerC()==r['measured']['side'],'eastern offer')
    return dict(intake=reachSL(),faces=centralSL(120),angles=tideSL(120),brake=recoilSL(),
        clock=rampSL(120),edge=quotaSL(),head=leftSL(),radius=horizonSL(120))
if __name__=='__main__':
    print(closeSL()['bill']['after9'])
    print(lowCoverageSL()['head'])
~~~~~~

<a id="src-porter-py"></a>
## porter.py

[回到本节](README.md)

~~~~~~python
"""Reusable frontier constructor and independent readback."""
from adjSL import *
from tight import *
from water import waterSL
from sealSL import homeSL
from billows import highSL
def getSL(plan):
    p=plan[0]
    if p in 'SR':return landSL(plan)
    if p in 'PWQT':return waterSL(plan)
    if p in 'ABJ':return highSL(plan)
    raise ValueError(plan)
def recompSL(plan,light=True,guide=False):
    n,m,s,g=getSL(plan)
    s=adjSL(s) if guide else tileSL(s)
    if light:s=tightSL(s)
    if not guide and plan[0]=='S':s=homeSL(s)
    return n,m,s,g
def portSL(tag,plan,prev=None,flavor='c',workers='9',light='1'):
    adj=flavor=='p'
    n,m,s,g=recompSL(plan,int(light),adj)
    inlet=TSL/(prev+'.bin')if prev and prev!='-'else'-'
    own=TSL/(tag+'.bin')
    if adj:
        need(not own.exists(),'overwrite proposal')
        foot=['-',inlet,own]
    else:
        need(own.exists()==(flavor=='c'),'query class')
        foot=[own if flavor=='c'else'-',inlet]
    out=liveSL(tag if adj else tag+'F',s,n,m,g,foot,int(workers))
    if adj:
        a=inspectSL(out)
        need(len(a)==n,'length');print('Probe',tag,sum(a[:-1]),int(bool(a[-1])),flush=True)
    elif flavor=='c':
        path=TSL/(tag+'.data')
        if not path.exists():path=TSL/(tag+'.out')
        need(yl.stripH(tag,out)==yl.stripH(tag,path.read_text()),'reference')
    if 'Home 'in out:
        print(tag,[x for x in out.splitlines()if x.startswith('Home ')])
if __name__=='__main__':
    for v in sys.argv[1:]:portSL(*v.split(':'))
~~~~~~

<a id="src-rangesl-py"></a>
## rangeSL.py

[回到本节](README.md)

~~~~~~python
"""Date and displacement guards. Do not charge a moving H before a payer exists."""
from slalom import *
from fractions import Fraction as Rn
def quotaSL():
    # Simultaneously controls fresh and carried eastern multipliers.
    values=[]
    for v,past,days,limit in ((390,False,20,4094341),(325,True,20,4094837)):
        # guard=-30: no positive H phase before examination.
        forward=yb.tunnelY(v,days,-30,past)
        inverse=vc.expandC(v,days,past,False)
        need(forward==inverse and max(inverse)==limit<4095000,'no eastern wall')
        values.append([v,past,days,forward])
    need(2745000+4001*9<2782000 and 2745000+4001*21<2840000,'column')
    c=yb.calY()
    need(c['high'][:4]==[0,0,0,1] and max(c['speed'][:4])<=26,'Zip')
    # If V not at the foot nor the immediate trigger, the only last
    # moving surface or prior surface for the side-flag is near the west.
    s=(390+4+49*21+120)*Rn(1201,1000)**3
    need(s<2800 and 3891+8+47<4098,'isolated middle')
    return values
def boundSL(n,start):
    # Move each single multiplier as late as it can still be consumed.
    # At least one request day without addition per NEW direction,
    # allowed to end with a fresh activation on the last read.
    items=[]
    for j in range((n-2)//12+2):
        dates=list(range(n-1-12*(j-1),n,12))+[n]
        need(len(dates)==j+1 and min(dates)>=1,'spacing')
        v=Rn(start)
        for l,r in zip([0]+dates,dates):
            paid=r-l-int(r<n)
            need(paid>=0,'zero')
            v=(v+41*paid)*Rn(1201,1000)
        travel=8-(-v*16667//1000000)
        items.append([dates,v.numerator,v.denominator,travel])
    return items
def horizonSL(t):
    c=cert('cleft12')
    r=yl.stripH('radius',(CC/'radius.out').read_text())
    need(len(r)==37 and c['ground']['radius']['prior']==None and not c['ground']['radius']['masks'],'prefix')
    s=ck('radius')
    need('census(2,max(int(a.r),int(a.wr[0])));'in s and 'census(3,max(int(a.l),int(a.wl[0])));'in s and
         'void census(int key,int x){gauge[key]=max(gauge[key],x);}'in s,'same witness')
    v=max(max(j[7:9])for j in r[5:])
    need(v==3872<=650*6,'velocity')
    normal=boundSL(t+21-37,650)
    reset=boundSL(t+21-26,325)
    rad=max(j[-1]for j in normal+reset)
    need(3412-rad-8>=3088 and 3820+rad+8<4144,'room radius')
    return dict(first=v,normal=normal,reset=reset,radius=rad)
def rampSL(t):
    # Construct the same upper endpoints as Cleft, through the longer horizon.
    fp=yp.tw.fp
    delta=fp(.0166667)
    need(delta==4473933/(1<<28),'dt')
    step=fp(300*delta)
    def rewind(v,step):
        z=fp(v+step)
        return min(240.,max(160.,z))
    err=[]
    old={0:160.,16:240.}
    for tick in range(1,t+21):
        rows={0:160.,16:240.}
        for k,u in old.items():
            for sign in [-1,1]:
                code=min(16,max(0,k+sign));v=rewind(u,sign*step)
                need(60*v<=60*(160+5*code)+1,'fall cap')
                rows[code]=max(rows.get(code,0),v)
        old=rows
        er=max(round((v-160-5*k)*65536)for k,v in rows.items())
        need(er<=tick,'ulp')
        err.append(er)
    v=fp(.1)
    reads=[]
    for _ in range(7):
        reads.append(v)
        v=fp(v-delta)
    need(min(reads[:6])>0>=reads[6],'7th eligible')
    return dict(fall=err,refill=reads)
if __name__=='__main__':print(horizonSL(120)['radius'],[a[-1][-1] for a in quotaSL()],max(rampSL(120)['fall']))
~~~~~~

<a id="src-sealsl-py"></a>
## sealSL.py

[回到本节](README.md)

~~~~~~python
"""Forward acceptance independent of proposals. Cold coverage at the plate."""
from tiled import *
import gzip
def homeSL(s):
    return chan.inject(s,'        report(*src,firstTab,lastTab,*dst);',r'''        if(day==12){
            unsigned ok=0,one=0,wrong=0;
            Sky p{};p.either();p.charged=1;p.zeroX();p.zeroY();p.clk=12;
            dst->each([&](Spot &f){
                if(X(f.id)!=40||Y(f.id)!=224||phase(f.id)!=N||f.a.mark)return;
                auto h=f.a;
                if(h.covers(p)){
                    ok++;one+=f.prev;
                    for(int i:{0,1,2,3})if(h.wr[i]||h.wl[i])wrong++;
                }
            });
            req(ok>0||!permitted(40,224,N,p),"coverage of entrance R");
            cout<<"Home "<<day<<" "<<ok<<" "<<one<<" "<<wrong<<endl;
        }
        report(*src,firstTab,lastTab,*dst);''')
def punchSL(z,make,plan,home=True):
    n,m,s,g=make(plan);s=tileSL(s)
    if home:s=homeSL(s)
    return n,m,s,g
def tagSL(k,q,prior=None,own=False):
    a=[TSL/(z+'b.bin') if z else '-' for z in (k if own else None,prior)]
    need(all(t=='-' or t.exists()for t in a),'tag')
    return a
def acceptSL(tag,plan,prev=None,fn=None,threads=9,life=True):
    if fn is None:
        from adjSL import landSL as fn
    n,m,s,g=punchSL(tag,fn,plan,life)
    lens=tag.endswith('b')
    if lens:tag=tag[:-1]
    foot=tagSL(tag,None,prev,lens)
    r=liveSL(tag+'F',s,n,m,g,foot,threads)
    if life:print([u for u in r.splitlines()if u.startswith('Home ')])
    if lens:
        old=TSL/(tag+'b.out')
        if not old.exists():old=TSL/(tag+'b.data')
        need(yl.stripH(tag,old.read_text())==yl.stripH(tag,r),'same forward sizes')
if __name__=='__main__':
    for q in sys.argv[1:]:acceptSL(*q.split(':'))
~~~~~~

<a id="src-shale-py"></a>
## shale.py

[回到本节](README.md)

~~~~~~python
"""Longer dynamic charts. Upper stone 6/9 need not have the same age."""
from tiled import *
from types import FunctionType
def layoutSL(t):
    need(112<=t<=122,'admit up to last pass at 128')
    nd=t+6-1-64
    rd=min(nd,t+6-1-(69 if t<=120 else 71))
    delta=yp.tw.shift_table(nd,0)
    return nd,rd,delta,delta[-1],delta[rd]
def shapesSL(t):
    *_,l,r=layoutSL(t)
    return tuple((*s[:4],w)for s,w in zip(vc.bounds,(72,l,r)))
def wrapSL(s,t,tag):
    c=chan.inject
    nd,rd,delta,l,r=layoutSL(t)
    need((l,r)==(85,72)if t==112 else r<=93,'squeeze range')
    base2=74+l+1
    first=base2+r+1
    ages=','.join(map(str,delta))
    s=between(s,'inline int far(){','int chart;',f'''inline int far(){{
    constexpr int ages[]={{{ages}}};
    return ages[{"max(0,min("+str(nd)+",day-1))" if tag!="J" else nd}];
}}
inline int farAt(int i){{return i==1?far():i?min(far(),{r}):72;}}
Meta (*rooms)[H+4][W]=new Meta[{first+1}][H+4][W]();
bool blank;
''')
    for a,b in [('160+s;',str(base2)+'+s;'),('chart<160','chart<'+str(base2)),
                ('chart==233','chart=='+str(first)),('chart>233','chart>'+str(first)),
                ('chart<=233','chart<='+str(first)),('chart!=233','chart!='+str(first)),('chart=233;','chart='+str(first)+';'),
                ('far()?0:233;','far()?0:'+str(first)+';'),('chart-234','chart-'+str(first+1)),
                ('chart=234+',f'chart={first+1}+'),('/86,x','/'+str(l+1)+',x'),('%86,x','%'+str(l+1)+',x'),
                ('*86+q.code','*'+str(l+1)+'+q.code'),
                ('selectT[3][5][86]',f'selectT[3][5][{l+1}]'),
                ('(i==1?85:72)',f'(i==1?{l}:i?{r}:72)'),
                ('unsigned char code[48];','uint16_t code[48];'),
                ('&&y<=204,"joint query"', '&&y<=242,"joint query"')]:
        need(a in s,a)
        s=s.replace(a,b)
    return s
def retimeSL(s,b,t):
    d=118-b;f=t-112
    s=demandSL(s,t)
    for a,e in [(f'if(day<{d}&&',f'if(day<{d+f}&&'),(f'if(day>={d}){{',f'if(day>={d+f}){{'),
                (f'({d}-day)',f'({d+f}-day)'),(f'({d+16}-day)',f'({d+f+16}-day)')]:
        s=s.replace(a,e)
    return s
def tideSL(t):
    import struct
    B=shapesSL(t)
    def wrap(f,env={}):return FunctionType(f.__code__,dict(f.__globals__,bounds=B,**env))
    hold=wrap(vc.flankC,dict(active=wrap(vc.active),lanes=wrap(vc.lanes)))
    blocks,stops,wrong,skip=hold()
    print(t,B,blocks,stops,wrong[:1],skip[:1],flush=True)
    need(blocks and not (stops or wrong or skip),'down through gap')
    nd,rd,values,*_=layoutSL(t)
    count=ban=0
    for i in (1,2):
        x0,x1,y,h,z=B[i]
        for d in range(z+1):
            for k in range((x0+28)//8,(x1+19)//8+1):
                for j in range((y+d+24)//8,(y+d+h+23)//8+1):need(vc.grid()[j][k]!='1','no tile change')
        for f in range(13,(nd if i==1 else rd)+1):
            p=y+h+values[f-1];u=y+h+values[f]
            for x in range(x0+1,x1):
                for H in (6,11):
                    for pre in range(p,u):
                        if vc.tile(x,pre+H,H):ban+=1;continue
                        for v in range(pre+1,u+1):
                            need(not vc.tile(x,v+H,H),'live solid squeeze')
                            count+=1
    need(count and ban and 72+B[1][4]+11+8<=242,'charts')
    return dict(steps=values,shape=[list(k)for k in B],tall=ban,full=count,flanks=blocks)
if __name__=='__main__':
    for q in sys.argv[1:]:print(tideSL(int(q))['full'])
~~~~~~

<a id="src-shock-lean"></a>
## Shock.lean

[回到本节](README.md)

~~~~~~lean
import Init
namespace LowStone

-- Screens of post-P contacts, t = translation before the sweep,
-- d = amount moved in this one coherent solid update.
def Cross (h t d : Nat) : Prop :=
  160 + t + h ≤ 232 ∧ 232 < 160 + t + d + h

theorem upright {t d : Nat} (step : t+d ≤ 61 ∨ (t=61 ∧ d=3) ∨ 64 ≤ t)
    (h : Cross 11 t d) : t = 61 ∧ d = 3 := by
  unfold Cross at h
  omega

theorem small {t d : Nat} (step : t+d ≤ 66 ∨ (t=66 ∧ d=3) ∨ 69 ≤ t)
    (h : Cross 6 t d) : t = 66 ∧ d = 3 := by
  unfold Cross at h
  omega

theorem before {y h t d : Nat} (foot : y ≤ 232)
    (head : 160+t+h ≤ y) (contact : 232 < 160+t+d+h)
    (step : (t+d ≤ 61 ∨ (t=61 ∧ d=3) ∨ (t=64 ∧ d=2) ∨ (t=66 ∧ d=3) ∨ 69 ≤ t))
    (shape : h = 6 ∨ h = 11) : y = 232 := by
  omega

theorem spike {x h : Nat} (column : 92 < x ∧ x < 116)
    (shape : h = 6 ∨ h = 11) :
    x+4 > 80 ∧ x < 120+4 ∧ 232-2 > 229 ∧ 232-h < 232 := by omega

theorem noGround {fatal down grounded : Prop}
    (alive : ¬ fatal) (hit : down → fatal) (read : grounded → down) : ¬ grounded :=
  fun g => alive (hit (read g))

theorem loose : 160+60+11 ≤ 231 ∧ 232 < 160+60+3+11 ∧ 231-2 ≤ 229 := by omega
~~~~~~

<a id="src-shocksl-py"></a>
## shockSL.py

[回到本节](README.md)

~~~~~~python
"""Reconcile the specific support concern. No Slalom reachability premise."""
from slalom import *
def staticSL():
    names='Player PlayerCollider Actor Platform Solid FallingBlock Spikes StaticMover'.split()
    files={k:sh(qbase.KB/(k+'.cs'))for k in names}
    def section(name,l,h):
        return '\n'.join(q.strip()for q in (qbase.KB/(name+'.cs')).read_text(encoding='utf-8-sig').splitlines()[l-1:h])
    for k,a,b,terms in [
        ('Player',609,611,['8f, 9f, -4f, -11f','8f, 4f, -4f, -6f']),
        ('Player',1898,1910,['Collider = hurtbox','GetComponents<PlayerCollider>','component2.Check(this)']),
        ('Player',1504,1508,['Speed.Y >= 0f']),
        ('Spikes',220,231,['player.Speed.Y >= 0f && player.Bottom <= Bottom','player.Die']),
        ('Platform',474,514,['Y = y;','MoveVExact(num2)']),
        ('Solid',207,240,['move - (int)(entity.Top - bottom)','entity.MoveVExact(moveV, entity.SquishCallback, this);']),
        ('Actor',238,260,['movementCounter.Y = 0f;','onCollide?.Invoke']),
        ('Player',3500,3537,['data.TargetPosition','TrySquishWiggle(data, 3, 5)'])]:
        s=section(k,a,b)
        need(all(v in s for v in terms),'read '+k+str(a))
    for k,a,b in [('Player',3500,3537),('Actor',67,125),('Player',1005,1029)]:
        need('Speed.'not in section(k,a,b),'recovery does not cancel vertical movement')
    return files
def checkShock():
    up=qbase.case('12','spikesUp')
    t=next(u for u in up if u['id']==2)
    need((t['x']-3400,t['y']+2920,t['width'])==(80,232,40),'static spike')
    l,r,x,h,cap=vc.bounds[0]
    need([l,r,x,h,cap]==[92,116,136,24,72],'low block')
    for a in range(l+4,r-4):
        need(all(vc.grid()[(b+24)//8][(a+24)//8]=='0' for b in range(x,232))
            and vc.grid()[(232+24)//8][(a+24)//8]=='1','descent')
        need(all(not(L+3<=a<R-3 and x<=y<=232)for L,R,y in vc.boards),'no board stop')
    clock=vc.clockC()['days'][:49]
    need(clock==yp.tw.shift_table(48,0)and clock[-5:]==[61,64,66,69,72],'coherent schedule')
    def candidates(before,after):
        return [[k,y]for k in (6,11)for y in range(222,233)if 160+before+k<=y<=232<160+after+k]
    crossing=[]
    for i,(a,b)in enumerate(zip(clock,clock[1:]),1):
        if a==b:continue
        need(0<b-a<=3,'shift')
        for k,y in candidates(a,b):
            need(y==232,'earlier support')
            for x in range(93,116):
                need(not vc.tile(x,y,k)and vc.tile(x,y+1,k),'base')
                need(x+4>80 and x-4<120 and y-2>229 and y-k<232 and y-2<=232,'hurtbox')
            crossing.append([i,a,b,k,y])
    need(crossing==[[45,61,64,11,232],[47,66,69,6,232]],'both heights')
    need([11,231]in candidates(60,63)and 60 not in clock and 231-2==229,'incoherent negative')
    need('(!optional&&t.poison)'in ck('wisp1'),'original point')
    return dict(old=FAIR,sources=staticSL(),clock=clock,events=crossing,loose=[60,63,11,231])
def checkClaim(write=False):
    a=checkShock()
    a['theorems']=chan.panes.proofs(write,SL,'Shock.lean','LowStone')
    need(len(a['theorems'])==6,'count')
    target=SL/'shock.json';need(not write or not target.exists(),'single')
    yl.keep(target,a,write)
    print(a['events'],a['loose'],sh(target))
if __name__=='__main__':checkClaim(sys.argv[1:]==['--write'])
~~~~~~

<a id="src-slabsl-py"></a>
## slabSL.py

[回到本节](README.md)

~~~~~~python
"""Movement exclusion inside the central drop, and low-zap side constraints."""
from slalom import *
def pinSL(s,k,t,bits):
    c=chan.inject
    if bits&16:
        s=c(s,'        if(gr){',r'''        if(gr){
            if(x>=189&&x<=219&&y>=55&&y<=202)continue;''')
        s=c(s,'    int shift=direct+(b.kick?3:0);',r'''    bool edgeBound=(x==92||x==116||x==148||x==188||x==220);
    if(q>=F&&edgeBound)direct=0;
    int shift=direct+(b.kick?3:0);''')
        if k=='B':
            nd=t+5-64
            s=c(s,f'ages[max(0,min({nd},day-1))]',f'ages[max(0,min({nd},day-3))]')
        s=c(s,'            emit(x+d,f-1,q,s);',r'''            if(abs(d)==5){
                if(s.l>=-1&&s.r>=-1){
                    Sky h=s;h.l=min<int>(h.l,1);h.r=min<int>(h.r,1);
                    emit(x+d,f-1,q,h);
                }
            }else emit(x+d,f-1,q,s);''')
    if bits&32:
        s=c(s,'    return key;',r'''    if(x>=134&&x<=241&&y>=98&&y<=169){
        key|=K(a.charged)<<21;
        int v=max(a.r,a.wr[0]);
        if(v>960){
            key|=K(clamp((v-960)/259,1,12))<<56;
            key|=K(a.wr[0]>0)<<61;
        }
    }
    return key;''')
    if bits&64:
        s=c(s,'    return key;',r'''    if(y>=140&&x>=190){
        int v=max(a.r,a.wr[0]);
        if(v>=1440){
            key|=K(!!a.kick)<<62;
            key|=K(a.l<0)<<47;
            key|=K(a.d>=0)<<48;
            key|=K(a.wr[0]>0)<<61;
        }
    }
    return key;''')
    # No bit 38 or 39: in phase 3 these are the support/translation class.
    if bits&128:
        s=c(s,'    return key;',r'''    if(day<=30&&y>=88&&x>=112&&x<=240){
        key|=K(a.d>=0)<<45;
        key|=K(a.charged)<<21;
        key|=K(bool(a.kick))<<62;
        if(a.r>860||a.wr[0]){
            key|=K(clamp((int(max(a.r,a.wr[0]))-720)/216,1,29))<<49;
            key|=K(bool(a.wr[0]))<<54;
        }
    }
    return key;''')
    if bits&256:
        s=c(s,'    return key;',r'''    if(x>=174&&x<=344&&y>=150&&max(a.r,a.wr[0])>=1230){
        int v=max(int(a.r),int(a.wr[0]));
        key&=~(K(63)<<56);
        key|=K(clamp((v-1200)/128,0,31))<<56;
        key|=K(a.wr[0]>0)<<61;
    }
    return key;''')
    if bits&512:
        s=c(s,'    return key;',r'''    if(x<=295&&y<=222&&max(a.r,a.wr[0])>=1580){
        key|=K(a.charged)<<21;
        key|=K(!!a.kick)<<62;
        key&=~(K(63)<<56);
        key|=K(min(31,(int(max(a.r,a.wr[0]))-1580)/253))<<56;
        key|=K(!!a.wr[0])<<61;
        key|=K(bool(a.grace))<<26;
        key|=K(a.r>1499)<<42;
        key|=K(a.d>0)<<47;
        key|=K(a.clk>=10)<<40;
        key|=K(a.clk>=6)<<41;
    }
    return key;'''.replace('key|=K(bool(a.grace))<<26;','key|=K(bool(a.grace))<<44;'))
    if bits&1024:
        need(k=='A','left appointment')
        s=c(s,'    if(day==4||day==6||day==7)supply(1);','''    if(day==4||day==6)supply(1);
    if(day==7||day==13){supply(0);supply(1);}''')
        s=c(s,'        if(slot==0)a.charged=0;',r'''        if(slot==0)a.charged=0;
        if(slot<2){
            int lo=day<=6?(slot?78:74):day==7?(slot?67:59):(slot?55:49);
            if(y<lo)continue;
            if(day<=6||slot){
                a.attack=a.mark=a.high=0;
                if(q==C)a.jump=0;
                else a.u=min<int>(a.u,105*YS);
            }else if(q==C){a.high=0;a.jump=0;}
        }''')
    return s
~~~~~~

<a id="src-slalom-py"></a>
## slalom.py

[回到本节](README.md)

~~~~~~python
"""Slalom: independent transactions on the last lip of 12."""
from pathlib import Path
import sys,json,inspect,collections
SL=Path(__file__).resolve().parent
sys.path.insert(0,str(SL.parent/'fairlead12'))
from fair import *
import cleft,verify_cleft12 as vc
from cleft import *
TSL=SL/'trial';CSL=SL/'checks'
FAIR='ef9c13f1fed90b0d6f6b2a910c50a31e2cc5c1a99b7a3812564ed313e22e6230'
def priorSL():
    need(sh(FA/'certificate.json')==FAIR,'fairlead')
    return cert('fairlead12')
def ck(q):
    return (CC/(q+'.cpp')).read_text(encoding='utf8')
def signedSL(s,mode=1):
    if not mode:return s
    c=chan.inject
    s=c(s,'b.clk>=6)a.charged=1;', 'b.clk>=7)a.charged=1;')
    s=c(s,'int mx=sign>0?a.r:a.l;',r'''int mx=sign>0?a.r:a.l;
            int lowSK=max(0,-int(sign>0?a.l:a.r));''')
    s=c(s,'h.r=upper;h.l=-lower;}',r'''h.r=upper;h.l=-max(lower,lower==1221?-mul(-lowSK):lowSK);}''')
    return c(s,'else {h.l=upper;h.r=-lower;}',r'''else {h.l=upper;h.r=-max(lower,lower==1221?-mul(-lowSK):lowSK);}''')
def demandSL(s,t,dt=0):
    a=ck('last')
    k=a[a.index('    int rise=',a.index('void early(')):a.index('    terminal();',a.index('void early('))]
    k=k.replace('l<112','l<'+str(t)).replace('135-1-l',str(t+23)+'-1-l').replace('127-1-l',str(t+15)+'-1-l')
    need(f'bool neck=head({t+15}-1-l)>=2797000;'in k and k.count(str(t+23)+'-1-l')==6,'distinct dates')
    return between(s,'    int needZ='if '    int needZ=' in s else '    int rise=max(0,(int(a.ay)','    terminal();',k)
def drySL(plan):
    law,t,mul=plan.split('.');t=int(t)
    if law=='S0' or law=='S1':
        n,m,s,g=vc.firstC(f'{law}.{t}.3')
    elif law=='R1' or law=='S2':
        n,m,s,g=vc.awakeC(f'{law}.{t}.3')
    else:
        n,m,s,g=vc.stitchC(f'S3.{t}.{int(law[1:])}')
    off=t+20-n
    s=demandSL(s,t)
    s=signedSL(s,int(mul))
    return n,m,s,g
def playSL(name,plan,fn=drySL,prev=None,limit=510):
    n,m,s,g=fn(plan)
    return od.trialsH(name,n,m,s,folder=TSL,lens=name.endswith('b'),hist=name.endswith('h'),
        prior=TSL/(prev+'.bin')if prev else None,footprint=g,timeout=limit)
if __name__=='__main__':
    for z in sys.argv[1:]:
        k,t,*prev=z.split(':')
        playSL(k,t,prev=prev[0]if prev else None)

def narrowSL(plan):
    law,t,bits=plan.split('.')
    n,m,s,g=drySL(plan)
    need(law[0]=='S','static')
    if int(bits)&2:
        s=vc.rampC(s,3)
    from spineSL import refineSL
    return n,m,refineSL(s,int(bits)),g
~~~~~~

<a id="src-spinesl-py"></a>
## spineSL.py

[回到本节](README.md)

~~~~~~python
"""Suppress joined age/subpixel loans only where the cut actually lives."""
from slalom import *
def refineSL(s,bits,base=0):
    if bits<=3:return s
    c=chan.inject
    key=r'''    if(((x>=216&&x<=335&&y>=171&&(modeSL&4))
         ||(x>=143&&x<=230&&y>=141&&(modeSL&8))
         ||(x>=320&&y>=128&&(modeSL&16))
         ||(x>=101&&x<=172&&y>=145&&(modeSL&32)))
            &&max(a.r,a.wr[0])>=((modeSL&64)?620:845)){
        int r=max(int(a.r),int(a.wr[0]));
        K z=(r+25*(day+baseSL))/((modeSL&128)?7:20);
        z=z*7+(!!a.wr[0]+!!a.wr[1]+!!a.wr[2]+!!a.wr[3]);
        z=z*12+min(11,int(a.clk));
        z=z*6+a.grace;
        z=z*4+(a.leg+2*a.i1);
        z=z*4+bool(a.refund)+2*bool(a.extra);
        z=z*4+(a.l<0)+2*(a.r>0);
        z=z*13+min(12,int(a.jump));
        z=z*3+bool(a.high)+bool(a.half)*2;
        z=z*40+((a.d+14400+25)/900);
        z=z*4+bool(a.d>=0)+2*bool(a.kick);
        if(modeSL&256){
            z=z*8+(a.u+14400)%900/120;
            z=z*40+(a.d+a.u)/900;
            z=z*6+a.ay/601;
        }
        if(modeSL&512){
            z=z*8+a.ax/451;
            z=z*8+int(a.bx)/451;
        }
        if(modeSL&1024)z=z*18+int(a.kick);
        if(modeSL&2048)z=z*8000+K(r);
        z^=z>>31;z*=0xC6A4A7935BD1E995ULL;z^=z>>23;
        key=(key&(((K(1)<<30)-1)|(K(3)<<62)))|((z>>32)<<30);
    }
'''
    key='    constexpr unsigned modeSL='+str(bits)+';constexpr int baseSL='+str(base)+';\n'+key
    s=c(s,'    return key;',key+'    return key;')
    if bits&4096:
        h=int(s.split("bool lift=u>=required[clamp(")[1].split('-1-')[0])
        s=c(s,'    if(!((unsigned(left)',f'''    if(!a.mark&&q!=S&&{h}-1-l<=21&&height<=2744&&u<=390)lift=false;
    if(!((unsigned(left)''')
    if bits&8192:
        h=int(s.split("bool lift=u>=required[clamp(")[1].split('-1-')[0])
        s=c(s,'    if(!((unsigned(left)',f'''    if({h}-1-l<=20&&height<=2744&&u<=325)lift=false;
    if(!((unsigned(left)''')
    return s
~~~~~~

<a id="src-telescope-py"></a>
## telescope.py

[回到本节](README.md)

~~~~~~python
from porter import *
def exhibit(tag,plan,prev,mode='',cnt=800):
    n,m,s,g=getSL(plan)
    s=tightSL(tileSL(s))
    s=between(s,'void terminal(){','void early(',r'''int bidsPaid;
void terminal(){++exits;}
''')
    s=chan.inject(s,'    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}',r'''    #pragma omp critical
    {
        if(++bidsPaid<=WMAX){
            cout<<"Bid "<<l<<" "<<height<<" "<<u<<" "<<left<<" "<<neck<<" "<<lift<<" ";
            print(address(x,y,q,a,0),a);
            cout<<" "<<int(a.d)<<" "<<int(a.leg)<<" "<<int(a.i1)<<" "<<int(a.extra)<<endl;
        }
    }'''.replace('WMAX',str(cnt)))
    if mode=='track':
        s=chan.inject(s,'        report(*src,firstTab,lastTab,*dst);',r'''        report(*src,firstTab,lastTab,*dst);
        if(day>=18){
            Spot *best=nullptr;int score=-999;
            dst->each([&](Spot&p){
                int merit=Q*X(p.id)+int(p.a.ax);
                if(merit>score){score=merit;best=&p;}
            });
            if(best){cout<<"Front "<<day<<" ";print(best->id,best->a);cout<<endl;}
        }''')
    out=liveSL(tag,s,n,m,g,['-',TSL/(prev+'.bin')],threads=5)
    R=[list(map(int,x.split()[1:]))for x in out.splitlines()if x.startswith('Bid ')]
    for p in sorted(set((a[0],*a[3:6],a[8],a[9],a[21])for a in R))[:12]:
        A=[a for a in R if (a[0],*a[3:6],a[8],a[9],a[21])==p]
        print(p,len(A),[(min(a[j]for a in A),max(a[j]for a in A))for j in (1,2,10)])
if __name__=='__main__':
    for v in sys.argv[1:]:exhibit(*v.split(':'))
~~~~~~

<a id="src-tight-py"></a>
## tight.py

[回到本节](README.md)

~~~~~~python
"""Bound outstanding cross-cell traffic, independent of duplicate rate.
Serial folds for the final partial tranche, owner lock for a full tranche.
Read/write ledgers use this alternative for pressure testing too."""
from tiled import *
def tightSL(s,cap=128):
    c=chan.inject
    recording='runReverse(' in s
    s=c(s,'    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];', '    int edge[2][2]; int8_t snap,side[2][2],nudge[2][2],drop[2];')
    # No change to the signed 16-bit coordinates or the grid.
    s=c(s,'    vector<uint32_t> order;','')
    s=s.replace('order.clear();','').replace('order.push_back(i);','')
    s=between(s,'    void wipe(){','z.clear();','    void wipe(){fill(head.begin(),head.end(),0);')
    s=between(s,'    void fold(){','};\nstruct Tank{',r'''    omp_lock_t commit;
    Segment(){omp_init_lock(&commit);}
    ~Segment(){omp_destroy_lock(&commit);}
    Segment(const Segment&)=delete;
    Segment& operator=(const Segment&)=delete;
    void flush(int w){
        auto &v=box[w].mail;
        for(auto &p:v){FOLDPOINT}
        v.clear();
    }
    void fold(){
        for(int w=0;w<LANES;w++)flush(w);
    }
    void batch(Spot p){
        auto &v=box[who].mail;
        v.push_back(p);
        if(v.size()==CAP){
            omp_set_lock(&commit);
            flush(who);
            omp_unset_lock(&commit);
        }
    }
'''.replace('CAP',str(cap)).replace('FOLDPOINT',
    'auto nr=strip.put(p.id,p.a,0);if(watch)rows[p.prev].arc.at(p.score)=idAt(tileOf(p.id),nr);' if recording else 'strip.put(p.id,p.a,p.prev);'))
    s=c(s,'    Tank():g(BN){}','''    Tank():g(BN){}
    long long retired=-1;
    void drain(){
        retired=size();
        for(auto &s:g)if(s.strip.z.capacity()>1024) s.strip=Strip();
        else s.strip.wipe();
    }''')
    s=c(s,'void wipe(){for(auto &s:g)', 'void wipe(){retired=-1;for(auto &s:g)')
    s=c(s,'size_t size(){size_t u=0;', 'size_t size(){if(retired>=0)return retired;size_t u=0;')
    if recording:
        s=c(s,'if(sending<0||sending==i){','if(sending<0){')
        s=c(s,'to.box[who].mail.push_back({key,unsigned(sending),off,a});','to.batch({key,unsigned(sending),off,a});')
        finish='    pass++;\n}'
    else:
        s=c(s,'if(sending<0||sending==i)to.strip.put(key,a,prev);','if(sending<0)to.strip.put(key,a,prev);')
        s=c(s,'else to.box[who].mail.push_back({key,prev,0,a});','else to.batch({key,prev,0,a});')
        finish='        for(int i=0;i<BN;i++)to.g[i].fold();\n    }\n}'
    old='bool held=false;' in s
    if old:s=c(s,'template<class F>void act(Tank &from,', 'extern bool held;\ntemplate<class F>void act(Tank &from,')
    s=c(s,finish,finish[:-1]+('    if(!held)from.drain();\n}'if old else '    from.drain();\n}'))
    need('order'not in s.replace('unordered','').replace('recorder',''),'spare index')
    return s
def lowMemSL(nm,plan,prev=None,z='dry',width=128,nth=9):
    if z=='dry':
        from adjSL import landSL
        n,m,s,g=landSL(plan)
    elif z=='high':
        from billows import highSL
        n,m,s,g=highSL(plan)
    elif z=='water':
        from water import waterSL
        n,m,s,g=waterSL(plan)
    else:raise ValueError(z)
    from trialSL import monitorSL
    s=tightSL(tileSL(s),width)
    s=monitorSL(s,int(plan.split('.')[1]))
    s=s.replace('    for(int pt=112;', '    #pragma omp critical\n    for(int pt=112;')
    lens=TSL/(prev+'.bin') if prev else '-'
    r=liveSL(nm,s,n,m,g,['-',lens],threads=nth)
    print([w for w in r.splitlines()if w.startswith('All ')],flush=True)
def testSlots(key,ref,th=7):
    n,m,s,g,*_=vc.stationsC()[ref](ref)
    s=tightSL(tileSL(s))
    r=liveSL(key,s,n,m,g,threads=th)
    need(r==(CC/(ref+'.out')).read_bytes().decode(),'equivalent tables')
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,b,*old=a.split(':')
        if '.' not in b:testSlots(k,b)
        else:lowMemSL(k,b,old[0]if old else None,'high' if b[0]in'ABJ'else 'water'if b[0]in'WPQT'else'dry')
~~~~~~

<a id="src-tiled-py"></a>
## tiled.py

[回到本节](README.md)

~~~~~~python
"""Parallel permutations of the scalar enclosure; no cut is decided by order."""
from slalom import *
import re
def tileSL(s):
    c=chan.inject
    e='Tank phase56;' in s
    w='bool held=false;' in s
    s='#include <omp.h>\n#ifndef LANES\n#define LANES 9\n#endif\n'+s
    s=c(s,'long long trans[5];',r'''struct alignas(64) Subtotals{
    uint64_t cleared=0,red=0,inf=0,terminalCount=0;
    int g[10]={};long long moves[5]={};
};
Subtotals laneStat[LANES];
thread_local Subtotals *mine=laneStat;
#define probed mine->cleared
#define trans mine->moves
#define redEdges mine->red
#define infected mine->inf
#define exits mine->terminalCount
#define gauge mine->g''')
    s=c(s,'uint64_t probed=0,redEdges=0,infected=0,claimed=0,exits=0;', 'uint64_t claimed=0;')
    s=c(s,'int gauge[10];','')
    for v in ['int inlet=0;','unsigned parent;', 'int victory=-1;', 'K finalKey;', 'Sky finalA;', 'bool blank;']+(['bool mightHaveGrace;']if 'bool mightHaveGrace;'in s else [])+(['int chart;']if 'int chart;'in s else [])+(['std::unordered_map<uint64_t,Meta> cached;']if e else []):
        s=c(s,v,'thread_local '+v)
    # A strip owns a small open-addressing dictionary. A hash match
    # without the full key never authorizes a join.
    s=c(s,'struct Tank{','struct Strip{')
    s=c(s,'Tank(){init(1<<13);}', 'Strip(){init(128);}')
    s=c(s,'constexpr int levelId=',(SL/'tiles.hpp').read_text()+'\nconstexpr int levelId=')
    i=s.index('void drive(){');j=s.index('    for(size_t i=src->z.size();',i)
    k=s.index('    for(size_t i=firstTab.z.size();',j)
    h=s.index('    for(size_t i=lastTab.z.size();',k)
    end=s.index('\n}',h)
    intake,post=s[j:k].split('\n    }\n',1)
    new=s[i:j].replace('fill(begin(gauge),end(gauge),0);','daystart();')
    new+='    act(*src,'+('phase56' if e else 'firstTab')+',[](Spot&z){\n        '+intake.split('auto &z=src->z[i];',1)[1]+'\n    });\n'
    if e:
        x,y=post.split('    for(auto &v:phase56.z){')
        need(y.endswith('    }\n'),'phase56')
        new+=x+'    act(phase56,firstTab,[](Spot&v){'+y[:-6]+'    });\n'
    else:need(not post.strip(),'extra before sweep')
    for a,b,f in [(k,h,'firstTab,lastTab'),(h,end,'lastTab,*dst')]:
        u,v=s[a:b].strip().split('\n',1);need(v.endswith('}'),'phase23')
        new+='    act('+f+',[](Spot&z){\n'+v[:-1]+'});\n'
    s=s[:i]+new+s[end:]
    if w:
        s=c(s,'for(auto &p:dst->z)all->put(p.id,p.a,p.prev);','dst->each([&](Spot&p){all->put(p.id,p.a,p.prev);});')
        s=c(s,'if(dst->z.empty())break;','if(!dst->size())break;')
    if 'req(argc==11' in s:
        s=between(s,'    req(argc==11','    for(day=open;','    int open=1,close=stopAt;\n')
        s=between(s,'    if(close!=stopAt){','    if(!support.empty()){','')
    i=s.index('        cout<<day<<');j=s.index('        swap(src,dst);',i)
    s=s[:i]+'        report(*src,firstTab,lastTab,*dst);\n'+s[j:]
    s=c(s,'    cout<<"Cleared "','    closeBooks();\n    cout<<"Cleared "')
    need(all(v not in s for v in ['->z','Tab.z','.z.size();i--','phase56.z']),'not all loops converted')
    return s
TFLAGS=('-fopenmp','-ffp-contract=off','-march=x86-64-v3')
def liveSL(tag,prog,n,m,g,foot=(),threads=9,timeout=510):
    folder=TSL; t0=time.monotonic()
    p=folder/(tag+'.data');need(not p.exists(),'output exists')
    with tempfile.TemporaryDirectory(dir=folder)as temp:
        path=Path(temp);world=path/'g';world.write_bytes(g.encode())
        try:
            b=chan.hall.compile(path,prog,flags=(*TFLAGS,'-DLANES='+str(threads)))
            r=wsl('/usr/bin/prlimit','--as=15900000000','--','/usr/bin/env','MALLOC_ARENA_MAX=6',b,world,str(n),str(m),'0',*(foot or ('-','-')),timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            bad=folder/f'run-{tag}-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:455],str(exc.stdout)[-240:]);raise
    p.write_bytes(r.encode())
    rows=yl.stripH(tag,r)
    print(tag,n,round(time.monotonic()-t0,2),r.splitlines()[-1],max(r[4]for r in rows),flush=True)
    return r
def pivotSL(q,tag,n=0,threads=9):
    k=vc.stationsC()
    top,m,s,g,own,prev=k[q](q)
    need(not n or n<=top,'date')
    foot=[]
    import gzip
    with tempfile.TemporaryDirectory(dir=TSL)as d:
        for name in ((q if own else None),prev):
            if name:
                t=Path(d)/name;t.write_bytes(gzip.decompress((CC/(name+'.gz')).read_bytes()))
                foot.append(t)
            else:foot.append('-')
        s=tileSL(s)
        if n and n<top:
            s=s.replace('day<=stopAt;day++',f'day<={n};day++').replace('if(!support.empty()){\n        uint32_t tail','if(false){\n        uint32_t tail')
        r=liveSL(tag,s,top,m,g,foot,threads)
        ref=(CC/(q+'.out')).read_bytes().decode()
        need((r==ref) if not n else (yl.stripH(q,r)==yl.stripH(q,ref)[:n]),'scalar reference '+q)
if __name__=='__main__':
    for k in sys.argv[1:]:
        tag,q,n,p=k.split(':')
        pivotSL(q,tag,int(n),int(p))
~~~~~~

<a id="src-tiles-hpp"></a>
## tiles.hpp

[回到本节](README.md)

~~~~~~cpp
// Per macro-cell inboxes. A scatter phase processes each source cell
// exactly once. Local writes stay with their unique owner. All other
// writes go to the sender's box; barrier before the separate gather.
constexpr int TW=16,TH=16,BX=32,BY=16,BN=BX*BY;
int tileOf(K id){return X(id)/TW+BX*(Y(id)/TH);}
thread_local int sending=-1,who=0;
struct alignas(64) Box{vector<Spot> mail;};
struct alignas(64) Segment{
    Strip strip;
    array<Box,LANES> box;
    void fold(){
        for(auto &part:box){
            auto &v=part.mail;
            for(auto &p:v)strip.put(p.id,p.a,p.prev);
            if(v.capacity()>512)vector<Spot>().swap(v);else v.clear();
        }
    }
};
struct Tank{
    vector<Segment> g;
    Tank():g(BN){}
    void wipe(){for(auto &s:g)s.strip.wipe();}
    void put(K key,const Sky &a,unsigned prev){
        int i=tileOf(key);
        auto &to=g[i];
        if(sending<0||sending==i)to.strip.put(key,a,prev);
        else to.box[who].mail.push_back({key,prev,0,a});
    }
    size_t size(){size_t u=0;for(auto &p:g)u+=p.strip.z.size();return u;}
    template<class F>void each(F call){
        for(auto &s:g)for(auto &v:s.strip.z)call(v);
    }
};
template<class F>void act(Tank &from,Tank &to,F call){
    req(&from!=&to,"buffer alias");
    #pragma omp parallel num_threads(LANES)
    {
        who=omp_get_thread_num();mine=laneStat+who;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<BN;i++){
            sending=i;
            auto &v=from.g[i].strip.z;
            for(size_t k=v.size();k-->0;)call(v[k]);
        }
        sending=-1;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<BN;i++)to.g[i].fold();
    }
}
void daystart(){
    for(auto &r:laneStat)fill(begin(r.g),end(r.g),0);
}
void report(Tank&src,Tank&first,Tank&last,Tank&dst){
    cout<<day<<' '<<src.size()<<' '<<first.size()<<' '<<last.size()<<' '<<dst.size()<<' ';
    for(int i=0;i<10;i++){int x=0;for(auto &r:laneStat)x=max(x,r.g[i]);cout<<x<<' ';}
    for(int i=0;i<5;i++){long long x=0;for(auto &r:laneStat)x+=r.moves[i];cout<<x<<' ';}
    cout<<endl;
}
void closeBooks(){
    for(int i=1;i<LANES;i++){
        auto &r=laneStat[i];
        probed+=r.cleared;redEdges+=r.red;infected+=r.inf;exits+=r.terminalCount;
    }
}
~~~~~~

<a id="src-trialsl-py"></a>
## trialSL.py

[回到本节](README.md)

~~~~~~python
"""Numeric pilots, never a receipt. Measure individual branch marginals."""
from slalom import *
def monitorSL(s,t):
    c=chan.inject
    s=c(s,'void early(int x,int y,int q,Sky a){',r'''int bids[48][3];int lower[3]={1000,1000,1000};
void early(int x,int y,int q,Sky a){''')
    i=s.index('    bool left=l<')
    j=s.index('    terminal();',i)
    k=s.index('    if(victory<0)',j)
    z=s.index('\n}',k)
    most=s[i:s.index('    if(!((unsigned(left)',i)]
    # Endpoint checks independent from the forward budget.
    most=most.replace('l<'+str(t)+';', 'l<pt;').replace(str(t+15)+'-1-l','pt+14-l').replace(str(t+23)+'-1-l','pt+22-l')
    s=s[:i]+r'''    for(int pt=112;pt<=MAXT;pt++){
'''.replace('MAXT',str(t))+most+r'''    if(left||neck||lift){
        ++exits;
        for(int j=0;j<3;j++)if(j==0?left:(j==1?neck:lift)){
           bids[pt-112][j]++;
           if(pt<lower[j]){lower[j]=pt;
              cout<<"Cheap "<<pt<<" "<<j<<" "<<l<<" "<<height<<" "<<u<<" ";print(address(x,y,q,a,0),a);cout<<endl;}
        }
    }
    }'''+s[z:]
    s=c(s,'    cout<<"Cleared "',r'''    for(int i=0;i<=MAXT-112;i++)cout<<"All "<<i+112<<" "<<bids[i][0]<<" "<<bids[i][1]<<" "<<bids[i][2]<<endl;
    cout<<"Cleared "'''.replace('MAXT',str(t)))
    return s
def heat(f):
    lines=(TSL/(f+'.out')).read_text().splitlines()
    for k in lines:
        if k.startswith('Cheap '): print(k,flush=True)
    a=[k for k in lines if k.startswith('All ')];print(a[-3:],flush=True)
def pilotSL(plan):
    n,m,s,g=drySL(plan)
    t=int(plan.split('.')[1])
    return n,m,monitorSL(yl.redH(s),t),g
if __name__=='__main__':
    for x in sys.argv[1:]:
        k,v,*b=x.split(':')
        playSL(k,v,pilotSL,b[0] if b else None)
        heat(k)
~~~~~~

<a id="src-verify-slalom-py"></a>
## verify_slalom.py

[回到本节](README.md)

~~~~~~python
"""Recompose one sealed query or check the whole combined ledger.
A cached check verifies all source/row digests, masks/ancestry, side
conditions, controls and Lean kernels. A --job also re-executes the C++."""
from slalom import *
from levySL import *
from auditSL import *
def sourcesSL():
    old=priorSL()
    anc=sourcesFA()
    need(anc==old['parents'],'references')
    for k,v in old['files'].items():need(sh(FA/k)==v,'predecessor '+k)
    for k,(v,_) in old['sources'].items():need(sh(qbase.KB/(k+'.cs'))==v,'source '+k)
    anc['fairlead12']=FAIR
    return anc
def filesSL():
    selected=[p for p in SL.iterdir()if p.suffix in ('.md','.py','.lean','.hpp','.log')or p.name=='shock.json']
    selected+=list(CSL.iterdir())+[TSL/k for k in examples]
    need(len(list(CSL.iterdir()))==104,'checks count')
    return {p.relative_to(SL).as_posix():sh(p) for p in sorted(selected)}
def recomposeSL(tag,rec,rate):
    p=CSL/(tag+'.cpp')
    s=p.read_text()
    days=rec['n']if 'n'in rec else rec['limit']
    price=int(rec['plan'].split('.')[1])
    b=price+20-days
    need(price>=rate and b>=0,'no weaker checkout')
    # Queries for two later tariffs must not be confused by text substitution.
    need(f'int l=day+{b};' in s and f'bool left=l<{price};'in s and
      f'bool neck=head({price+15}-1-l)>=2797000;'in s and
      f'bool lift=u>=required[clamp({price+23}-1-l,0,25)]&&head({price+23}-1-l)>=2798000;' in s,
      'all three conditions '+tag)
    need('b.prev|=prev;b.a.join(a);'in s and
        'if(support.empty()||parent)' in s and 'exit(5);'in s and 'runReverse'not in s,'forward '+tag)
    need('omp_set_lock(&commit)'in s and 'if(sending<0)to.strip.put'in s
        and 'if(v.size()==128)'in s and 'if(!permitted('in s,'partition '+tag)
    return [price,b,days]
def layersSL():
    allrows={}
    terminal=[]
    edges=0
    alarms=0
    dates={}
    for k,(plan,old,ask)in entriesSL().items():
        r=paidSL(k,'read')
        need(r['plan']==plan and r['prev']==old and bool(r['cut'])==ask,'plan')
        need(r['basis']==(allrows[old]['cut']if old else None),'projection '+k)
        if old:need(allrows[old]['cut'] and allrows[old]['n']>=r['n'],'lens '+k)
        edges+=r['census']['Cleared']
        alarms+=r['census']['terminal']
        if not ask:terminal.append(k)
        allrows[k]=r
        dates[k]=recomposeSL(k,r,120)
    need(terminal==['dwon','u2','to1','to2','to3','right','early','late'],'tree')
    need({k for k,r in allrows.items() if r['cut']}=={r['prev']for r in allrows.values()}-{''},'no orphan')
    need(allrows['s10']['home']==[[12,6,6,0]]and allrows['dwon']['home']==[[12,0,0,0]],'R at plate')
    for k in ('left1','left2'):
        r=amberSL(k,'read')
        allrows[k]=r
        dates[k]=recomposeSL(k,r,120)
        edges+=r['hits']
    a,b=allrows['left1'],allrows['left2']
    need((a['first'],a['last']+1,b['first'],b['last'],b['limit'])==(1,49,49,76,76),'left clock')
    need(a['code']==b['code']and a['outgoing']==b['incoming']and a['size']==19027364,'carry')
    need({z['world']for z in allrows.values()}=={yl.digestH(yp.t.geom12().encode())},'world')
    need(edges==93751958138 and alarms==20309118,'known totals')
    return dict(runs=allrows,leaves=terminal+['left2'],tariffs=dates,checked=edges,alarms=alarms)
def verifySL(mode):
    dst=SL/'certificate.json'
    need(mode!='write' or not dst.exists(),'single')
    files=filesSL()
    a=sourcesSL()
    checkClaim(False)
    b=chan.panes.proofs(False,SL,'LedgerSL.lean','Slalom')
    need(len(b)==26,'logic')
    c=lowCoverageSL()
    d=layersSL()
    tests=dict(transport=matchSL(),shadow=pressureSL(False))
    pack=dict(**closeSL(),parents=a,cover=c,layers=d,controls=tests,lean=b,files=files)
    need(filesSL()==files,'no race')
    print(len(files),d['checked'],d['leaves'],pack['bill']['after9'],pack['bill']['lower'],pack['bill']['gap'])
    if mode!='preview':
        yl.keep(dst,pack,mode=='write')
        print(sh(dst))
def rerunSL(k):
    if k in entriesSL():paidSL(k,'verify')
    elif k in ('left1','left2'):amberSL(k,'verify')
    elif k=='shadow':print(pressureSL(True))
    elif k=='drip':print(leftSL('verify'))
    else:raise ValueError(k)
if __name__=='__main__':
    opts=sys.argv[1:]
    if not opts or opts in (['--write'],['--preview']):verifySL(opts[0][2:] if opts else 'read')
    elif opts==['--list']:print(*entriesSL(),'left1 left2 drip shadow')
    else:
        need(opts[:1]==['--job']and len(opts)>1,'command')
        for k in opts[1:]:rerunSL(k)
~~~~~~

<a id="src-water-py"></a>
## water.py

[回到本节](README.md)

~~~~~~python
"""Low #21 alone: dated initial conditions and the earned posture."""
from billows import *
def waterSL(plan):
    ttip,t,bits=plan.split('.');bits=int(bits);t=int(t)
    k=ttip[0];h=int(ttip[1:]or'0')
    tag='ground'+str(h)if k=='W'else 'branch'+k
    day=dict(W=28,P=28,Q=30,T=37)[k]
    s=retimeSL(ck(tag),day,t)
    c=chan.inject
    if bits&1:s=signedSL(s)
    if bits&2:
        if k=='W':
            s=c(s,'if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;',r'''if(optional&&x>116)continue;
            if((!t.floor&&!support)||a.d<0||(!optional&&t.poison))continue;''')
        if bits&4:
            s=c(s,'    auto &t=at(x,y);\n    if(b.refund)b.reverse(130*XS);',r'''    auto &t=at(x,y);
    if(optional&&(x<92||x>116)){
        b.r=min<int>(b.r,325*XS);b.l=min<int>(b.l,325*XS);
        for(auto &v:b.wr)v=min<int>(v,325*XS);
        for(auto &v:b.wl)v=min<int>(v,325*XS);
        if(b.r+b.l<0)return;
    }
    if(b.refund)b.reverse(130*XS);''')
    if bits&8:s=fallSL(s)
    if bits&16:
        need(k in 'PQT','no promotion')
        if k=='T':
            day=38
            s=c(s,'int l=day+37;','int l=day+38;')
            u=t+6-37
            s=c(s,f'if(day>={u}){{',f'if(day>={u-1}){{')
            for n in (u,u+16):s=c(s,f'({n}-day)',f'({n-1}-day)')
        else:
            s=c(s,'        src->put(address(x,y,q,a,0),a,0);',r'''        if(tag||y<HEAD)returnIfSkipped;
        a.grace=0;a.attack=0;a.high=0;
        if(q==C)a.jump=0;
        else{
            a.d=160*YS;a.u=105*YS;
            a.l=250*XS;for(auto &v:a.wl)v=250*XS;
        }
        src->put(address(x,y,q,a,0),a,0);'''.replace('HEAD','169||q!=C' if k=='P'else '153').replace('returnIfSkipped','continue'))
    if bits&32:
        s=c(s,'    return key;',r'''    if(x>=152&&x<=262&&y>=144){
        if(q<=C)key|=K(min(10,(max(0,int(a.d))+1439)/1440))<<38;
        key|=K(bool(a.i1))<<50;key|=K(bool(a.leg))<<51;
    }
    return key;''')
    if bits&64:
        s=c(s,'    return key;',r'''    if(x>=225&&y>=136){
        key|=K(min(12,int(a.clk)))<<48;
        if(x>=300)key|=K(bool(a.leg)+2*a.i1)<<52;
        if(x<305)key|=K(bool(a.jump))<<53;
    }
    return key;''')
    if bits&128:
        s=c(s,'    return key;',r'''    if(x>=110&&x<=340&&y>=135){
        key&=~(K(63)<<56);
        key|=K(clamp((int(max(a.r,a.wr[0]))-765)/65,0,31))<<56;
        key|=K(a.wr[0]>0)<<61;
        if(a.wr[0]&&x<=256)key|=K(!!a.wr[1]+2*!!a.wr[2]+4*!!a.wr[3])<<47;
    }
    return key;''')
    if bits&256:
        s=c(s,'    return key;',r'''    if(x>=110&&x<=327&&y>=135){
        key|=K(a.d>0)<<37;
        key|=K(!(a.high||a.jump||a.half))<<46;
        if(q<=C)key|=K(a.grace>0)<<45;
        if(x<=233)key|=K(a.refund>0)<<52;
    }
    return key;''')
    if k=='T' and h in (1,2,3):
        need(day==38,'epoch')
        if h==1:
            s=c(s,'        src->put(address(x,y,q,a,0),a,0);',r'''        if(y<151)continue;
        a.grace=0;a.attack=0;a.high=0;
        if(q==C)a.jump=0;
        else{
            a.u=105*YS;a.d=180*YS;
            a.l=265*XS;for(auto &v:a.wl)v=265*XS;
        }
        src->put(address(x,y,q,a,0),a,0);''')
        elif h==2:
            s=c(s,'        src->put(address(x,y,q,a,0),a,0);',r'''        a.charged=0;a.grace=0;
        if(q==C){a.high=0;a.jump=0;}
        src->put(address(x,y,q,a,0),a,0);''')
        else:
            s=c(s,'int l=day+38;', 'int l=day+49;')
            u=t+6-38
            s=c(s,f'if(day>={u}){{',f'if(day>={u-11}){{')
            for n in (u,u+16):s=c(s,f'({n}-day)',f'({n-11}-day)')
            day=49
    if k=='Q' and h==9:
        need(bits&16 and day==30,'combined')
        s=c(s,'int l=day+30;', 'int l=day+28;')
        u=t+6-30
        s=c(s,f'if(day>={u}){{',f'if(day>={u+2}){{')
        for n in (u,u+16):s=c(s,f'({n}-day)',f'({n+2}-day)')
        day=28
    if bits>>10:
        from spineSL import refineSL
        s=refineSL(s,bits>>10,day)
    return t+20-day,64 if k=='W'else 69,s,yp.t.geom12()
if __name__=='__main__':
    from tight import lowMemSL
    for a in sys.argv[1:]:
        k,b,*old=a.split(':')
        lowMemSL(k,b,old[0]if old else None,'water')
~~~~~~
