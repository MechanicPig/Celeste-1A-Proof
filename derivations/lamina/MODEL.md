# lamina · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Lamina.lean](Lamina.lean)

- [latlas.py](#src-latlas-py)
- [laxis.py](#src-laxis-py)
- [lbase.py](#src-lbase-py)
- [lcheck.py](#src-lcheck-py)
- [lcut.py](#src-lcut-py)
- [lfacts.py](#src-lfacts-py)
- [lgate.py](#src-lgate-py)
- [lheight.py](#src-lheight-py)
- [linventory.py](#src-linventory-py)
- [llaw.py](#src-llaw-py)
- [llens.py](#src-llens-py)
- [lnegative.py](#src-lnegative-py)
- [lopen.py](#src-lopen-py)
- [lpin.py](#src-lpin-py)
- [lpositive.py](#src-lpositive-py)
- [lread.py](#src-lread-py)
- [lscope.py](#src-lscope-py)
- [lshaft.py](#src-lshaft-py)
- [lsign.py](#src-lsign-py)
- [lstart.py](#src-lstart-py)
- [lsteam.py](#src-lsteam-py)
- [lstep.py](#src-lstep-py)
- [ltrial.py](#src-ltrial-py)
- [lwin.py](#src-lwin-py)
- [ribbons.cc](#src-ribbons-cc)
- [Steps.lean](#src-steps-lean)
- [verify_lamina.py](#src-verify-lamina-py)

<a id="src-latlas-py"></a>
## latlas.py

[回到本节](README.md)

~~~~~~python
"""Implement lifted necessary-condition layers with independent positive coverage."""
from lbase import *
def ribbonsL(s,review=False,band=0):
    c=chan.inject
    ribbons=(LU/'ribbons.cc').read_text(encoding='utf8')
    if '// directedL' in s:
        # The two-valued public field is kept backward-compatible:
        # 0 = no hop, 1 = may have hop. A distinct westward refund bit
        # lives only within the current expansion and is forgotten on disk.
        ribbons=mx.overlay(ribbons,[
           ('a.refund,a.hop,a.charged,','a.refund,uint8_t(a.hop>1),a.charged,'),
           ('a.hop>hop','(a.hop>1&&!hop)'),
           ('b.hop=hop;','b.hop=hop?2:1;')])
    if review:
        # Do not implement the intersection with the same vector operation.
        ribbons=between(ribbons,'        struct Triple{','        return a.r+',r'''        auto v=bit_cast<array<int16_t,24>>(a),w=bit_cast<array<int16_t,24>>(b);
        for(int j=0;j<16;j++)v[j]=min(v[j],w[j]);
        auto x=bit_cast<array<uint8_t,48>>(v),y=bit_cast<array<uint8_t,48>>(w);
        for(int j=32;j<48;j++)x[j]=min(x[j],y[j]);
        a=bit_cast<Sky>(x);
''')
        # redH writes status at the clearance step, never in a physical field.
        s=redH(s)
        a=s.index('unsigned stamp(');i=s.index('vector<unsigned> liveMask;',a)
        s=s[:i]+ribbons+s[i:]
        s=between(s,'    selectDay();', 'void tally(',r'''    selectDay();if(day>1)warrant.load();
}
''')
        s=between(s,'        net.open(argv[5]', '    if(argc>6',r'''        warrant.init(argv[5]);support.resize(1);
    }
''')
        s=between(s,'    if(!support.empty()){\n        uint32_t tail=', '    cout<<"Cleared "',r'''    if(warrant.active){
        warrant.load();
        req(warrant.raw.empty()&&warrant.input.peek()==EOF,"support end");
    }
''')
        s=c(s,'ifstream net;','')
        s=c(s,'    selectDay();if(day>1)warrant.load();','    selectDay();if(day>1){warrant.load();claimed+=warrant.raw.size();}')
        s=c(s,'if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;',
            'if(!z.a.i1&&!z.a.leg)continue;\n        if(warrant.active&&day>=2&&!warrant.includes(stamp(X(k),Y(k),phase(k),z.a),z.a))parent=1;')
    else:
        a=s.index('struct Layer{');i=s.index('constexpr int floorSize=',a)
        j=s.index('vector<unsigned> liveMask;',i)
        s=s[:a]+s[i:j]+ribbons+s[a:i].replace('vector<unsigned> plane','vector<StampL> plane')+s[j:]
        s=c(s,'        parent=i;inlet=k>>63;','        if(!z.a.i1&&!z.a.leg)continue;\n        parent=i;inlet=k>>63;')
        prog=r'''    for(auto&z:s.z){
        auto k=z.id; int x=X(k),y=Y(k),q=phase(k);
        Sky a=z.a;
        unsigned i=a.charged;
        if(BN>=1){
            i|=unsigned(bool(a.wr[0]))<<1;
            i|=unsigned(bool(a.high))<<2;
            i|=unsigned(bool(a.half))<<3;
            i|=unsigned(bool(a.attack))<<4;
            i|=unsigned(bool(a.jump))<<5;
        }
        if(BN==2)i|=unsigned(cl(max(0,int(a.r))/722,3))<<6;
        if(BN==3)i|=unsigned(a.leg+a.i1*2)<<6;
        v.push_back(StampL::take(x,y,q,a,i));
    }'''.replace('BN',str(band))
        s=c(s,'    for(auto&z:s.z)v.push_back(stamp(X(z.id),Y(z.id),phase(z.id),z.a));',prog)
        s=c(s,'vector<vector<unsigned>> kept(stopAt+1);','vector<vector<StampL>> kept(stopAt+1);')
        s=c(s,'        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());',r'''        sort(v.begin(),v.end(),[](auto&l,auto&r){
            return l.id()!=r.id()?l.id()<r.id():l.word<r.word;
        });
        size_t live=0;
        for(auto&u:v){
            if(live&&v[live-1].word==u.word)v[live-1].combined(u);
            else v[live++]=u;
        }
        v.resize(live);v.shrink_to_fit();''')
        s=c(s,'storeLens.write((char*)v.data(),n*4);','storeLens.write((char*)v.data(),n*sizeof(StampL));')
    return mx.overlay(s,[
        ('    if(!permitted(x,y,q,a))return;', '    if(!permitted(x,y,q,a)||!inL.allowed(x,y,q,a))return;'),
        ('    for(day=1;day<=stopAt;day++){','''    if(argc>7&&string(argv[7])!="-")inL.init(argv[7]);
    for(day=1;day<=stopAt;day++){
        restrictL(*src);'''),
        ('        for(auto j:trans)cout<<j<<\' \';', '''        for(auto j:trans)cout<<j<<' ';
        cout<<unchangedL<<' '<<strictL<<' '<<dropL;''')])
def outL(k,rev=False):
    return LT/(k+('.chk'if rev else'.out'))
def buildL(spec,act='propose',fn=formL,uses=None,seconds=529):
    k,params,band,prev=spec.split(':')
    rev=act in ('verify','reject')
    need(act in ('verify','reject','propose','trace'),'mode')
    n,m,s,board,*args=fn(*params.split('_'))
    s=ribbonsL(s,rev,int(band))
    path=outL(k,rev);want=LT/(k+'.dat')if k.endswith('b')else None
    if not rev:need(not path.exists()and(not want or not want.exists()),'exists '+k)
    base=anchoredL(prev) if prev and prev.startswith('@')else None
    guide=LT/(prev+'.dat') if prev and not base else None
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=LT)as d:
        t=Path(d);f=t/'cells';f.write_bytes(board.encode())
        if args:args[0](t)
        if rev and uses:
            want,guide=uses(t)
        try:
            run=chan.hall.compile(t,s)
            r=wsl('/usr/bin/prlimit','--as=13743895347','--',run,f,str(n),str(m),str(int(act=='trace')),want or '-',base or '-',guide or '-',timeout=seconds)
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError)as x:
            j=LT/f'{k}-{time.time_ns()}.log';j.write_text(str(x)+'\n'+str(x.stderr)+'\n'+str(x.stdout),encoding='utf8')
            print(j.name,str(x.stderr)[:510],str(x.stdout)[-160:],flush=True)
            raise
    if not rev or not path.exists():path.write_bytes(r.encode())
    else:need(path.read_bytes()==r.encode(),'recurrence')
    a=[list(map(int,w.split()))for w in r.splitlines()if w and w[0].isdigit()]
    goal=[int(w.split()[1])for w in r.splitlines()if w.startswith('Goal')]
    peak=max(max(w[1:5])for w in a)
    receipt=[w for w in r.splitlines()if w.startswith('Cleared')]
    print(k,round(time.monotonic()-start,1),goal[:2],peak,'M',round(sum(w[1]for w in a)/1e6,2),
             a[-1][20:],receipt or (want.stat().st_size if want else 0),flush=True)
    return r
if __name__=='__main__':
    for arg in sys.argv[1:]:
        buildL(arg,'trace' if arg.split(':')[0].endswith('h')else'propose')
~~~~~~

<a id="src-laxis-py"></a>
## laxis.py

[回到本节](README.md)

~~~~~~python
from latlas import *
garage.rules['parade']=r'''
    if(levelId==3&&day<10){
        flags|=3+32+4096;
        if(channel>630){
            key|=K(min(63,max(0,channel-632)/22))<<57;
            flags|=8;
        }
    }else if(levelId==2&&day<8){
        flags|=39+4096;
    }
    if(levelId==2&&day>=8&&day<26&&x<118&&channel>850){
        flags|=47+16;
        key|=K(a.jump?a.jump:12+a.half)<<57;
    }
    if(levelId==2&&x>106&&x<240&&channel>1100){
        flags|=3+8+32;
        if(x>143&&x<172)key|=K(a.jump+15*int(a.half>0))<<57;
    }
    if(x>=239){
        flags|=135;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(levelId==3&&x>=80&&x<150&&y<=115&&y>=83){
        flags|=3+8+128;
        if(channel>750)flags|=32;
        key|=K(a.high?a.high:a.half?16+a.half:32+bool(a.jump)*16+(a.ay/230))<<57;
    }
    if(levelId==3&&x>=144&&x<239&&channel>820)flags|=3+8+32;
'''
garage.rules['ray']=r'''
   if(day<=10){
       flags|=39+4096;
       if(channel>610)key|=K(min(63,(channel-604)/23))<<57;
   }else if(y>=130&&x<110&&channel>820){
       flags|=15+32;
       key|=K(a.jump+16*bool(a.half))<<57;
   }
   if(channel>840&&x>=120&&x<245){
       flags|=15+32;
       key|=K(min(63,(channel-830)/25))<<57;
   }
   if(x>=240){
       flags|=7+128;
       key|=K(a.high?a.high:15+int(a.attack))<<57;
   }
   if(y>=65&&y<=120&&x>=80&&x<160){
       flags|=7+8+128;
       if(channel>810||x>110)flags|=32;
       if(x>110)key|=K(a.high?a.high:a.half?16+a.half:32+min(7,int(a.ay)/460)+8*min(3,int(a.by)/905))<<57;
   }
'''
def tryL(arg,fn=formL):
    p,*v=arg.split('=')
    return buildL(p,v[0]if v else'trace' if arg.split(':')[0].endswith('h')else'propose',fn)
garage.rules['atrium']=r'''
    if(day<=8){
       flags|=7+32+4096;
       if(channel>680)key|=K(min(63,(channel-669)/28))<<57;
    }
    if(x>95&&x<155&&y<113){
       flags|=6+128;
       if(day<37)key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(channel>910&&x>=137&&x<252)flags|=1;
    if(x>=238&&y<=69)flags|=7+128;
'''

garage.rules['spur']=r'''
    if(day<11){
        flags|=1+2+4+32;
        if(day<7)flags|=4096;
        if(channel>600)key|=K(min(63,(channel-600)/19))<<57;
    }else if(channel>810&&x<256){
        flags|=15+32;
        if(channel>1180&&x<221){
           if(x>45&&x<174)flags|=16;
           key|=K(min(63,(channel-1179)/28))<<57;
        }
    }
    if(x>=240&&y<=124){
        flags|=7+128;
        key|=K(a.high?a.high:(15+int(a.attack)))<<57;
    }
'''
garage.rules['nave']=r'''
    if(day<=12){
        flags|=3+32+4096;
        if(channel>760)key|=K(min(63,(channel-730)/20))<<57;
    }
    if(day>=13&&channel>=840){
        flags|=7+8;
        if(x<244)flags|=32;
    }
    if(x>=90&&x<141&&y<=113&&y>=82){
        flags|=7+128;
        key|=K(a.high?a.high:(15+int(a.attack)))<<57;
    }
    if(x>234&&y<=74)flags|=7+128;
'''

garage.rules['bevel']=r'''
    if(day<=9){
        flags|=35+4096;
        if(channel>720)key|=K(min(63,(channel-720)/24))<<57;
    }
    if(day>=10&&channel>824){
        flags|=1+2+8;
        if(x>121&&x<252)flags|=32;
    }
    if(x>90&&x<150&&y<113){
        flags|=7+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(x>=238&&y<=70)flags|=7+128;
'''

garage.rules['fanlight']=r'''
    if(day<=12){
        flags|=15+32+4096;
        if(channel>=625)key|=K(min(63,max(0,channel-625)/17))<<57;
    }
    if(day>12&&x<166){
        flags|=7;
        if(channel>800){
            flags|=8+32;
            key|=K(a.half?a.half:16+a.jump)<<57;
        }
    }
    if(x>=145&&x<246&&y>=83&&channel>689){
        flags|=7+32+128+4096;
        key|=K(a.jump?a.jump:16+min(15,int(a.ay)/227)+16*int(a.half>0))<<57;
    }
    if(x>=235){
        flags|=15+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''

garage.rules['spine3']=r'''
    if(day<=9){
        flags|=11+32+4096;
        if(channel>685)key|=K(min(63,(channel-680)/20))<<57;
    }else if(x>=140&&y>=94&&y<168){
        flags|=7+128;
        if(channel>890)flags|=8+32;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }else if(x>=94&&x<=156&&y<=119&&y>=74){
        flags|=7+128+4096;
        if(channel>760)flags|=8+32;
        if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
        else key|=K(32+min(7,max(0,int(a.ay)/451))+min(3,int(a.by)/905)*8)<<57;
    }else if(x>143&&x<253&&channel>800){
        flags|=3+8+32;
        key|=K(min(63,(channel-789)/30))<<57;
    }else if(x>=251){
        flags|=7+128;key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''

garage.rules['speed3']=r'''
    if(day<=8){
        flags|=15+32+4096;
        if(channel>570)key|=K(min(63,max(0,channel-570)/18))<<57;
    }else if(x<=93){
        flags|=15;
        if(channel>820){
            flags|=32;
            key|=K(min(63,(channel-816)/20))<<57;
        }
    }
    if(x>94&&x<165&&y<128&&y>65){
        flags|=15+128;
        if(x>=111||channel>=740)flags|=32;
        if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
        else key|=K(32+min(7,max(0,int(a.u)+4100)/220%8)+min(3,int(a.ay)/904)*8)<<57;
    }
    if(x>=145&&x<=248){
        flags|=7;
        if(channel>860){
            flags|=8+32;
            key|=K(min(63,(channel-860)/24))<<57;
        }
    }
    if(x>=248&&y<=90){
        flags|=15+128+32;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
~~~~~~

<a id="src-lbase-py"></a>
## lbase.py

[回到本节](README.md)

~~~~~~python
"""Study an implication/closure proof, not a handpicked room handoff."""
from pathlib import Path
import sys
LU=Path(__file__).resolve().parent
sys.path.insert(0,str(LU.parent/'quarry6'))
from qfinance import *
import garage,guard,airlock,optics,stroke,phase,epoch
LT=LU/'work';LT.mkdir(exist_ok=True)
LA=LU/'ledger';LA.mkdir(exist_ok=True)
def oldL():
    need(sh(QU/'certificate.json')=='4c440fb11757d49f36ce495bf90cee28cdbe00459ed6a669ea62c0949755ac95','epoch')
    return cert('quarry6')
def baseL(k,rule='starter',root='D',gate=1):
    if k==3:
        s=garage.roomthree('3'+root)
    else:
        need(k==2,'site')
        s=guard.high('2'+root)
        if root!='R':s=stroke.intake(s)
    s=garage.compact(garage.prone(garage.pcode(s,rule)))
    s=airlock.direction(s)
    i=s.index("constexpr int levelId=")
    s=s[:i].replace("levelId",str(k))+s[i:]
    s=bounceK(slopeV(s))
    if gate and k==2:
        s=mx.overlay(s,[('            if(!t.floor||a.d<0||t.poison)continue;',
            '            if(!t.floor||a.d<0||t.poison||(bouncing(x,y)&&y==144))continue;'),
            ('        for(int t=137;t<=139;t++)settle(x,t,N,b);',
             '''        for(int t=137;t<=139;t++)settle(x,t,N,b);
        if(y>=141&&y<=144){if(a.u<=0)return;a.d=cl(a.d,0);}''')])
    s=chan.inject(s,'void census(int key,int x){','void terminal(){hit(~0u);}\nvoid census(int key,int x){')
    s=chan.inject(s,'        hit(~0u);','        terminal();')
    return compactY(s)
def anchoredL(tag):
    here=P/'prism2'
    if tag.startswith('@'):
        _,c=tag[1],tag[2:]
        root='prism2'if _=='2' else 'helix3'
        d=here/('bridges'if _=='2'else 'trio')
        z=d/(c+'.bin')
        u=cert(root)['stages'if _=='2'else 'admission']
        need(sh(z)==u['pins'][z.name],'pinned '+str(z))
        return z
    return LT/(tag+'.bin') if tag else None
def formL(k,n,rule,game='D'):
    s=baseL(int(k),rule,game)
    return int(n),320,s,optics.world(int(k))
def trialL(tag,fn=formL):
    name,r,*p=tag.split(':')
    n,m,s,g,*more=fn(*r.split('_'))
    prior=anchoredL((p+[''])[0])
    return trialsH(name,n,m,s,lens=name.endswith('b'),hist=name.endswith('h'),prior=prior,
         folder=LT,footprint=g,extra=more[0]if more else None,timeout=523)
if __name__=='__main__':
    for x in sys.argv[1:]:trialL(x)
~~~~~~

<a id="src-lcheck-py"></a>
## lcheck.py

[回到本节](README.md)

~~~~~~python
"""Deterministic audit/receipt reader. Not a replacement for --replay."""
from linventory import *
from lread import loadL,xL,yL,qL
import re,struct,hashlib
def indexL():
    k={}
    for fn,u in specs:
        name,j,b,p=u.split(':')
        need(name not in k,name+' unique')
        k[name]=fn,u
        need(not p or p.startswith('@') or p in k,name+' ancestor available')
    return k
def orderL(tips):
    s=set()
    idx=indexL()
    for k in tips:
        need(k in idx and not k.endswith('b'),'final pass '+k)
        while not k.startswith('@'):
            f,whole=idx[k]
            chain=whole.split(':')
            old=chain[-1]
            site,depth,*_=chain[1].split('_')
            depth=int(depth)
            s.add(k)
            if old.startswith('@'):
                need(old in ('@2x2','@3alpha') and old[1]==site and depth<=({'2':108,'3':97}[site]),'anchor')
                anchoredL(old)
            else:
                p=idx[old][1].split(':')[1].split('_')
                need(p[0]==site and int(p[1])>=depth and old.endswith('b'),'not covered: '+k)
            k=old
    return [k for k in idx if k in s]
def bytesL(s):
    return hashlib.sha256(s.encode()).hexdigest()
def digestL(p):
    with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def samplesL(p):
    lines=p.read_text(encoding='utf8').splitlines()
    return lines,[list(map(int,r.split())) for r in lines if r and r[0].isdigit()]
def checkL(label,full=True):
    fn,u=indexL()[label];name,params,b,base=u.split(':')
    n,m,s,g=fn(*params.split('_'));room=params[0]
    need(name==label and base,'item')
    prod=ribbonsL(s,False,int(b));rev=ribbonsL(s,True,int(b))
    data=LT/(label+'.dat')
    external=base.startswith('@')
    head=anchoredL(base) if external else LT/(base+'.dat')
    z,a=samplesL(outL(label))
    v,d=samplesL(outL(label,True))
    sig=re.fullmatch(r'Cleared (\d+) red (\d+) tainted (\d+) support (\d+) terminal (\d+)',v[-1])
    need(sig and n+1==len(v)and n==len(d)and 0<len(a)<=n,label+' full verification')
    need(a==d[:len(a)] and all(len(c)==23 and c[0]==t and min(c[1:5])>=0
        and (t==1 or c[1]==d[t-2][4]) for t,c in enumerate(d,1)),label+' recurrence')
    need(all(not any(c[1:5])for c in d[len(a):]),'only empty tail')
    top=d[0][1]
    entered=sum(c[1] for c in d)
    tests,red,infected,records,terminal=map(int,sig.groups())
    need(tests>=terminal+top+sum(sum(c[2:5])for c in d) and tests>=red>=0 and entered>=infected>=0,'counts')
    unchanged,narrow,discard=d[-1][20:23]
    need(unchanged+narrow+discard==(0 if external else entered-top),'incidence '+label)
    pages=[]
    goals=[int(row.split()[1]) for row in z if row.startswith('Goal ')]
    if label.endswith('b'):
        need(len(a)==n and z[-1].startswith('root ')and int(z[-1].split()[2])==top,'full support '+label)
        need(goals and terminal>0 and records>0,'positive')
        for t,p in loadL(label):
            pages.append(len(p))
            if len(p) and full:
                ids=p['w']&0xffffff
                need(np.all(ids[:-1]<=ids[1:])and np.max(qL(p))<=74 and np.max(xL(p))<320 and np.max(yL(p))<=195,'atlas order')
                for i in ('ax','bx','ay','by'):need(maxD(p[i])<=240,'credit')
                need(minD(p['ax'].astype('i2')+p['bx'])>=240 and minD(p['ay'].astype('i2')+p['by'])>=240,'slab')
                need(minD(p['pose'])>=1 and maxD(p['pose'])<=3 and maxD(p['c'])<=1 and maxD(p['hop'])<=1,'discrete')
        need(len(pages)==n and pages[-1]==0 and sum(pages)==records and data.stat().st_size==4*n+32*records,'layers')
    else:
        need(not any([records,red,infected,terminal,goals,data.exists()])and z[-1]=='excluded '+str(n),'exclusion '+label)
    paths={k:digestL(p)for k,p in dict(request=head,forward=outL(label),audit=outL(label,True)).items()}
    if pages:paths['atlas']=digestL(data)
    return dict(recipe=u,maker=fn.__name__,days=n,mode=m,roots=top,source=bytesL(prod),audit=bytesL(rev),
       terrain=bytesL(g),disks=paths,pages=pages,visits=entered,peak=max(max(row[1:5])for row in d),
       meet=[unchanged,narrow,discard],tally=[tests,red,infected,records,terminal],daysFound=goals)
def minD(a):return int(a.min())
def maxD(a):return int(a.max())
def liveL(label):
    fn,u=indexL()[label]
    r=buildL(u,'verify',fn)
    return checkL(label)
if __name__=='__main__':
    for k in sys.argv[1:]:
        x=(liveL if k.startswith('!')else checkL)(k.lstrip('!'))
        print(k,x['roots'],x['days'],x['tally'],flush=True)
~~~~~~

<a id="src-lcut-py"></a>
## lcut.py

[回到本节](README.md)

~~~~~~python
"""Refine only the time band spanning a disputed change of foothold."""
from lpin import *
def finerL(s,b,e,gran=0):
    return chan.inject(s,'    if(day<=6)key|=',r'''    if(day>=BEGIN&&day<=LAST){
        // Keep bits below 30 including motion, dash age, paid refill, ground.
        key&=(K(1)<<30)-1;
        key|=K(a.grace)<<30;
        key|=K(a.clk)<<33;
        key|=K(a.leg+a.i1*2)<<37;
        key|=K(bool(a.wr[0]))<<39;
        unsigned h=0;
        auto push=[&](int t){h=h*1009U+unsigned(t);};
        auto bin=[](int v,int width)->int{return (v+32400+width/2)/width;};
        // Hashing only the optional splits. Every colliding key still
        // computes the full hull (not index equality as dominance).
        push(a.high?a.high:15+int(a.attack));push((a.jump>0)+2*(a.half>0));
        if(GRAIN==0){
            push(bin(a.u,150));push(bin(a.d,150));push(a.ay/360);push(a.by/540);
            push(a.r/128);push(a.wr[0]/86);
        }else if(GRAIN==1){
            push(a.u/651);push(a.d/651);push(bin(a.r,40));push(a.wr[0]/41);push(a.ax/360);push(a.bx/541);
        }else if(GRAIN==2){
            push(bin(a.u,150));push(bin(a.d,150));push(a.ay/180);push(a.by/240);
            push(a.jump);push(a.half);push(bin(a.r,56));push(a.wr[0]/62);
        }else if(GRAIN==3){
            push(a.r/14);push(a.l/52);push(bin(a.u,450));push(bin(a.d,450));push(a.ax/180);
            push(a.ay/436);push(a.wr[0]/18);push(a.refund);
        }else if(GRAIN==4){
            push(a.jump);push(a.half);push(a.refund);push(a.hop);
            push(bin(a.u,145));push(bin(a.d,145));push(a.ay/107);push(a.by/107);
            push(bin(a.r,20));push(bin(a.l,55));push(a.ax/445);push(a.wr[0]/36);
        }else{
            push(a.jump);push(a.half);push(a.refund);
            push(bin(a.u,571));push(bin(a.d,581));push(a.ay/603);
            push(a.r/127);push(a.wr[0]/77);
        }
        h^=h>>24;h^=h<<8;h*=246023449U;
        key|=K(h>>9)<<40;
    }
    if(day<=6)key|='''.replace('BEGIN',str(b)).replace('LAST',str(e)).replace('GRAIN',str(gran)))
def cutL(k,n,rule,lever,u,v,f,scope='15'):
    maker=delayL if int(k)==3 else castL
    n,m,s,g=maker(k,n,rule,lever,scope)
    s=finerL(s,int(u),int(v),int(f))
    return n,m,s,g
if __name__=='__main__':
    for a in sys.argv[1:]:tryL(a,cutL)
~~~~~~

<a id="src-lfacts-py"></a>
## lfacts.py

[回到本节](README.md)

~~~~~~python
from lcheck import *
from fractions import Fraction
def sourceL():
    a=oldL();dig=dict(a['parents'],quarry6=sh(QU/'certificate.json'),
       helix3='b18832be2ff89b99ccea6b22311182c48cc159bc5c93363b32b6988a7d45d73a',prism2=cert('helix3')['parent'])
    need(all(sh(P/k/'certificate.json')==v for k,v in dig.items())and
        not a['gameAdvanced'] and cert('flintlock')['goal']==2886,'chain')
    code=[
        checklines('Player','else if (Speed.Y >= 0f)','wallBoostTimer -= Engine.DeltaTime;','moveX == wallBoostDir',
          'Stamina += 27.5f;', 'jumpGraceTimer = 0.1f;', 'jumpGraceTimer -=','varJumpTimer -=',
          'moveX = Input.MoveX.Value;', 'if (wallSpeedRetentionTimer > 0f)','wallSpeedRetentionTimer -=',
          'if (hopWaitX != 0)','base.Update();','!JumpThruBoostBlockedCheck()', 'DashDir.Y == 0f','MoveVExact(3);',
          'MoveH(Speed.X * Engine.DeltaTime','MoveV(Speed.Y * Engine.DeltaTime','Collider = hurtbox;',
          'foreach (PlayerCollider','component2.Check(this)','level.EnforceBounds(this)'),
        checklines('Player','public bool TransitionTo','ZeroRemainderX();','ZeroRemainderY();','BeforeUpTransition()',
          'varJumpSpeed = (Speed.Y = -105f);','AutoJump = true;', 'AutoJumpTimer = 0f;','varJumpTimer = 0.2f;',
          'dashCooldownTimer = 0.2f;','private void ClimbJump()','Jump(particles: false','if (moveX == 0)',
          'wallBoostDir = 0 - Facing;','wallBoostTimer = 0.2f;'),
        checklines('Player','wallSpeedRetained = Speed.X;','wallSpeedRetentionTimer = 0.06f;',
           '400f * num2 * Engine.DeltaTime','if (AutoJump || Input.Jump.Check)',
           'if (jumpGraceTimer > 0f)','WallJumpCheck(1)','Facing == Facings.Right','ClimbJump();',
           'WallJumpCheck(-1)','Facing == Facings.Left','ClimbJump();',
           'private void DashBegin()', 'dashAttackTimer = 0.3f;', 'DashDir = Vector2.Zero;',
           'private int DashUpdate()','jumpGraceTimer > 0f','SuperJump();',
           'else if (Input.Jump.Pressed && CanUnDuck)','WallJumpCheck(1)','Facing == Facings.Right','ClimbJump();',
           'WallJumpCheck(-1)','Facing == Facings.Left','ClimbJump();'),
        checklines('Spring','new Hitbox(16f, 6f, -8f, -6f)','private void OnCollide','if (player.Speed.Y >= 0f)','player.SuperBounce(Top);'),
        checklines('Spikes','new Hitbox(size, 3f, 0f, -3f)','Add(new LedgeBlocker());'),
        checklines('LedgeBlocker','JumpThruBoostCheck','DashCorrectCheck','player.CollideCheck(Entity, player.Position)')]
    need(all(x[1]==a['code'][0][1] for x in code[:3]),'same Player')
    return dict(parents=dig,code=code)
def slabL():
    # Static supports for the two incoming vertical transitions.
    shape=[]
    for h in (6,11):
        for l,r,b,t in ((252,284,-11,23),(516,540,83,199)):
            need(all(atW(x,y,h)==(l<=x<=r)for y in range(b,t+1)for x in range(l-1,r+2)),'wall')
            shape.append([h,l,r,b,t])
        need(all(atW(x,200,h) for x in range(516,554)) and
            all(atW(x,-y,h)for y in range(3,17)for x in range(252,285)),'cut')
        need(all(not atW(x,-17,h)for x in range(277,285)) and
            all(not atW(x,39,h)for x in range(349,372)),'landing')
    need(not any(x in (KB/f).read_text(encoding='utf-8-sig')for f in ['JumpthruPlatform.cs','Wire.cs','Spring.cs'] for x in ['LedgeBlocker']),'no unexpected blocker')
    j=[];sp=[]
    for k in ('2','3'):
        for z in city[k]['entities']:
            t=z['type']
            need(t in ('strawberry','spikesUp','wire','jumpThru','spring'),'unexpected actor '+t)
            if t=='jumpThru':j.append([z['x'],z['y'],z['width']])
            if t=='spikesUp':sp.append([k,z['x']-3,z['x']+z['width']+3,z['y']])
    need(j==[[248,-24,40],[512,-200,32]] and all(x[1]>284 if x[0]=='2' else x[1]>540 for x in sp),'boost')
    need([(s['x'],s['y'],s['attrs']['playerCanUse'])for k in ('2','3')for s in city[k]['entities']if s['type']=='spring']==[(360,-40,True)],'spring')
    return dict(shape=shape,slats=j,hazards=sp)
def roundingL():
    f=np.float32;dt=f(.0166667)
    need(dt.dtype==np.dtype('float32'),'IEEE')
    air=f(f(f(400)*f(.65))*dt)
    def cycles(t):
        t=f(t);i=0
        while t>0 and i<100:
            t=f(t-dt);i+=1
        return i
    budget=[cycles(t) for t in (.06,.1,.2,.25,.3)]
    need(budget==[4,6,12,15,18],'timer')
    bumps={}
    for c,top in [(1081,1295),(1295,1510),(1261,1510)]:
        a=f(c/6)
        if float(a)*6<c:a=np.nextafter(a,f(np.inf))
        b=f(f(a-air)+f(40))
        need(float(a)*6>=c and float(b)*6<=top,'wall velocity')
        bumps[c]=[float(a),float(b),float(b)*6]
    need(f(210)*dt>3.5 and f(180)*dt>3 and f(240)*dt>4,'rounding')
    rate=Fraction(float(dt))
    # Full one-step X: <=334 suffices before adding the old half.
    # The absolute round-off bound below even allows *two* full ulps
    # of the enclosing binade, plus the non-exact rate itself.
    one=abs(60*rate-1)
    error=lambda v,ulp:Fraction(v*60)*one+2*3600*ulp
    tests=[(20000,-15,5),(240,-21,1),(105,-22,1)]
    eps=[error(i,Fraction(2)**j)for i,j,x in tests]
    need(all(0<a<x for a,(_,_,x)in zip(eps,tests)),'outward')
    need((error(105,Fraction(2)**-22)+error(40,Fraction(2)**-23))*6<2,'drift')
    return dict(rate=str(rate),brake=float(air),ticks=budget,add=bumps,bounds=list(map(str,eps)))
if __name__=='__main__':
    print(len(sourceL()['parents']),slabL()['slats'],roundingL())
~~~~~~

<a id="src-lgate-py"></a>
## lgate.py

[回到本节](README.md)

~~~~~~python
from llaw import *
def gateL(s,k,features=3):
    need(k==2,'prepayment')
    rep=[]
    if features&1:
        # No instantaneous old X>240 when free on the second step.
        rep+=[('if(x>=38||levelId==3)a.wr[i]=HI;','if(x>=41||levelId==3)a.wr[i]=HI;'),
          ('a.wr[i]=cl(a.wr[i],(i==0?280:220)*XS+1);','a.wr[i]=cl(a.wr[i],220*XS+1);')]
    if features&2:
        # Based only on one-sided heights. Available entry: W no prior WB.
        rep+=[('        if(x<12||x>44||y<160||y>175)return;',r'''        if(x<12||x>44||y<160||y>175)return;
        if(y==160){
            if(q!=N||a.u<6300||a.d<-6300)return;
            a.vy(6300);
            a.ay=cl(a.ay,2);
        }
        if(y==161){a.d=cl(a.d,-4498);if(a.u+a.d<0)return;}
        if(y==162){a.d=cl(a.d,-3598);if(a.u+a.d<0)return;}''')]
    if features&4:
        rep+=[('if(x<=18||levelId==3)a.wl[i]=HI;', 'if(x<=15||levelId==3)a.wl[i]=HI;'),
         ('a.wl[i]=cl(a.wl[i],(i==0?280:220)*XS+1);','a.wl[i]=cl(a.wl[i],220*XS+1);')]
    return mx.overlay(s,rep)
def deriveL(k,n,rule,extra='3',scope='15',root='D'):
    n,m,s,y=broadL(k,n,rule,scope,root)
    return n,m,gateL(s,int(k),int(extra)),y
garage.rules['sill']=r'''
    if(day<=12){
        flags|=39+4096;
        if(channel>490)key|=K(min(63,(channel-486)/19))<<57;
    }
    if(day>12&&x<174&&channel>805){
        flags|=15+32;
        key|=K(min(63,(channel-805)/26))<<57;
    }else if(x>=174&&x<253&&channel>800){
        flags|=15+32;
        key|=K(min(63,(channel-798)/22))<<57;
    }
    if(x>=249){
        flags|=15+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
if __name__=='__main__':
    for spec in sys.argv[1:]:tryL(spec,deriveL)
~~~~~~

<a id="src-lheight-py"></a>
## lheight.py

[回到本节](README.md)

~~~~~~python
"""Independent vertical-only relaxations of up to 6 updates after a seam.
Give the benefit of jumping again or holding on any update, exactly
round both the pre-sweep board drift and the main sweep to binary32."""
from lfacts import *
def heightL():
    f=np.float32;dt=f(.0166667)
    def tick(y,u,v):
        s=f(u+f(v*dt))
        z=int(round(float(s)))
        return y+z, f(s-f(z))
    allways={}
    for k,N in [(2,6),(3,3)]:
        p=([(175,f(0),f(-105))]);table=[]
        for j in range(1,N+1):
            q=[]
            for y,u,v in p:
                need(v<0,'no support')
                if k==3:
                    need(168<y<168+5+6,'under board')
                else:need(y>160,'no prior ground')
                for drift in ([-40] if k==3 else [-40,0]):
                    z,a=tick(y,u,f(drift))
                    need(z>=169 if k==3 else z>=161,'straight H')
                    variants=[f(-105),f(v+f(900)*dt)]
                    if abs(v)<40:variants.append(f(v+f(450)*dt))
                    for n in variants:
                        b,c=tick(z,a,n)
                        need(n<0,'until end')
                        rise=-60*float(n)
                        cap=(0.5-float(c))*3600
                        if k==3:
                            need((173,170,168)[j-1]<=b<=(173,171,169)[j-1]and
                                (6300-901*j if b!=168 else 4497)<=rise<=6300 and
                                cap<=1800+8701*j-(175-b)*3600,'R3')
                        if k==2 and j==6:
                            need(160<=b<=175 and (b!=160 or (rise==6300 and cap<=2))
                                 and (b!=161 or rise>=4498)and(b!=162 or rise>=3598),'R2')
                        q.append((b,c,n))
            p=q
            bound={}
            for d in sorted(set(v[0]for v in p)):
                w=[(-60*float(v),(0.5-float(c))*3600)for y,c,v in p if y==d]
                bound[d]=[len(w),min(v[0]for v in w),max(v[1]for v in w)]
            table.append(bound)
        allways[k]=table
    return allways
if __name__=='__main__':
    r=heightL()
    for k,v in r.items():print(k,v[-1])
~~~~~~

<a id="src-linventory-py"></a>
## linventory.py

[回到本节](README.md)

~~~~~~python
"""Reproducible recipes — ledger chooses the terminals and all ancestors."""
from lsteam import *
from lwin import winL
specs=[
(formL,'lens2b:2_103_cheap:1:@2x2'),
(formL,'front2b:2_103_parade:2:lens2b'),
(formL,'spur2b:2_101_spur:2:front2b'),
(broadL,'press2b:2_101_bridge:15:spur2b'),
(deriveL,'gate2b:2_101_sill:2:press2b'),
(castL,'arch2b:2_103_bridge_3_3:1:front2b'),
(castL,'cross2b:2_103_sill_3_15:2:arch2b'),
(steam,'leaf2b:2_103_bridge:2:cross2b'),
(steam,'wing2b:2_103_bridge_3_15_0_66_99:2:leaf2b'),
(winL,'pass2:2_108_air_8_0_0:0:@2x2'),
(formL,'top3b:3_96_atrium:0:@3alpha'),
(broadL,'tilt3b:3_92_bevel:3:top3b'),
(shaftL,'eaves3b:3_91_eaves_0_3:2:tilt3b'),
(shaftL,'rim3b:3_91_spine3_0_15:2:eaves3b'),
(shaftL,'arc3b:3_90_speed3_1_7:2:rim3b'),
(delayL,'calm3b:3_90_lobby_4:3:arc3b'),
(cutL,'loft3b:3_90_lobby_4_57_86_2:2:calm3b'),
(cutL,'rift3:3_90_lobby_4_54_87_4:2:loft3b'),
(steam,'pane3b:3_91_speed3_4_7:2:rim3b'),
(steam,'quad3b:3_91_lobby_4_15_2_57_86:2:pane3b'),
(steam,'eve3b:3_91_lobby_4_15_4_53_91:2:quad3b'),
(startL,'angle1b:1_85_thread_1_3:0:'),
(castL,'oak1b:1_83_oak_1_3:1:angle1b'),
]
from lopen import *
specs += [
(steam,'stern3b:3_91_lobby_4_15_2_32_57:2:eve3b'),
(signL,'signed3:3_91_lobby_4_15_3_1_68:2:stern3b'),
(castL,'rich3b:3_89_speed3_0_7:2:rim3b'),
(openL,'atop3b:3_89_lobby_15_2_52_79:2:rich3b'),
(signL,'tow2b:2_102_bridge_3_15_0_27_52:2:wing2b'),
]
specs += [
(openL,'atrium3:3_87_lobby_15_0_51_74:2:atop3b'),
(signL,'roof2:2_101_sill_3_15_0_78_96:2:tow2b'),
(signL,'pond2b:2_102_sill_3_15_1_19_32:2:tow2b'),
]
~~~~~~

<a id="src-llaw-py"></a>
## llaw.py

[回到本节](README.md)

~~~~~~python
from laxis import *
def lawL(s,k,scope=15):
    c=chan.inject
    # Ground requests on F/R and jump in Normal override wall taps.
    if scope&1:
        # Separate grace in all grouping calls. Intersected permission that
        # could match an actual prefix has the same grace as that prefix.
        s=mx.overlay(s,[
             ('    if(day<=6)key|=','    key=(key&~(K(7)<<49))|(K(a.grace)<<49);\n    if(day<=6)key|='),
             ('if(a.ground&&(q==F||q==R))break;','if(grace&&(q==F||q==R))break;'),
             ('if(!cell.in[1]&&!a.ground)for(int k:', 'if(!cell.in[1]&&!grace)for(int k:')])
    # Mandatory snap at a fresh F0 over clean support. Skip all columns
    # containing a spike, so no directional effect has to be assumed.
    if scope&2:
        ids=city[str(k)]
        l=ids['x']
        bad=[(v['x']-l-(11 if 'width'not in v else 3),v['x']+v.get('width',8)-l+3)for v in ids['entities']if 'spike'in v['type']]
        if k==2:bad.append((109,131))
        clean='&&'.join(f'(x<{u}||x>{v})'for u,v in bad)
        s=c(s,'    pose(x,f,q,a);', '''    bool bar=crossbar(x)&&f<=py&&f+3>py;
    const bool force=q==F&&!a.ground&&at(x,f).snap&&
       (bar||rock(x,f+3))&&CLEAN;
    if(!force)pose(x,f,q,a);'''.replace('CLEAN',clean))
    if scope&4:
        # Tick of cooldown as a fixed field on every packet, even out of dash.
        s=c(s,'    if(day<=6)key|=', '    key=(key&~(K(15)<<38))|(K(a.clk)<<38);\n    if(day<=6)key|=')
    if scope&8:
        # Stop overestimating the middle of a leap by a later-frame,
        # low-y rebound. This is only a second partition.
        s=c(s,'    if(day<=6)key|=', '''    if(a.high)key=(key&~(K(15)<<43))|(K(a.high)<<43);
    if(day<=6)key|=''')
    return s
def broadL(k,n,rule,scope='15',root='D'):
    n,m,s,y=formL(k,n,rule,root)
    return n,m,lawL(s,int(k),int(scope)),y
garage.rules['bridge']=r'''
    if(day<=10){
        flags|=3+32+4096;
        if(channel>765)key|=K(min(63,max(0,channel-765)/31))<<57;
    }
    if(x<254&&channel>950&&day>8){
        flags|=1+2+8;
        if(x>121&&x<224)flags|=32;
    }
    if(x>=254)flags|=7;
    if(x>=90&&x<138&&y<=107&&y>=80){
        flags|=6+128;
        if(channel>870)flags|=32;
    }
'''
def doLaw(arg):
    return tryL(arg,broadL)
if __name__=='__main__':
    for spec in sys.argv[1:]:doLaw(spec)
~~~~~~

<a id="src-llens-py"></a>
## llens.py

[回到本节](README.md)

~~~~~~python
"""Use the credit before the sweep, not only the new integer column."""
from lshaft import *
from lstart import startL
def tiltL(s,fl=3):
    c=chan.inject
    if fl&1:
        # old rX >= .5 - bx/Q. Full d: dt*vx <= d + bx/Q.
        s=c(s,'        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);',r'''        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        b.r=cl(b.r,(Q*d+a.bx+5)/10);b.l=cl(b.l,(-Q*d+a.ax+5)/10);''')
    if fl&2:
        z='        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);'
        s=c(s,z,z+r'''
        w.u=cl(w.u,Q*n+a.by+1);w.d=cl(w.d,-Q*n+a.ay+1);''')
    if fl&4:
        # A free displacement greater than one read of vertical acceleration
        # cannot be a different horizontal sign.
        s=c(s,'    if(mode&2)key|='if '    if(mode&2)key|='in s else '    if(flags&2)key|=', '    key|=K(a.leg+2*a.i1)<<55;\n    if(flags&2)key|=')
    return s
def castL(k,n,rule,route='1',options='15',fl='3'):
    m=int(k)
    f=(startL if m==1 else deriveL if m==2 else shaftL)
    n,z,s,b=f(k,n,rule,route,options)
    return n,z,tiltL(s,int(fl)),b
garage.rules['keel']=r'''
    if(day<=12){
        flags|=15+32+4096;
        if(channel>610)key|=K(min(63,(channel-610)/19))<<57;
    }else if(x<96){
        flags|=135;
        if(channel>720){flags|=32;key|=K(min(63,(channel-720)/26))<<57;}
    }
    if(x>=85&&x<157){
        flags|=15+32+128;
        if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
        else if(channel>1120)key|=K(32+min(31,(channel-1120)/21))<<57;
        else if(y>78&&y<=110)key|=K(32+min(31,max(0,int(a.u)+3600)/155))<<57;
    }
    if(x>=157&&x<246&&channel>835){
        flags|=15+32;
        key|=K(min(63,(channel-835)/22))<<57;
    }
    if(x>=242){
        flags|=15+32+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
garage.rules['pulp']=r'''
    if(day<=12){
        flags|=15+32+4096+1024;
        key|=K((a.jump?a.jump:0)+min(3,int(a.ay)/905)*16)<<57;
    }
    if(day>12&&channel>680&&x<240){
        flags|=15+32;
        key|=K(min(63,max(0,channel-675)/25))<<57;
    }
    if(x>=243){
        flags|=7+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
garage.rules['oak']=r'''
    if(day<10&&x<=76)flags|=7;
    if(channel>970&&x<241)flags|=3+8+32;
    if(x>=130&&x<=148&&y<=100){
       flags|=7+128;
       if(a.half||a.high)key|=K(a.high?a.high:16+a.half)<<57;
       else key|=K(32+min(15,int(a.ay)/235))<<57;
    }
    if(x>=238){
        flags|=7+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
if __name__=='__main__':
    for t in sys.argv[1:]:tryL(t,castL)
~~~~~~

<a id="src-lnegative-py"></a>
## lnegative.py

[回到本节](README.md)

~~~~~~python
"""Three rejection tests. Never take a new failure as proof of exclusion."""
from lcheck import *
def verifyD(what):
    name='signed3' if what=='undirected' else 'stern3b'
    fn,u=indexL()[name]
    z,p,b,prev=u.split(':')
    if what=='undirected':fn=steam
    n,m,s,g=fn(*p.split('_'))
    source=ribbonsL(s,True,int(b))
    with tempfile.TemporaryDirectory(dir=LT)as d:
        q=Path(d)
        f=q/'cells';f.write_bytes(g.encode())
        run=chan.hall.compile(q,source)
        inp=LT/(prev+'.dat')
        atlas='-'
        if name.endswith('b'):
            atlas=q/'offer'
            with atlas.open('wb') as stream:
                for t,a in loadL(name):
                    if what=='credit' and t==47:
                        # All IDs kept, horizontal velocity
                        # replaced with an invalid upper limit for that day.
                        need(len(a)>0 and minD(a['r'])>1650 and maxD(a['l'])<0,'offer')
                        a['r']=a['l']=0
                    stream.write(struct.pack('<I',len(a)))
                    stream.write(a.tobytes())
                if what=='suffix':stream.write(b'?')
        try:
            wsl('/usr/bin/prlimit','--as=13743895347','--',run,f,str(n),str(m),'0',atlas,'-',inp,timeout=129)
        except subprocess.CalledProcessError as exc:
            v=[exc.returncode,exc.stderr.strip()]
            return dict(test=what,code=bytesL(source),input=digestL(inp),claim=digestL(atlas)if atlas!='-'else None,
                final=v)
        raise RuntimeError('unrejected '+what)
def controlD(live=False,write=False):
    res=[]
    cases={'undirected':[5,'failed clearance 91 0 1'],'credit':[5,'failed clearance 91 1 1'],
        'suffix':[4,'support end']}
    for k,expected in cases.items():
        path=LA/(k+'.test.json')
        if live:
            item=verifyD(k)
            if item['final']!=expected:
                keep(LT/(k+'-'+str(time.time_ns())+'.test.log'),item,True)
                raise ValueError(item['final'])
            keep(path,item,write)
        item=read(path)
        need(item['final']==expected and item['test']==k,'expected '+k)
        res.append(item)
    return res
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--init']),'mode')
    print([r['final']for r in controlD(True,len(sys.argv)>1)])
~~~~~~

<a id="src-lopen-py"></a>
## lopen.py

[回到本节](README.md)

~~~~~~python
"""No fast threshold assumed, regardless of the previous invoice."""
from lsign import *
def openL(k,n,rule,scope='15',grain='2',l='0',h='0'):
    need(k=='3','door')
    n,m,s,g=castL(k,n,rule,'0',scope)
    if int(l):s=finerL(s,int(l),int(h),int(grain))
    return n,m,directL(steamL(s)),g
if __name__=='__main__':
    for arg in sys.argv[1:]:tryL(arg,openL)
~~~~~~

<a id="src-lpin-py"></a>
## lpin.py

[回到本节](README.md)

~~~~~~python
from llens import *
def ceilingL(s,hard=1):
    # Nonvanishing cap on the actual retained heading in a straight shaft.
    p='    if(inlet&&day<=3){'
    block=r'''    if(inlet&&day<=3){
        for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],1510);
            a.wl[i]=cl(a.wl[i],1510);
        }
        if(day>=2){
            a.r=cl(a.r,1081);a.l=cl(a.l,1081);
            if(a.l+a.r<0)return;
        }
        if(day==1){
            a.r=cl(a.r,1261);a.l=cl(a.l,1261);
            if(a.l+a.r<0)return;
        }'''
    if hard>1:
        block=r'''    if(inlet&&day<=4&&day>=1){
        if(x<44)a.drop(1);
        if(x>20&&x<=44)a.drop(-1);
        if(day==4&&x>=20&&x<=52){
            a.r=cl(a.r,1485);
            if(a.l+a.r<0)return;
        }
    }
'''+block
    if hard==4:
        block=block.replace('1485','1510')
    if hard in (3,4):
        block=block.replace("        if(x<44)a.drop(1);","").replace("        if(x>20&&x<=44)a.drop(-1);","")
    return chan.inject(s,p,block)
def delayL(k,n,rule,hard='1',options='15'):
    n,m,s,g=castL(k,n,rule,'1',options)
    return n,m,ceilingL(s,int(hard)),g
garage.rules['lobby']=r'''
    if(day<=13){
        flags|=63+4096+1024;
        if(channel>538)key|=K(min(63,(channel-530)/16))<<57;
    }else if(day<38&&x<159){
        flags|=15+32+128+4096;
        if(a.high||a.half)key|=K(a.high?a.high:16+a.half)<<57;
        else key|=K(32+min(15,int(a.ay)/231)+16*bool(a.jump))<<57;
    }else if(x<169||x>=249){
        flags|=15+128+32;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }else if(channel>650){
        flags|=15+32;
        key|=K(min(63,(channel-638)/23))<<57;
    }
'''
if __name__=='__main__':
    for t in sys.argv[1:]:tryL(t,delayL)
~~~~~~

<a id="src-lpositive-py"></a>
## lpositive.py

[回到本节](README.md)

~~~~~~python
"""Actual chapter-start prefixes and controlled changes. No simulator state edits."""
from lcheck import *
def snapshotL(write=False):
    h=g.join(g.ROW[:1],enter_after_last=True);v=g.join(g.ROW[:2],enter_after_last=True)
    k=['1,G,K'];R=['1,R'];L=['1,L']
    pieces={'arr2':(h,[]),'grip':(h,k),'r':(h,k+R),'rl':(h,k+R+L),'ll':(h,k+L+L),
         'lr':(h,k+L+R),'arr3':(v,[]),'touch':(v,R+k),'quit':(v,R+k+L),
         'right':(v,R+k+R+L),'left':(v,R+k+L+R),'full':(g.join(g.ROW),[])}
    raw=g.runs([dict(inputs=a+b,stop_on_room=False,time=True,player=True)for a,b in pieces.values()])
    record=dict(zip(pieces,raw,strict=True));z=record['full']
    need(z['times'][-1]==2887*170000 and z['events'][-1][1:]==['cutscene','end_city'] and
        z['stop']=='cutscene','whole')
    tests={}
    for name,(root,after)in pieces.items():
        b=record[name]
        j=sum(int(a.split(',')[0])for a in root)
        need(z['frames'][:j]==b['frames'][:j] and z['times'][:j]==b['times'][:j],'prefix')
        if name=='full':continue
        p=b['player']
        need(b['stop']=='done' and len(b['frames'])==j+len(after),'complete samples')
        tests[name]=dict(raw=j,fromEntry=after,last=b['frames'][-1],
            fee=b['times'][-1]//170000,**{x:p[x]for x in
             ('Facing','Stamina','moveX','wallBoostDir','wallBoostTimer','wallSpeedRetentionTimer','wallSpeedRetained')})
    def vel(k):return tests[k]['last'][3]
    def strength(k):return tests[k]['Stamina']
    def sign(k):return tests[k]['wallBoostDir']
    def timeleft(k):return tests[k]['wallBoostTimer']
    need(sign('grip')==1 and sign('touch')==-1 and
        all(timeleft(k)>0 and strength(k)==82.5 for k in ('grip','r','ll','lr','touch','right','quit')),'away')
    need(10<vel('r')<11 and -11<vel('quit')<-10 and 119<vel('rl')<120 and -120<vel('left')<-119
         and all(timeleft(k)==0 and strength(k)==110 for k in ('rl','left')),'previous direction')
    need(vel('lr')==0 and -22<vel('ll')<-21 and 195<vel('right')<196,'no wrong-way payout')
    paid={}
    for d in (80,120,229,269,270,271,272,273,367,407,2887):
        i=z['times'].index(170000*d);paid[d]=z['frames'][i]
    need(tests['arr2']['last']==paid[120] and tests['arr3']['last']==paid[269] and
        all(paid[b][0]-paid[a][0]==40 for a,b in ((80,120),(229,269),(367,407))),'seams')
    need(paid[120][1:6]==[254,-9,0,-105,'Normal'] and paid[269][1:6]==[538,-193,0,-105,'Normal'] and
         paid[272][2]<-200 and 242<paid[273][3]<243 and
         210<tests['arr3']['wallSpeedRetained']<211 and tests['arr3']['wallSpeedRetentionTimer']>0,'live contact')
    out=dict(prefixes=tests,film=paid,original=digestL(g.START),program=digestL(g.EXE),
             inputs=bytesL(json.dumps(g.join(g.ROW),separators=(',',':'))))
    keep(LU/'sample.json',out,write)
    return out
if __name__=='__main__':
    print(snapshotL(sys.argv[1:]==['--write'])['film'][269])
~~~~~~

<a id="src-lread-py"></a>
## lread.py

[回到本节](README.md)

~~~~~~python
from laxis import *
pulseL=np.dtype([('w','<u4')]+[(k,'<i2') for k in 'r l u d wr wl'.split()]+[(k,'u1')for k in 'ax bx ay by clk grace a j h wb refund hop c pose kick wsr'.split()])
def loadL(label):
    with (LT/(label+'.dat')).open('rb')as f:
        k=0
        while (w:=f.read(4)):
            n=struct.unpack('<I',w)[0]
            k+=1;pkt=np.fromfile(f,dtype=pulseL,count=n)
            need(len(pkt)==n,'short')
            yield k,pkt
def xL(a):return (a['w']&511).astype('i4')
def yL(a):return (a['w']>>9&255).astype('i4')
def qL(a):return (a['w']>>17&127).astype('i4')
def qoL(q):return 'NCF'[q]if q<3 else 'n-'if q==73 else 'c-'if q==74 else 'UBRSDTL'[(q-3)//10]+str(1+(q-3)%10)
def warnL(label,mod=5,start=1,stop=999,fields=0):
    gs=2 if '2'in label else 3
    xx=[0,0,240,496][gs];yy=(gs-1)*184
    for t,p in loadL(label):
        if not len(p)or not start<=t<=stop:continue
        if t%mod and t!=start:continue
        X=xL(p)+xx;Y=yy-yL(p);Q=qL(p)
        v=np.maximum(p['r'],p['wr'])
        peak=np.max(v)
        front=np.max(X)
        s=[t,len(p),X.min(),X.max(),Y.min(),Y.max(),max(p['c']),f'{peak/6:.0f}',f'{max(v[X==front])/6:.0f}',max(p['wb'])]
        if fields>0:s+=[' '.join(qoL(q)for q in np.unique(Q)[:fields])]
        print(*s)
if __name__=='__main__':warnL(sys.argv[1],*map(int,sys.argv[2:]))
~~~~~~

<a id="src-lscope-py"></a>
## lscope.py

[回到本节](README.md)

~~~~~~python
from lshaft import *
def scopeL(k,n,rule,domain='free',fea='3',law='15'):
    if k=='2':n,m,s,g=deriveL(k,n,rule,fea,law)
    else:n,m,s,g=shaftL(k,n,rule,fea,law)
    if domain.startswith('low'):
        s=mx.overlay(s,[('x<=44;x++){',f'x<={int(domain[3:])};x++)'+'{'),('int m=0;m<2;', 'int m=0;m<1;')])
    if domain=='flat':s=chan.inject(s,'int m=0;m<2;', 'int m=0;m<1;')
    if domain.startswith('west'):
        s=chan.inject(s,'x<=44;x++){',f'x<={int(domain[4:])};x++)'+'{')
    if domain=='inactive':
        s=chan.inject(s,"if(entryType!='W'){",'if(false){')
    if domain=='control':
        s=chan.inject(s,'int x=12;x<=44;x++){','int x=14;x<=14;x++){')
    if domain=='nogear':
        s=mx.overlay(s,[('if(x>=41||levelId==3)a.wr[i]=HI;', 'if(x>=45)a.wr[i]=HI;'),
           ('if(x<=18||levelId==3)a.wl[i]=HI;', 'if(x<12)a.wl[i]=HI;')])
    return n,m,s,g
if __name__=='__main__':
    for t in sys.argv[1:]:tryL(t,scopeL)
~~~~~~

<a id="src-lshaft-py"></a>
## lshaft.py

[回到本节](README.md)

~~~~~~python
from lgate import *
def narrowL(s,p):
    r1='if(x>=38)a.wr[i]=280*XS+1;'
    l1='if(x<=26)a.wl[i]=280*XS+1;'
    fast=(p!=0)
    w='1295'if fast else '280*XS+1'
    start=41 if p>=0 else 38
    end=23 if p>=0 else 26
    rep=[(r1,f'if(x>={start})a.wr[i]={w};'),(l1,f'if(x<={end})a.wl[i]={w};')]
    if fast:
        rep.append(('for(int m=0;m<2;m++){','for(int m=0;m<1;m++){'))
    s=mx.overlay(s,rep)
    # y = 175- round(sum(drift+main)). The plate tick precedes the
    # primary motion, so the first 3 overlap tests are guaranteed.
    s=chan.inject(s,'    Meta &m=at(x,y);',r'''    if(inlet&&day<=3){
        if(x<20||x>44||q!=N||!a.charged||a.mark>1)return;
        if(day==1&&y!=173)return;
        if(day==2&&(y<170||y>171))return;
        if(day==3&&(y<168||y>169))return;
        const int up=6300;
        int m=6300-day*901;
        if(day==3&&y==168)m=4497;
        a.d=cl(a.d,-m);a.u=cl(a.u,up);
        if(a.u+a.d<0)return;
        a.ay=cl(a.ay,1800+8701*day-(175-y)*3600);
        if(a.ay+a.by<3600)return;
    }
    Meta &m=at(x,y);''')
    return s
def shaftL(k,n,rule,scope='0',feat='3',root='D'):
    n,m,s,y=broadL(k,n,rule,feat,root)
    need(int(k)==3,'room')
    return n,m,narrowL(s,int(scope)),y
garage.rules['eaves']=r'''
    if(day<=9){
        flags|=39+4096;
        if(channel>690)key|=K(min(63,(channel-678)/19))<<57;
    }else if(channel>1010&&x<105){
        flags|=1+8+32;
    }
    if(x>=91&&x<145&&y>=74&&y<=116){
        flags|=3+8+128;
        if(channel>780)flags|=32;
        key|=K(a.high?a.high:a.half?16+a.half:32+min(7,int(a.ay)/470)+8*min(3,int(a.by)/973))<<57;
    }
    if(x>=137&&x<261&&channel>905)flags|=1+8+32;
    if(x>=238&&y<70){
        flags|=7+128;key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
'''
if __name__=='__main__':
    for spec in sys.argv[1:]:tryL(spec,shaftL)
~~~~~~

<a id="src-lsign-py"></a>
## lsign.py

[回到本节](README.md)

~~~~~~python
"""Positive Westward refund requires a grip with a right-hand wall."""
from lsteam import *
def directL(s):
    need(s.count('z.refund=12;')==2,'two CJ')
    return '// directedL\n'+mx.overlay(s.replace('z.refund=12;', 'z.refund=12;z.hop=max<int>(z.hop,k);'),[
        ('a.hop=1;','a.hop=2;'),
        ('s.hop=1;','s.hop=2;'),
        ('p.refund=fromGrip?12:0;', 'p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;'),
        ('if(b.hop)b.reverse(100*XS);', 'if(b.hop==2)b.reverse(100*XS);'),
        ('if(b.refund)b.reverse(130*XS);', '''if(b.refund){
        b.r=max<int>(b.r,130*XS);
        b.l=max<int>(b.l,b.hop?130*XS:-130*XS);
        }''')])
def signL(*a):
    n,m,s,g=steam(*a)
    return n,m,directL(s),g
if __name__=='__main__':
    for arg in sys.argv[1:]:tryL(arg,signL)
~~~~~~

<a id="src-lstart-py"></a>
## lstart.py

[回到本节](README.md)

~~~~~~python
from lshaft import *
def startL(k,n,rule,t='0',scope='3'):
    need(int(k)==1,'first')
    s=baseL(3,rule)
    s=chan.inject(s,'constexpr int levelId=3,px=16,py=168,pw=32,exitWest=64,zone=159;',
        'constexpr int levelId=1,px=330,py=196,pw=0,exitWest=0,zone=196;')
    s=between(s,'void launch(){','#ifndef PROFILE',r'''void launch(){
    Sky a{};a.clk=12;a.charged=1;a.zeroX();a.zeroY();a.tall();
    src->put(address(19,144,N,a,0),a,0);
}
''')
    s=lawL(s,1,int(scope))
    if int(t):
        code=['x>=271||a.mark','a.mark','x>=281||a.mark','x>=271','a.mark||a.wr[0]>0','x>=259||a.mark'][int(t)-1]
        # Challenge also the delayed exit on any crouched touches. At y<=2
        # neither stance can stay; allow either to stay at y in [3,5].
        s=mx.overlay(s,[
            ('    if(y<=EV){','    if(y<=EV&&('+code+')){'),
            ('    if(!permitted(x,y,q,a))return;','    if(y<=2)return;\n    if(!permitted(x,y,q,a))return;'),
            ('Meta board[H+4][W];','Meta board[H+12][W];'),
            ('return board[y][x];','req(y>=-6&&y<=H+3&&x>=0&&x<W,"strip");return board[y+6][x];'),
            ('for(int y=0;y<=H;y++)','for(int y=-6;y<=H;y++)'),
            ('if(x<4||x>316||y<0)','if(x<4||x>316||y< -5)'),
            ('y>=6&&y<=195','y>=3&&y<=195'),
            ('K key=x+(K(y)<<9)','req(y>=-5&&y<=244,"shift");K key=x+(K(y+5)<<9)'),
            ('return k>>9&255;', 'return int(k>>9&255)-5;')])
    return int(n),320,s,optics.world(1)
garage.rules['thread']=r'''
   if(channel>800)flags|=1;
   if(x>=141&&y<=85)flags|=2+128;
   if(x>=230&&y<72)key|=K(a.high?a.high:15+int(a.attack))<<57;
'''
if __name__=='__main__':
    for spec in sys.argv[1:]:tryL(spec,startL)
~~~~~~

<a id="src-lsteam-py"></a>
## lsteam.py

[回到本节](README.md)

~~~~~~python
from lcut import *
def steamL(s):
    return mx.overlay(s,[
      ('    if(day<=6)key|=', '''    key=(key&~(K(1)<<62))|(K(a.i2>=128)<<62);
    if(day<=6)key|='''),
      ('a.either();a.vy(105*YS);a.jump=11;', 'a.either();a.vy(105*YS);a.jump=11;a.i2=192;'),
      ('a.refund=12;a.hop=1;a.extra=18;a.i2=18;', 'a.refund=12;a.hop=1;a.extra=18;a.i2=192;'),
      ('a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;', 'a.save(s);a.vx(0);a.attack=a.extra=0;if(a.i2<128)a.i2=0;'),
      ('    Sky b=p;b.nojump();', '''    if(day<=11&&p.i2>=128){
        p.jump=11-day;
        p.vy(105*YS);p.ground=0;
        prepare(x,y,N,p);return;
    }
    Sky b=p;b.nojump();'''),
      ('    b.clk=min(12,b.clk+1);', '''    if(day>11&&b.i2>=128)b.i2=18;
    b.clk=min(12,b.clk+1);''')])
def steam(k,n,rule,scope='3',a='15',grain='0',l='0',h='0'):
    fun=castL if k=='2' else delayL
    n,m,s,g=fun(k,n,rule,scope,a)
    if int(l)>0:s=finerL(s,int(l),int(h),int(grain))
    return n,m,steamL(s),g
if __name__=='__main__':
    for z in sys.argv[1:]:tryL(z,steam)
~~~~~~

<a id="src-lstep-py"></a>
## lstep.py

[回到本节](README.md)

~~~~~~python
from laxis import *
if __name__=='__main__':
    for k in sys.argv[1:]:tryL(k)
~~~~~~

<a id="src-ltrial-py"></a>
## ltrial.py

[回到本节](README.md)

~~~~~~python
"""Factual ablation of the intermediate test. No debit/credit in the theorem."""
from lcheck import *
def diagnose(label,features):
    f,u=indexL()[label]
    _,p,b,prev=u.split(':')
    n,m,s,g=f(*p.split('_'))
    source=ribbonsL(s,False,int(b))
    if 'bare' in features:
        # Keep inL.allowed after emit and all parent IDs. Do not inspect
        # resource fields at the start of expansion.
        source=chan.inject(source,'if(day!=1&&inL.active){','if(false&&day!=1&&inL.active){')
    if 'wrong' in features:
        source=chan.inject(source,'b.l=max<int>(b.l,b.hop?130*XS:-130*XS);',
                'b.l=max<int>(b.l,130*XS);')
    path=LT/(prev+'.dat')
    with tempfile.TemporaryDirectory(dir=LT)as d:
        q=Path(d);a=q/'cells';a.write_bytes(g.encode())
        run=chan.hall.compile(q,source)
        try:
            detail=wsl('/usr/bin/prlimit','--as=6300000000','--',run,a,str(n),str(m),'0','-','-',path,timeout=234)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            (LT/('ablate-'+str(time.time_ns())+'.log')).write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            raise
    t=detail.splitlines();rows=[list(map(int,v.split()))for v in t if v[0].isdigit()]
    first=next((int(v.split()[1])for v in t if v.startswith('Goal ')),None)
    return dict(label=label,change=features,terrain=bytesL(g),source=bytesL(source),prior=digestL(path),
         visits=sum(r[1] for r in rows),peak=max(max(r[1:5])for r in rows),reached=first,
         stop=rows[-1][0],digest=bytesL(detail))
def casesL(live=False,write=False):
    whole=[]
    for k in ['normal','bare','wrong','bare-wrong']:
        path=LA/('trial-'+k+'.json')
        if live:
            item=diagnose('signed3',k)
            print(k,item['visits'],item['reached'],item['stop'],flush=True)
            keep(path,item,write)
        whole.append(read(path))
    return whole
if __name__=='__main__':casesL(True,sys.argv[1:]==['--write'])
~~~~~~

<a id="src-lwin-py"></a>
## lwin.py

[回到本节](README.md)

~~~~~~python
from lshaft import *
def quotaL(s,c):
    # Test for an arrival not controlled by ordinary limits.
    current='max(a.r,a.l)>1080'
    tag='(q!=N&&q!=C&&q!=U&&q!=T)||a.mark||a.charged'
    bank='max(a.wr[0],a.wl[0])>1295'
    codes={1:'||'.join([tag,current,bank]),2:tag,3:'a.charged',4:'a.mark',5:current+'||'+bank,
           6:'a.charged||a.mark||q==S||q==B||q==R',7:'true'}
    return mx.overlay(s,[
         ('    if(y<=EV){', '    if(y<=EV&&('+codes[c]+')){'),
         ('    if(!permitted(x,y,q,a))return;', '    if(y<=EV)return;\n    if(!permitted(x,y,q,a))return;')])
def winL(k,n,rule,code='1',scope='3',feat='7'):
    n,m,s,g=deriveL(k,n,rule,scope,feat)
    c=int(code)
    y=quotaL(s,c if c<8 else 1)
    if c>=8:y=chan.inject(y,'max(a.r,a.l)>1080','max(a.r,a.l)>1081')
    return n,m,y,g
garage.rules['air']=r'''
    (void)channel;
    if(x>=253&&y<=118){
        flags|=7;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }
    if(day<=9)flags|=3;
'''
garage.rules['railx']=r'''
    if(x>=254&&y<=128){
        flags|=15+128;
        key|=K(a.high?a.high:15+int(a.attack))<<57;
    }else if(x>193&&x<254&&y<=135&&channel>900)flags|=1+2;
    if(day<=9)flags|=7;
'''
if __name__=='__main__':
    for t in sys.argv[1:]:tryL(t,winL)
~~~~~~

<a id="src-ribbons-cc"></a>
## ribbons.cc

[回到本节](README.md)

~~~~~~cpp
// Public proof object: an integer cell plus upper bounds shared by all
// alternative envelopes. Round credits outward only.
struct StampL {
    uint32_t word;
    int16_t right,left,up,down,east,west;
    uint8_t ax,bx,ay,by,clk,grace,attack,jump,half,high,refund,hop,charged,shape,kick,wsr;
    static uint8_t outer(int v){return (v+14)/15;}
    static StampL take(int x,int y,int q,const Sky&a,unsigned label){
        unsigned cell=stamp(x,y,q,a);
        req(cell<(1u<<24)&&label<256&&a.kick<16,"stamp layout");
        uint8_t w=0;
        for(int i=0;i<4;i++){
            w|=unsigned(!!a.wr[i])<<i;
            w|=unsigned(!!a.wl[i])<<(4+i);
            req(a.wr[i]<=a.wr[0]&&a.wl[i]<=a.wl[0],"order");
        }
        return {cell+(label<<24),a.r,a.l,a.u,a.d,a.wr[0],a.wl[0],
              outer(a.ax),outer(a.bx),outer(a.ay),outer(a.by),
              a.clk,a.grace,a.attack,a.jump,a.half,a.high,a.refund,a.hop,a.charged,
              uint8_t(a.leg+2*a.i1),a.kick,w};
    }
    uint32_t id()const{return word&0xffffff;}
    void combined(const StampL& p){
        req(word==p.word,"same page");
        auto a=bit_cast<array<int16_t,16>>(*this),b=bit_cast<array<int16_t,16>>(p);
        for(unsigned j=2;j<8;j++)a[j]=max(a[j],b[j]);
        auto u=bit_cast<array<uint8_t,32>>(a),v=bit_cast<array<uint8_t,32>>(b);
        for(unsigned j=16;j<32;j++)u[j]=(j==29||j==31)?(u[j]|v[j]):max(u[j],v[j]);
        *this=bit_cast<StampL>(u);
    }
    bool covers(const Sky& a)const{
        if(right<a.r||left<a.l||up<a.u||down<a.d||a.ax>ax*15||a.bx>bx*15||
           a.ay>ay*15||a.by>by*15||a.clk>clk||a.grace>grace||a.attack>attack||
           a.jump>jump||a.half>half||a.high>high||a.refund>refund||
           a.hop>hop||a.charged>charged||a.kick>kick||
           (a.leg&&!(shape&1))||(a.i1&&!(shape&2)))return false;
        for(int i=0;i<4;i++){
            if(a.wr[i]>(wsr&(1<<i)?east:0))return false;
            if(a.wl[i]>(wsr&(16<<i)?west:0))return false;
        }
        return true;
    }
    Sky box()const{
        Sky b{};
        b.r=right;b.l=left;b.u=up;b.d=down;
        b.ax=ax*15;b.bx=bx*15;b.ay=ay*15;b.by=by*15;
        b.clk=clk;b.grace=grace;b.attack=attack;b.jump=jump;b.half=half;
        b.high=high;b.refund=refund;b.hop=hop;b.charged=charged;b.leg=shape&1;b.i1=shape>>1;b.kick=kick;
        b.ground=b.extra=b.i2=b.mark=255;
        for(int i=0;i<4;i++){
            if(wsr&(1<<i))b.wr[i]=east;
            if(wsr&(16<<i))b.wl[i]=west;
        }
        return b;
    }
};
static_assert(sizeof(StampL)==32&&offsetof(StampL,shape)==29&&offsetof(StampL,wsr)==31);
struct AtlasL {
    static constexpr unsigned slots=1<<24;
    struct Index{int from,to;};
    vector<Index> index;
    vector<StampL> raw;vector<Sky> v;
    bool active=false;ifstream input;
    void init(const char*path){
        active=true;input.open(path,ios::binary);req(input.good(),"required atlas");
        index.resize(slots);
    }
    void load(){
        if(!active)return;
        for(auto&r:raw)index[r.id()]={0,0};
        int count=0;input.read((char*)&count,4);
        req(input.good()&&0<=count&&count<30000000,"page header");
        raw.resize(count);v.resize(count);
        input.read((char*)raw.data(),count*32);req(input.good(),"page length");
        for(int i=0;i<count;i++){
            auto&w=raw[i];auto&o=index[w.id()];
            if(!i||w.id()!=raw[i-1].id()){
                req(!o.to,"nonconsecutive");
                o.from=i;
            }
            o.to=i+1;
            v[i]=w.box();
        }
    }
    bool includes(unsigned label,const Sky&a)const{
        auto o=index.at(label);
        for(int i=o.from;i<o.to;i++)if(raw[i].covers(a))return true;
        return false;
    }
    static inline bool intersect(Sky&a,const Sky&b){
        struct Triple{__m128i a,b,c;};
        auto v=bit_cast<Triple>(a),w=bit_cast<Triple>(b);
        a=bit_cast<Sky>(Triple{_mm_min_epi16(v.a,w.a),_mm_min_epi16(v.b,w.b),_mm_min_epu8(v.c,w.c)});
        return a.r+a.l>=0&&a.u+a.d>=0&&a.ax+a.bx>=Q&&a.ay+a.by>=Q&&(a.leg||a.i1);
    }
    bool allowed(int x,int y,int q,const Sky&a)const{
        return !active||index[stamp(x,y,q,a)].to;
    }
    // No choice is made between two price bands. The union of all
    // nonempty intersections is enclosed before control is re-expanded.
    bool limit(int x,int y,int q,Sky&a)const{
        if(!active)return true;
        auto h=index.at(stamp(x,y,q,a));
        bool set=false;Sky out{};
        for(int i=h.from;i<h.to;i++){
            Sky u=a;
            if(intersect(u,v[i])){
                if(!set){out=u;set=true;}else out.join(u);
            }
        }
        if(set){
            req(!dash(q)||a.clk==out.clk,"age");
            a=out;
        }
        return set;
    }
};
AtlasL inL,warrant;
long long unchangedL=0,strictL=0,dropL=0;
template<class T>void restrictL(T &src){
    if(day!=1&&inL.active){
        for(auto&z:src.z){
            auto k=z.id;auto b=z.a;
            if(!inL.limit(X(k),Y(k),phase(k),z.a)){
                z.a.leg=z.a.i1=0;
                ++dropL;
            }else if(z.a.covers(b))++unchangedL;
            else ++strictL;
        }
    }
    inL.load();
}
~~~~~~

<a id="src-steps-lean"></a>
## Steps.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 8000000
namespace Lamina

/- One inspection per abstract motion (including internal joins). -/
inductive Trail {B : Type} (step : B → B → Prop) (tip : B → Prop) : B → Prop where
  | last {z : B} : tip z → Trail step tip z
  | prior {z w : B} : step z w → Trail step tip w → Trail step tip z

theorem taint {B : Type} {step : B → B → Prop} {tip red : B → Prop}
    (propagate : ∀ x y, step x y → red x → red y)
    (fin : ∀ x, tip x → ¬red x) {x : B} (ok : Trail step tip x) : ¬red x := by
  induction ok with
  | last h => exact fin _ h
  | prior p _ ih => exact fun h => ih (propagate _ _ p h)

theorem warrant {B A : Type} {step : B → B → Prop}
    {tip red : B → Prop} {inside : B → A → Prop} {offer : A → Prop}
    (propagate : ∀ x y, step x y → red x → red y)
    (fin : ∀ x, tip x → ¬red x)
    {b : B} (checked : ¬red b → ∀ a, inside b a → offer a)
    {a : A} (within : inside b a) (run : Trail step tip b) : offer a :=
  checked (taint propagate fin run) a within

theorem survives {A B : Type} {real : A → Prop} {box : B → A → Prop}
    {covered : B → Prop}
    (sufficient : ∀ a, real a → ∃ b, box b a ∧ covered b)
    {newP oldP : A → Prop}
    (hold : ∀ b a, covered b → box b a → oldP a → newP a)
    {a : A} (r : real a) (q : oldP a) : newP a := by
  obtain ⟨b,h,c⟩ := sufficient a r
  exact hold b a c h q

theorem mergeTag {p q : Prop} (u : p ∨ q → False) : ¬p ∧ ¬q :=
  ⟨fun hp => u (Or.inl hp),fun hq => u (Or.inr hq)⟩

theorem preserveExact (a u : Nat) (one : a ≤ u) : min a u = a := by omega
theorem exactAfter (a b c : Nat) (w : a ≤ b) :
    max (min a b) (min a c) = a := by omega
theorem meetSeparation (a b u v d : Int) (p : d ≤ a) (q : d ≤ b)
    (m : -d ≤ u) (n : -d ≤ v) : 0 ≤ min a b + min u v := by omega
theorem residualSeparation (a b u v d : Nat) (p : d ≤ a) (q : d ≤ b)
    (m : 3600 ≤ d+u) (n : 3600 ≤ d+v) : 3600 ≤ min a b + min u v := by omega
theorem residualOutward (d : Nat) (h : d ≤ 3600) :
    d ≤ 15 * ((d+14)/15) ∧ (d+14)/15 ≤ 240 := by omega
theorem bandUnion (a b c : Int) (h : a≤b ∨ a≤c) : a≤max b c := by omega
theorem classSupport (p q k : Nat) (h : k ≤ p) : min k (max p q) = k := by omega

/- Signed speed upper bound from an existing credit: the other side
   of the old half interval and the last rounding tolerance matter. -/
theorem xcost (v a e dx : Int) (lo : 1800-a ≤ e)
   (rounding : e + 10*v ≤ 3600*dx+1800+5) : 10*v ≤ 3600*dx+a+5 := by omega
theorem ycost (v a e dy : Int) (lo : 1800-a ≤ e)
   (rounding : e + v ≤ 3600*dy+1800+1) : v ≤ 3600*dy+a+1 := by omega
theorem straight (x u : Int) (h : 180 < u → 3 ≤ x) (wall : x≤2) : u≤180 := by omega
theorem lastFromWall (x p m : Int) (touch : x=p) (span : -3≤m ∧ m≤3) :
    p-3 ≤ x+m ∧ x+m≤p+3 := by omega
theorem edgeAfter (x d : Int) (origin : 537 ≤ x) (p : 3 ≤ d) (q : x+d ≤ 540) :
    x=537 ∧ d=3 ∧ x+d=540 := by omega
theorem edgeBefore (x d : Int) (origin : x ≤ 519) (p : 3 ≤ d) (q : 516 ≤ x-d) :
    x=519 ∧ d=3 ∧ x-d=516 := by omega
theorem stepThree (g : Int) (h : 3600*g ≤ 5*6300+6*2400+1810) : g≤13 := by omega
theorem sixth (g : Int) (h : 3600*g ≤ 6*8700+1802) : g≤15 := by omega
theorem noDouble (g : Int) (h : 3600*g ≤ 6*8700+1802-898) : g≤14 := by omega
theorem tenMore (e d y : Nat) (h : 98 ≤ e) (r : d ≤ 108) (f : e≤d)
    (p : y≤5+8*(d-e)) : d-e≤10 ∧ y≤85 := by omega
theorem fourth (a b c r : Int) (small : a≤1081) (one : b≤1295) (old : c≤1510)
    (movement : r≤a+215 ∨ r≤b+215 ∨ r≤c) : r≤1510 := by omega
theorem east (r l : Int) :
    780 ≤ max r 780 ∧ -780 ≤ max l (-780) ∧ l ≤ max l (-780) := by omega
theorem opposite (r l : Int) : -780 ≤ max r 780 ∧ 780 ≤ max l 780 := by omega
theorem outwardOnly (side : Int) (p : side = -1) : 0 - side = 1 := by omega
theorem notNow (m n : Int) (paid : m = n) (quiet : m=0) (dir : n=1 ∨ n=-1) :
    False := by omega
theorem dateSwitch (n k : Nat) (t : n + 40 < 149)
    (h : k≤n) : k≤108 := by omega

theorem two (n : Nat) (direct : 102+40≤n ∨ 150≤n ∨ 149≤n) : 142≤n := by omega
theorem fare (a b : Nat)
    (left : 142 ≤ a) (price : a ≤ 148 → 92+40≤b ∨ 138≤b ∨ 148≤b)
    (fallback : 88+40≤b ∨ 138≤b ∨ 148≤b) : 274 ≤ a + b := by
  by_cases q : a ≤ 148
  · have x := price q; omega
  · omega
theorem eastInvoice (a b c d e f r : Nat)
    (x : 120 ≤ a) (h : 274 ≤ b) (l : 105 ≤ c) (m : 113 ≤ d)
    (k : 134 ≤ e) (n : 157 + 697 ≤ f) (w : 882≤r) :
    2482 ≤ a+b+c+d+e+f+r := by omega
theorem westInvoice (p s : Nat) (h : 1600 ≤ p) (q : 950 ≤ s) :
    2550 ≤ p+s := by omega
theorem cutoff (n : Nat) (ok : n ≤ 2886 → 2482≤n) : 2482 ≤ n := by omega
theorem gap : 2887-2482=405 ∧ 2482*17=42194 ∧ 2550*17=43350 ∧
    2887*17=49079 := by decide
~~~~~~

<a id="src-verify-lamina-py"></a>
## verify_lamina.py

[回到本节](README.md)

~~~~~~python
"""Lamina: whole chapter bill plus support proof. See README for replay."""
from lheight import *
from lnegative import controlD
from lpositive import snapshotL
from ltrial import casesL
TIPS=['roof2','pass2','signed3','atrium3']
def verifyTip(entries):
    need(list(entries)==orderL(TIPS),'closure order')
    for k,x in entries.items():
        _,args,_,base=x['recipe'].split(':')
        i=args.split('_')[0]
        kind=2 if i=='2' else 31 if x['roots']==50 else 30
        need(x['roots']=={2:99,30:75,31:50}[kind]and x['mode']==320,'all roots')
        need((kind!=31)==(k not in ('pane3b','quad3b','eve3b','stern3b','signed3')),'quick roots')
        need(x['days']==int(args.split('_')[1])and max(x['tally'])<2**63 and x['peak']<2**24,'layers')
        if k in TIPS:
            need(not x['tally'][4]and not x['daysFound']and not x['pages'],'zero')
        else:need(x['tally'][4]>0 and x['pages']and x['tally'][3]==sum(x['pages']),'sufficient')
        if not base.startswith('@'):
            a=entries[base]
            need(a['roots']>=x['roots']and a['disks']['atlas']==x['disks']['request']and
                 a['days']>=x['days'],'prior coverage')
    need([entries[k]['days']for k in TIPS]==[101,108,91,87] and len(entries)==21,'sessions')
    rpt=dict(cost=sum(t['tally'][0]for t in entries.values()),peak=max(t['peak']for t in entries.values()),
         sources=sum(t['visits'] for t in entries.values()),narrow=sum(t['meet'][1]for t in entries.values()),
         drop=sum(t['meet'][2]for t in entries.values()),claims=sum(t['tally'][3]for t in entries.values()),
         tainted=sum(t['tally'][2]for t in entries.values()))
    return rpt
def newL(block):
    old=oldL()
    prev=old['bill'];hp=cert('helix3')['bill'];pp=cert('prism2')['bill']
    need(pp['alternatives']==[138,150,149] and hp['thirdReset']==138 and
        hp['thirdReturn']==148 and hp['items'][:2]==[120,266] and hp['any3']==126 and
        prev['lower']==2474 and prev['gap']==413,'prior')
    cam=40
    def stop(k):return block[k]['days']
    ma=stop('roof2')+1+cam
    first3=min(ma,*pp['alternatives'][1:])
    cheap=stop('pass2')+cam
    need(first3==142<=cheap==148<min(pp['alternatives'][1:]),'direct toll')
    def tail(k):
        return min(stop(k)+1+cam,hp['thirdReset'],hp['thirdReturn'])
    tier=[[first3,cheap,tail('signed3')],[cheap+1,None,tail('atrium3')]]
    need(tier==[[142,148,132],[149,None,128]],'tariffs')
    joint=min(a+b for a,h,b in tier)
    add=joint-266
    sensitivity=dict(old=266,separate=first3+tail('atrium3'),coupled=joint,
        cheapOnly=min(first3+tail('signed3'),cheap+1+hp['any3']),tailOnly=pp['second']+tail('atrium3'))
    need(list(sensitivity.values())==[266,270,274,274,266],'opportunity')
    official=[[a,b,v+add*int(a=='2'),u,gap-add*int(a=='2')]for a,b,v,u,gap in old['official']]
    lo,up,gap=[sum(x[j]for x in official)for j in [2,3,4]]
    prefix=sum(x[2]for x in official[:5]);f=prefix+prev['mid']
    need([row[2]for row in official[:5]]==[120,274,105,113,134]and
      [lo,up,gap,prefix,f]==[2482,2887,405,746,1600],'amount')
    need([min(q)for q in old['arms']]==prev['after9']==[882,950]and
        prev['toK']+old['dfa']['proof']['result'][0]==prev['mid']==854,'no simultaneous discount')
    west=f+prev['after9'][1]
    need(west==2550<=cert('flintlock')['goal'] and lo==f+prev['after9'][0],'domain')
    pay=read(ROOT/'fork1/race_resume/result.json')
    need([pay[k]for k in ['map','side','slot','paid_game_ticks','native_ticks_100ns']]==
        ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and
        all(pay[k]for k in ['valid','completed','recorded_from_start']),'incumbent')
    bill=dict(prev,first3=120+first3,first4=120+joint,first6=prefix,first9=f,
           fork=[f+j for j in prev['segment']],lower=lo,west=west,ms=17*lo,westMs=west*17,gap=gap)
    return dict(bill=bill,official=official,arms=old['arms'],levels=tier,contrast=sensitivity,prior=prev)
def certifyL(write=False):
    f=LU/'certificate.json'
    need(not write or not f.exists(),'immutable report')
    a=sourceL()
    proof=chan.panes.proofs(False,LU,'Steps.lean','Lamina')
    need(len(proof)==33,'logic')
    entries={k:checkL(k) for k in orderL(TIPS)}
    stats=verifyTip(entries)
    controls=controlD()
    need(controls[0]['input']==entries['signed3']['disks']['request']and
         all(x['input']==entries['stern3b']['disks']['request']for x in controls[1:]),'negative request')
    sample=snapshotL()
    trials=casesL()
    need([r['reached']for r in trials]==[None,None,91,91] and [r['visits']for r in trials]==[291505,408002,357348,553554]and
        trials[0]['source']==entries['signed3']['source']and trials[0]['digest']==entries['signed3']['disks']['forward']
        and all(r['prior']==entries['signed3']['disks']['request']for r in trials),'factorial')
    files=sorted(p for p in LU.iterdir()if p!=f and p.suffix in ('.py','.cc','.lean','.log','.md','.json'))
    report=dict(**a,gameAdvanced=False,shape=slabL(),precision=roundingL(),profile=heightL(),negative=controls,
        tables=entries,stats=stats,ablation=trials,logic=proof,real=sample,files={p.name:sh(p)for p in files},**newL(entries))
    keep(f,report,write)
    return report
def replayL(jobs,fresh=False):
    # Rebuild with fixed names only if all outputs targeted are absent.
    entries=orderL(TIPS);sel=set(jobs)or set(entries)
    need(sel<=set(entries),'unknown label')
    ref=cert('lamina')['tables']
    for label in entries:
        if label not in sel:continue
        fn,u=indexL()[label]
        if fresh:
            need(not outL(label,True).exists(),'already checked '+label)
            buildL(u,'propose',fn)
        x=liveL(label)
        need(x==ref[label],'changed result '+label)
if __name__=='__main__':
    if sys.argv[1:2] in (['--replay'],['--fresh']):replayL(sys.argv[2:],sys.argv[1]=='--fresh')
    else:
        need(sys.argv[1:] in ([],['--write']),'mode')
        u=certifyL(sys.argv[1:]==['--write'])
        print(sh(LU/'certificate.json'),u['stats'],u['bill'])
~~~~~~
