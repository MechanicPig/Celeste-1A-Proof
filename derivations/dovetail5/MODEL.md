# dovetail5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Dovetail.lean](Dovetail.lean)

- [dgoal.cc](#src-dgoal-cc)
- [dovecase.py](#src-dovecase-py)
- [dovedate.py](#src-dovedate-py)
- [doveflat.py](#src-doveflat-py)
- [doveghost.py](#src-doveghost-py)
- [dovemill.py](#src-dovemill-py)
- [dovequilt.py](#src-dovequilt-py)
- [doveseal.py](#src-doveseal-py)
- [doveshaft.py](#src-doveshaft-py)
- [dovestock.py](#src-dovestock-py)
- [dovestop.py](#src-dovestop-py)
- [dovewage.py](#src-dovewage-py)
- [dovewire.py](#src-dovewire-py)
- [dovewitness.py](#src-dovewitness-py)
- [markd.cc](#src-markd-cc)
- [Pieces.lean](#src-pieces-lean)
- [quilt.cc](#src-quilt-cc)
- [verify_dovetail.py](#src-verify-dovetail-py)

<a id="src-dgoal-cc"></a>
## dgoal.cc

[回到本节](README.md)

~~~~~~cpp
int gauge[10],cold[200],firstDay;
void census(int key,int x){gauge[key]=max(gauge[key],x);}
bool strong(int q,const Sky&a){
    return a.i2||(a.lease&&(a.high||a.jump||a.half))||
        (q<=C&&a.u>160*YS+1)||a.ext[2]||(a.kick&15&&motor<30);
}
void hitDV(int x,int y,int q,Sky a){
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
    ++trans[3];
}
void settle(int x,int y,int q,Sky a){
    if(y>=320||x<20)return;
    req(x<=352&&y>=6,"margin");
    auto &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    int g=1040-y,H=max(761,g+1),rem=stopAt-day;
    if(x>=276)census(8,g);
    if(x>=276&&a.attack)census(9,g);
    if(g>=1019){
        if(rem>=discount||a.attack)hitDV(x,y,q,a);
        return;
    }
    // Release from the old lift; include both ordinary displacement and any
    // pending following delta, and a one-time displacement at the moving lip.
    if(day>=38&&!strong(q,a)){
        if(H*1000<cold[rem]){trans[4]++;return;}
    }else if(H+2*(trip[motor].y-200)+(motor<30?5:0)+5*rem<1019
             &&(rem<25||H+2*(trip[motor].y-200)+(motor<30?5:0)+5*rem<1001)){trans[4]++;return;}
    if(x<=260&&rem<24)return;
    if(x>=300&&g<=825){hitDV(x,y,q,a);return;}
    if(day>=66&&x<=167&&g<=855){hitDV(x,y,q,a);return;}
    if(y<=208)census(0,x);
    if(y<=132)census(1,x);
    if(y<=141)census(2,x);
    if(x>=156)census(3,276-y);
    if(x>=205)census(4,276-y);
    if(x>=245)census(5,276-y);
    if(a.charged)census(6,x);
    census(7,int(a.r));
    dst->put(address(x,y,q,a,0),a,parent);trans[2]++;
}
void emit(int x,int y,int q,Sky a){
    // A lower side exit or trigger must be covered by a separate run.
    if(x>=301&&x<=323&&y>=141&&y<=154&&a.d>=0){
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.ext[2]=11;
        b.grace=b.attack=b.extra=b.refund=0;b.charged=1;b.either();
        for(int t=137;t<=139;t++){
            Sky m=b;
            m.ay=cl(Q,a.ay+Q*(t-138)+2);m.by=cl(Q,a.by-Q*(t-138)+2);
            if(m.ay>=0&&m.by>=0)settle(x,t,N,m);
        }
        if(y<=144){
            if(a.u<=0||q==F)return;
            a.d=cl(a.d,0);
        }
    }
    settle(x,y,q,a);
}
~~~~~~

<a id="src-dovecase-py"></a>
## dovecase.py

[回到本节](README.md)

~~~~~~python
"""Final verifier spec: a ducked player at the wide terminal condition may
need more motion until the true centre crosses. A continuing F0 or charged
visit may still start a cast; they too are alarms. Never price only the
first observation of an uncharged integer y as a player transition."""
from dovestop import *
def caseDV(part,rev=False):
    s,g,w,l,h,n=stopDV(part,rev)
    s=chan.inject(s,'if(rem>=discount||a.attack)hitDV','if(rem>=discount||a.attack||a.charged||q==F)hitDV')
    return s,g,w,l,h,n
if __name__=='__main__':
    for q in sys.argv[1:]:launchDV(q,caseDV)
~~~~~~

<a id="src-dovedate-py"></a>
## dovedate.py

[回到本节](README.md)

~~~~~~python
"""Choose which past events still matter at the mouth. All bucket bits are
one-way refinements; never read the bucket back as a usable control."""
from dovequilt import *
def lensDV(s,a):
    s=chan.inject(s,'    (void)band;',r'''    if(x<226&&day>=13&&day<=56&&y<=297){
        if(PAY&1) key|=K(min(15,max(0,band-1000)/185))<<53;
        if(PAY&2) key|=K(min(3,max(0,band-1400)/510))<<53;
        if(PAY&4) key|=K(a.d<0)<<48;
        if(PAY&8) key|=K(min(15,int(a.clk)))<<44;
        if(PAY&16)key|=K(min(3,int(a.clk)/3))<<44;
        if(PAY&32)key|=K(a.wr[0]>0)<<49;
        if(PAY&64)key|=K(a.l<0)<<50;
        if((PAY&128)&&q!=C)key|=K((int(a.jump)+2)/3)<<59;
        if(PAY&256)key|=K(a.jump)<<49;
        if(PAY&512)key|=K(bool(a.high||a.half||a.jump))<<51;
        if((PAY&1024)&&q==N)key|=K(min(7,int(a.i2)/2))<<59;
        if(PAY&2048)key|=K(min(3,int(a.i2)/3))<<51;
        if((PAY&4096)&&ph)key|=K(a.i1+2*a.leg)<<55;
        if((PAY&8192)&&day>=29&&x>=156)key|=K(min(15,max(0,int(a.r)-1019)/154))<<44;
    }
    if(x>=226&&y<=180){
        if(PAY&16384)key|=K(min(15,max(0,band-1000)/155))<<53;
        if(PAY&32768)key|=K(min(3,int(a.jump)/3))<<46;
        if((PAY&65536)&&q!=C)key|=K(min(7,int(a.clk)/2))<<59;
        if((PAY&131072)&&q!=C)key|=K(min(7,int(a.ext[2])/2))<<59;
    }
    (void)band;'''.replace('PAY',str(a)))
    return s
def tagDV(part,rev=False):
    b,p=part.split('+')
    s,g,w,x,y,z=shaftDV(b,rev)
    if part[0]=='R':w=DT/'smallD.rider'
    return lensDV(s,int(p)),g,w,x,y,z
if __name__=='__main__':
    for q in sys.argv[1:]:launchDV(q,tagDV)
~~~~~~

<a id="src-doveflat-py"></a>
## doveflat.py

[回到本节](README.md)

~~~~~~python
"""Enlarge Cistern's static opening with the same payer and thresholds.
All generated files are local, never write in the parent."""
from dovemill import *
import cearly,cshaft
from types import FunctionType
def proofKit(d):
    def clone(f,**kw):return FunctionType(f.__code__,dict(f.__globals__,CT=d,**kw),f.__name__,f.__defaults__,f.__closure__)
    fc=clone(fileC)
    lc=clone(ledgeC,fileC=fc)
    gc=clone(gridC,fileC=fc)
    kc=clone(keysC,gridC=gc)
    shelf=clone(runC,fileC=fc,ledgeC=lc,keysC=kc)
    porch=clone(cearly.porchC,fileC=fc,ledgeC=lc,keysC=kc)
    return shelf,porch
def flatDV(z,d=DT):
    k,rev,s=z.split('/')
    shelf,porch=proofKit(d)
    if k=='seed':porch(s,int(rev))
    elif k=='pad':shelf(s,cshaft.shelfC,bool(int(rev)))
    else:raise ValueError(k)
if __name__=='__main__':
    for z in sys.argv[1:]:flatDV(z)
def rightDV(n,level,mode,boot=2):
    n=int(n)
    dur,m,s,g=cshaft.shelfC(n,level,mode,boot)
    ink=r'''    int h=x>=276?min(899,max(761,961-y)):899;
    int slack=x>=276?0:5;
    int d=day+slack+max(0,(1000*(899-h)-1)/4001);
    int first=day+slack+max(0,(1000*(896-h)-1)/4001);
    // Entire crossing read free. Last spring foot is >=896.
    censusD(d,first);
    if(min(d+38,first+39)>PRICE&&min(d+35,first+37)>PRICE-4)return;
'''
    ink=ink.replace('censusD(d,first);','gauge[8]=max(gauge[8],200-d);gauge[9]=max(gauge[9],200-first);').replace('PRICE',str(n))
    s=chan.inject(s,'    if(x>=276&&obsolete(y,day-1))return;',ink)
    return dur,m,s,g
if __name__=='__main__' and not sys.argv[1:]:
    shelf,_=proofKit(DT)
    shelf('highDV:116_31_320_2:1:',rightDV,False)
def cutDV(n,level=31,mode=320,boot=2):
    n=int(n)
    dur,m,s,g=cshaft.shelfC(n,level,mode,boot)
    ink=r'''    int h=x>=276?min(899,max(761,961-y)):899;
    int slack=x>=276?0:5;
    int d=day+slack+max(0,(1000*(899-h)-1)/4001);
    int first=day+slack+max(0,(1000*(896-h)-1)/4001);
    // 936 support may round the foot up. Not more than half a pixel.
    int S=day+slack+max(0,(936000-1000*h-1)/4001);
    gauge[7]=max(gauge[7],200-S);
    gauge[8]=max(gauge[8],200-d);
    gauge[9]=max(gauge[9],200-first);
    if(min(S+29,first+39)>PRICE&&min(d+35,first+37)>PRICE-4)return;
'''
    s=chan.inject(s,'    if(x>=276&&obsolete(y,day-1))return;',ink.replace('PRICE',str(n)))
    return dur,m,s,g
def costDV(n,level=31,mode=320,boot=2):
    # First crossing g>=937. Before then, a collision rounding up to 936
    # requires P>=935.5 and one MORE update, more than .5/4.
    n=int(n)
    dur,m,s,g=cutDV(n,level,mode,boot)
    E=[snowgate.earn(i) for i in range(32)]
    s=chan.inject(s,'    int S=day+slack+max(0,(936000-1000*h-1)/4001);',r'''    constexpr int up[]={EARN};
    int H=x>=276?min(899000,max(761000,(960-y)*1000+500)):899000;
    int z=0;while(z<30&&H+up[z+1]<936500)++z;
    int S=day+slack+z;'''.replace('EARN',','.join(map(str,E))))
    return dur,m,s,g
def onsetDV(n,level=31,mode=320,boot=2):
    d,m,s,g=costDV(n,level,mode,boot)
    # The first east report occurs while X is still 25 or more columns
    # west of the first spring column, or the limited corrections after it.
    s=chan.inject(s,'    gauge[7]=max(gauge[7],200-S);',r'''    if(x>=276&&x<=280&&a.r<=720*XS)first=max(first,day+1);
    gauge[7]=max(gauge[7],200-S);''')
    return d,m,s,g
def chargedDV(n,level=31,mode=320,boot=2):
    d,m,s,g=onsetDV(n,level,mode,boot)
    # In the cold east shaft a sufficiently high final passage with charged
    # inventory cannot use 10 consecutive powered rises. Read README proof.
    s=chan.inject(s,'    gauge[7]=max(gauge[7],200-S);','    S=max(S,d+10);\n    gauge[7]=max(gauge[7],200-S);')
    return d,m,s,g
~~~~~~

<a id="src-doveghost-py"></a>
## doveghost.py

[回到本节](README.md)

~~~~~~python
"""Single diagnosed walk through a hull. Neither a proof nor an input."""
from dovewire import *
def ghostMakerDV(v,rev=False):
    q,over=v.split(':')
    s,g,w,l,h,n=wireMakerDV(q,rev)
    s=chan.inject(s,'struct Spot{',soilDV('markd.cc')+'\nstruct Spot{')
    s=chan.inject(s,'    dst->put(address(x,y,q,a,0),a,parent);','''    if(!lowDV.allows(day,x,y,q,a))return;
    dst->put(address(x,y,q,a,0),a,parent);''')
    s=chan.inject(s,'    req(argc==10,"arg");','    req(argc==10,"arg");lowDV.start("../'+over+'.mask");')
    need(over.isalnum(),"short tag")
    s="#include <filesystem>\n"+chan.inject(s,'lowDV.start("../'+over+'.mask");','lowDV.start((std::filesystem::path(argv[1]).parent_path().parent_path()/"'+over+'.mask").string());')
    s=chan.inject(s,'        ++day;','        ++day;lowDV.load(day);')
    return s,g,w,l,h,n
if __name__=='__main__':
    for q in sys.argv[1:]:
        a,b=q.split(':',1)
        testDV(a+':'+b.replace(':','|'),lambda z,r:ghostMakerDV(z.replace('|',':'),r))
~~~~~~

<a id="src-dovemill-py"></a>
## dovemill.py

[回到本节](README.md)

~~~~~~python
"""Whole five, clocked from first actual activation. Compare with cutting the
problem horizontally at the narrow ceiling. This branch imports Cistern, not VE."""
from pathlib import Path
import sys,inspect,collections,json,gzip,struct
DV=Path(__file__).resolve().parent
DT=DV/'trial';DS=DV/'checks'
sys.path.insert(0,str(DV.parent/'linchpin6'))
from pinriser import *
def gridDV():
    g=terrainC().splitlines()
    n=int(g[0])
    _,rooms,_,F=chan.atlas()
    tiles=[''.join('1'if(x,y)in F else '0'for x in range(123,175))for y in range(-133,-85)]
    need([q[:46]for q in tiles[10:]]==g[n+1:],'same foreground')
    spikes=[[x,y+80,w,z] for x,y,w,z in (map(int,z.split())for z in g[1:n+1])]
    return '\n'.join([str(n)]+[' '.join(map(str,z))for z in spikes]+tiles)+'\n'
def soilDV(k):
    return (DV/k).read_text(encoding='utf8')
def frameDV(rev=False,flags=0):
    s=pilotSource(rev,0)
    old=json.dumps(phasesC()).replace('[','{').replace(']','}')
    cal=json.dumps([[x,y+80,v,h]for x,y,v,h in phasesC()]).replace('[','{').replace(']','}')
    s=subG(s,'int gauge[10],','int down(int v)',soilDV('dgoal.cc'))
    s=mx.overlay(s,[(old,cal),
            ('W=320, H=248','W=368, H=328'),('solid[38][46]','solid[48][52]'),
            ('s.size()==46','s.size()==52'),('i<46;i++','i<52;i++'),
            ('return x>=37&&x<=75?208:280;','return (x>=37&&x<=75)||(x>=301&&x<=331)?288:360;'),
            ('x+(K(y)<<9)+', 'x+(K(y&255)<<9)+(K(y>>8)<<38)+'),
            ('return k>>9&255;','return (k>>9&255)+(k>>38&1)*256;'),
            ('address(p.x,p.y,p.q,w,0)','address(p.x,p.y+80,p.q,w,0)'),
            ('if(x>=276||y<=6){early(x,y,q,a);return;}','req(x>=13&&x<=352&&y>=7&&y<=326,"horizontal");'),
            ('    if(x>=276||f<=6){early(x,f,q,a);return;}','    req(x>=13&&x<=352&&f>=7&&f<=326,"pose range");'),
            ('    if(x+hi>=276&&p.edge[h0][1]>=276)early(276,y,q,a);',''),
            ('min({275,x+hi,p.edge[h0][1]})','min(x+hi,p.edge[h0][1])'),
            ('            if(b>=276){early(276,y,q,a);continue;}','            req(b<=352,"edge");'),
            ('    while(day<stopAt-23','    while(day<stopAt'),
            ('    if(min(f,zone)>','    req(x>=4&&x<W-3&&f>5&&f<=326,"poses");\n    if(min(f,zone)>'),
            ('    if(a.ground||a.u<0||!overlay(x,f,1)){','    if(a.ground||a.u<0||!overlay(x,f,1)){'),
            ('void nojump(){jump=half=high=lease=0;}','void nojump(){jump=half=high=lease=ext[2]=0;}'),
            ('void ageJump(){if(jump)', 'void ageJump(){if(ext[2])ext[2]--;if(jump)'),
            ('    if(p.jump||p.high||p.half){', '''    if(p.ext[2]){
        Sky c=b;c.ext[2]=p.ext[2]-1;
        c.u=max(int(b.u),185*YS);c.d=min(int(b.d),-185*YS);prepare(x,y,N,c);
    }
    if(p.jump||p.high||p.half){'''),
            ('    for(auto &kv:docket){','    for(auto &kv:docket){')])
    s=subG(s,'    for(auto &kv:docket){','    cout<<"OK "', '')
    s=mx.overlay(s,[
        ('    int lo=-down(neg),hi=down(pos);','''    int lo=-down(neg),hi=down(pos);
    if(a.l<=0)lo=max(lo,0);
    if(a.r<=0)hi=min(hi,0);'''),
        ('    int lo=-down(dn),hi=down(up);','''    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);'''),
        ('if(!rock(x+i*d,y+1))a.drop[k]=i;', 'if(!rock(x+i*d,y+1)&&!lip(x+i*d,y)){a.drop[k]=i;break;}'),
        ('b.r=cl(b.r,(Q*d+a.bx+5)/10);b.l=cl(b.l,(-Q*d+a.ax+5)/10);',
         'b.r=cap(cl(b.r,(Q*d+a.bx+5)/10));b.l=cap(cl(b.l,(-Q*d+a.ax+5)/10));'),
        ('        if(q==U)q=T;', '''        if(s.jump<9)s.jump=0;
        if(s.half<9)s.half=0;
        if(s.high<9)s.high=0;
        if(s.ext[2]<9)s.ext[2]=0;
        if(q==U)q=T;'''),
        ('    if(day>=13){','    if(day>=13){'),
        ('min(f,zone)','min(f,zone)')])
    # analytic parameter: how many unprotected days the last price gets
    return chan.inject(s,'int gauge[10],cold[200],firstDay;',f'constexpr int discount={flags};\nint gauge[10],cold[200],firstDay;')
def courtDV(fields,rev=False):
    t,lo,hi,stop,cut,*args=fields.split('.')
    l,r,n,d=map(int,(lo,hi,stop,cut))
    s=frameDV(rev,d)
    return s,gridDV(),fileC('actual5','rider'),l,r,n
def testDV(text,maker=courtDV,rev=False,timeout=550):
    k,part=text.split(':')
    s,g,w,l,h,n=maker(part,rev)
    stamp=DT/(k+('.right'if rev else'.left'))
    need(not stamp.exists(),'sold '+k)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=DT)as tmp:
        t=Path(tmp);a=t/'map';b=t/'rate'
        a.write_bytes(g.encode());b.write_bytes(feesC().encode())
        try:
            exe=chan.hall.compile(t,s)
            out=wsl('/usr/bin/prlimit','--as=12104660000','--',exe,a,b,w,str(l),str(h),str(n),str(int(k.endswith('h'))),'0','1',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            f=DT/f'{k}-{time.time_ns()}.adverse'
            f.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(f.name,str(err.stderr)[:240],str(err.stdout)[-182:],flush=True)
            raise
    stamp.write_bytes(out.encode());z=out.splitlines()
    nums=[list(map(int,v.split()))for v in z if v[0].isdigit()]
    peak=max(max(v[1:5])for v in nums);w=sum(v[1]for v in nums)
    print(k,rev,round(time.monotonic()-start,1),w,peak,len(nums),next((q for q in z if q.startswith('Goal ')),z[-1])[:98],flush=True)
if __name__=='__main__':
    for q in sys.argv[1:]:testDV(q.lstrip('!'),rev=q.startswith('!'))
~~~~~~

<a id="src-dovequilt-py"></a>
## dovequilt.py

[回到本节](README.md)

~~~~~~python
"""A backward existence offer and separate forward challenge.
Path histories through a real payment clock; no inverse physics."""
from doveshaft import *
def loomDV(s,rev=False):
    pre=soilDV('markd.cc')+('' if rev else soilDV('quilt.cc'))
    c=chan.inject
    s=c(s,'struct Spot{',pre+'\nstruct Spot{')
    s=c(s,'        if(victory>=0){viewG(day);return 0;}','')
    s=c(s,'    req(argc==10,"arg");','''    req(argc==12,"arg");
    lowDV.start(argv[11]);''')
    s=c(s,'    ++trans[3];','''    ++trans[3];
    firstDV=min(firstDV,day);
    ++over;
    if(firstDV==day&&over==1)cerr<<"alarm "<<day<<" "<<x<<" "<<y<<endl;
    '''+('''if(parent){
        cerr<<"rejected "<<day<<" "<<over<<" "<<parent<<endl;
        exit(7);
    }''' if rev else 'finalDV();'))
    s=c(s,'    dst->put(address(x,y,q,a,0),a,parent);','''    if(!lowDV.allows(day,x,y,q,a))return;
    dst->put(address(x,y,q,a,0),a,parent);''')
    s=c(s,'        drive();','''        lowDV.load(day);
        drive();''')
    s=c(s,'    while(day<stopAt&&!src->z.empty()){','''    if(history)exit(8);
    while(day<stopAt){''')
    s=c(s,'    cout<<"OK "<<input','''    cout<<"Charges "<<over<<" "<<firstDV<<" "<<scarlet<<" "<<badDV<<" "<<lowDV.claims<<" "<<topDV.claims<<endl;
    cout<<"OK "<<input''')
    if rev:
        s=c(s,'    lowDV.start(argv[11]);','    lowDV.start(argv[11]);topDV.start(argv[10]);')
        s=c(s,'    firstTab.wipe();lastTab.wipe();dst->wipe();','    firstTab.wipe();lastTab.wipe();dst->wipe();\n    if(day>1)topDV.load(day-1);')
        s=c(s,'w,~0u);hot++','w,0u);hot++')
        s=c(s,'        parent=j;auto k=z.id;',r'''        parent=z.prev;auto k=z.id;
        if(day>1&&!topDV.allows(day-1,X(k),Y(k),phase(k),z.a))parent=1;
        badDV+=parent;''')
        s=subG(s,'                if(a.r+a.wr[0]/2','                b.a.join(a);','                b.prev|=prev;\n')
        s=c(s,'    void put(K key,const Sky &a,unsigned prev){',r'''    void put(K key,const Sky &a,unsigned prev){
        req(prev<=1,"pigment");scarlet+=prev;''')
        s=c(s,'    cout<<"Charges "',r'''    if(!topDV.mask.empty()){
        topDV.load(stopAt);req(topDV.f.peek()==EOF,"long witness");
    }
    cout<<"Charges "''')
    else:
        s=c(s,'                b.a.join(a);','                markDV(head[i]-1);b.a.join(a);')
        s=c(s,'        z.push_back({key,prev,','        markDV(z.size());z.push_back({key,prev,')
        s=c(s,'    for(unsigned j=0;j<src->z.size();j++){','''    stageDV(0,src->z.size());
    days[day].codes.reserve(src->z.size());
    for(unsigned j=0;j<src->z.size();j++){''')
        s=c(s,'        bank(X(k),Y(k),phase(k),z.a,when(k));','''        days[day].codes.push_back(stampDV(X(k),Y(k),phase(k),z.a));
        bank(X(k),Y(k),phase(k),z.a,when(k));overDV();''')
        for ix,tab,f in [(1,'firstTab','horizontal'),(2,'lastTab','vertical')]:
            anchor='    for(auto &z:'+tab+'.z)'
            s=c(s,anchor,'    stageDV('+str(ix)+','+tab+'.z.size());\n'+anchor)
            u='        '+f+'(X(k),Y(k),phase(k),z.a);'
            s=c(s,u,u+'overDV();')
        s=c(s,'        drive();','        drive();stageDV(3,dst->z.size());')
        s=c(s,'    cout<<"Charges "','    unwindDV(argv[10],src->z.size());\n    cout<<"Charges "')
    return s
def spoolDV(k,params,old='',archive='',maker=shaftDV,proof=False,review=False,limit=550):
    check=review or proof
    s,g,w,l,h,n=maker(params,check)
    trace=not check
    p=DT
    source=loomDV(s,check)
    f=p/(k+'.mask')
    result=p/(k+('.lit' if check else '.packed'))
    need(not result.exists() and (not trace or not f.exists()),'locked '+k)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=DT)as tmp:
        t=Path(tmp);a=t/'map';b=t/'rate'
        a.write_bytes(g.encode());b.write_bytes(feesC().encode())
        inputs=[a,b,w,str(l),str(h),str(n),'0','0','1',f if trace else DT/(archive+'.mask')if archive else '-',DT/(old+'.mask') if old else '-']
        try:
            exe=chan.hall.compile(t,source)
            out=wsl('/usr/bin/prlimit','--as=13637900000','--',exe,*inputs,timeout=limit)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            file=DT/f'{k}-{time.time_ns()}.adverse'
            file.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(file.name,str(err.stderr)[:270],str(err.stdout)[-160:],flush=True)
            raise
    result.write_bytes(out.encode())
    rows=out.splitlines()
    tab=[list(map(int,r.split()))for r in rows if r[0].isdigit()]
    print(k,'challenge' if check else 'graph',round(time.monotonic()-start,1),sum(r[1]for r in tab),max(max(r[1:5])for r in tab),
           rows[-2],rows[-1],None if check else f.stat().st_size,flush=True)
    return out
def launchDV(z,maker=shaftDV):
    k,params,old,tag=z.lstrip('!').split(':')
    spoolDV(k,params,old,tag,maker,review=z[0]=='!')
if __name__=='__main__':
    for z in sys.argv[1:]:launchDV(z)
~~~~~~

<a id="src-doveseal-py"></a>
## doveseal.py

[回到本节](README.md)

~~~~~~python
"""The receipt consumes masks only as untrusted data. Never uses quilt.cc
or the trial drivers to validate red propagation."""
from dovestock import *
from dovecase import *
import hashlib
hashDV=lambda s:hashlib.sha256(s).hexdigest()
earlyDV='D.19.25.116.4.13+'
heatDV={'hot0':(earlyDV+'0~0^0','','loft'),'hot1':(earlyDV+'16510~0^0','loft','cool'),
        'wall':(earlyDV+'115821~2^0','cool',''),'tail':('D.26.43.116.4.13+0~0^0','',''),
        'infant':('R.15.16.90.4.13+0~0^0','',''),
        'counter':(earlyDV+'115821~0^0','cool','')}
def activationDV(w):
    if w==fileC('actual5','rider'):
        need(sh(w)==cert('cistern5')['front']['digest'],'prior riders')
    else:
        w=DS/w.name
        need(sh(w)==read(w.with_suffix('.static.json'))['raw'],'registered riders')
    return w
def maskDV(k,act,saved):
    if not k:return '-'
    p=DS/(k+'.mask')
    if act=='mark'and not p.exists():freezeDV(p,(DT/p.name).read_bytes(),act)
    a=np.fromfile(p,dtype='<u4')
    counts=[];off=0
    for i in range(97):
        j=int(a[off]);off+=1;u=a[off:off+j]
        need(len(u)==j and (j==0 or (u[-1]<1<<26 and np.all(u[1:]>u[:-1]))),'projection')
        counts.append(j);off+=j
    need(len(a)==off and counts[-1]==0 and counts[-2]>0,'empty last')
    saved[k]=dict(hash=sh(p),cells=sum(counts),pages=counts)
    return p
def auditDV(key,act='read',neg=False):
    order,low,top=heatDV[key]
    s,g,w,l,h,n=caseDV(order,True)
    w=activationDV(w)
    src=loomDV(s,True)
    name='break'if neg else key
    path=DS/(name+'.heat.json')
    need(act!='mark'or not path.exists(),'sealed')
    need('unwindDV'not in src and 'b.prev|=prev' in src and 'scarlet+=prev;' in src,'separate')
    if not neg:freezeDV(DS/(name+'.cc'),src.encode(),act)
    stock=np.fromfile(w,dtype=grainG);count=int(np.count_nonzero((stock['t']>=l)&(stock['t']<=h)))
    info={}
    p=maskDV(low,act,info);q=maskDV(top,act,info)
    rec=dict(order=order,origin=w.name,raw=sh(w),cost=[l,h,n,n-l,len(stock),count],masks=info,base=low,upper=top,
             grid=bytesL(g),code=bytesL(src),bounds=bytesL(feesC()))
    tag=DS/(key+'.audit')
    with tempfile.TemporaryDirectory(dir=DT)as tmp:
        d=Path(tmp)
        if neg:
            need(key=='hot1'and info['cool']['pages'][-2]==51,'damage')
            a=np.fromfile(q,dtype='<u4')
            need(a[-53]==51,'penultimate')
            a[-53]=50;rec['deleted']=int(a[-52]);b=np.delete(a,-52).tobytes()
            q=d/'damaged';q.write_bytes(b)
            rec['adverse']=sh(q)
        if act=='read':
            if not neg:r=tag.read_text()
            else:rec['rejected']=read(path)['rejected']
        else:
            clock=time.monotonic();m=d/'map';m.write_bytes(g.encode());bill=d/'due';bill.write_bytes(feesC().encode())
            try:
                exe=chan.hall.compile(d,src)
                r=wsl('/usr/bin/prlimit','--as=13637900000','--',exe,m,bill,w,str(l),str(h),str(n),'0','0','1',q,p,timeout=545)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
                if (not neg or not isinstance(err,subprocess.CalledProcessError)or
                   err.returncode!=7 or not re.search(r'rejected 97 \d+ 1\s*$',err.stderr)):
                    f=DT/(name+'-'+str(time.time_ns())+'.bad')
                    f.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout))
                    print(f.name,str(err.stderr)[:124],str(err.stdout)[-112:],flush=True)
                    raise
                rec['rejected']=[err.returncode,err.stderr.strip(),hashDV(err.stdout.encode())]
            else:
                need(not neg,'damage not detected')
                need((DT/(key+'.lit')).read_bytes()==r.encode(),'previous full run')
            print(name,round(time.monotonic()-clock,2),flush=True)
    if neg:
        need(rec['rejected'][0]==7 and re.search(r'rejected 97 \d+ 1$',rec['rejected'][1]),'outcome')
    else:
        rows=r.splitlines()
        need(rows[-1].startswith('OK ') and rows[-2].startswith('Charges '),'done')
        t=[list(map(int,a.split()))for a in rows[:-2]]
        over,first,red,tainted,old,new=map(int,rows[-2].split()[1:])
        total,chosen,selected,hot,arcs,hits=map(int,rows[-1].split()[1:])
        need(len(t)==n-l and [v[0]for v in t]==list(range(1,n-l+1))and all(len(v)==18 for v in t)
          and t[0][1]>0 and all(u[4]==v[1]for u,v in zip(t,t[1:])),'counts')
        need(len(stock)==total and count==chosen==selected==hot and count>0 and t[-1][16]==arcs and
             [v[15]for v in t]==[hot]*len(t),'intake')
        need([old,new]==[info.get(k,{}).get('cells',0)for k in (low,top)],'claims')
        if top:
            need(red>0 and tainted>0 and first<=n-l and over>0,'witness')
        elif key=='counter':need(first<=n-l and over>0,'contrast')
        else:need(over==red==tainted==0 and first==999,'failure')
        rec.update(summary=list(map(int,rows[-2].split()[1:])),source=sum(v[1]for v in t),arcs=arcs,
               peak=max(max(v[1:5])for v in t),trace=freezeDV(tag,r.encode(),act))
    keep(path,rec,act=='mark')
    return rec
if __name__=='__main__':
    for z in sys.argv[2:]:
        r=auditDV('hot1'if z=='break'else z,sys.argv[1],z=='break')
        print(z,r.get('summary',r.get('rejected')),flush=True)
~~~~~~

<a id="src-doveshaft-py"></a>
## doveshaft.py

[回到本节](README.md)

~~~~~~python
from dovemill import *
def splitDV(s,v=0):
    c=chan.inject
    # hard deadline on old heat; all late paths still have their current speed
    s=c(s,'    int g=1040-y,H=max(761,g+1),rem=stopAt-day;',r'''    int g=1040-y,H=max(761,g+1),rem=stopAt-day;
    if(!a.jump&&!a.high&&!a.half)a.lease=0;
    if(day>=61){
       a.lease=0;
       if(q!=U)a.u=min<int>(a.u,YS*max(185,290-14*(day-61)));
       if(a.u+a.d<0)return;
    }''')
    s=c(s,'    if(x<=260&&rem<24)return;',r'''    if(x<=260&&(rem<24||(day>=55&&rem<32)))return;''')
    s=c(s,'    if(x>=300&&g<=825)','    if(x>=228&&g<=825)')
    ink=''
    if v&1:ink+='    if(x>226)key|=K(bool(a.ext[2]))<<44;\n    if(y<160&&x>=180)key|=K(bool(a.lease&&(a.jump||a.high)))<<45;\n'
    if v&2:ink+='    if(x>=216&&y<=174)key|=K((a.l<0)+2*(a.r<0))<<46;\n'
    if v&4:ink+='    if(y<=182&&x>=246)key|=K(a.d<0)<<48;\n'
    if v&8:ink+='    if(y<=126&&x>=224)key|=K(a.high)<<49;\n'
    if v&16:ink+='    if(y<=198&&x>=214)key|=K(min(15,max(0,int(a.r))/193))<<53;\n'
    if v&32:ink+='    if(day>=16&&x>=96&&x<214)key|=K(a.wr[0]>1020)<<53;\n'
    if v&64:ink+='    if(y<=149&&x>=179&&q<=C)key|=K(a.clk/4)<<50;\n'
    if v&128:ink+='    if(y<=160&&x>=170)key|=K((int(a.leg)<<1)+a.i1)<<48;\n'
    s=c(s,'    (void)band;',ink+'    (void)band;')
    return s
def shaftDV(part,rev=False):
    t,l,r,n,d,f=part.split('.')
    s,g,w,x,y,z=courtDV(part,rev)
    if y>34:w=DT/'launchD.rider'
    return splitDV(s,int(f)),g,w,x,y,z
if __name__=='__main__':
    for q in sys.argv[1:]:testDV(q.lstrip('!'),shaftDV,q.startswith('!'))
~~~~~~

<a id="src-dovestock-py"></a>
## dovestock.py

[回到本节](README.md)

~~~~~~python
from doveflat import *
import cverify,re
def gateDV(n,level=31,mode=320,boot=2):
    # To finish in 116 paid reads with a live pure-up cast, or 112 at all,
    # one must cross (or spring) before day 78; include the crossing read.
    dur,m,s,g=cshaft.shelfC(n,level,mode,boot)
    s=chan.inject(s,'    if(x>=276&&obsolete(y,day-1))return;',r'''    int h=x>=276?min(899,max(761,961-y)):899;
    int slack=x>=276?0:5;
    int d=day+slack+max(0,(1000*(899-h)-1)/4001);
    int first=day+slack+max(0,(1000*(896-h)-1)/4001);
    if(x>=276&&x<=280&&a.r<=720*XS)first=max(first,day+1);
    if(min(d,first)>=78)return;''')
    return dur,m,s,g
stockDV={'launchD':('43_31_320_2',1),'smallD':('17_31_320_1',1),'guard':('116_31_320_2',0),'rebuild':('90_31_320_1',0)}
def freezeDV(path,blob,act):
    if act=='mark'and not path.exists():path.write_bytes(blob)
    need(path.read_bytes()==blob,'record '+path.name)
    return sh(path)
def readStock(k,act):
    end=DS/(k+'.static.json')
    q,r=stockDV[k]
    text=k+':'+q+':1:'
    need(act!='mark' or not end.exists(),'already logged')
    source=cearly.triggerC if r else gateDV if k=='guard'else cshaft.shelfC
    code=[]
    with tempfile.TemporaryDirectory(dir=DT)as temp:
        z=Path(temp)
        shelf,porch=proofKit(z)
        for j in [0,1]:
            key,n,mode,s,g,_,_=keysC(text,source,bool(j))
            need(mode==320 and key==k and g==snowgate.scenery(),'spec')
            payload=cearly.observationsC(s)if r else s
            name=f'{k}-{j}.cc'
            code.append(freezeDV(DS/name,payload.encode(),act))
            if act!='read':
                if r:porch(text,bool(j))
                else:shelf(text,source,bool(j))
        for suf in (['.out','.chk','.rider']if r else ['.out','.chk']):
            f=DS/(k+suf)
            if act!='read':
                a=z/f.name;freezeDV(f,a.read_bytes(),act)
                g=DT/f.name
                if g.exists():need(sh(g)==sh(f),'trial check '+k+suf)
        out=[DS/(k+t) for t in ('.out','.chk')]
        a,t=samplesL(out[0]);b,w=samplesL(out[1])
        need(len(a)==len(t)+1+r and len(b)==len(w)+1+r and t==w[:len(t)]
             and (len(t)==n or t[-1][4]==0)and all(max(v[1:5])==0 for v in w[len(t):]),'twin')
        need([y[0]for y in w]==list(range(1,n+1))and w[0][1]==(1 if k in ('smallD','rebuild')else 75)
             and a[len(t)]=='excluded '+str(n) and re.fullmatch(r'Cleared [0-9]+ red 0 tainted 0 support 0 terminal 0',b[len(w)]),'cover')
        rec=dict(name=k,code=code,days=n,order=text,summary=b[len(w)],terrain=bytesL(snowgate.scenery()),
                 files=list(map(sh,out)),peak=max(max(u[1:5])for u in w),arcs=int(b[len(w)].split()[1]))
        if r:
            f=DS/(k+'.rider');x=np.fromfile(f,dtype=grainG)
            need(a[-1]==b[-1]=='riders '+str(len(x)) and f.stat().st_size==len(x)*64 and
                 np.all((117<=x['x'])&(x['x']<=155)&(x['y']==200)&(x['q']<10)&(x['q']>=0))
                 and np.all(np.diff(x['t'])>=0)and maxD(x['t'])==n,'rider rows')
            if k=='launchD':
                old=fileC('actual5','rider')
                need(sh(old)==cert('cistern5')['front']['digest']and f.read_bytes().startswith(old.read_bytes()),'same dates')
            rec.update(total=len(x),first=minD(x['t']),receipts=np.bincount(x['t']).tolist(),raw=sh(f))
        keep(end,rec,act=='mark');return rec
if __name__=='__main__':
    for k in sys.argv[2:]:print(k,readStock(k,sys.argv[1])['summary'],flush=True)
~~~~~~

<a id="src-dovestop-py"></a>
## dovestop.py

[回到本节](README.md)

~~~~~~python
"""A moving ceiling is NOT a permitted teleport to either side.
Both normal standing squish and climbing are included at the call site."""
from dovewire import *
def stopWall(s,opt):
    c=chan.inject
    if opt&1:
        s=c(s,'''            if(h)w.either();
            for(int u=j+5;u>=z-5;--u)
                for(int i=x-3;i<=x+3;i++)give(i,u,w);''',r'''            auto resolve=[&](int hh,bool check){
                Sky u=w;u.choose(hh);
                auto test=[&](int a,int b){
                    if(rock(a,b,hh))return false;
                    if(check&&!rock(a,b,1))u.either();
                    give(a,b,u);
                    return true;
                };
                if(check&&(test(x,j)||test(x,z)))return;
                for(int base:{j,z})for(int i=0;i<=3;++i)for(int b=0;b<=5;++b){
                    if(!i&&!b)continue;
                    for(int h1:{1,-1})for(int h2:{1,-1})
                        if(test(x+h1*i,base+h2*b))return;
                }
            };
            if(h)resolve(0,true);
            resolve(h,false);''')
    if opt&2:
        s=c(s,'    if((mode&8192)&&d&&!a.refund){','    if((mode&8192)&&d&&!a.refund){')
        s=c(s,'    if(day>=13){','''    if(day>=15&&day<=36&&x<=169&&y<=283&&q!=C){
        key|=K(min(3,int(a.ay)/901))<<59;
        key|=K(a.wr[1]>0)<<61;
    }
    if(day>=13){''')
    if opt&4:s=c(s,'    if(day>=13){','''    if(day>=17&&day<=37&&x<=169&&y<=283&&q!=C){
        key|=K(min(3,int(a.kick>>4)))<<59;
        key|=K(a.leg)<<61;
    }
    if(day>=13){''')
    if opt&8:s=c(s,'    if(day>=13){','''    if(day>=20&&x<209&&y<=262&&q!=C){
        key|=K(min(7,int(a.jump+1)/2))<<59;
    }
    if(day>=13){''')
    if opt&16:s=c(s,'    if(day>=13){','''    if(day>=17&&day<=47&&x<226){
        key|=K(bool(a.hop))<<56;
        if(a.kick&15)key|=K(a.edge)!=0;
    }
    if(day>=13){'''.replace('        if(a.kick&15)key|=K(a.edge)!=0;',''))
    return s
def stopDV(part,rev=False):
    r,u=part.split('^')
    s,g,w,x,y,z=wireMakerDV(r,rev)
    return stopWall(s,int(u)),g,w,x,y,z
if __name__=='__main__':
    for q in sys.argv[1:]:launchDV(q,stopDV)
~~~~~~

<a id="src-dovewage-py"></a>
## dovewage.py

[回到本节](README.md)

~~~~~~python
from doveseal import *
import cverify,cfacts,pinprice5
def prevDV():
    need(sh(P/'vernier11/certificate.json')=='164b35f41043d54d8798e6c3e60a7b5b20942f81627913d40c51937a6eb18b1e','Vernier')
    return cert('vernier11')
def parentsDV():
    prevDV()
    out=cverify.prevC()
    for k in ['cistern5','vernier11','linchpin6','lamina','viaduct','switchback','harp11','pulley5','siphon','windlass8']:
        root=P/k
        out[k]=sh(root/'certificate.json')
        if k in ('vernier11','linchpin6','cistern5'):
            for p,v in cert(k)['files'].items():need(sh(root/p)==v,'changed '+p)
    return out
def surveyDV():
    a=cert('cistern5');pin=cert('linchpin6')
    norm=lambda s:json.loads(json.dumps(s))
    need(norm(cverify.crossingsC(104))==a['geometry'] and norm(cfacts.numericC())==a['motion'],'geometric baseline')
    need(norm(pinprice5.shapeP())==pin['lift']['east'] and a['motion']['phases']==phasesC(),'phase')
    for k,h,*more in a['sources']:need(sh(KB/(k+'.cs'))==h,'engine '+k)
    for k in ('Player','Actor','Spring'):
        need(sh(KB/(k+'.cs'))==prevDV()['physics']['spring']['code'][k],'spring law')
    old=chan.atlas();room=old[1]['5']
    need([room['x'],room['y'],room['height'],room['width']]==[1024,-1024,288,320],'room')
    lines=gridDV().splitlines()
    need(len(lines)==57 and lines[0]=='8','spikes')
    need(all(s=='1'if (123+i,j-133)in old[3]else s=='0'
             for j,row in enumerate(lines[9:])for i,s in enumerate(row)),'local cells')
    scan=0
    for x in range(14,346):
        for y in range(6,325):
            for h in (6,11):
                can=not any('1'in row[(x+20)//8:(x+27)//8+1]for row in lines[9+(y-h+24)//8:10+(y+23)//8])
                need(can==atW(1008+x,1040-y,h),'raster')
                scan+=1
    roots=[(w['type'],w['x']-1008,w['y']+1040,w.get('width'),w.get('height')) for w in room['entities']
              if w['type']in ('jumpThru','spring','zipMover','dashBlock')]
    need(roots==[('jumpThru',40,288,32,None),('zipMover',120,280,32,16),
                 ('spring',312,144,None,None),('dashBlock',320,256,24,32),('jumpThru',304,288,24,None)],'objects')
    free=lambda x,y,h=6:atW(1008+x,1040-y,h)
    # A wide near-alarm already precedes any effect of the east block.
    need([[x for x in range(14,345)if x+4>u and x-4<u+h]for typ,u,y,h,_ in roots if typ=='jumpThru']
         ==[list(range(37,76)),list(range(301,332))],'lip bounds')
    need(not any(free(x,y)for x in range(213,228)for y in range(169,321)),'thick western band')
    need(825-9>784 and 300-5>228 and 855-9>840 and 228-5>156,'early guards')
    need([x for x in range(14,346)if any(free(x,y)for y in range(12,22))]==list(range(300,317)),'top')
    need(all(not free(x,y)for x in range(261,276)for y in range(12,142)),'header')
    need([x for x in range(13,340)if x+4>304 and x-4<320]==list(range(301,324)),'spring aperture')
    need(all(free(x,y,11)for x in range(301,324)for y in range(137,145))
         and not any(free(x,y)for x in range(301,324)for y in range(145,155)),'spring column')
    need(280+13+5+1<301 and 720*4473933<13*2**28 and 4*4001<18000,'speed')
    need(min(g for g in range(1010,1026)if 2*g+11>2048)==1019,'terminal')
    need(1019-4*9>936 and 1019-4*9>902,'dry')
    return dict(cover=scan,tiles=bytesL(gridDV()),objects=roots,engine=a['sources'],first=min(w[1]for w in roots))
def calendarDV():
    c=cert('cistern5')
    need(c['clocks']['schedules']==[28]*4+[30]*3+[32]*12 and
       [(r['V'],r['length'],r['cost'])for r in c['tables']]==[(240,8,36),(240,10,35),(240,12,34),(290,14,28),(290,10,30),(290,7,32)],'old fees')
    r=cert('stair5')['orders'];need(r['checked']==3514 and not r['unresolved'],'post trigger')
    x=c['front'];need(x['days']==34 and x['total']==198202,'seeds')
    shift=[]
    for n,first in [(116,42),(90,16)]:
        pad,k=snowgate.validity(n,first+7)
        need(pad>=12000 and k>=first+8 and first+74==n,'clearance')
        count=0
        for t in range(first,n+1):
            off=t-13;need(n-off<=87,'sealed')
            for j in range(t+8,n+1):
                for i in range(1,min(30,j-t-7)+1):
                    need(i<=j-off-20 and n-j==n-off-(j-off),'phase')
                    count+=1
        shift.append([n,first,pad,k,count])
    # Cistern's cold purchases, repeated via independent acceleration-age recurrence.
    z=[0]*12;earn=[]
    for t in range(117):
        need(max(z)<=snowgate.earn(t),'height')
        earn.append(max(z))
        w=[0]*12
        for j,v in enumerate(z):
            u=min(j+1,11)
            w[u]=max(w[u],v+(4001 if j<10 else 3000))
            if j==11:w[0]=max(w[0],v)
        z=w
    need(list(map(int,feesC().split()))==[snowgate.grade(t,0)for t in range(200)],'screen')
    w=pinprice5.rowP(('cold',0,940501,160,1),28)
    a=pinprice5.rowP(('sprung',0,940501,185,1),28)
    need(max(w['peak'],a['peak'])<1018500 and 899000+9*4001<936000
         and 899000+5*(3000+4001)<936000 and 896000+5*(3000+4001)<936000,'cold cost')
    need(38+9+14==61 and 55+6==61 and 97-66<32,'sunset')
    need(8+6+9<30 and 40+10>=45 and 954-50>898,'entry')
    return dict(shift=shift,up=earn,maxP=[w,a],clock=c['clocks'])
def priceDV():
    t=prevDV();b=t['bill'];p=cert('linchpin6')
    need(p['joint']==[[149,160],[145,164],[145,170]] and p['other']==[170]*4,'Linchpin')
    edges=cert('cistern5')['geometry']['edges']
    need([x for x in edges if len(x)==4]==[['5','3b','5','6'],['5','5a','5','6'],['5','5z','5','6']]
          and [x[-3:]for x in edges if len(x)==5]==[['3b','5','6']]*2,'walks')
    top=cert('cistern5')['motion']['phases']
    need(856+32*5<1019 and 903+23*5<1019 and
         max(784+5*i+2*(200-top[max(0,i-7)][1])+5 for i in range(15))<886,'no rapid return')
    other=[118+39,118+19+24,118+28+11,146+11,5*37-2]
    need(min(other)==157 and 880+11*5<1019 and 903+10*5<1019,'other legs')
    A=min([117+40,91+26+40]+other);W=min([113+40,87+26+40]+other)
    joint=[[A,160],[W,164],[W,170]];a=min(map(sum,joint))
    first=b['first5']+a;down=first+b['K9']
    lo,sw=[down+z for z in b['after9']]
    need([A,W,a,first,down,lo,sw]==[157,153,317,944,1687,2623,2655] and
         b['firstK']==936 and b['first5']==627 and b['K9']==743,'whole')
    v=dict(b,firstK=first,first6=b['first5']+W,first9=down,fork=[down+j for j in b['segment']],
       fiveK=a,lower=lo,west=sw,ms=lo*17,westMs=sw*17,gap=2887-lo)
    of=[[x,y,c+8*(x=='5'),w,d-8*(x=='5')] for x,y,c,w,d in t['official']]
    need([sum(z[j]for z in of)for j in (2,3,4)]==[2623,2887,264],'prices')
    file=ROOT/'fork1/race_resume/result.json';d=read(file)
    need(t['recorded']==sh(file)and all(d[k]for k in ('valid','recorded_from_start','completed'))
         and [d[k]for k in ('map','side','slot','native_ticks_100ns','paid_game_ticks')]==
            ['Celeste/1-ForsakenCity','A',14,490790000,2887],'recorded upper')
    return dict(joint=joint,alternatives=other,prior=b,bill=v,arms=t['arms'],recorded=t['recorded'],official=of,gameAdvanced=False)
if __name__=='__main__':
    print(priceDV()['bill'])
    print(calendarDV()['shift'])
    print(surveyDV()['cover'])
~~~~~~

<a id="src-dovewire-py"></a>
## dovewire.py

[回到本节](README.md)

~~~~~~python
"""Thermal paths: old phase clocks, mandatory orientation and loss of contact."""
from dovedate import *
def wireDV(s,opt):
    c=chan.inject
    if opt&1:s=c(s,'    if(day>=61){',r'''    if(day>=58&&!a.high){
       a.lease=0;
       // The velocity itself can still be 290 even on the final held update.
    }
    if(day>=61){''')
    if opt&2:
        s=c(s,'history=atoi(argv[7]);mode=0;','history=atoi(argv[7]);mode=64;')
        s=c(s,'(levelId!=2||j<104||j>136)', '(j<289||y<126||y>176)')
        s=c(s,'            side(b,y,q,k?1:-1,v);',r'''            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            side(b,y,q,k?1:-1,v);''')
    if opt&4:
        s=c(s,'    if(motor<30&&y<=p.y+8&&','    if(motor<30&&y<=p.y+6&&')
    if opt&8:
        # Resolution after mandatory following, before the WSR probe.
        s=c(s,'    for(int s:{-1,1}){\n        int16_t& val=',r'''    if(b.i1&&b.leg&&((b.wl[0]&&rock(x-1,y,1)&&!rock(x-1,y))||
              (b.wr[0]&&rock(x+1,y,1)&&!rock(x+1,y)))){
        Sky r=b;r.tall();resolveG(x,y,q,r,grace);b.shortOnly();
    }
    for(int s:{-1,1}){
        int16_t& val=''')
        s=c(s,'}else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;',
          '}else if(a.d>=0&&!a.leg&&(rock(x-1,y)||rock(x+1,y))&&!cell.in[1])b.leg=1;')
    if opt&16:
        # A WB overwrites any old speed and clears attack. A stationary airborne
        # climb hop cannot be carried through a fresh upward cast.
        s=c(s,'if(i==2){p.high=14;','if(i==2){p.hop=0;p.high=14;')
    if opt&32:
        # The final pure-up attack has a clock. Stamp just a downstream slice.
        s=c(s,'    (void)band;',r'''    if(y<145&&x>=260&&q==N){
        key|=K(a.attack+1>4)<<28;
    }
    (void)band;''')
    return s
def wireMakerDV(part,rev=False):
    t,v=part.split('~')
    s,g,w,x,y,z=tagDV(t,rev)
    return wireDV(s,int(v)),g,w,x,y,z
if __name__=='__main__':
    for q in sys.argv[1:]:launchDV(q,wireMakerDV)
~~~~~~

<a id="src-dovewitness-py"></a>
## dovewitness.py

[回到本节](README.md)

~~~~~~python
from dovecase import *
from cmovie import ms,seed,viewC,rawC
import ctrial as ct

def filmsDV():
    # Re-run the stored full prefix every time. Do not inject a player state.
    f=inspect.getsource(ct.tracksC)
    f=mx.overlay(f,[('def tracksC():','def ownDV():'),('ms[:86]','ms'),
                    ('[73,80]','[120,80]'),('need(pts[f]==','if d<=67:need(pts[f]=='),
                    ('Y+960,','Y+1040,')])
    x=dict(vars(ct))
    exec(f,x);tr,posts=x['ownDV']()
    w=tr['films'][0]
    need(len(w)==100 and w[62][0]==83 and w[62][7]==-185 and w[62][5]==1 and w[-1][0]==120,'spring')
    full=viewC([ms],True)[0]
    need(full['times'][-1]==778*170000 and full['events'][-1][1:]==['room','6'] and
      full['frames'][-1][1]==1324 and round(full['frames'][-1][2])==-1019,'exit')
    tr.update(door=full['frames'][-1],cost=121)
    return tr,posts

def customDV(part,drop=0):
    s=caseDV(part,True)[0]
    if drop:s=chan.inject(s,'    if(p.ext[2]){','    if(false&&p.ext[2]){')
    s=chan.inject(s,'    if(victory<0){victory=parent;', '    if(x==316&&y==21)gauge[0]=100000;\n    if(victory<0){victory=parent;')
    # This is a trajectory inclusion check, not a price. Use a long horizon.
    s=s[:s.index('int main(')]+fileC0('cpilot.cc')
    s=mx.overlay(s,[('mode=0;','mode='+str(64 if 'mode=64;' in caseDV(part,True)[0]else 0)+';'),
        ('if(want.accepts(p.x,p.y,p.q,w))src->put(address(p.x,p.y,p.q,w,0)',
         'if(want.accepts(p.x,p.y+80,p.q,w))src->put(address(p.x,p.y+80,p.q,w,0)'),
        ('    string tail;req(!(in>>tail),"end");','''    string tail;req(!(in>>tail),"end");
    if(start==21){
        phaseLimit=phaseFloor=30;drive();
        req(n==99&&day==100&&victory>=0&&gauge[0]==100000,"no door");
    }''')])
    return s
def probeDV(part='D.19.25.116.4.13+115821~47^0'):
    tr,v=filmsDV()
    out=[]
    with tempfile.TemporaryDirectory(dir=DT)as temp:
        d=Path(temp);m=d/'room';m.write_bytes(gridDV().encode())
        for f in [1,0]:
            s=customDV(part,f);exe=chan.hall.compile(d,s)
            for i in ([0]if f else [0,1]):
                p=d/'w';p.write_bytes(v[i].encode())
                try:r=wsl(exe,m,p,fileC('actual5','rider')).strip()
                except subprocess.CalledProcessError as e:
                    if not (f and e.returncode==8 and e.stderr.startswith("absent 21 63 ")):
                        (DT/('witness-'+str(time.time_ns())+'.issue')).write_text(str(e)+'\n'+e.stderr+'\n'+e.stdout)
                        print(str(e.stderr)[:136]);raise
                    r=e.stderr.strip()
                else:need(not f and r.startswith('covered '),'distinguishing')
                out.append([i,f,bytesL(s),r])
    return dict(tapes=tr,results=out,recipe=part)
if __name__=='__main__':
    print([x[-1]for x in probeDV()['results']])
~~~~~~

<a id="src-markd-cc"></a>
## markd.cc

[回到本节](README.md)

~~~~~~cpp
constexpr unsigned saltDV=1u<<26;
unsigned stampDV(int x,int y,int q,const Sky &a){
    req(0<=x&&x<512&&0<=y&&y<512&&q<=L,"mark area");
    if(q==F)req(!a.clk,"f0");
    if(q>F)req(a.clk>=1&&a.clk<=10,"age stamp");
    int lane=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)lane+=73;
    req(lane<128&&a.charged<=1,"class");
    return unsigned(x)+(unsigned(y)<<9)+(unsigned(lane)<<18)+(unsigned(a.charged)<<25);
}
struct ReadDV{
    ifstream f;vector<uint8_t> mask;
    uint64_t claims=0;
    void start(string name){
        if(name!="-"){f.open(name,ios::binary);req(f.good(),"input file");mask.resize(saltDV);}
    }
    void load(int d){
        if(mask.empty())return;
        uint32_t n=0;f.read((char*)&n,4);
        req(f.good()&&0<=d&&d<200&&n<16000000,"bad length");
        vector<uint32_t> a(n);
        if(n){f.read((char*)a.data(),4*n);req(f.good(),"mask file");}
        for(unsigned u:a){
            req(u<saltDV&&mask[u]!=d,"bad entry");mask[u]=d;
        }
        claims+=n;
    }
    bool allows(int d,int x,int y,int q,const Sky&a)const{
        return mask.empty()||mask[stampDV(x,y,q,a)]==d;
    }
};
ReadDV topDV,lowDV;
unsigned pigment=0;
long long scarlet=0,over=0,badDV=0;
int firstDV=999;
~~~~~~

<a id="src-pieces-lean"></a>
## Pieces.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 10000000
namespace Dovetail

-- The predecessor need not be unique. Even an edge that contributes no
-- additional velocity credit carries the colour of its own predecessor.
theorem contaminated (red : Nat → Prop) (n : Nat)
    (next : ∀ i, i < n → red i → red (i+1))
    (clear : ¬ red n) : ∀ k, k ≤ n → ¬ red k := by
  induction n with
  | zero =>
    intro k h
    have hk : k = 0 := by omega
    exact hk.symm ▸ clear
  | succ n ih =>
    intro k h
    by_cases e : k = n+1
    · exact e.symm ▸ clear
    have no : ¬ red n := fun rn => clear (next n (by omega) rn)
    exact ih (fun i il => next i (by omega)) no k (by omega)

theorem aperture {g h : Nat} (size : h ≤ 11) (centre : 2048 < 2*g+h) :
    1019 ≤ g := by omega
theorem keepCast {f t : Int} (low : 1019 ≤ f) (short : t ≤ 4) :
    936 < f-9*t := by omega
theorem spring {x g : Int} (r : x+4>304) (l : x-4<320)
    (h : g ≤ 899) (solid : 896 ≤ g) :
    301 ≤ x ∧ x ≤ 323 ∧ 141 ≤ 1040-g ∧ 1040-g ≤ 144 := by omega
theorem shortX {x d a : Nat} (w : x ≤ 280) (speed : d ≤ 13) (plus : a ≤ 6) :
    x+d+a < 301 := by omega
theorem lastSupport : 899000+9*4001 < 936000 := by decide
theorem noTen {k m : Nat} (poss : k ≤ 5) (days : k+m ≤ 10) :
    899000+4001*k+3000*m < 936000 := by omega
theorem fromLow {h t : Nat} (cost : 78 ≤ t) (cold : t+35 ≤ h) :
    113 ≤ h := by omega
theorem mustKeep {t s u : Nat} (cost : 78 ≤ t) (pre : t+10 ≤ s) (post : s+29 ≤ u) :
    117 ≤ u := by omega
theorem springClock {t w : Nat} (old : 78 ≤ t) (body : t+37 ≤ w)
    (A : Prop) (attack : A → t+39 ≤ w) : 113 ≤ w ∧ (A → 117 ≤ w) := by
  constructor
  · omega
  · intro h
    have := attack h
    omega

theorem lease {c f p : Nat} (last : c ≤ 38) (earned : f ≤ c+9)
    (held : p ≤ f+14) : p ≤ 61 := by omega
theorem remaining {n t : Nat} (cap : n ≤ 97) (late : 66 ≤ t) :
    n-t < 32 := by omega
theorem upper {h : Nat} (low : h ≤ 899) : h + 23*5 < 1019 := by omega
theorem advance {n t l d : Nat} (start : l ≤ t) (segment : t+d ≤ n) :
    l+d ≤ n := by omega
theorem shift {endDay t j i : Nat} (first : 13 ≤ t) (short : endDay ≤ t+74)
    (paid : t+7+i ≤ j) (before : j ≤ endDay) :
    endDay-(t-13) ≤ 87 ∧ 20+i ≤ j-(t-13) ∧ endDay-(t-13)-(j-(t-13)) = endDay-j := by omega
theorem late {t n : Nat} (ceiling : n ≤ 116) (r : 42 ≤ t) :
    n ≤ t+74 := by omega
theorem lateR {t n : Nat} (ceiling : n ≤ 90) (r : 16 ≤ t) :
    n ≤ t+74 := by omega

-- The velocity and paid-history conditions themselves are numerical
-- certificates + inclusion obligations, not inferred by the kernel.
def obligation (A : Prop) (n : Nat) : Prop := 113 ≤ n ∧ (A → 117 ≤ n)
theorem hot {t n : Nat} (A : Prop) (door : 19 ≤ t)
    (one : 19 ≤ t → t ≤ 25 → obligation A n)
    (two : 26 ≤ t → t ≤ 43 → obligation A n)
    (beyond : 42 ≤ t → obligation A n) : obligation A n := by
  by_cases h : t ≤ 25
  · exact one door h
  by_cases k : t ≤ 43
  · exact two (by omega) k
  exact beyond (by omega)
theorem reborn {n : Nat} (A : Prop) (w : 87 ≤ n) (a : A → 91 ≤ n) :
    obligation A (26+n) := by
  constructor
  · omega
  · intro h
    have := a h
    omega
theorem other (A : Prop) : 157 ≤ 120+39-2 ∧ 157 ≤ 120+19+24-2 ∧
    157 ≤ 120+28+11-2 ∧ 157 ≤ 4*37+11-2 ∧ 157 ≤ 5*37-2 ∧
    obligation A 117 := by
  unfold obligation
  omega
theorem detour : 856+32*5 < 1019 ∧ 903+23*5 < 1019 ∧ 880+11*5 < 1019 := by decide
theorem joint {h u : Nat} (A : Prop) (before : obligation A h)
    (early : A → 160 ≤ u) (late : ¬ A → 164 ≤ u) :
    153 ≤ h+40 ∧ 317 ≤ h+40+u := by
  have h0 := before.1
  by_cases yes : A
  · have := before.2 yes
    have ht := early yes
    omega
  · have := late yes
    omega
theorem alternative {h u : Nat} (pre : 153 ≤ h) (post : 170 ≤ u) :
    317 ≤ h+u := by omega
theorem sum {a b c e : Nat} (west : Prop)
    (k : 627 ≤ a) (five : 317 ≤ b) (nine : 743 ≤ c)
    (suffix : 936 ≤ e) (w : west → 968 ≤ e) :
    2623 ≤ a+b+c+e ∧ (west → 2655 ≤ a+b+c+e) := by
  constructor
  · omega
  · intro r
    have := w r
    omega
theorem units : 2623*17=44591 ∧ 2655*17=45135 ∧ 2887-2623=264 := by decide
~~~~~~

<a id="src-quilt-cc"></a>
## quilt.cc

[回到本节](README.md)

~~~~~~cpp
// Local mask witness only. Verification has no dependency on Quilt.
#include <memory>
struct SegmentDV{
    static constexpr size_t block=1u<<16;
    vector<unique_ptr<uint32_t[]>> pool;
    size_t n=0,h=0;
    size_t parents=0,targets=0;
    static constexpr uint32_t stop=0x80000000u,hit=stop-1,miss=stop-2;
    uint32_t &at(size_t i){return pool[i>>16][i&65535];}
    void save(uint32_t u){
        if(!(n&65535))pool.emplace_back(new uint32_t[block]);
        at(n++)=u;
    }
    void close(){
        if(n==h)save(miss);
        at(n-1)|=stop;h=n;++parents;
    }
    vector<uint8_t> trace(const vector<uint8_t>& cost){
        req(cost.size()==targets&&n==h,"flush shape");
        vector<uint8_t> prev(parents);
        size_t t=0;
        for(size_t i=0;i<parents;++i){
            uint32_t w=0;
            do {
                req(t<n,"short arc");
                w=at(t++);uint32_t z=w&~stop;
                req(z>=miss||z<cost.size(),"edge range");
                prev[i]|=z==hit?1:z==miss?0:cost[z];
            }while(!(w&stop));
        }
        req(t==n,"trailing arc");
        pool.clear();
        return prev;
    }
};
struct DayDV{
    SegmentDV arc[3];
    vector<uint32_t> codes;
};
DayDV days[110];
SegmentDV *seg=nullptr;
void markDV(uint32_t k){if(seg)seg->save(k);}
void overDV(){seg->close();}
void finalDV(){seg->save(SegmentDV::hit);}
void stageDV(int s,int n){
    if(s)seg->targets=n;
    if(s!=3)seg=&days[day].arc[s];
}
void unwindDV(string path,size_t count){
    vector<uint8_t> phase(count);
    vector<vector<uint32_t>> cut(stopAt+1);
    size_t sent=0;
    for(int j=stopAt;j>0;--j){
        auto &d=days[j];
        for(int i=2;i>=0;--i)phase=d.arc[i].trace(phase);
        req(phase.size()==d.codes.size(),"trace size");
        if(j>1){
            auto &p=cut[j-1];
            for(size_t z=0;z<phase.size();++z)if(phase[z])p.push_back(d.codes[z]);
            sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());sent+=p.size();
        }
    }
    ofstream f(path,ios::binary);
    for(int j=1;j<=stopAt;++j){
        uint32_t n=cut[j].size();req(n<16000000,"mask size");
        f.write((char*)&n,4);
        if(n)f.write((char*)cut[j].data(),4*n);
    }
    f.close();req(f.good(),"emit");
    cerr<<"cells "<<sent<<endl;
}
~~~~~~

<a id="src-verify-dovetail-py"></a>
## verify_dovetail.py

[回到本节](README.md)

~~~~~~python
"""Dovetail. Published data verification or full second compilation. No native inputs."""
from dovewage import *
from dovewitness import probeDV

def packageDV():
    v=[f for f in DV.iterdir()if f.is_file()and f.suffix in ('.md','.cc','.py','.lean','.log')]
    v.extend(sorted(DS.iterdir()))
    v.extend([DT/f for f in ('cool116-1798355244345435800.log','surveyA.log','surveyB.log','canary.log',
       'shelter.out','winprice2.out','cool116.out','spur116.out','arc0h.left','gust.packed','net.log','net1.log')])
    return {f.relative_to(DV).as_posix():sh(f)for f in sorted(v)}
def compareDV(act):
    pack={k:readStock(k,act)for k in stockDV}
    need([pack[k]['days']for k in stockDV]==[43,17,81,55] and sum(y['arcs']for y in pack.values())==427622368,'stock')
    costs={q:auditDV(q,act)for q in heatDV}
    plan=costs['hot0'],costs['hot1'],costs['wall'],costs['tail'],costs['infant']
    a,b,c,d,e=plan
    need(a['masks']['loft']==b['masks']['loft'] and b['masks']['cool']==c['masks']['cool'],'arrows')
    need(all(t['raw']==a['raw']and t['cost']==a['cost']for t in (b,c))and
       [y['cost']for y in (a,d,e)]==[[19,25,116,97,198202,49097],[26,43,116,90,375319,325659],
           [15,16,90,75,1277,303]],'terms')
    need([a['summary'][0],b['summary'][0],c['summary'][0],d['summary'][0],e['summary'][0]]==[8512,2883,0,0,0],'shield')
    need(sum(y['arcs']for y in plan)==4791749608,'amount')
    pure=costs['counter']
    need(pure['masks']==c['masks'] and pure['cost']==c['cost']and pure['summary'][0:2]==[2144,90]and
         pure['order'].replace('~0^0','~2^0')==c['order'],'control')
    collapse=(DS/'wall.cc').read_text().replace('mode=64;','mode=0;')
    collapse=chan.inject(collapse,'            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);\n','')
    collapse=chan.inject(collapse,'(j<289||y<126||y>176)','(levelId!=2||j<104||j>136)')
    need(collapse==(DS/'counter.cc').read_text(),'only opposite loss differs')
    neg=auditDV('hot1',act,True)
    need(neg['code']==b['code'] and neg['rejected'][0]==7,'same challenge')
    p=probeDV(c['order'])
    need(p['results'][0][-1].startswith('absent 21 63')and p['results'][1][-1].startswith('covered 21 99'),'independent')
    return dict(stock=pack,runs=costs,broken=neg,canary=p)
def verifyDV(mode):
    path=DV/'certificate.json'
    need(mode!='write'or not path.exists(),'sealed')
    files=packageDV()
    parents=parentsDV()
    t=priceDV()
    c=calendarDV();ground=surveyDV()
    lean=chan.panes.proofs(False,DV,'Pieces.lean','Dovetail')
    need(len(lean)==25,'theorems')
    print('combined',t['bill']['lower'],t['bill']['west'],t['bill']['gap'],'lean',len(lean),flush=True)
    v=compareDV('check'if mode=='check'else 'read')
    need(parentsDV()==parents and packageDV()==files,'sealed inputs')
    res=dict(parents=parents,files=files,**t,clock=c,world=ground,lean=lean,**v)
    print('sets',len(v['stock']),len(v['runs']),[x[-1]for x in v['canary']['results']],flush=True)
    if mode!='preview':
        keep(path,res,mode=='write');print(sh(path),flush=True)
if __name__=='__main__':
    need(sys.argv[1:]in ([],['--check'],['--write'],['--preview']),'mode')
    verifyDV(sys.argv[1][2:]if sys.argv[1:]else 'read')
~~~~~~
