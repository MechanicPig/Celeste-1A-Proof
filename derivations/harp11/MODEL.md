# harp11 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Harp.lean](Harp.lean)

- [harp_arm.py](#src-harp-arm-py)
- [harp_axis.py](#src-harp-axis-py)
- [harp_base.py](#src-harp-base-py)
- [harp_blind.py](#src-harp-blind-py)
- [harp_gate.py](#src-harp-gate-py)
- [harp_gear.py](#src-harp-gear-py)
- [harp_high.py](#src-harp-high-py)
- [harp_jamb.py](#src-harp-jamb-py)
- [harp_lift.py](#src-harp-lift-py)
- [harp_live.py](#src-harp-live-py)
- [harp_map.py](#src-harp-map-py)
- [harp_nodes.py](#src-harp-nodes-py)
- [harp_pair.py](#src-harp-pair-py)
- [harp_probe.py](#src-harp-probe-py)
- [harp_red.py](#src-harp-red-py)
- [harp_start.py](#src-harp-start-py)
- [harp_strong.py](#src-harp-strong-py)
- [harp_sync.py](#src-harp-sync-py)
- [harp_test.py](#src-harp-test-py)
- [harp_weir.py](#src-harp-weir-py)
- [inspect.cc](#src-inspect-cc)
- [Plumb.lean](#src-plumb-lean)
- [verify_harp.py](#src-verify-harp-py)

<a id="src-harp-arm-py"></a>
## harp_arm.py

[回到本节](README.md)

~~~~~~python
from harp_weir import *
def spoolH(o):
    s=activationH(staticH(o))
    s=chan.inject(s,'int x=X(z.id),y=Y(z.id),q=phase(z.id);','int x=X(z.id),y=Y(z.id);')
    s=chan.inject(s,'y>136&&y<=178&&q<=C','y>136&&y<=178')
    s=between(s,'    if(x>44 && n<14)','    trans[2]++;','''    if(max(g,2464)+3<2518-4*n||g>2560+8*n)return;
    if(n<=18&&x<324){
        int u=max({325*XS,int(a.r),int(a.wr[0])}),k=n<=12?148:179;
        if(u<HI&&(324-x-8*n)*72000>k*n*(2*u+246*(n+1)))return;
    }
''')
    # No accepting endpoint: reaching the upper aperture without leaving 11
    # is deliberately unspecial here, until a body would transition.
    s=chan.inject(s,'    if(y<=22){','    if(y<18){')
    return s
def spooljob(k):
    o,n=k.split('.')
    return trialsH('wire.'+k,int(n),64,spoolH(o),arms=True)
if __name__=='__main__':
    for k in sys.argv[1:]:spooljob(k)
~~~~~~

<a id="src-harp-axis-py"></a>
## harp_axis.py

[回到本节](README.md)

~~~~~~python
from harp_probe import *
def axisH(s):
    s=chan.inject(s,'void bank(int x,int y,int q,Sky b){','''void bank(int x,int y,int q,Sky b){
    use(b);
    if(b.leg&&b.i1&&((b.wl[0]&&rock(x-1,y,1)&&!rock(x-1,y))||
                     (b.wr[0]&&rock(x+1,y,1)&&!rock(x+1,y)))){
        Sky r=b;r.tall();bank(x,y,q,r);b.shortOnly();
    }''')
    s=chan.inject(s,'}else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;',
                  '}else if(a.d>=0&&!a.leg&&(rock(x-1,y)||rock(x+1,y))&&!cell.in[1])b.leg=1;')
    return s
def staticH(o='all'):
    return axisH(westH(guardH(baseH(o))))
def now(k):
    o,n,b,h=k.split('.')
    s=probeH(staticH(o))
    pilotH('axis.'+k,o,int(n),int(b),s,bool(int(h)),limit=370)
if __name__=='__main__':
    for k in sys.argv[1:]:now(k)
~~~~~~

<a id="src-harp-base-py"></a>
## harp_base.py

[回到本节](README.md)

~~~~~~python
"""Share verified models, not modified binaries. 11:E and continuation gates."""
from pathlib import Path
import sys, time, inspect, argparse
sys.setrecursionlimit(max(16000,sys.getrecursionlimit()))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'flintlock'))
from verify_flint import *
HARP=Path(__file__).resolve().parent
def prefixH():
    need(sh(FLINT/'certificate.json')=='170c3872399bf962db40c3d366d9ad517088171bafe07de6bf689edac5b80633','flint')
    s=cert('flintlock')
    need(s['goal']==2886 and s['bill']==cert('wash6b')['bill'],'funds')
    return s['bill']
def officialH():
    a=(ROOT/'fork1/race_resume/native_splits.tsv').read_text(encoding='utf8').splitlines()
    names=['1','2','3','4','3b','5','6','6a','6b','6c','7','8','8b','9','9b','10a','11','12','12a','end','registered']
    cells={}
    for w,key in zip(a[1:],names,strict=True):
        n,d,p,r=w.split()
        f=Fraction(p)*1000/17
        need(n==key and f.denominator==1 and r=='0','reference')
        cells[n]=int(f)
    return cells
def estimateH():
    c=prefixH();R=officialH()
    z=graphT()
    K=c['toK'];u=cert('escapement5')['bill']['items']
    p0=[0,120,386,491,604,738,z['paid']['7'],c['first9'],c['fork'][0],c['first9']+376,c['first9']+376+142,c['lower']-47,c['lower']]
    labels=['1','2','4','3b','5','6','7','9','10a','11','12','end','registered']
    need([b-a for a,b in zip(p0,p0[1:])][:5]==u,'fees')
    return [[s,t,p0[i+1]-p0[i],R[t]-R[s],R[t]-R[s]-p0[i+1]+p0[i]]for i,(s,t)in enumerate(zip(labels,labels[1:]))]
if __name__=='__main__':
    print(*estimateH(),sep='\n')
~~~~~~

<a id="src-harp-blind-py"></a>
## harp_blind.py

[回到本节](README.md)

~~~~~~python
"""Tests that must *fail*. All perturbations occur in a temporary copy."""
from harp_pair import *
def pagesH(b):
    cursor=0
    while cursor<len(b):
        n=struct.unpack_from('<I',b,cursor)[0]
        start=cursor;cursor+=4+4*n;need(cursor<=len(b),'proof tape')
        yield n,start,cursor
def denyH(b,t):
    pages=list(pagesH(b))
    n,l,r=pages[t-1]
    need(n==1 and len(pages)==128,'bottleneck')
    k=struct.unpack_from('<I',b,l+4)[0]
    return dict(day=t,x=k&511,y=(k>>9)&511,tag=k>>18),b[:l]+struct.pack('<I',0)+b[r:]
def foulH(save=False):
    def void(exe,args):
        key=args[4]
        pose,q=denyH(key.read_bytes(),116)
        need(key.parent.parent==HARP,'only private copy')
        key.write_bytes(q)
        try:wsl(exe,*args,timeout=508)
        except subprocess.CalledProcessError as err:
            need(err.returncode==5 and err.stderr.strip()=='failed clearance 128 1 1','rejection '+err.stderr[:128])
            return dict(broken=pose,reason=err.stderr.strip(),through=stripH('late',err.stdout)[-1][0])
        raise ValueError('deleted node went unnoticed')
    pay=baseCheckH('S2',negative=void)
    keep(HARP/'deleted.json',pay,save)
    print('deleted',pay,flush=True)
    return pay
if __name__=='__main__':foulH('--write'in sys.argv)
~~~~~~

<a id="src-harp-gate-py"></a>
## harp_gate.py

[回到本节](README.md)

~~~~~~python
from harp_gear import *
import struct
formH=struct.Struct('<iQ16h16B')
def armsH(path):
    for r,k,*a in formH.iter_unpack(path.read_bytes()):
        x=k&511;y=(k>>9)&255;q=(k>>17)&15
        yield r,x,y,q,a
def statH(path):
    cnt=collections.defaultdict(list)
    for t,x,y,q,a in armsH(path):cnt[t].append([x,y,q,a])
    print('days',min(cnt),max(cnt),sum(map(len,cnt.values())))
    for t,w in cnt.items():
        if t>65 and t%6:continue
        west=lambda z:(max(z[-1][1],z[-1][12]),z[1],z[2],z[-1][26])
        print(t,len(w),min(v[1]for v in w),min((z[1]for z in w if z[-1][26]),default='-'),max(west(z) for z in w),max(v[0]for v in w),sorted(set(z[2]for z in w)))
def coalsH():
    s=cert('spout')['motors']['64']
    need(s['low']==s['high'] and s['high'][-1]==64 and len(s['low'])==31,'deterministic positions')
    return s['low'],s['speed']
if __name__=='__main__':
    import collections
    for z in sys.argv[1:]:statH(HARP/'scratch'/(z+'.arm'))
~~~~~~

<a id="src-harp-gear-py"></a>
## harp_gear.py

[回到本节](README.md)

~~~~~~python
from harp_axis import *
def priceH(s,arm=False,top=20):
    fwd='''    bool wantV=thermal&&n>=19&&max(g,2464)+3>=2518-4*(n-19);
    if(!wantV){
        int d=n-13;
        if(x>44){
            if(d<=0)return;
            if(d<=18){
                int vel=max({325*XS,int(a.l),int(a.wl[0])}),k=d<=12?148:179;
                if(vel<HI&&(x-44-8*d)*72000>k*d*(2*vel+246*(d+1)))return;
            }
        }
        if(max(g,2464)+3<2674-4*n)return;
        if(x>163&&max(g,2464)+3<2616-4*d)return;
    }
'''
    s=between(s,'    if(x>44 && n<14)','    trans[2]++;',fwd.replace('thermal&&','true&&'if arm else'false&&'))
    return s
def activationH(s):
    s=chan.inject(s,'void drive(){','''ofstream sensors;
void scout(){
    unsigned nx=0;
    for(auto &z:dst->z){
        int x=X(z.id),y=Y(z.id),q=phase(z.id);
        if(!((x>=325&&y==136)||(x==324&&y>136&&y<=178&&q<=C)))continue;
        sensors.write((char*)(&day),4);sensors.write((char*)(&z.id),8);sensors.write((char*)(&z.a),48);
        nx++;
    }
    req(sensors.good(),"funnel");
    trans[3]=nx;
}
void drive(){''')
    s=chan.inject(s,'    for(day=1;day<=stopAt;day++){','''    sensors.open(string(argv[1])+".arm",ios::binary);
    for(day=1;day<=stopAt;day++){''')
    s=chan.inject(s,'        drive();','        drive();scout();')
    return s
def spectraH(s):
    s=chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;','''    if(day<=6)key|=K(inlet)<<63;
    if((mode&16384)&&y<=106&&q<=C)key|=K(min(3,int(a.clk)/4))<<58;
    if((mode&32768)&&y<=120&&x>=152&&q<=C)
        key|=K(a.l<0?0:a.l<=160*XS?1:a.l<300*XS?2:3)<<56;''')
    return s
def genesisH(o='all',arm=True):
    s=spectraH(priceH(staticH(o),arm))
    if arm:s=activationH(s)
    return s
def trialsH(name,n,mode,s,arms=False,lens=False,prior=None,hist=False,timeout=485,folder=HARP/'scratch',footprint=None,extra=None,flags=()):
    d=time.monotonic()
    folder.mkdir(exist_ok=True)
    need(not(folder/(name+'.out')).exists(),'name already used')
    new=folder/(name+'.bin') if lens else '-'
    with tempfile.TemporaryDirectory(dir=folder)as temp:
        t=Path(temp);world=t/'grid';world.write_bytes((footprint or boardH()).encode())
        if extra:extra(t)
        try:
            b=chan.hall.compile(t,s,flags=flags)
            r=wsl(b,world,str(n),str(mode),str(int(hist)),new,prior or '-',timeout=timeout)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            bad=folder/f'run-{name}-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:650],str(exc.stdout)[-190:]);raise
        if arms:(t/'grid.arm').replace(folder/(name+'.arm'))
    (folder/(name+'.out')).write_bytes(r.encode())
    B=[l.split()for l in r.splitlines()if l and l[0].isdigit()]
    marks=[next((int(u[0])for u in B if int(u[5+j])),0)for j in range(10)]
    lim=max([max(map(int,z[1:5]))for z in B]or[0])
    D=[(int(q.split()[1]))for q in r.splitlines() if q.startswith('Goal ')]
    print(name,round(time.monotonic()-d,1),'first',D[:1],marks,lim,'lens',new.stat().st_size if lens else None,flush=True)
    return r
def driveH(name):
    typ,o,n,m=name.split('.')
    v=typ[0]=='v';b='b'in typ
    s=genesisH(o,v)
    return trialsH(name,int(n),int(m),s,arms=v,lens=b)
if __name__=='__main__':
    for k in sys.argv[1:]:driveH(k)
~~~~~~

<a id="src-harp-high-py"></a>
## harp_high.py

[回到本节](README.md)

~~~~~~python
from harp_lift import *
def universalH():
    return between(fireH(80,160),'void launch(string path)','\n#ifndef PROFILE','''void launch(string){
    for(int x=324;x<=340;x++)for(int y=136;y<=(x==324?178:136);y++)
    for(int q=N;q<=L;q++)for(int f=0;f<2;f++)for(int blank0=0;blank0<=1;blank0++)
    for(int clock=q<=C?12:q==F?0:1;clock<=(q<=C?12:q==F?0:10);clock++){
        Sky a{};a.either();a.kick=(blank0<<7)|11;
        a.hop=1;a.refund=12;a.grace=5;a.leg=a.i1=a.charged=1;
        a.clk=clock;a.jump=11;a.high=14;a.half=11;
        a.attack=a.extra=a.i2=18;a.mark=f;
        a.fresh(HI);a.u=a.d=14400;
        a.freeX();a.freeY();for(int j=0;j<4;j++)a.wr[j]=a.wl[j]=HI;
        use(a);
        if(!rock(x,y))src->put(address(x,y,q,a,0),a,0);
    }
}
''')
if __name__=='__main__':
    for k in sys.argv[1:]:
        trialsH('any.'+k,int(k),64,probeH(universalH()),hist=True)
~~~~~~

<a id="src-harp-jamb-py"></a>
## harp_jamb.py

[回到本节](README.md)

~~~~~~python
from harp_strong import *
def jambH():
    out=[]
    # The previous scalar grant to either posture faked an instant 40 bonus.
    for revised in (False,True):
        s=guardH(baseH())
        if revised:s=axisH(s)
        s=s[:s.index('#ifndef PROFILE')]+r'''
int main(int argc,char**argv){
    req(argc==2,"arg");ifstream f(argv[1]);make_board(f);blank=false;
    stopAt=128;day=64;mode=64;
    const int x=292,y=95;
    req(!rock(x,y,1)&&rock(x-1,y,1)&&!rock(x-1,y)&&!rock(x+1,y,1)&&!at(x,y).floor,"conflict");
    for(int h=0;h<3;h++){
        Sky a{};a.vy(0);a.vx(0);a.clk=12;a.freeX();a.freeY();a.wl[0]=2400;
        a.either();if(h<2)a.choose(h);
        firstTab.wipe();bank(x,y,N,a);
        int cost=0,jump=0;
        for(auto&r:firstTab.z){
            cost=max<int>(cost,r.a.l);
            if(r.a.jump)jump=max<int>(jump,r.a.l);
        }
        cout<<h<<' '<<cost<<' '<<jump<<'\n';
    }
}'''
        with tempfile.TemporaryDirectory(dir=HARP) as root:
            t=Path(root);f=t/'grid';f.write_bytes(boardH().encode())
            r=wsl(chan.hall.compile(t,s),f)
        v=[list(map(int,i.split()))for i in r.splitlines()]
        out.append(dict(guard=revised,ceilings=v,sha=digestH(s.encode())))
    p,a=[x['ceilings']for x in out]
    need(p[-1][1]>a[-1][1]and a[-1][1]==max(a[0][1],a[1][1]) and a[0][1]>0,'disjoint cases')
    return out
def rehearseH(make=False,film=False):
    if film:
        v,b,l=pairsH()
        need(b==(VIG/'input').read_bytes(),'fresh body')
        keep(VIG/'proof.json',v);keep(VIG/'names.json',l)
    p=read(VIG/'proof.json')
    need(digestH((VIG/'input').read_bytes())==p['edges'],'fixed bodies')
    sig=reviewPowerH(make,film)
    trial={}
    for c in (False,True):
        a=testH(c,False)
        need(all(v==[p['pairs']-int(c)*p['hot'],0,0]for v in a['receipts'].values()),'exact coverage of sample')
        trial['static'if c else 'warm']=a
    return dict(suite=p,pressure=sig,steps=trial,adversary=jambH(),negative=read(HARP/'deleted.json'))
if __name__=='__main__':
    if '--full'in sys.argv:
        z=rehearseH('--write'in sys.argv,True)
        keep(HARP/'canary.json',z,'--write'in sys.argv)
    else:print(jambH())
~~~~~~

<a id="src-harp-lift-py"></a>
## harp_lift.py

[回到本节](README.md)

~~~~~~python
"""Relative-clock extension. The basis is the first real pressure read, not the first observed acceleration."""
from harp_gate import *
def timeH(s,lo,hi):
    heights,speeds=coalsH()
    k=','.join(map(str,heights))
    h=','.join(map(str,speeds))
    s=chan.inject(s,'bool blank;',f'''bool blank;
constexpr int origin={lo},latest={hi},miles[]={{{k}}},rates[]={{{h}}};
int crest=136,former=136,press=0;''')
    s=chan.inject(s,'if(x>324&&x<348&&y>136&&y-h0<168)','if(x>324&&x<348&&y>crest&&y-h0<crest+32)')
    s=chan.inject(s,'    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){','''}
void cal(int d){
    int j=clamp(d-7,0,30);
    former=crest;crest=136-miles[j];
    press=d<=37?min(130,rates[j]):0;
    if(d>0&&former==crest)return;
    for(bool b:{false,true})for(int y=(d?64:0);y<=(d?191:H);y++)for(int x=4;x<W-3;x++){''')
    s=chan.inject(s,'        Meta &a=at(x,y);','        Meta &a=at(x,y);a=Meta{};')
    s=chan.inject(s,'if(x>324&&x<348&&y==136)a.poison=true;', 'if(x>324&&x<348&&y==crest)a.poison=true;')
    s=chan.inject(s,'if(!t.floor||a.d<0||t.poison)continue;','if(!t.floor||a.d<0||(t.poison&&!(x>=325&&y==crest)))continue;')
    s=chan.inject(s,'    Tank u,v;src=&u;dst=&v;launch();','    cal(0);Tank u,v;src=&u;dst=&v;launch(string(argv[1])+".arm");')
    s=chan.inject(s,'        drive();','        cal(day);drive();')
    return s
def warmthH(s):
    # separate outstanding boost, grace and potential lease
    s=su.overlay(s,[
        ('    void vx(int n)', '''    uint8_t heat,fuel,extraJump,stub[13];
    void vx(int n)'''),
        ('void nojump(){jump=half=high=0;', 'void nojump(){jump=half=high=extraJump=0;'),
        ('struct Triple{__m128i a,b,c;};','struct Triple{__m128i a,b,c,d;};'),
        ('_mm_max_epu8(v.c,w.c)}','_mm_max_epu8(v.c,w.c),_mm_max_epu8(v.d,w.d)}'),
        ('sizeof(Sky)==48','sizeof(Sky)==64'),('sizeof(Spot)==64','sizeof(Spot)==80'),
        ('a.u<=14400&&a.d<=14400&&a.d>=-14400','a.u<=17400&&a.d<=14400&&a.d>=-17400'),
        ('if(i==2){p.high=14;p.vy(160*YS);p.tall();}', '''if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    p.extraJump=p.heat;p.u+=YS*p.heat/(i==1?2:1);'''),
        ('c.u=max(int(b.u),n);','''int bonus=n==185*YS?0:p.extraJump*YS/(n==3150?2:1);
            c.extraJump=p.extraJump;c.u=max(int(b.u),n+bonus);'''),
        ('    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);','''    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    s.u+=int(s.heat)*YS;'''),
        ('    if(b.refund)b.reverse(130*XS);','''    if(!b.fuel)b.heat=0;
    else --b.fuel;
    if(press&&x>=312&&y<=former+48&&y>=crest-6){
        b.heat=max<int>(b.heat,press);
        b.fuel=12;
    }
    if(b.refund)b.reverse(130*XS);'''),
        ('            a.ground=0;a.grace=dec(b.grace);','''            a.ground=0;a.grace=dec(b.grace);
            if(q==N&&a.d>=0)a.u=max<int>(a.u,a.heat*YS);'''),
        ('if(day>=70 && !(z.a.kick&128))','if(day+latest>=70 && !(z.a.kick&128))'),
    ])
    s=s.replace('array<uint64_t,6>','array<uint64_t,8>')
    s0='z.vy(105*YS);z.jump=11;'
    need(s.count(s0)==2,'both neutral climbjump')
    s=s.replace(s0,s0+'z.extraJump=z.heat;z.u+=int(z.heat)*YS;')
    return s
def deliveryH(s):
    s=between(s,'constexpr char entryType=','#ifndef PROFILE','''void launch(string path){
    ifstream f(path,ios::binary);req(f.good(),"priming");
    unsigned count=0;
    int t;K key;Sky z{};
    while(f.read((char*)&t,4)){
        f.read((char*)&key,8);f.read((char*)&z,48);req(f.good(),"wire");
        if(t<origin||t>latest)continue;
        int x=X(key),y=Y(key),q=phase(key);
        req(x>=324&&y>=136&&y<=178,"pressure");
        use(z);req(!rock(x,y),"position");
        inlet=0;
        src->put(address(x,y,q,z,0),z,0);count++;
    }
    req(f.eof()&&count,"nonempty arm");
    cout<<"Seeds "<<count<<' '<<src->z.size()<<endl;
}
''')
    s=chan.inject(s,'void drive(){','''void service(int x,int y,int q,Sky z){
    use(z);
    if(!rock(x,y)){
        auto w=z;
        if(rock(x,y,1))w.leg=0;
        if(w.i1||w.leg)bank(x,y,q,w);
    }
    if(x<324||former==crest||y>former+44||y<crest)return;
    for(int k=1;k<=former-crest;k++){
        if(rock(x,y-k))continue;
        auto w=z;
        if(rock(x,y-k,1))w.leg=0;
        if(!w.i1&&!w.leg)continue;
        w.freeY();
        bank(x,y-k,q,w);
    }
}
void drive(){''')
    need(s.count('bank(X(k),Y(k),phase(k),')==2,'switch')
    s=s.replace('bank(X(k),Y(k),phase(k),','service(X(k),Y(k),phase(k),')
    # cold last-transition optimism not used after activation
    s=between(s,'    if(x>44 && n<14)','    trans[2]++;','''    if(x>44&&n<11)return;
    if(x>44){
        int d=n-10;
        if(d<=18){
            int vel=max({325*XS,int(a.l),int(a.wl[0])}),k=d<=12?148:179;
            if(vel<HI&&(x-44-8*d)*72000>k*d*(2*vel+246*(d+1)))return;
        }
    }
    int remaining=miles[30]-miles[clamp(day-7,0,30)];
    if(max(g,2464)+remaining+2<2674-5*n)return;
    if(x>163&&max(g,2464)+remaining+2<2616-5*(n-10))return;
''')
    return s
def fireH(lo,hi):
    return deliveryH(warmthH(timeH(spectraH(staticH()),lo,hi)))
def hotH(name,feed,o,n,mode,lo,hi,folder=HARP/'scratch',hist=False,src=None,lens=False,prior=None):
    q=folder/feed
    def send(t):
        import shutil
        shutil.copyfile(q,t/'grid.arm')
    s=src or fireH(lo,hi)
    if hist:s=probeH(s)
    return trialsH(name,n-lo,mode,s,lens=lens,prior=prior,hist=hist,folder=folder,extra=send)
def firetestH(k):
    o,n,b,l,h=k.split('.')
    return hotH('fire.'+k,'v.'+o+('.124' if o=='all' else'.100')+'.64.arm',o,int(n),int(b),int(l),int(h),hist=True)
if __name__=='__main__':
    for v in sys.argv[1:]:firetestH(v)
~~~~~~

<a id="src-harp-live-py"></a>
## harp_live.py

[回到本节](README.md)

~~~~~~python
"""Check real engine moves; never construct or overwrite engine states."""
from harp_sync import *
import math
VIG=HARP/'movies'
def originH():
    p=next(a for a in read(m.game('11'))['entities']if a['type']=='Celeste.Player')
    c=next(c['f']['state']for c in p['c']if c['type']=='Monocle.StateMachine')
    return {**p['f'],'StateMachine.State':c}
def rawH(p,enter=False):
    V=m.S
    extra=0;spring=False;n=V.clocks(p['varJumpTimer'])-1
    if n>0:
        v=-p['varJumpSpeed']
        if v==185:spring=True
        if v not in(105,160,52.5):
            if v!=185:
                need(105<v<=290,'warm jump '+str(v))
                extra=math.ceil(V.f32(v)-(160 if v>235 else 105))
            p={**p,'varJumpSpeed':-160 if v>235 else -105}
    z=V.real(p)
    z[0]-=XX;z[1]+=YY
    if spring:z[31]=z[23];z[23]=0
    if enter:return z
    # Heat still available before calling player on a frame without a new boost.
    # The current movement of the motor follows the player; sample before that.
    cur,old=p['currentLiftSpeed'],p['lastLiftSpeed']
    need(not cur[0]and not old[0],'no horizontal lift')
    fuel=min(10,V.clocks(p['liftSpeedTimer']))
    heat=min(130,max(0,math.ceil(-old[1])))if fuel else 0
    z+= [heat,fuel,extra]
    return z
def topreH(z,p,t,relative):
    z=z.copy()
    if p['currentLiftSpeed']!=[0,0]:
        # For the side rider, push correction is exactly the integer car step.
        j=relative-7
        need(0<j<=30 and z[0]==324 and p['currentLiftSpeed'][1]<0,'between moves '+str((t,z[:3],j)))
        c,v=coalsH()
        need(c[j]>c[j-1] and -p['currentLiftSpeed'][1]<=v[j],'lift waveform')
        z[1]+=c[j]-c[j-1]
        z[35]=z[36]=0
    return z
def pilotsH():
    # Reprice the two full prefixes and the jump-vs-carry witness.
    raw=g.ROW[16]
    lift=cert('ridge')['controls']['eastGrab']
    need(lift==raw[:6]+['9,R,J','27,R','80,R,G'],'east')
    tape=g.join(g.ROW)
    aa=g.runs([dict(inputs=tape,time=True,player=True,stop_on_room=False)])[0]
    st=read(m.game('11'))['frame'];off=st-aa['frames'][0][0]+1
    need(aa['time']==2887*170000 and aa['detail']=='end_city'and aa['times'][off-1]==2298*170000,'time')
    need([st,'entered','11']in aa['events'],'origin')
    u,v=list(m.bat('11',[dict(inputs=w,time=True,player=True,track=['ZipMover'])for w in(raw,lift)]))
    need(u['stop']=='room' and u['detail']=='12'and u['time']==146*170000,'room')
    need(aa['frames'][off:off+len(u['frames'])]==u['frames'],'official trajectory')
    car=lambda r:[-e[2]-2560 for e in next(a for a in r['tracked'].values()if a[0][1]==3736)]
    need(not any(car(u)),'direct')
    co,b=coalsH()
    traces={}
    w=g.sim.expand(lift)
    for i,rec in enumerate(v['frames']):
        t=v['times'][i]//170000
        if t<=151:need(car(v)[i]==co[min(30,max(0,t-86-7))],str(t)+' positions')
        if 84<=t<=99:traces[t]=i
    jobs=[dict(inputs=g.sim.compress(w[:j]+[k]),time=True,player=True,rows='last',track=['ZipMover']) for j in traces.values()for k in('R,G','L,J')]
    rows=list(m.bat('11',jobs))
    ex=[]
    for t,(r,b)in zip(traces,zip(rows[::2],rows[1::2]),strict=True):
        p=r['player'];k=b['player']
        need(p['Position'][0]<3733 and r['time']==b['time']==t*170000,'counter')
        ex.append([t,p['Position'],p['StateMachine.State'],p['climbTriggerDir'],car(r)[-1],p['currentLiftSpeed'][1],k['Speed'][1]])
    need(ex[1][2:5]==[0,0,0] and ex[2][2:5]==[1,0,0],'trigger')
    need(ex[12][4:]==[1,-26.2353,-105]and ex[13][4:]==[1,0,-131.2353],'clock phase')
    return dict(wire=sh(m.game('11')),st=st,base=2298,end=2887,
        campaign=digestH(json.dumps(tape).encode()),ride=lift,cycles=ex),[(raw,u),(lift,v)]
def pairsH():
    info,bases=pilotsH()
    tests=['','L','R','U','D','L,D','R,D','G','R,G','R,U,G','D,G','R,D,G','L,U,G','L,G','J','K','J,K','L,J','R,J','G,J','L,G,K','R,G,J','G,J,K','R,G,J,K','L,G,J,K','U,X','R,X','L,Z','X','Z','L,D,X','R,U,Z','D,Z','X,J','Z,J','L,X,K','U,X,K','R,Y','R,X,J,K']
    jobs=[];link=[]
    for j,(w,r)in enumerate(bases):
        v=g.sim.expand(w);last=0
        for i,(row,k) in enumerate(zip(r['frames'],r['times'],strict=True)):
            if last==k:continue
            t=k//170000;last=k
            if t> (145 if not j else 136):break
            for nth,key in enumerate(dict.fromkeys([v[i]]+tests)):
                jobs.append(dict(inputs=g.sim.compress(v[:i]+[key]),time=True,player=True,rows='last'))
                link.append((j,t,i,nth,key))
    tags=collections.Counter();data={};evidence={};counts=collections.Counter()
    section=[rawH(originH()),rawH(originH())]
    for (j,t,i,nth,key),a in zip(link,m.bat('11',jobs),strict=True):
        if a['stop']!='done':need(nth>0,'nominal');tags[a['stop']]+=1;continue
        need(a['time']==170000*t,'paid')
        if not nth:
            need(a['frames'][0]==bases[j][1]['frames'][i],'denomination')
            before=section[j]
        p=a['player'];current=rawH(p)
        rel=max(0,t-86)if j else 0
        want=topreH(current,p,t,rel)
        if not nth:section[j]=current
        # Input is immediately after the preceding zip movement. Its location
        # already contains the side rise; compare output just before the next one.
        pos=tuple([rel,*before,*want])
        data.setdefault(pos,[j,t,i,key])
        if t in(19,28,63,82,101,120) and not nth:evidence[str((j,t))]=p['Position']
        counts[rel>0]+=1
    rows=sorted(data)
    blob=''.join(str(i)+' '+' '.join(map(str,x))+'\n'for i,x in enumerate(rows)).encode()
    info.update(expand=len(jobs),survive=[counts[False],counts[True]],pairs=len(rows),hot=sum(1 for z in rows if z[0]),other=dict(tags),edges=digestH(blob),evidence=evidence)
    return info,blob,[data[x] for x in rows]
if __name__=='__main__':
    info,d,labels=pairsH()
    print({k:v for k,v in info.items()if k in ('expand','survive','pairs','hot','other')})
    VIG.mkdir(exist_ok=True)
    depositH(VIG/'input',d,True);keep(VIG/'names.json',labels,True);keep(VIG/'proof.json',info,True)
~~~~~~

<a id="src-harp-map-py"></a>
## harp_map.py

[回到本节](README.md)

~~~~~~python
from harp_jamb import *
parentsH={
 'cleft11': '7cbad009bc37aadff7f5ab5cad6281ac51f09c1f8217411c5f936b4405ca16e6',
 'lock12':'737e693946c6e65763dc5369d7dbb990bb5b6679b46b8ee98bbd112c1f09787e',
 'spout':'bde0ab2bac9a0f5d439af6e4b5121a6c8eeca523d003200b7f4b3821e34e8624',
 'fulcrum11':'d4e89d276b05d55b96eb73ec477da049774e36fcd3e350fb31e34597e6fb7664',
 'abutment':'28175547de38bf08b340168aded7ddc25287e2b1eae302716d5839f56ffac65d',
 'channel6':'44aa203dedaab53bd07c861ed0342670413e9c151d4cf92204e7e3582a66a42f',
 'iris1':'cbf724e08915c5b33ef2131284f85b6c5ff5d6af2f793f823cb9b3a1cd931879',
 'delta12':'148cc2087f2f493dc98179d1a875ceb4a21714a8f6d2d6722114ca40de6d7278',
 'gantry12a':'d5dd4d1240e8f28e0937a1c571db4363b1cf089c3caf43bf7c3cb8b0ec5b851e',
 'flintlock':'170c3872399bf962db40c3d366d9ad517088171bafe07de6bf689edac5b80633',
}
def engineH():
    prefixH()
    for p,q in parentsH.items():need(sh(P/p/'certificate.json')==q,p)
    sources={**cert('flintlock')['engine']['code'],**cert('iris1')['engine']}
    for n,h in sources.items():need(sh(KB/(n+'.cs'))==h,n)
    w={'../Monocle/EntityList':['entities.Sort(CompareDepth);','b.actualDepth - a.actualDepth'],
       '../Monocle/Coroutine':['waitTimer > 0f','waitTimer -=','waitTimer = (float)enumerator.Current;'],
       'ZipMover':['if (!HasPlayerRider())','yield return 0.1f;','MoveTo(vector);','yield return 0.5f;','Depth = -9999;'],
       'Player':['Depth = 0;','StateMachine.State == 1 || StateMachine.State == 6','return base.IsRiding(solid);',
              '0.06f','wallSpeedRetentionTimer > 0f','wallSpeedRetentionTimer -= Engine.DeltaTime;',
              'CollideCheck<Solid>(Position + Vector2.UnitX * (float)Facing)','Speed.Y = -105f;','Speed.Y = -160f;',
              'LiftYCap = -130f;','Speed += LiftBoost;','Speed.Y = Math.Min(Speed.Y, varJumpSpeed);'],
       'Solid':['GetRiders();','riders.Contains(entity)','entity.LiftSpeed = LiftSpeed;'],
       'Actor':['0.16f;','movementCounter.Y = 0f;','liftSpeedTimer -= Engine.DeltaTime;'],
       'CrumblePlatform':['Collidable = false;','yield return 2f;','Collidable = true;']}
    hits={}
    for name,v in w.items():
        f=KB/(name+'.cs');sources[name]=sh(f)
        lines=f.read_text(encoding='utf8').splitlines()
        hit=[[i+1 for i,z in enumerate(lines)if k in z]for k in v]
        need(all(hit),str([name,[a for a,b in zip(v,hit)if not b]]));hits[name]=hit
    return dict(sources=sources,occurrences=hits)
def shapeCheckH():
    need(border('10a')==(3676,3988,2192,2416) and border('11')==(3356,3756,2416,2680),'vertical cut')
    need(city['11']['spawns']==[[3400,-2432],[3720,-2432],[3568,-2432]],'spawn')
    objects=[[k['type'],int(k['x']),int(k['y']),int(k.get('width',0)),int(k.get('height',0))]for k in city['11']['entities']if k['x']>=XX]
    need([k['type'] for k in city['11']['triggers']]==['cameraTargetTrigger'],'events')
    need([k for k in objects if not k[0].startswith('spikes')]==[
        ['strawberry',3616,-2464,0,0],['jumpThru',3704,-2432,24,0],
        ['spring',3672,-2456,0,0],['zipMover',3736,-2560,16,32],['crumbleBlock',3656,-2616,40,0]],'participants')
    need([z['nodes']for z in case('11','zipMover')if z['x']==3736]==[[[3736,-2624]]],'sweep')
    need(not any(-d['y']>=2370 for d in city['10a']['entities']),'no shift')
    for h in (6,11):
        for z in range(2370,2432):
            need([x for x in range(3652,3749)if atW(x,z,h)]==list(range(3708,3725)),'tunnel')
        for z in range(2401,2417):
            need([x for x in range(3676,3989)if atW(x,z,h)]==list(range(3708,3725)),'last')
        need(not any(atW(x,z,h) and not atW(x,z-1,h) for z in range(2370,2416) for x in range(3676,3989)),'old grace')
    need(all(min(city['11']['spawns'],key=lambda z:(z[0]-x)**2+(z[1]+2421)**2)==[3720,-2432]for x in range(3708,3725)),'nearest')
    # The letter-box component at X<3652 cannot be entered from the
    # upper chamber without clearing the transverse barriers.
    rects=[[20,243,2579,2583],[141,163,2584,2615],[221,243,2396,2583],
        [0,19,2580,2680],[45,59,2619,2680],[341,348,2396,2680]]
    for a,b,c,d in rects:
        need(not any(atW(XX+x,g)for x in range(a,b+1)for g in range(c,d+1)),str((a,b,c,d)))
    need([x for x in range(20,341)if any(atW(x+XX,h)for h in range(2674,2681))]==list(range(28,45)),'goal slot')
    # At the top and along the left face of the lift, a riding actor
    # cannot be pushed through another solid or into the crumble.
    moves=0
    for peak in range(2560,2625):
        for x in range(3732,3749):
            for h in (6,11):
                if x>3732:need(atW(x,peak,h),'roof')
                else:need(all(atW(x,k,h)for k in range(peak-32-h+1,peak+1)),'rider')
                moves+=1
    plate=boardH();rows=plate.splitlines()[10:]
    assert len(rows)==47
    tested=0
    for y in range(14,310):
        for x in range(12,346):
            for h in (6,11):
                k=not any('1'in row[(x+20)//8:(x+27)//8+1]for row in rows[(24+y-h)//8:(23+y)//8+1])
                need(k==atW(x+XX,YY-y,h),'raster')
                tested+=1
    return dict(objects=objects,grid=digestH(plate.encode()),raster=tested,rects=rects,sweep=moves,
        lip=sorted([x for x in range(3652,3749)if atW(x,2507)]))
def rateH():
    from struct import pack,unpack
    fl=lambda x:unpack('<f',pack('<f',x))[0]
    dt=fl(0.0166667)
    need(dt==float(dtw),'delta')
    def wait(z):
        t=fl(z);seq=[t]
        while t>0:t=fl(t-dt);seq.append(t)
        return seq
    wait1,wait2=map(wait,(.1,.5))
    need([len(wait1),len(wait2),len(wait(.06)),len(wait(.16))]==[7,31,5,11],'chronology')
    ue,sp=coalsH();bound=2886
    need(len(ue)==len(sp)==31 and ue[1:5]==[0,0,1,1]and all(0<=b-a<=4 for a,b in zip(ue,ue[1:])),'exact pulses')
    weighted=[(d, max(0,min(30,d-8)),ue[max(0,min(30,d-8))],min(130,sp[d-8])if 8<d<=38 else 0)for d in range(78)]
    assert weighted[11][2]==1 and weighted[10][2]==0
    # An independent upper staircase (one movement before checking vertical
    # contact; the drift, when eligible, is applied before the horizontal).
    edge=[(int((i*105+(i+1)*40)*dt*10000+2)+5000)//10000 for i in range(5)]
    need(edge==[1,3,6,8,10],'aperture drift')
    sums=[sum(2*325*6+492*i for i in range(1,j+1)) for j in range(1,19)]
    need(sums==[j*(2*1950+246*(j+1))for j in range(1,19)],'cone')
    return dict(tick=str(dtw),decrement=wait1,stop=len(wait2)-1,phase=weighted,prior=edge,unit=sums,guard=bound)
if __name__=='__main__':
    for f in (engineH,shapeCheckH,rateH):
        print(f.__name__,list(f()))
~~~~~~

<a id="src-harp-nodes-py"></a>
## harp_nodes.py

[回到本节](README.md)

~~~~~~python
"""Payloads and acceptance for static cuts and dated motor inputs.
No graph or claim of equality of clock, stamina or speed is read by acceptance."""
from harp_red import *
import gzip, collections
BASEH=HARP/'proof'
scH=HARP/'scratch'
STATIC=[
 ('S0','ab.all.128.64',64,'watch',None),
 ('S1','49216.watch',49216,'watch','S0'),
 ('S2','65.current',65,'current','S1'),
 ('S3','72.gate',72,'gate','S2'),
 ('B0','a.reset.102.64',64,'watch',None),
]
SUPPORT={'S0','S1','S2'}
WIRE={'XA':('all',109),'XB':('reset',83)}
baseKeys=[z[0] for z in STATIC]+list(WIRE)
def wirefile(key):
    o,n=WIRE[key]
    return scH/f'wire.{o}.{n}.arm'
def sortedArm(data):
    m=formH.size
    need(m==60 and len(data)%m==0,'coded inputs')
    return b''.join(sorted(data[i:i+m]for i in range(0,len(data),m)))
def stripH(key,s):
    rows=[list(map(int,x.split())) for x in s.splitlines() if x and x[0].isdigit()]
    need([r[0]for r in rows]==list(range(1,len(rows)+1))and all(len(r)==20 for r in rows),'numbers '+key)
    return rows
def digestH(q):
    import hashlib
    return hashlib.sha256(q).hexdigest()
def archiveH(key,body,build):
    z=BASEH/(key+'.gz')
    if build and not z.exists():z.write_bytes(gzip.compress(body,compresslevel=6,mtime=0))
    need(gzip.decompress(z.read_bytes())==body,'support '+key)
    return (len(body),digestH(body),sh(z))
def depositH(key,data,write):
    if write and not key.exists():
        key.write_bytes(data)
    need(key.read_bytes()==data,'locked '+key.name)
def redcheckH(key,s,n,mode,save=False,negative=None,extras=None,mesh=None,draft=None):
    now=time.monotonic();BASEH.mkdir(exist_ok=True)
    done=BASEH/(key+'.entry.json')
    need(not(save and done.exists()),'sealed '+key)
    wire=key in WIRE
    nets={}
    with tempfile.TemporaryDirectory(dir=HARP) as temp:
        t=Path(temp)
        def loadH(k):
            if not k:return '-'
            f=t/(k+'.bin')
            if save and k==key:
                data=(scH/(draft+'.bin')).read_bytes()
            else:data=gzip.decompress((BASEH/(k+'.gz')).read_bytes())
            nets[k]=archiveH(k,data,save and k==key)
            f.write_bytes(data)
            return f
        args=[t/'grid',str(n),str(mode),'0',loadH(key if key in SUPPORT else None),loadH(mesh)]
        if extras:extras(t,loadH)
        args[0].write_bytes(boardH().encode())
        red=redH(s)
        depositH(BASEH/(key+'.cpp'),red.encode(),save)
        try:
            exe=chan.hall.compile(t,red)
            if negative:return negative(exe,args)
            r=wsl(exe,*args,timeout=532)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            bad=HARP/f'fault-{key}-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:500],str(exc.stdout)[-160:]);raise
        a=stripH(key,r)
        if save and draft:
            b=stripH(draft,(scH/(draft+'.out')).read_text())
            need(len(a)>=len(b)and a[:len(b)]==b and(len(a)==len(b)or b[-1][4]==0),'different scalar audit '+key)
        if wire:
            q=sortedArm((t/'grid.arm').read_bytes())
            if save:need(sortedArm(wirefile(key).read_bytes())==q,'pressure list')
            nets[key]=archiveH(key,q,save)
    rc=r.splitlines()[-1].split()
    need(rc[::2]==['Cleared','red','tainted','support','terminal']and len(a)==n,'sweep')
    cols=dict(zip(rc[::2],map(int,rc[1::2]),strict=True))
    need((cols['terminal']>0)==(key in SUPPORT),'roles')
    if key in SUPPORT:
        need(min(cols.values())>0,'nontrivial certificate')
    elif wire:need(sum(k[18] for k in a)*60==nets[key][0],'subtables')
    f=BASEH/(key+'.out')
    depositH(f,r.encode(),save)
    z=dict(stage=key,n=n,mode=mode,source=digestH(red.encode()),output=sh(f),using=nets,
          audit=cols,first=[next((v[0]for v in a if v[5+i]),0)for i in range(10)],
          peak=max(max(v[1:5])for v in a))
    keep(done,z,save)
    print(key,'verified',round(time.monotonic()-now,1),'s',z['audit'],flush=True)
    return z
def baseCheckH(k,save=False,negative=None):
    if k in WIRE:
        o,n=WIRE[k]
        return redcheckH(k,spoolH(o),n,64,save,negative,draft=f'wire.{o}.{n}')
    _,raw,m,f,prior=next(w for w in STATIC if w[0]==k)
    n=128 if k[0]=='S'else 102
    s=shapeH(genesisH('all'if n==128 else'reset',False),f)
    return redcheckH(k,s,n,m,save,negative,mesh=prior,draft=raw)
if __name__=='__main__':
    need(sys.argv[1]in('mark','review'),'mode')
    for k in sys.argv[2:]:baseCheckH(k,sys.argv[1]=='mark')
~~~~~~

<a id="src-harp-pair-py"></a>
## harp_pair.py

[回到本节](README.md)

~~~~~~python
from harp_live import *
def plateH(cold=False,full=False):
    # independent bitmap membership, not a state import.
    shell=(P/'iris1'/'probe.cc').read_text(encoding='utf8')
    s=genesisH('all',False)if cold else synchronizeH(57,62)
    s=s[:s.index('#ifndef PROFILE')]
    shell=su.overlay(shell,[
        ('    Sample o{},w{};int u;','    Sample o{},w{};int u,rel;'),
        ('while(file>>u)','while(file>>u>>rel)'),
        ('        victory=-1;', '''        if(rel>0&&COLDFLAG){--n;continue;}
        day=rel;stopAt=day+180;
        CAR
        victory=-1;'''),
        ('stopAt=98;', 'SETUP stopAt=98;'),
        ('if(w.y<=EV)','if(w.y<=22)'),
        ('cout<<"miss "<<u','if(fail<15)cout<<"miss "<<u')
    ])
    if cold:
        shell=shell.replace('p.a=bit_cast<Sky>(bytes);','p.a=bit_cast<Sky>(bytes);file>>v>>v>>v;')
    else:
        shell=su.overlay(shell,[
            ('for(int i=0;i<16;i++){\n        file>>v;c[i]','for(int i=0;i<19;i++){\n        file>>v;c[i]'),
            ('for(int j=32;j<48;j++)','for(int j=32;j<51;j++)')])
        shell=shell.replace(',48>',',64>').replace(',24>',',32>')
    shell=shell.replace('CAR',''if cold else 'if(day)cal(day);').replace('COLDFLAG',str(int(cold))).replace('SETUP',''if cold else'cal(0);')
    if full:
        shell=chan.inject(shell,'        victory=-1;', '''        if(rel&&o.x==324&&former>crest&&o.q==C){
            o.y+=former-crest;
        }
        victory=-1;''')
    return s+shell
def testH(cold=False,full=False,modes=(64,49216),save=False):
    path=VIG/'input'
    result={}
    with tempfile.TemporaryDirectory(dir=HARP)as q:
        t=Path(q);world=t/'grid';world.write_bytes(boardH().encode())
        try:
            exe=chan.hall.compile(t,plateH(cold,full))
            for mode in modes:
                r=wsl(exe,world,path,str(mode),'1',timeout=70)
                verdict=r.splitlines()[-1]
                print(cold,mode,verdict,flush=True)
                need(verdict.split()[::2]==['tested','miss','terminal'],'pair verdict')
                if int(verdict.split()[3])>0:
                    err=HARP/f'mismatch-{time.time_ns()}.txt'
                    err.write_text(r,encoding='utf8')
                    print(err.name);print('\n'.join(r.splitlines()[:4]));raise ValueError('membership failed')
                result[str(mode)]=[int(k)for k in verdict.split()[1::2]]
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            bad=HARP/f'pair-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:550],str(exc.stdout)[-160:]);raise
    return dict(receipts=result,src=digestH(plateH(cold,full).encode()),probes=sh(path))
if __name__=='__main__':
    for k in sys.argv[1:]:testH(k=='static',k=='car')
~~~~~~

<a id="src-harp-probe-py"></a>
## harp_probe.py

[回到本节](README.md)

~~~~~~python
from harp_start import *
def guardH(s):
    s=chan.inject(s,'(levelId!=2||j<104||j>136)','(j<244||j>286||y<220)')
    s=chan.inject(s,'    Meta &m=at(x,y);','''    if(day<=5&&inlet==1){
        if(x<300||x>316)return;
        a.r=cl(a.r,240*XS);a.l=cl(a.l,240*XS);
        if(a.r+a.l<0)return;
        if(day==5)for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],280*XS);a.wl[i]=cl(a.wl[i],280*XS);
        }
    }
    Meta &m=at(x,y);''')
    return s
def probeH(s):
    p='''    K key=address(x,y,q,a,0);'''
    f='''    if(day<=5&&inlet==1){'''
    s=chan.inject(s,'void settle(int x,int y,int q,Sky a){','''struct Loan{int v=0,x=0,y=0,p=0;K k=0;Sky a{};};
Loan peak[3];
void settle(int x,int y,int q,Sky a){''')
    s=chan.inject(s,'    trans[2]++;','''    int tier=x<=244?2:y<=140?1:0;
    int west=max<int>(a.l,a.wl[0]);auto &z=peak[tier];
    if(west>z.v)z=Loan{west,x,y,int(parent),key,a};
    trans[2]++;''')
    s=chan.inject(s,'        if(victory>=0){goal();','''        for(int k=0;k<3;k++)if(peak[k].v){
            auto &w=peak[k];auto &p=src->z.at(w.p);
            cout<<"p "<<day<<' '<<k<<' ';print(p.id,p.a);cout<<" => ";print(w.k,w.a);cout<<'\\n';w={};
        }
        if(victory>=0){goal();''')
    v='a.r+a.wr[0]/2+a.ay/10+a.u/10'
    s=s.replace(v,'int(max(a.l,a.wl[0]))*20+a.ay/10+a.u/10')
    s=chan.inject(s,'(z.id&0xffffffff)','(z.id&0xfffffff)|((z.id>>33)&0x10000000ul)')
    s=chan.inject(s,'<<Y(i)<<','<<(Y(i)+(i>>28&1)*256)<<')
    return s
def westH(s):
    s=chan.inject(s,'if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;',
       '''if((mode&32)&&y<=136)key|=K(min(31,max(0,int(max(a.l,a.wl[0]))-995)/180))<<42;''')
    return s
def sample(k):
    o,n,b,h=k.split('.')
    s=probeH(westH(guardH(baseH(o))))
    pilotH('probe.'+k,o,int(n),int(b),s,bool(int(h)),limit=345)
if __name__=='__main__':
    for k in sys.argv[1:]:sample(k)
~~~~~~

<a id="src-harp-red-py"></a>
## harp_red.py

[回到本节](README.md)

~~~~~~python
"""Forward-only challenge of a support cut.  Scalar join and reversed scheduling.
Any state left unclaimed by this round's cut acquires a permanent red flag.
There is exactly one flag per abstract box, NOT per entry with nonzero influence.
If an accepting edge is reachable from any such box the cut is rejected."""
from harp_arm import *
def redH(s,tone=True):
    width=64 if 'uint8_t heat,fuel' in s else 48
    s=between(s,'        struct Triple{','    bool covers(','''        using I=array<int16_t,BYTEWIDTH/2>;using U=array<uint8_t,BYTEWIDTH>;
        auto a=bit_cast<I>(*this),b=bit_cast<I>(p);
        for(unsigned j=0;j!=16;++j)a[j]=max(a[j],b[j]);
        auto x=bit_cast<U>(a),y=bit_cast<U>(p);
        for(unsigned j=32;j!=x.size();++j)x[j]=max(x[j],y[j]);
        *this=bit_cast<Sky>(x);
    }
'''.replace('BYTEWIDTH',str(width)))
    s=between(s,'struct Lists{','constexpr int floorSize','')
    s=between(s,'bool recordArcs=','bool permitted(','')
    s=between(s,'template<class T>void openDay','struct Spot', '''ifstream net;
vector<uint8_t> support;
uint64_t probed=0,redEdges=0,infected=0,claimed=0,exits=0;
void masks(){
    selectDay();
    if(support.empty()||day<=1)return;
    uint32_t n=0;
    net.read((char*)&n,4);
    req(n<8000000&&net.good(),"missing table");
    vector<uint32_t> v(n);net.read((char*)v.data(),4*n);req(net.good(),"truncated cut");
    for(auto j:v){
        req(j<support.size()&&support[j]!=day,"stamp repeated");
        support[j]=day;
    }
    claimed+=n;
}
void tally(unsigned red){
    req(red<=1,"indicator");
    probed++;
    redEdges+=red;
}
''')
    s=between(s,'        x^=x>>30;', '    void init(', '''        x^=x>>33;x*=0xff51afd7ed558ccdULL;
        x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
    }
''')
    s=between(s,'                if(a.r+a.wr[0]/2','            }\n        }\n        if(here)hit(z.size());','''                b.prev|=prev;b.a.join(a);tally(prev);return;
''')
    s=chan.inject(s,'        if(here)hit(z.size());','        tally(prev);')
    s=chan.inject(s,'void terminal(){hit(~0u);}', '''void terminal(){
    tally(parent);exits++;
    if(support.empty()||parent){
        cerr<<"failed clearance "<<day<<' '<<parent<<' '<<exits<<'\\n';
        exit(5);
    }
}''')
    s=chan.inject(s,'    openDay(*src);','    masks();')
    s=chan.inject(s,'    for(unsigned i=0;i<src->z.size();i++){','    for(size_t i=src->z.size();i-- >0;){')
    s=chan.inject(s,'        parent=i;inlet=k>>63;', '''        parent=z.prev;
        if(!support.empty()&&day>=2&&support[stamp(X(k),Y(k),phase(k),z.a)]!=day)parent=1;
        infected+=parent;inlet=k>>63;''')
    for k in ('firstTab','lastTab'):
        s=chan.inject(s,'    for(auto &z:'+k+'.z){','    for(size_t i='+k+'.z.size();i-- >0;){auto &z='+k+'.z[i];')
    s='\n'.join(l for l in s.splitlines() if 'cutDay('not in l and 'if(recordArcs)for(auto'not in l)+'\n'
    s=between(s,'void record(){','constexpr char entryType=' if 'constexpr char entryType=' in s else 'void launch(string path)','')
    s=between(s,'    if(argc>5','    if(argc>6','''    if(argc>5&&string(argv[5])!="-"){
        net.open(argv[5],ios::binary);req(net.good(),"support file");support.resize(floorSize);
    }
''')
    s=chan.inject(s,'        if(history)record();','        req(!history,"no history");')
    s=between(s,'        if(victory>=0){goal();','        swap(src,dst);','')
    s=between(s,'    if(recordArcs)finishArcs','}\n#endif','''    if(!support.empty()){
        uint32_t tail=0;net.read((char*)&tail,4);req(net.good()&&tail==0&&net.peek()==EOF,"support end");
    }
    cout<<"Cleared "<<probed<<" red "<<redEdges<<" tainted "<<infected<<" support "<<claimed<<" terminal "<<exits<<endl;
''')
    for bad in ['recordArcs','hit(','cutDay','openDay','goal();','Lists','dag[','storeLens.open']:
        need(bad not in s,'checker artifact '+bad)
    return s
def redtrialH(s,name,n,mode,mask,prev=None,extra=None,scope=HARP/'scratch',seconds=505):
    prefix=scope/name
    with tempfile.TemporaryDirectory(dir=scope)as tmp:
        t=Path(tmp);m=t/'grid';m.write_bytes(boardH().encode())
        if extra:extra(t)
        t0=time.monotonic()
        try:
            exe=chan.hall.compile(t,redH(s))
            r=wsl(exe,m,str(n),str(mode),'0',mask or '-',prev or '-',timeout=seconds)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
            bad=scope/f'red-{name}-{time.time_ns()}.log'
            bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
            print(bad.name,str(exc.stderr)[:550],str(exc.stdout)[-180:]);raise
        print(name,round(time.monotonic()-t0,2),r.splitlines()[-1],flush=True)
        return r
if __name__=='__main__':
    s=genesisH('all',False)
    r=redtrialH(s,'dry',15,64,None)
~~~~~~

<a id="src-harp-start-py"></a>
## harp_start.py

[回到本节](README.md)

~~~~~~python
"""Harp11 build the dated footprint. Origin X=3408, g=2696. Positive y down."""
from harp_base import *
XX,YY=3408,2696
cut=YY-2674
def boardH():
    U=atlas()[3]
    spikes=[[d['x']-XX,YY+d['y']-3,d['width'],3]for d in case('11','spikesUp') if d['x']>=XX and d['x']!=3736]
    need([(z['x'],z['y'],z['width'])for z in case('11','spikesUp')if z['x']==3736]==[(3736,-2560,16)],'zip spikes')
    need(len(spikes)==9,'up')
    return '\n'.join([str(len(spikes))]+[' '.join(map(str,q))for q in spikes]+
        [''.join('1'if (XX//8+i-3,j-YY//8-3)in U else '0'for i in range(62))for j in range(47)])+'\n'
def stampH(s):
    s=su.overlay(s,[
        ('H=256','H=320'),('solid[39][62]','solid[47][62]'),
        ('K key=x+(K(y)<<9)','K key=x+(K(y&255)<<9)+(K(y>>8)<<61)'),
        ('int Y(K k){return k>>9&255;}','int Y(K k){return (k>>9&255)|int(k>>61&1)*256;}'),
        ('floorSize=1<<24','floorSize=1<<25'),
        ('y<=248,"stamp fields"','y<=311,"stamp fields"'),('return x+(y<<9)+(k<<17);','return x+(y<<9)+(k<<18);'),
        ('inline bool bouncing(int,int){return false;}','inline bool bouncing(int x,int y){return 252<x&&x<276&&y>=237&&y<=250;}'),
        ('b.kick=11;','b.kick=11|(a.kick&128);'),('for(int t=137;t<=139;t++)','for(int t=233;t<=235;t++)'),
        ('    if(bouncing(x,y)&&a.d>=0){','    if(bouncing(x,y)&&a.d>=0){'),
        ('    if(x<10)return;','    req(x>=10&&x<=351&&y<312,"sweep");'),
        ('if(b<10)continue;','req(b>=10,"blocked");'),
        ('                inDash(x,py,a,q,grace);','''                inDash(x,y,a,q,grace);
                inDash(x,py,a,q,grace);''')])
    s=between(s,'inline int boardAt(','inline bool lip(','''inline int boardAt(int x,int){
    if(x>292&&x<324)return 264;
    return 400;
}
''')
    s=between(s,'    if((x>92&&x<116','    for(int b=(y-h0','''    if(x>324&&x<348&&y>136&&y-h0<168)return true;
    if(!blank&&x>244&&x<292&&y>80&&y-h0<88)return true;
''')
    s=chan.inject(s,'        a.floor=rock(x,y+1)||lip(x,y);','''        a.floor=rock(x,y+1)||lip(x,y);
        if(x>324&&x<348&&y==136)a.poison=true;''')
    return s
def startH(o='all'):
    mask={'all':3,'attack':1,'wall':2,'reset':4}[o]
    return f'''constexpr char entryType='H';
void launch(){{
    blank=false;
    for(int i=0;i<3;i++)if({mask}&(1<<i))for(int x=300;x<=316;x++){{
        Sky a{{}};a.either();a.charged=1;a.zeroX();a.zeroY();
        if(i==2){{
            if(x!=312)continue;
            a.clk=12;
            src->put(address(312,264,N,a,0),a,0);continue;
        }}
        a.vx(0);a.vy(105*YS);a.jump=12;
        if(i==1)for(int j=0;j<4;j++){{
            if(x>=313)a.wr[j]=HI;
            if(x<=303)a.wl[j]=HI;
        }}
        a.attack=i==0?18:0;
        a.extra=a.i2=18;a.hop=1;a.refund=12;
        req(!rock(x,275),"aperture");
        inlet=i;
        for(int t:{{0,1}}){{
            a.mark=t;src->put(address(x,275,N,a,0),a,0);
        }}
    }}
}}
'''
def baseH(o='all',deadline=True):
    s=stampH(fixed12())
    s=between(s,'    if(x>=421){early(x,y,q,a);return;}\n    if(y>240)','    Meta &m=at(x,y);','''    if(y>295)return;
    req(x>=18&&x<=340&&y>=12,"body");
''')
    s=between(s,'    const int g=2920-y;','    trans[2]++;','''    const int g=2696-y;
    census(0,g-2400);
    if(g>=2507)census(1,400-x);
    if(g>=2518&&x>=324)census(2,400-y);
    if(x<=244&&g>=2584)census(3,g-2500);
    if(x<=163&&g>=2616)census(4,g-2500);
    if(x<=44&&g>=2600)census(5,g-2500);
    if(x<=244&&g>=2584)census(6,max(int(a.l),int(a.wl[0])));
    if(g>=2507&&a.charged)census(7,g-2400);
    if(x>=312&&g>=2507)census(8,g-2400);
    if(g>=2616)census(9,400-x);
'''+('''
    // Early rejection under a fixed end-date. Beyond the final throat
    // the left shaft needs the final pure rise: even on crossing itself
    // it cannot buy more than 5, and subsequent cold reads at most 4.001.
    int n=stopAt-day;
    if(x>44 && n<14)return;
    if(g<2673-4*n&&max(g,2464)+1<2674-4*n-1)return;
    if(x>163&&max(g,2464)+1<2615-4*(n-14+1)-1)return;
''' if deadline else ''))
    s=chan.inject(s,'    if(false){','    if(y<=22){')
    s=between(s,'constexpr char entryType=', '#ifndef PROFILE',startH(o))
    s=chan.inject(s,'        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);','''        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
        if(day>=70 && !(z.a.kick&128)){
            Sky v=z.a;
            v.kick|=128;
            bank(X(k),Y(k),phase(k),v);
        }''')
    s=chan.inject(s,'if(x>=421){early(x,y,q,a);return;}', 'if(x>=421){early(x,y,q,a);return;}')
    return compress_arcs(s)
def pilotH(name,o='all',n=118,mode=64,source=None,hist=False,prev=None,limit=225,grid=None):
    start=time.monotonic()
    folder=HARP/'scratch';folder.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder)as B:
        t=Path(B);f=t/'grid';f.write_bytes((grid or boardH()).encode())
        s=source or baseH(o)
        try:r=wsl(chan.hall.compile(t,s),f,str(n),str(mode),str(int(hist)),'-',prev or '-',timeout=limit)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as err:
            bad=folder/f'run-{time.time_ns()}.log'
            bad.write_text(str(err)+'\n'+str(err.stderr)+'\n'+str(err.stdout),encoding='utf8')
            print(bad.name,str(err.stderr)[:650],str(err.stdout)[-190:]);raise
        l=folder/(name+'.out');l.write_bytes(r.encode())
        lines=[i.split()for i in r.splitlines()if i and i[0].isdigit()]
        markers=[next((int(v[0])for v in lines if int(v[5+j])),0)for j in range(10)]
        peak=max([max(map(int,z[1:5]))for z in lines]or [0])
        print(name,round(time.monotonic()-start,1),next((i for i in r.splitlines()if i.startswith('Goal ')),r.splitlines()[-1])[:132],markers,peak,flush=True)
        return r
if __name__=='__main__':
    for k in sys.argv[1:]:
        p,n,b=k.split('.')
        pilotH(k,p,int(n),int(b))
~~~~~~

<a id="src-harp-strong-py"></a>
## harp_strong.py

[回到本节](README.md)

~~~~~~python
"""An additional d1 zip capture, measuring a -290 WB in the real controller.
Counterfactual inputs only, through the project's exposed simulator."""
from harp_blind import *
def powerH():
    # Stay on the left wall for three jumps, cross right while saving a dash.
    w=g.ROW[16][:5]+['3,L','11,L,G,J','11,L,G,K','3,L,G,J','14,R,K','55,R,G','5,U,X','16,L,J']
    raw=g.sim.expand(w)
    tape=g.sim.expand(g.join(g.ROW))
    start=read(m.game('11'))['frame']-read(g.START)['frame']
    need(tape[start:start+len(g.sim.expand(g.ROW[16]))]==g.sim.expand(g.ROW[16]),'entry')
    a=g.runs([dict(inputs=g.sim.compress(tape[:start]+raw),time=True,player=True,stop_on_room=False)])[0]
    need(a['time']==(2298+149)*170000 and a['stop']=='done'and a['room']=='11','new film')
    r=next(m.bat('11',[dict(inputs=w,time=True,player=True,track=['ZipMover'])]))
    need(a['frames'][start:]==r['frames']and a['player']['Speed']==r['player']['Speed'],'new prefix')
    car=[-u[2]-2560 for u in next(k for k in r['tracked'].values()if k[0][1]==3736)]
    z=[(t//170000,i,f)for i,(t,f)in enumerate(zip(r['times'],r['frames'],strict=True)) if i==0 or r['times'][i-1]!=t]
    c,rate=coalsH()
    keys=[dict(inputs=g.sim.compress(raw[:i+1]),time=True,player=True,rows='last')for _,i,_ in z]
    actual=list(m.bat('11',keys));rows=[];sample=[]
    previous=rawH(originH());pulse=0
    for (t,i,fr),v in zip(z,actual,strict=True):
        need(v['frames'][0]==fr and v['time']==170000*t and v['stop']=='done','match')
        p=v['player']
        if t==108:need(p['Position']==[3732,-2525] and p['Dashes']==p['StateMachine.State']==1,'charge')
        if t==134:need(fr[3:7]==[-170,-290,'Normal',0]and p['varJumpSpeed']==-290,'release')
        if t in (107,108,117,118,119,130,131,132,133,134,148,149):sample.append([t,p['Position'],*fr[3:7],car[i]])
        rel=max(0,t-108)
        need(car[i]==c[min(30,max(0,rel-7))],'wave')
        after=rawH(p);beforeMove=topreH(after,p,t,rel)
        rows.append([t,rel,*previous,*beforeMove])
        if after[-1]==130 and after[25]>0:pulse+=1
        previous=beforeMove
    need(pulse>=10,'retained power')
    blob=''.join(' '.join(map(str,x))+'\n'for x in rows).encode()
    return dict(start=start,path=w,data=digestH(blob),strong=pulse,frames=sample),blob
def tryH(d,exe,world,probes,mode='49216'):
    try:
        return wsl(exe,world,probes,mode,'1',timeout=120)
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired)as exc:
        bad=HARP/f'heat-{time.time_ns()}.log'
        bad.write_text(str(exc)+'\n'+str(exc.stderr)+'\n'+str(exc.stdout),encoding='utf8')
        print(bad.name,str(exc.stderr)[:350],str(exc.stdout)[-230:]);raise
def reviewPowerH(build=False,replay=False):
    key=VIG/'aligned.json';path=VIG/'aligned.input'
    if build or replay:
        row,data=powerH()
        depositH(path,data,build);keep(key,row,build)
    live=read(key);need(sh(path)==live['data'],'body')
    ans={}
    with tempfile.TemporaryDirectory(dir=HARP)as tmp:
        f=Path(tmp);world=f/'map';world.write_bytes(boardH().encode())
        for kind in ('now','early','colder'):
            s=plateH(False,False)
            if kind=='early':
                # Deliberately restore the off-by-one phase, leaving the real motion unchanged.
                s=s.replace('d-8','d-7').replace('press=d<=38','press=d<=37')
            if kind=='colder':s=chan.inject(s,'p.u+=YS*p.heat/(i==1?2:1);','if(i!=2)p.u+=YS*p.heat/(i==1?2:1);')
            exe=chan.hall.compile(f,s)
            r=tryH(f,exe,world,path)
            depositH(VIG/('aligned-'+kind+'.out'),r.encode(),build)
            miss=[int(l.split()[1])for l in r.splitlines()if l.startswith('miss ')]
            last=r.splitlines()[-1]
            print(kind,last,miss[:5],flush=True)
            need(last.split()[1]=='149'and (not miss if kind=='now' else (119 if kind=='early'else 134)in miss),kind)
            ans[kind]=[last,miss,digestH(s.encode()),digestH(r.encode())]
    return dict(physical=live,driver=ans)
if __name__=='__main__':reviewPowerH('--write'in sys.argv,'--movie'in sys.argv)
~~~~~~

<a id="src-harp-sync-py"></a>
## harp_sync.py

[回到本节](README.md)

~~~~~~python
"""Move between player updates, not one step earlier. Reject old trial wave."""
from harp_nodes import *
import shutil
def synchronizeH(lo,hi,kind='watch',pin=True):
    code=shapeH(fireH(lo,hi),kind)
    code=su.overlay(code,[
        ('int j=clamp(d-7,0,30);','int j=clamp(d-8,0,30);'),
        ('press=d<=37?','press=d<=38?'),
        ('miles[clamp(day-7,0,30)]','miles[clamp(day-8,0,30)]'),
        ('the left shaft needs the final pure rise: even on crossing itself','the left shaft needs a rise: even on crossing itself'),
        ('it cannot buy more than 5, and subsequent cold reads at most 4.001.', 'it cannot buy more than 5, nor in any subsequent west read.'),
    ])
    if pin:code=chan.inject(code,'if(press&&x>=312&&y<=former+48&&y>=crest-6)','if(press&&x>=320&&y<=former+48&&y>=crest-6)')
    return code
WAVES={
 'H0':('XA',51,56,49216,'watch'),
 'H1':('XA',57,62,49216,'watch'),
 'H2':('XA',63,109,64,'watch'),
 'HB':('XB',53,83,64,'watch'),
}
def waveH(k,build=False,tunes=WAVES,raw=None):
    fam,a,b,mode,kind=tunes[k]
    n=(128 if fam=='XA'else 102)-a
    need(0<n<=77 and a<=b,'relative dates')
    def lex(t,load):
        f=load(fam)
        shutil.copyfile(f,t/'grid.arm')
    return redcheckH(k,synchronizeH(a,b,kind),n,mode,build,extras=lex,draft=raw)
if __name__=='__main__':
    need(sys.argv[1]in('mark','review'),'choice')
    for k in sys.argv[2:]:waveH(k,sys.argv[1]=='mark')
~~~~~~

<a id="src-harp-test-py"></a>
## harp_test.py

[回到本节](README.md)

~~~~~~python
from harp_arm import *
def steam(o,lo,hi,n,m,kind='watch',lens=False,root=HARP/'scratch',hist=True,prefix='ride'):
    p=str(lo)+'-'+str(hi)
    tag=f'{prefix}.{o}.{n}.{p}.{m}.{kind}'
    wire='wire.'+o+('.109'if o=='all'else'.83')+'.arm'
    src=shapeH(fireH(lo,hi),kind)
    return hotH(tag,wire,o,n,m,lo,hi,root,hist,src,lens)
def pilots(v):
    o,l,h,n,m,k=v.split('.')
    steam(o,int(l),int(h),int(n),int(m),k)
if __name__=='__main__':
    for k in sys.argv[1:]:pilots(k)
~~~~~~

<a id="src-harp-weir-py"></a>
## harp_weir.py

[回到本节](README.md)

~~~~~~python
from harp_lift import *
def shapeH(s,kind="watch"):
    a={
        'watch':'',
        'launch':'''    if(q==N||q==C){
        key|=K(min(5,(int(a.clk)+2)/3))<<58;
        if(a.u>0)key|=K(bool(a.jump||a.half||a.high||a.kick&127))<<48;
    }
''',
        'current':'''    if((q<=C&&y<=182)||y<=96){
        int p=max(a.l,a.wl[0]);
        key|=K(clamp((p+180)/100,0,31))<<42;
        key|=K(a.wl[0]>0)<<52;
        if(q<=C)key|=K(min(2,(int(a.clk))/6))<<53;
    }
''',
        'gate':'''    if(y<=95)key|=K(a.leg+a.i1*2)<<55;
    if(q<=C){
        key|=K(min(8,(int(a.clk)+1)/2))<<38;
        key|=K(a.grace>2)<<52;
    }
''',
        'read':'''    if(q<=C){
        key|=K(min(11,int(a.clk)))<<38;
        if(y<=104)key|=K(min(7,int(a.grace)))<<55;
    }
    key|=K(a.l<0?0:a.l<240*XS?1:a.l<300*XS?2:3)<<48;
''',
        'shield':'''    if(y<=100&&x>=110){
        key|=K(a.mark&&a.leg)<<50;
        key|=K(a.d>=0)<<51;
        key|=K(clamp((int(max(a.l,a.wl[0]))-600)/240,0,15))<<42;
    }
    if(q<=C)key|=K((int(a.clk)+1)/2)<<53;
'''
    }[kind]
    return chan.inject(s,'    if(day<=6)key|=K(inlet)<<63;',a+'    if(day<=6)key|=K(inlet)<<63;')
def netH(name,p,o='all',n=128,mode=64,kind='watch',lens=True):
    s=shapeH(genesisH(o,False),kind)
    return trialsH(name,n,mode,s,lens=lens,prior=(HARP/'scratch'/(p+'.bin'))if p else None)
def chainH(a):
    p='ab.all.128.64'
    for k in a:
        mode,kind=k.split('.')
        r=netH(k,p,mode=int(mode),kind=kind)
        if 'Goal 'not in r:break
        p=k
if __name__=='__main__':chainH(sys.argv[1:])
~~~~~~

<a id="src-inspect-cc"></a>
## inspect.cc

[回到本节](README.md)

~~~~~~cpp
// Iris, intrinsic array width is *not* the engine's discretisation.
// Controller operates on OUTER bounds. Columns are actual body positions.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <smmintrin.h>
#include <memory>
#include <vector>
using namespace std;
void req(bool v,const char*m){if(!v){cerr<<m<<'\n';exit(4);}}
constexpr int Q=3600, XS=6, YS=60, HI=30000, W=432, H=256, EV=5;
enum Mode:uint8_t {N,C,F,U,B,R,S,D,T,L};
constexpr bool dash(int q){return q>=F;}
constexpr bool upward(int q){return q==U||q==B;}
constexpr bool belted(int q){return q==U||q==T;}
constexpr bool scuff(int q){return q==T||q==L;}
struct alignas(16) Sky{
    int16_t r,l,u,d,ax,bx,ay,by;
    int16_t wr[4],wl[4];
    uint8_t clk,grace,mark,attack,jump,half,high,refund,hop,ground,charged,leg,kick,extra,i1,i2;
    void vx(int n){r=n;l=-n;}
    void vy(int n){u=n;d=-n;}
    void zap(){for(int i=0;i<4;i++)wr[i]=wl[i]=0;}
    void nojump(){jump=half=high=0;kick&=128;}
    void ageJump(){if(jump)jump--;if(half)half--;if(high)high--;if(kick&127)kick--;}
    void tall(){leg=1;i1=0;}
    void shortOnly(){leg=0;i1=1;}
    void either(){leg=i1=1;}
    bool allows(int h)const{return h?leg:i1;}
    void choose(int h){if(h)tall();else shortOnly();}
    void fresh(int n){r=l=n;}
    void reverse(int n){r=max(int(r),n);l=max(int(l),n);}
    void freeX(){ax=bx=Q;}
    void freeY(){ay=by=Q;}
    void zeroX(){ax=bx=Q/2;}
    void zeroY(){ay=by=Q/2;}
    void save(int sign){
        int v=sign>0?r:l;
        auto a=sign>0?wr:wl;
        for(int i=0;i<4;i++)a[i]=max(v,int(a[i]));
    }
    void drop(int s){auto a=s>0?wr:wl;for(int i=0;i<4;i++)a[i]=0;}
    void join(const Sky&p){
        struct Triple{__m128i a,b,c;};
        auto v=bit_cast<Triple>(*this),w=bit_cast<Triple>(p);
        *this=bit_cast<Sky>(Triple{_mm_max_epi16(v.a,w.a),_mm_max_epi16(v.b,w.b),_mm_max_epu8(v.c,w.c)});
    }
    bool covers(const Sky &b)const{
        auto v=*this;v.join(b);
        return bit_cast<array<uint64_t,6>>(v)==bit_cast<array<uint64_t,6>>(*this);
    }
};
static_assert(sizeof(Sky)==48&&offsetof(Sky,clk)==32&&offsetof(Sky,wr)==16);
using K=uint64_t;
int mode,stopAt,day;
long long trans[5];
int cap(int n){return clamp(n,-HI+1,HI);}
struct XSlope{int16_t air,floor,quiet,plus,minus,ultra;};
XSlope xslope[2*HI+1];
static_assert(numeric_limits<float>::is_iec559&&numeric_limits<float>::digits==24);
void xcurve(){
    constexpr float dt=0.0166667f;
    static_assert(dt*268435456.0f==4473933.0f);
    auto c=[](float x){return int16_t(cap(int(ceil(double(x)*XS))));};
    for(int i=-HI;i<HI;i++){
        float v=float(i)/XS;
        if(double(v)*XS>i)v=nextafterf(v,-INFINITY);
        req(double(v)*XS<=i&&double(nextafterf(v,INFINITY))*XS>i,"grid");
        auto go=[&](float m){
            float up=(1000.f*m)*dt,brake=(400.f*m)*dt;
            return c(v>90?max(90.f,v-brake):min(90.f,v+up));
        };
        float u=(1000.f*.65f)*dt;
        xslope[i+HI]={go(.65f),go(1.f),c(v>0?max(0.f,v-u):min(0.f,v+u)),c(v+40.f),c(v-40.f),c(v*1.2f)};
    }
    xslope[2*HI]={HI,HI,HI,HI,HI,HI};
}
int add(int a,int b){return b>0?xslope[HI+a].plus:xslope[HI+a].minus;}
int mul(int n){return xslope[HI+n].ultra;}
int delta(int n){return n>=HI?W*Q+Q*2:10*n+1;}
int horiz(int v,int n){return cap(min(v,360*(n+1)+1));}
int digit(int n){return !!n;}
int cl(int n,int m){return min(n,m);}
const int NPH=0;
int inlet=0;
K address(int x,int y,int q,Sky a,int ph){
    K key=x+(K(y)<<9)+(K(q)<<17)+(K(a.charged)<<21);
    if(dash(q))key+=K(a.clk)<<22;
    else{
        key+=(K(a.u>0?min(15,(a.u+899)/900):0)<<22);
        key+=K(bool(a.grace))<<26;
        key+=K(bool(a.high))<<27;
    }
    key|=K(bool(a.mark))<<28;
    if(ph==1)key|=K(bool(a.ground))<<29;
    if((mode&1)||ph==1)key|=K(a.r<0?2:a.l<0?1:0)<<30;
    if(mode&2)key|=K((a.wr[0]>0)+2*(a.wl[0]>0))<<32;
    if(mode&4)key|=K(a.d<=0?0:min(7,(a.d-1)/1800+1))<<34;
    if(mode&8)key|=K(bool(a.jump||a.half))<<37;
    if(mode&16)key|=K(min(11,int(a.clk)))<<38;
    if(mode&32)key|=K(min(31,max(0,int(a.r)+149)/150))<<42;
    if(mode&128)key|=K(a.d>=0&&a.u>0)<<47;
    if(mode&256)key|=K(bool(a.attack))<<48;
    if(mode&512)key|=K(min(6,(a.clk+1)/2))<<49;
    if(mode&1024)key|=K(bool(a.refund))<<52;
    if(mode&2048)key|=K((a.r>=0&&a.wr[0]>0)+(a.l>=0&&a.wl[0]>0)*2)<<53;
    if(mode&4096)key|=K(a.i1+2*a.leg)<<55;
    if(day<=6)key|=K(inlet)<<63;
    key|=K(a.kick>=128)<<62;
    return key;
}
int X(K k){return k&511;}
int Y(K k){return k>>9&255;}
int phase(K k){return k>>17&15;}
struct Lists{
    vector<unsigned char> v;
    void push_back(unsigned k){
        req(k<0xffffffu||k==~0u,"index too wide");
        v.push_back(k);v.push_back(k>>8);v.push_back(k>>16);
    }
    unsigned get(unsigned j)const{
        unsigned k=unsigned(v[j])+(unsigned(v[j+1])<<8)+(unsigned(v[j+2])<<16);
        return k==0xffffffu?~0u:k;
    }
};
struct Arcs{
    vector<unsigned char> start;vector<unsigned> wide;
    Lists link;unsigned last=0;bool started=false;
    void open(){
        if(!started){started=true;return;}
        req(link.v.size()<uint64_t(~0u),"overflow");
        unsigned count=(link.v.size()-last)/3;last=link.v.size();
        if(count>=255){wide.push_back(count);count=255;}
        start.push_back(count);
    }
    void seal(){start.shrink_to_fit();link.v.shrink_to_fit();}
    vector<char> back(const vector<char>& live){
        vector<char> cold(start.size());
        size_t wi=0,j=0;
        for(unsigned i=0;i<start.size();i++){
            unsigned n=start[i];if(n==255)n=wide.at(wi++);
            for(unsigned u=0;u<n;u++){
                auto k=link.get(j+u*3);
                if(k==~0u||live.at(k)){cold[i]=1;break;}
            }
            j+=3*n;
        }
        req(wi==wide.size()&&j==link.v.size(),"arity");
        return cold;
    }
};
struct Layer{
    Arcs edge[3];vector<unsigned> plane;
};
constexpr int floorSize=1<<24; // x 9, y 8, observed movement tag 7
unsigned stamp(int x,int y,int q,Sky a){
    req(q<=L&&x>=4&&x<=421&&y>=6&&y<=248,"stamp fields");
    if(q==F)req(a.clk==0,"initial charge");
    if(q>F)req(a.clk>=1&&a.clk<=10,"clock");
    int k=q<=F?q:3+(q-U)*10+a.clk-1;
    if(q<=C&&a.mark)k+=73;
    return x+(y<<9)+(k<<17);
}
vector<unsigned> liveMask;
bool recordArcs=false;vector<Layer> dag;
Layer *here;int stage=0;
void hit(unsigned to){
    if(recordArcs)here->edge[stage].link.push_back(to);
}
bool permitted(int x,int y,int q,Sky a){
    return liveMask.empty()||liveMask[stamp(x,y,q,a)]==unsigned(day);
}
ofstream storeLens;ifstream readLens;
void selectDay(){
    if(liveMask.empty())return;
    unsigned n;readLens.read((char*)&n,4);
    req(n<8000000&&readLens.good(),"field");
    vector<unsigned> k(n);readLens.read((char*)k.data(),4*n);
    req(readLens.good(),"mask");
    for(unsigned u:k)liveMask.at(u)=day;
}
template<class T>void openDay(T& s){
    selectDay();if(!recordArcs)return;
    here=&dag[day];auto&v=here->plane;v.reserve(s.z.size());
    for(auto&z:s.z)v.push_back(stamp(X(z.id),Y(z.id),phase(z.id),z.a));
}
void cutDay(int t){if(recordArcs){stage=t;here->edge[stage].open();}}
void finishArcs(size_t end){
    if(!recordArcs)return;
    vector<char> yes(end);
    vector<vector<unsigned>> kept(stopAt+1);
    for(int t=stopAt;t>0;t--){
        auto &z=dag[t];
        int sizes[3];
        for(int j=2;j>=0;j--){
            yes=z.edge[j].back(yes);
            sizes[j]=count(yes.begin(),yes.end(),1);
        }
        req(yes.size()==z.plane.size(),"input");
        auto&v=kept[t-1];
        for(size_t i=0;i<yes.size();i++)if(yes[i])v.push_back(z.plane[i]);
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        cout<<"V "<<t-1<<" "<<yes.size()<<" "<<v.size()<<" "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<'\n';
        z=Layer{};
    }
    req(!yes.empty(),"origin");
    cout<<"root "<<count(yes.begin(),yes.end(),1)<<" "<<yes.size()<<endl;
    for(int t=1;t<=stopAt;t++){
        auto&v=kept[t];unsigned n=v.size();
        storeLens.write((char*)&n,4);storeLens.write((char*)v.data(),n*4);
    }
    req(storeLens.good(),"write");
}
struct Spot{K id;uint32_t prev;int score;Sky a;};
static_assert(sizeof(Spot)==64);
struct Tank{
    vector<Spot> z;
    vector<uint32_t> order;
    vector<uint32_t> head;
    int mask=0;
    Tank(){init(1<<13);}
    static uint64_t mix(K x){
        x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;x^=x>>31;return x;
    }
    void init(int n){
        req(n<=1<<26,"storage bound");
        head.assign(n,0);mask=n-1;order.clear();
        for(size_t j=0;j<z.size();j++){
            int i=mix(z[j].id)&mask;
            while(head[i])i=(i+1)&mask;
            head[i]=j+1;order.push_back(i);
        }
    }
    void wipe(){
        if(order.size()*24>head.size())fill(head.begin(),head.end(),0);
        else for(unsigned i:order)head[i]=0;
        order.clear();z.clear();
    }
    void put(K key,const Sky &a,unsigned prev){
        req(a.r>=-HI&&a.l>=-HI&&a.r<=HI&&a.l<=HI&&a.u>=-14400&&a.u<=14400&&a.d<=14400&&a.d>=-14400,"enclosure width");
        req(a.ax>=0&&a.bx>=0&&a.ay>=0&&a.by>=0&&a.ax<=Q&&a.bx<=Q&&a.ay<=Q&&a.by<=Q,"credit");
        req(a.i1+a.leg>0,"posture");
        if(z.size()*3>head.size()*2)init(head.size()*2);
        int i=mix(key)&mask;
        for(;head[i];i=(i+1)&mask){
            auto &b=z[head[i]-1];
            if(b.id==key){
                req(b.a.mark==a.mark&&(!dash(phase(key))||b.a.clk==a.clk),"projection");
                if(a.r+a.wr[0]/2+a.ay/10+a.u/10>b.score){
                    b.prev=prev;b.score=a.r+a.wr[0]/2+a.ay/10+a.u/10;
                }
                b.a.join(a);hit(head[i]-1);return;
            }
        }
        if(here)hit(z.size());
        z.push_back({key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a});
        head[i]=z.size();order.push_back(i);
    }
};

constexpr int levelId=6,exitWest=0,zone=0;
inline int boardAt(int x,int){
    if(x>=29&&x<=59)return 224;
    if(x>=109&&x<=123)return 112;
    if(x>=325&&x<=347)return 208;
    return 310;
}
inline bool lip(int x,int y){return boardAt(x,y)==y;}
inline bool overlay(int x,int y,int tall){int py=boardAt(x,y);return y>py&&y<py+5+(tall?11:6);}
inline bool bouncing(int,int){return false;}
struct Meta{
    bool in[2],floor,poison,can1[2],can3[2],can5[2];
    int snap,edge[2][2],side[2][2],nudge[2][2],drop[2];
    bool leap[2];
};
Meta rooms[2][H+4][W];
bool blank;
inline void use(Sky a){blank=a.kick>=128;}
bool solid[39][62];int room;
struct Spike{int x,y,w,h;};vector<Spike> spikes;
inline Meta &at(int x,int y){return rooms[blank][y][x];}
bool rock(int x,int y,int h=0){
    int h0=h?11:6;

    if((x>92&&x<116&&y>136&&y-h0<160)||
       (x>116&&x<148&&y>32&&y-h0<72)||
       (x>188&&x<220&&y>72&&y-h0<104))return true;
    for(int b=(y-h0+24)/8;b<=(y-1+24)/8;b++)
        for(int a=(x-4+24)/8;a<=(x+3+24)/8;a++)if(solid[b][a])return true;
    return false;
}
void make_board(ifstream &f){
    xcurve();
    int n;f>>n;spikes.resize(n);
    for(auto &p:spikes)f>>p.x>>p.y>>p.w>>p.h;
    for(auto &r:solid){string s;f>>s;req(s.size()==62,"row");for(int i=0;i<62;i++)r[i]=s[i]=='1';}
    for(bool b:{false,true})for(int y=0;y<=H;y++)for(int x=4;x<W-3;x++){
        blank=b;
        Meta &a=at(x,y);
        a.floor=rock(x,y+1)||lip(x,y);
        for(auto b:spikes)if(x+4>b.x&&x-4<b.x+b.w&&y==b.y+3)a.poison=true;
        for(int h=0;h<2;h++){
            a.in[h]=rock(x,y,h);
            for(int k:{0,1}){
                int d=k?1:-1;
                for(int u=1;u<=5;u++){
                    if(!a.in[h]&&rock(x+d*u,y,h)){
                        if(u==1)a.can1[k]=true;
                        if(u<=3)a.can3[k]=true;
                        a.can5[k]=true;
                    }
                    if(!a.in[h]&&rock(x,y-1,h)&&!a.nudge[h][k]&&!rock(x+d*u,y-1,h))a.nudge[h][k]=d*u;
                }
                int j=x;
                while(!rock(j+d,y,h)&&j+d>=4&&j+d<=W-4)j+=d;
                a.edge[h][k]=j;
                // Horizontal corner: only first adjacent legal height in an axis direction.
                if(!a.in[h]&&j==x)for(int i=1;i<=4&&!a.side[h][k];i++){
                    for(int v:{1,-1}){
                        if(!rock(x+d,y+v*i,h)&&rock(x+d,y+v*(i-1),h)){
                            a.side[h][k]=v*i;
                            break;
                        }
                    }
                }
                if(!a.in[h]&&a.floor){
                    for(int i=1;i<=4;i++)if(!rock(x+i*d,y+1))a.drop[k]=i;
                }
            }
        }
        for(int i=1;i<=3;i++)if(!a.snap&&(rock(x,y+i)||lip(x,y+i-1)))a.snap=1;
    }
}
void print(K id,Sky a){
    cout<<X(id)<<' '<<Y(id)<<' '<<phase(id)<<' '<<int(a.charged)<<' '
        <<int(a.clk)<<' '<<a.r<<' '<<a.l<<' '<<a.u<<' '<<a.d<<' '
        <<a.wr[0]<<' '<<a.wl[0]<<' '<<int(a.grace)<<' '<<int(a.attack)<<' '
        <<a.ax<<' '<<a.ay<<' '<<int(a.mark)<<' '<<int(a.jump)<<' '<<int(a.half);
}

Tank *src,*dst,firstTab,lastTab;
unsigned parent;int victory=-1;K finalKey;Sky finalA;
bool history=false;
vector<vector<uint64_t>> story;
int gauge[10];
void terminal(){hit(~0u);}
void early(int x,int y,int q,Sky a){
    terminal();
    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}
}

void census(int key,int x){gauge[key]=max(gauge[key],x);}
void settle(int x,int y,int q,Sky a){
    if(x>=421){early(x,y,q,a);return;}
    if(y>240)return;
    req(x>=12&&x<=420&&y>=12,"body");
    if(day<=5&&inlet==1){
        if(x<36||x>52)return;
        a.r=cl(a.r,240*XS);a.l=cl(a.l,240*XS);
        if(a.r+a.l<0)return;
        if(day==5)for(int i=0;i<4;i++){
            a.wr[i]=cl(a.wr[i],280*XS);a.wl[i]=cl(a.wl[i],280*XS);
        }
    }
    Meta &m=at(x,y);
    if(m.in[0])return;
    if(m.in[1])a.leg=0;
    if(!a.i1&&!a.leg)return;
    if(m.poison){if(a.u<=0)return;a.d=cl(a.d,0);}
    K key=address(x,y,q,a,0);
    if(false){
        terminal();
        if(victory<0){victory=parent;finalKey=key;finalA=a;}
        return;
    }
    if(!permitted(x,y,q,a))return;
    const int g=2920-y;
    census(0,x);
    if(x>=100)census(1,g-2679);
    if(x>=165)census(2,x);
    if(x>=221&&g<=2730)census(3,x);
    if(x>=330)census(4,g-2679);
    if(x>=221&&g<2747)census(5,max(int(a.r),int(a.wr[0])));
    if(x>=92&&x<=116&&g>=2750)census(6,g-2679);
    if(x>=188&&x<=220&&g>=2806)census(7,g-2679);
    if(x>=225&&g<=2746&&a.charged)census(8,x);
    if(x>=182&&x<=224)census(9,max(int(a.r),int(a.wr[0])));
    trans[2]++;
    dst->put(key,a,parent);
}
// Maximal integer step from each one-sided interval, credits already enclose 1/2.
void emit(int x,int y,int q,Sky a){
    if(bouncing(x,y)&&a.d>=0){
        // Optional when testing by the larger collision body.  On a real
        // spring, Speed.X is 0, but unspent dash markers and retention
        // can survive.  Do not propagate a dash label after SuperBounce.
        Sky b=a;b.vx(0);b.vy(185*YS);b.nojump();b.kick=11;
        b.grace=b.attack=b.extra=b.i2=b.refund=0;b.charged=1;b.freeY();b.either();
        for(int t=137;t<=139;t++)settle(x,t,N,b);
    }
    settle(x,y,q,a);
}

int down(int v){return v>=0?v/Q:-((-v+Q-1)/Q);}
void land(int x,int f,int q,Sky p,int n,int h){
    auto &a=at(x,f);
    Sky s=p;
    s.choose(h);
    s.zeroY();
    if(n>0){
        // The next pixel was blocked. Only the first opening per sign is eligible.
        for(int k:{0,1})if(int d=a.nudge[h][k]){
            if(abs(d)==5&&!dash(q)&&!s.attack&&!s.extra&&!s.i2)continue;
            if((k?s.r:s.l)<-1)continue;
            emit(x+d,f-1,q,s);
        }
        s.attack=s.extra=s.i2=0;
        if(q==U)q=T;
        if(q==B)q=L;
    }else{
        if(dash(q)&&q!=F){
            for(int k:{0,1})if(a.drop[k]){
                if((k?s.r:s.l)<-1)continue;
                Sky m=s;m.freeX();
                for(int j=1;j<=a.drop[k];j++){
                    int z=x+(k?j:-j);
                    if(at(z,f).in[h])break;
                    if(!at(z,f+1).in[h]&&!lip(z,f))emit(z,f+1,q,m);
                    else emit(z,f,q,m);
                }
            }
        }
        if(s.mark){
            s.r=mul(s.r);s.l=mul(s.l);s.mark=0;s.shortOnly();
            if(q==S)q=R;
        }
        s.attack=s.extra=s.i2=0;
    }
    s.vy(0);
    emit(x,f,q,s);
}
void vertical(int x,int f,int q,Sky a){
    use(a);
    int up=a.ay+a.u+1,dn=a.by+a.d+1;
    int lo=-down(dn),hi=down(up);
    int z0=f,z1=f;
    int small=!a.i1;
    while(f-z0<hi&&!at(x,z0-1).in[small])z0--;
    while(f-z1>lo&&!at(x,z1+1).in[small]&&!lip(x,z1))z1++;
    for(int n=max(lo,f-z1);n<=min(hi,f-z0);n++){
        Sky w=a;
        w.ay=cl(up-Q*n,Q);w.by=cl(dn+Q*n,Q);
        w.u=cl(w.u,Q*(n+1)+1);w.d=cl(w.d,Q*(1-n)+1);
        if(n<0)w.u=cl(w.u,0);
        if(n>0)w.d=cl(w.d,0);
        emit(x,f-n,q,w);
    }
    for(int h=small;h<=int(a.leg);h++){
        if(hi>0){
            int i=f;
            while(f-i<hi&&!at(x,i-1).in[h])i--;
            if(f-i<hi)land(x,i,q,a,1,h);
        }
        if(lo<0){
            int i=f;
            while(f-i>lo&&!at(x,i+1).in[h]&&!lip(x,i))i++;
            if(f-i>lo)land(x,i,q,a,-1,h);
        }
    }
}
void swept(int x,int y,int q,Sky a){
    trans[1]++;
    if(x>=421){early(x,y,q,a);return;}
    if(x<10)return;
    lastTab.put(address(x,y,q,a,2),a,parent);
}
void side(int x,int y,int q,int s,Sky a){
    a.zeroX();auto&t=at(x,y);
    // A real obstruction can make the returned deposit; exact free steps cannot.
    if(a.leg&&!t.in[1]&&rock(x+s,y,1)&&!rock(x+s,y)&&dash(q)&&a.ground){
        Sky w=a;w.shortOnly();swept(x,y,q,w);
    }
    if(dash(q)&&q!=F&&a.u>=0&&a.d>=0){
        for(int h=0;h<=1;h++)if(a.allows(h)&&!t.in[h]&&rock(x+s,y,h)){
            for(int v:{1,-1})for(int j=1;j<=4;j++){
                int b=y+j*v;
                if(rock(x+s,b,h)||!rock(x+s,b-v,h))continue;
                int i=y;
                while(i!=b&&!at(x,i+v).in[h]&&!(v>0&&lip(x,i)))i+=v;
                Sky w=a;w.zap();w.vy(0);w.choose(h);
                if(i!=b)w.zeroY();
                int xp=at(x+s,i).in[h]?x:x+s;
                swept(xp,i,q,w);
            }
        }
    }
    a.save(s);a.vx(0);a.attack=a.extra=a.i2=0;
    swept(x,y,q,a);
}
void horizontal(int x,int y,int q,Sky a){
    use(a);
    auto& p=at(x,y);
    if(q==F||belted(q)){swept(x,y,q,a);return;}
    int pos=a.ax+delta(a.r),neg=a.bx+delta(a.l);
    int lo=-down(neg),hi=down(pos);
    int h0=!a.i1;
    if(x+hi>=421&&p.edge[h0][1]>=421)early(421,y,q,a);
    for(int j=max(x+lo,p.edge[h0][0]);j<=min({421,x+hi,p.edge[h0][1]});j++){
        int d=j-x;
        Sky b=a;
        if(j<p.edge[1][0]||j>p.edge[1][1])b.leg=0;
        b.ax=cl(pos-d*Q,Q);b.bx=cl(neg+d*Q,Q);
        b.r=horiz(b.r,d);b.l=horiz(b.l,-d);
        if(d<0)b.r=cl(b.r,0);
        if(d>0)b.l=cl(b.l,0);
        // Free move, exact sign nonzero even if the interval end
        // rounds to zero. Do not offer opposite big loans for use.
        if((mode&8192)&&d&&!a.refund){
            b.drop(d<0?1:-1);
        }else if((mode&64)&&d&&day>4&&(levelId!=2||j<104||j>136)){
            auto ww=d<0?b.wr:b.wl;
            for(int k=0;k<4;k++)ww[k]=cl(ww[k],abs(d)>6?0:170*XS);
        }
        swept(j,y,q,b);
    }
    for(int k:{0,1}){
        for(int h=h0;h<=int(a.leg);h++){
            int b=p.edge[h][k];
            if(h&&a.i1&&b==p.edge[0][k])continue;
            if(k?b>=x+hi:b<=x+lo)continue;
            if(b<10)continue;
            if(b>=421){early(421,y,q,a);continue;}
            Sky v=a;
            if(day>4&&abs(b-x)>6)v.drop(k?-1:1);
            if(p.edge[0][k]!=p.edge[1][k])v.choose(h);
            if(k)v.l=cl(v.l,0);else v.r=cl(v.r,0);
            side(b,y,q,k?1:-1,v);
        }
    }
}
void pose(int x,int f,int q,Sky a){
    if(min(f,zone)>EV+1+4*(stopAt-day+1)||at(x,f).in[0])return;
    if(at(x,f).in[1])a.leg=0;
    else if(a.d>0&&!a.ground)a.leg=1;
    if(!a.i1&&!a.leg)return;
    firstTab.put(address(x,f,q,a,1),a,parent);
}
void settleSnap(int x,int f,int q,Sky a){
    if(x>=421){early(x,f,q,a);return;}
    trans[0]++;
    pose(x,f,q,a);
    if((q==F||a.extra||q==R)&&!a.ground&&at(x,f).snap){
        for(int h=0;h<=int(!at(x,f).in[1]);h++)if(a.allows(h)){
            int y=f;
            while(y<f+3&&!at(x,y+1).in[h]&&!lip(x,y))y++;
            Sky b=a;b.choose(h);
            if(y!=f+3)b.zeroY();
            pose(x,y,q,b);
        }
    }
}

void prepare(int x,int f,int q,Sky a){
    if(a.ground||a.u<0||!overlay(x,f,1)){
        settleSnap(x,f,q,a);return;
    }
    // If climbing up is not certain, explicitly allow a frame without drift.
    if(q==C)settleSnap(x,f,q,a);
    for(int h=0;h<=1;h++)if(a.allows(h)){
        Sky m=a;m.choose(h);
        if(!overlay(x,f,h)){
            settleSnap(x,f,q,m);continue;
        }
        if(a.d>0){
            Sky r=m;r.u=min(int(a.u),0);settleSnap(x,f,q,r);
        }
        m.d=min(0,int(a.d));
        for(int rise:{0,1}){
            int up=m.ay+2401-Q*rise,dn=m.by-2399+Q*rise;
            if(up<0||dn<0)continue;
            Sky s=m;s.ay=cl(up,Q);s.by=cl(dn,Q);
            if(rise&&rock(x,f-1,h)){
                s.zeroY();settleSnap(x,f,q,s);
            }else settleSnap(x,f-rise,q,s);
        }
    }
}

// Unknown directional input is an interval; chronology and surface predicates
// are applied before joining alternatives.
int friction(int v,bool floor){
    return floor?xslope[HI+v].floor:xslope[HI+v].air;
}
void after(int x,int y,Sky p,int i,bool fromGrip=false){
    p.attack=p.extra=p.i2=p.grace=0;p.refund=fromGrip?12:0;p.nojump();
    if(i==0){p.jump=11;p.vy(105*YS);}
    if(i==1){p.half=11;p.vy(3150);p.tall();}
    if(i==2){p.high=14;p.vy(160*YS);p.tall();}
    prepare(x,y,N,p);
}
void airborne(int x,int y,Sky p){
    // This room has no wind, water, or vertical LiftBoost.
    Sky b=p;b.nojump();
    if(!b.ground){
        // Approach, including weak gravity on a held apex and optional wall slide.
        b.u=max(min(-20*YS+1,int(p.u)+901),int(p.u)-899);
        if(p.u>=-2401&&p.d>=-2401)b.u=max(int(b.u),min(2401,int(p.u))-449);
        b.d=min(240*YS,int(p.d)+901);
    }
    if(p.jump||p.high||p.half||(p.kick&127)){
        for(int n:{105*YS,160*YS,3150,185*YS}){
            int count=n==105*YS?p.jump:n==160*YS?p.high:n==3150?p.half:(p.kick&127);
            if(!count)continue;
            Sky c=b;c.u=max(int(b.u),n);c.d=min(int(b.d),-n);
            (n==105*YS?c.jump:n==160*YS?c.high:n==3150?c.half:c.kick)=count-1;
            c.kick|=p.kick&128;
            prepare(x,y,N,c);
        }
    }
    prepare(x,y,N,b);
}
void groundedClimb(int x,int y,Sky v){
    Sky s=v;s.vx(0);s.zap();s.ageJump();
    s.u=45*YS+2;s.d=80*YS+1;
    auto &t=at(x,y);
    if(t.can1[0]||t.can1[1])prepare(x,y,C,s);
    prepare(x,y,N,s);
    // A hop does not erase a stronger previous vertical lease.
    s.u=120*YS;s.d=-120*YS;s.reverse(100*XS);s.hop=1;
    prepare(x,y,N,s);
}
void normal(int x,int y,Sky a,int q,bool grace){
    auto &cell=at(x,y);
    if(a.charged&&a.clk==12){
        Sky w=a;w.attack=w.i2=0;w.extra=18;w.clk=w.charged=w.refund=w.hop=w.mark=0;
        w.ageJump();w.either();
        w.vy(0);w.zap();prepare(x,y,F,w);
    }
    // Release and climb. If Climb has lost its wall then a no-grab jump
    // can still fire; a full rider cannot accelerate in this chamber.
    if(q==C){
        groundedClimb(x,y,a);
        a.fresh(130*XS);a.zap();a.leg=1;
        after(x,y,a,0,true);
        return;
    }
    if(a.d>=0&&a.leg){
        for(int i=0;i<=2;i++){
            if(rock(x,y-i,1))break;
            for(int k:{0,1}){
                int d=k?1:-1;
                if(!rock(x+d*2,y-i,1))continue;
                int pos=x;while(pos!=x+2*d&&!rock(pos+d,y-i,1))pos+=d;
                if(rock(pos,y-i,1))continue;
                Sky w=a;w.vx(0);w.u=0;w.d=min(48*YS+1,(a.d+4)/5+int(a.d>0));
                w.tall();w.ageJump();w.zap();w.refund=w.hop=0;
                prepare(pos,y-i,C,w);
            }
        }
    }
    Sky b=a;
    b.l=friction(a.l,a.ground);b.r=friction(a.r,a.ground);
    if(a.ground){
        b.i1=1;
        if(!cell.in[1])b.leg=1;
        else if(a.r>=0&&a.l>=0)b.freeX();
    }else if(a.d>=0&&(cell.can1[0]||cell.can1[1])&&!cell.in[1])b.leg=1;
    airborne(x,y,b);
    if(grace){
        Sky z=b;
        z.l=add(b.l,240);z.r=add(b.r,240);
        after(x,y,z,0);
    }
    if(!cell.in[1]&&!a.ground)for(int k:{0,1}){
        int sign=k?-1:1;
        bool acc=a.attack&&cell.can5[k];
        bool shortWall=b.i1&&(rock(x-3*sign,y)||(acc&&rock(x-5*sign,y)));
        if(!b.leg&&!shortWall)continue;
        if(acc){
            Sky z=a;z.vx(sign*170*XS);z.zap();
            after(x,y,z,2);
        }
        if(!cell.can3[k]&&!acc)continue;
        Sky z=b;
        z.vx(sign*130*XS);z.tall();after(x,y,z,0);
        // A neutral CJ creates a possible refund, but consumes no +40.
        z=b;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
        z.r=xslope[HI+a.r].quiet;z.l=xslope[HI+a.l].quiet;
        z.vy(105*YS);z.jump=11;
        prepare(x,y,N,z);
        z=b;z.i1=shortWall;
        if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
        else {z.l=add(z.l,240);z.r=add(z.r,-240);}
        after(x,y,z,0);
    }
    if(a.ground&&cell.in[1]&&a.r>=0&&a.l>=0){
        for(int d:{-1,1}){
            bool clear=false;
            for(int i=1;i<=4;i++)clear|=!rock(x+i*d,y,1);
            if(clear&&!rock(x+d,y)){
                Sky w=a;w.freeX();w.fresh(170*XS);w.either();
                airborne(x+d,y,w);after(x+d,y,w,0);
            }
        }
    }
}
void inDash(int x,int y,Sky a,int q,bool grace){
    auto &t=at(x,y);
    // DashUpdate precedes this tick's coroutine; a request can be
    // cancelled even prior to receiving its first full velocity.
    Sky active=a;
    if(q==F)active.vx(0);
    if(!t.in[1]){
        if((q==F||q==R)&&grace){
            Sky z=active;z.tall();
            for(int s:{1,-1}){
                if(active.leg){z.vx(s*260*XS);after(x,y,z,0);}
                if(active.i1){z.vx(s*325*XS);after(x,y,z,1);}
            }
        }
        for(int k:{0,1}){
            int sign=k?-1:1;
            if(belted(q)){
                if(t.can5[k]&&(active.leg||rock(x-sign*5,y))){
                    Sky z=a;z.zap();z.vx(sign*170*XS);
                    after(x,y,z,2);
                }
                continue;
            }
            bool shortWall=active.i1&&rock(x-sign*3,y);
            if(!t.can3[k]||(!active.leg&&!shortWall))continue;
            Sky z=active;z.tall();z.vx(sign*130*XS);
            after(x,y,z,0);
            z=active;z.i1=shortWall;z.refund=12;z.grace=z.attack=z.extra=z.i2=0;z.nojump();
            z.vy(105*YS);z.jump=11;
            prepare(x,y,N,z);
            z=active;z.i1=shortWall;
            if(k){z.r=add(z.r,240);z.l=add(z.l,-240);}
            else {z.l=add(z.l,240);z.r=add(z.r,-240);}
            after(x,y,z,0);
        }
    }
    a.ageJump();
    if(q==F){
        // Direction is freely selectable. No holdable or dream actions.
        Sky z=a;z.vx(0);z.vy(240*YS);z.attack=17;z.extra=0;
        prepare(x,y,U,z);
        z.vy(-240*YS);z.attack=0;z.i2=17;prepare(x,y,D,z);
        for(int sign:{1,-1}){
            int mx=sign>0?a.r:a.l;
            auto speed=[&](Sky& h,int upper,int lower){
                if(sign>0){h.r=upper;h.l=-lower;}
                else {h.l=upper;h.r=-lower;}
            };
            Sky v=a;v.extra=v.attack=0;v.i2=17;
            speed(v,max(1019,mx),1018);
            v.u=10183;v.d=-10182;prepare(x,y,B,v);
            v.u=-10182;v.d=10183;v.mark=1;
            if(!v.ground)prepare(x,y,S,v);
            v.vy(0);v.mark=v.i2=0;v.extra=17;
            if(v.ground){
                speed(v,mul(max(1019,mx)),1221);
                Sky g=v;g.shortOnly();prepare(x,y,R,g);
            }
            speed(v,max(1440,mx),1440);
            prepare(x,y,R,v);
        }
        return;
    }
    if(a.clk<11){
        prepare(x,y,q,a);
        return;
    }
    if(belted(q)){a.vx(0);a.vy(120*YS);}
    if(q==B||q==L){
        a.r=679;a.l=-678;a.u=5092;a.d=-5091;
        prepare(x,y,N,a);swap(a.r,a.l);
    }
    if(q==R){
        a.vx(160*XS);a.vy(0);prepare(x,y,N,a);a.vx(-160*XS);
    }
    prepare(x,y,N,a);
}
uint8_t dec(int n){return n?uint8_t(n-1):0;}
void bank(int x,int y,int q,Sky b){
    use(b);
    auto &t=at(x,y);
    if(b.refund)b.reverse(130*XS);
    b.refund=dec(b.refund);
    for(int s:{-1,1}){
        int16_t& val=s==1?b.r:b.l;
        int16_t *w=s==1?b.wr:b.wl;
        if(val<0){b.drop(s);continue;}
        if(w[0]&&!rock(x+s,y,!b.i1)){
            val=max(val,w[0]);
            int16_t& opp=s==1?b.l:b.r;
            opp=max<int>(0,opp);
        }
        if(t.can1[s==1]&&(b.leg||rock(x+s,y))){
            for(int k=0;k<3;k++)w[k]=w[k+1];
            w[3]=0;
        }else b.drop(s);
    }
    if(b.hop){
        b.reverse(100*XS);
        if(!t.can1[0]&&!t.can1[1])b.hop=0;
    }
    b.clk=min(12,b.clk+1);
    b.attack=dec(b.attack);b.extra=dec(b.extra);b.i2=dec(b.i2);
    for(int gr=0;gr<=1;gr++){
        Sky a=b;
        if(gr){
            if(!t.floor||a.d<0||t.poison)continue;
            a.u=min<int>(a.u,0);a.ground=1;a.grace=5;
            if(!t.poison&&b.clk>=6)a.charged=1;
        }else{
            if(t.floor&&a.u<=0)continue;
            a.ground=0;a.grace=dec(b.grace);
        }
        bool grace=gr||b.grace;
        if(dash(q)){
            // DashUpdate aligns BEFORE checking super/wall taps or changing angle.
            int py=boardAt(x,y);
            if((q==F||q==R)&&y>py&&y<=py+6){
                inDash(x,py,a,q,grace);
            }else inDash(x,y,a,q,grace);
        }else normal(x,y,a,q,grace);
    }
}

void drive(){
    fill(begin(gauge),end(gauge),0);
    firstTab.wipe();lastTab.wipe();dst->wipe();
    openDay(*src);
    for(unsigned i=0;i<src->z.size();i++){
        cutDay(0);
        auto &z=src->z[i];K k=z.id;
        parent=i;inlet=k>>63;bank(X(k),Y(k),phase(k),z.a);
    }
    cutDay(0);
    for(auto &z:firstTab.z){
        cutDay(1);
        K k=z.id;parent=z.prev;inlet=k>>63;
        horizontal(X(k),Y(k),phase(k),z.a);
    }
    cutDay(1);
    for(auto &z:lastTab.z){
        cutDay(2);
        K k=z.id;parent=z.prev;inlet=k>>63;
        vertical(X(k),Y(k),phase(k),z.a);
    }
    cutDay(2);
    if(recordArcs)for(auto &z:here->edge)z.seal();
}
void record(){
    vector<uint64_t> h;h.reserve(src->z.size());
    for(auto &z:src->z)h.push_back(((K)z.prev<<32)|(z.id&0xffffffff));
    story.push_back(move(h));
}
void goal(){
    cout<<"Goal "<<day<<" ";print(finalKey,finalA);cout<<endl;
    if(!history)return;
    unsigned j=victory;
    for(int k=day-1;k>=0;k--){
        uint64_t i=story[k].at(j);
        cout<<"s "<<k<<' '<<X(i)<<' '<<Y(i)<<' '<<phase(i)<<' '<<(i>>21&1)<<' '<<(i>>22&15)<<' '<<(i>>26&63)<<'\n';
        j=i>>32;
    }
}

constexpr char entryType='M';
void launch(){
    blank=false;
    for(int i=0;i<3;i++)if(3&(1<<i))for(int x=36;x<=52;x++){
        Sky a{};a.either();a.charged=1;a.zeroX();a.zeroY();
        if(i==2){
            if(x!=40)continue;
            a.clk=12;
            src->put(address(40,224,N,a,0),a,0);continue;
        }
        a.vx(0);a.vy(105*YS);a.jump=12;
        if(i==1)for(int j=0;j<4;j++){
            if(x>=49)a.wr[j]=HI;
            if(x<=39)a.wl[j]=HI;
        }
        a.attack=i==0?18:0;
        a.extra=a.i2=18;a.hop=1;a.refund=12;
        req(!rock(x,235),"aperture");
        inlet=i;
        for(int t:{0,1}){
            a.mark=t;src->put(address(x,235,N,a,0),a,0);
        }
    }
}
#ifndef PROFILE
int main(int argc,char **argv){
    req(argc>=4,"arg");ifstream f(argv[1]);make_board(f);
    stopAt=atoi(argv[2]);mode=atoi(argv[3]);history=argc>4&&atoi(argv[4]);
    req(stopAt>1&&stopAt<=200,"time");
    Tank u,v;src=&u;dst=&v;launch();
    if(argc>5&&string(argv[5])!="-"){
        storeLens.open(argv[5],ios::binary);
        recordArcs=true;dag.resize(stopAt+1);
        req(!history&&storeLens.good(),"create lens");
    }
    if(argc>6&&string(argv[6])!="-"){
        readLens.open(argv[6],ios::binary);req(readLens.good(),"input lens");
        liveMask.resize(floorSize);
    }
    for(day=1;day<=stopAt;day++){
        if(history)record();
        drive();
        cout<<day<<' '<<src->z.size()<<' '<<firstTab.z.size()<<' '<<lastTab.z.size()<<' '<<dst->z.size()<<' ';
        for(auto j:gauge)cout<<j<<' ';
        for(auto j:trans)cout<<j<<' ';
        cout<<endl;
        if(victory>=0){goal();if(!recordArcs)return 0;victory=-1;}
        if(dst->z.empty()&&!recordArcs)break;
        swap(src,dst);
    }
    if(recordArcs)finishArcs(src->z.size());
    else cout<<"excluded "<<stopAt<<endl;
}
#endif
~~~~~~

<a id="src-plumb-lean"></a>
## Plumb.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
namespace Harp

-- The inspection direction is forwards. A juncture is an abstract
-- stage vertex, including the day. These lemmas do not assume that the
-- boxes at two vertices have identical completions.
inductive Trace {V : Type} (step : V → V → Prop) : V → V → Prop where
| one (x : V) : Trace step x x
| cons {x y z : V} : step x y → Trace step y z → Trace step x z

theorem follows {V : Type} {step : V → V → Prop} {x z : V}
    {red : V → Prop} (p : Trace step x z)
    (keep : ∀ ⦃a b⦄, step a b → red a → red b) :
    red x → red z := by
  induction p with
  | one => exact id
  | cons h _ ih => exact fun a => ih (keep h a)

theorem necessary {V T : Type} {step : V → V → Prop} {x z : V}
    {red finish checkpoint : V → Prop} {ok : T → Prop} {token : V → T}
    (dye : ∀ a, checkpoint a → ¬ ok (token a) → red a)
    (carry : ∀ ⦃a b⦄, step a b → red a → red b)
    (law : ∀ a, finish a → ¬ red a) (p : Trace step x z)
    (cut : checkpoint x) (exit : finish z) : ok (token x) := by
  apply Classical.byContradiction
  intro h
  exact law z exit (follows p carry (dye x cut h))

theorem intersection {T V : Type} {q : T} {ok : T → Prop}
    {step : V → V → Prop} {red finish checkpoint : V → Prop} {token : V → T}
    (dye : ∀ a, checkpoint a → ¬ ok (token a) → red a)
    (carry : ∀ ⦃a b⦄, step a b → red a → red b)
    (law : ∀ a, finish a → ¬ red a)
    (lift : ∃ x z, token x = q ∧ Trace step x z ∧ checkpoint x ∧ finish z) :
    ok q := by
  obtain ⟨x,z,e,h,c,g⟩ := lift
  rw [← e]
  exact necessary dye carry law h c g

-- A raw state need not have a unique representative.
theorem simulate {V S : Type} {arc : V → V → Prop} {next : S → S → Prop}
    {covered : S → V → Prop}
    (motion : ∀ ⦃a b v⦄, next a b → covered a v → ∃ w, arc v w ∧ covered b w)
    {x z : S} (p : Trace next x z) :
    ∀ v, covered x v → ∃ w, Trace arc v w ∧ covered z w := by
  induction p with
  | one => exact fun v hv => ⟨v,.one v,hv⟩
  | cons h _ ih =>
    intro v hv
    obtain ⟨j,d,r⟩ := motion h hv
    obtain ⟨w,t,e⟩ := ih j r
    exact ⟨w,.cons d t,e⟩

theorem atMostMin {a b x : Nat} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ min a b := by omega

-- Sensor time is an index between player updates. Detection is a call,
-- not the first decrement.
def phase (d : Nat) := min 30 (d-8)
theorem schedule (r d : Nat) : min 30 (r+d-(r+1+6+1)) = phase d := by
  unfold phase; omega
theorem later (d : Nat) : phase d ≤ phase (d+1) ∧ phase (d+1) ≤ phase d + 1 := by
  unfold phase; omega
theorem first (d : Nat) (h : d ≤ 8) : phase d = 0 := by unfold phase; omega
theorem noReturnThreat (j t d : Nat) (r : t ≤ j+77)
    (back : 68 ≤ d) : t - (j+d-1) < 11 := by omega

-- The last westbound slit is below g=2619, before the eligible motion;
-- the lower shaft is crossed elsewhere. Distinguish the two speed caps.
theorem finalCold (n : Nat) (h : 2674000 ≤ 2619000 + 4001*n) : 14 ≤ n := by omega
theorem finalWarm (n : Nat) (h : 2674 ≤ 2618+5*n) : 12 ≤ n := by omega
theorem finalWarmLoose (n : Nat) (h : 2674 ≤ 2619+5*n) : 11 ≤ n := by omega
theorem coldRidge (i j n : Nat) (ridge : i ≤ j) (order : j ≤ n)
    (h : 2674000 ≤ 2619000+4001*(n-j+1)) : i+13 ≤ n := by omega
theorem warmRidge (i j n : Nat) (ridge : i ≤ j) (order : j ≤ n)
    (h : 2674 ≤ 2619+5*(n-j+1)) : i+10 ≤ n := by omega
theorem afterSensor (i j n : Nat) (ridge : i ≤ j) (order : j ≤ n)
    (before : i ≤ 8 → 2616 ≤ 2561+6*i)
    (h : 2674 ≤ 2619+5*(n-j+1)) : 19 ≤ n := by
  have q := warmRidge i j n ridge order h
  omega
theorem armCeiling (r n T : Nat) (cost : 19 ≤ n) (limit : r+n ≤ T) :
    r ≤ T-19 := by omega
theorem horizon (n g goal : Nat) (days : n ≤ 200)
    (reach : goal*1000 ≤ g*1000+1000+n*4001) :
    goal ≤ g+3+n*4 := by omega

def steps (u : Nat) : Nat → Nat
| 0 => 0
| n+1 => steps u n + (2*u+492*(n+1))
theorem line (n u : Nat) : steps u n = n*(2*u+246*(n+1)) := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps, ih, Nat.succ_mul]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
               Nat.mul_left_comm, Nat.mul_comm]
    omega
theorem span (D n k u : Nat)
    (m : D*72000 ≤ (8*n)*72000 + k*steps u n) :
    (D-8*n)*72000 ≤ k*n*(2*u+246*(n+1)) := by
  rw [line, ← Nat.mul_assoc] at m
  rw [Nat.sub_mul]
  omega

-- The four terminal sinks and the clock interval covers are the finite
-- computational obligations. None of them uses an attained upper speed.
theorem activationA (d : Nat) (cap : d ≤ 128)
    (trip : ∃ r, 51 ≤ r ∧ r+19 ≤ d ∧
      (r ≤ 56 → 78 ≤ d-r) ∧ (57 ≤ r ∧ r ≤ 62 → 72 ≤ d-r) ∧
      (63 ≤ r ∧ r ≤ 109 → 66 ≤ d-r)) : False := by
  obtain ⟨r,a,b,c,f,g⟩ := trip
  omega
theorem activationB (d : Nat) (cap : d ≤ 102)
    (trip : ∃ r, 53 ≤ r ∧ r+19 ≤ d ∧ (r ≤ 83 → 50 ≤ d-r)) : False := by
  obtain ⟨r,a,b,c⟩ := trip
  omega
theorem zones {r s lo hi : Nat} (a : lo ≤ r) (b : r ≤ hi)
    (off : 70 ≤ r+s) : 70 ≤ hi+s ∧ lo+s ≤ r+s := by omega
theorem priceA (n : Nat) (unmoved : 129 ≤ n ∨
    (∃ r, 51 ≤ r ∧ r+19 ≤ n ∧
      (r ≤ 56 → 78 ≤ n-r) ∧ (57 ≤ r ∧ r ≤ 62 → 72 ≤ n-r) ∧
      (63 ≤ r ∧ r ≤ 109 → 66 ≤ n-r))) : 129 ≤ n := by
  rcases unmoved with x|h
  · exact x
  · by_cases u : n ≤ 128
    · exact False.elim (activationA n u h)
    · omega
theorem priceB (n fee : Nat) (charge : 26 ≤ fee)
    (unmoved : 103 ≤ n ∨ (∃ r, 53 ≤ r ∧ r+19 ≤ n ∧ (r ≤ 83 → 50 ≤ n-r))) :
    129 ≤ n + fee := by
  rcases unmoved with x|h
  · omega
  · by_cases u : n ≤ 102
    · exact False.elim (activationB n u h)
    · omega

theorem twoEdges (a b : Nat) (wide : 31 ≤ b) (fresh : a < 18 → 86 ≤ b) :
    129 ≤ a+80+b := by omega
theorem manyEdges (edges b : Nat) (h : 3 ≤ edges) (wide : 31 ≤ b) :
    142 ≤ edges*37+b := by omega
theorem core (j k m : Nat) (a : 129 ≤ j) (b : 237 ≤ k) (c : 47 ≤ m) :
    453 ≤ j+40+k+m := by omega
theorem aggregate (p t : Nat) (a : 1549 ≤ p) (b : 829 ≤ t) : 2378 ≤ p+t := by omega
theorem west (p t : Nat) (a : 1549 ≤ p) (b : 911 ≤ t) : 2460 ≤ p+t := by omega

def prices (one two script amount : Nat) : List Nat :=
  [one + amount,one + 549,one + 654,two + amount,two + 475,two + 654,script]
def eastList := prices 376 575 1032 453
def westList := prices 458 511 968 453
theorem eastCheck : (eastList.all fun t => decide (829 ≤ t)) = true := by decide
theorem westCheck : (westList.all fun t => decide (911 ≤ t)) = true := by decide
theorem clockCheck : 2378*17 = 40426 ∧ 2460*17 = 41820 ∧ 2887-2378 = 509 := by decide
~~~~~~

<a id="src-verify-harp-py"></a>
## verify_harp.py

[回到本节](README.md)

~~~~~~python
"""Acceptance of Harp. No live bridge action. '--full' recomputes all eleven transfer jobs."""
from harp_map import *
checksH=baseKeys+list(WAVES)
def runJobH(k):
    return baseCheckH(k) if k in baseKeys else waveH(k)
def readPassH(k):
    data=read(BASEH/(k+'.entry.json'))
    f=BASEH/(k+'.out')
    if k in WIRE:
        o,n=WIRE[k];mode=64
        src=spoolH(o);use=[k]
    elif k in baseKeys:
        _,tag,mode,kind,prev=next(q for q in STATIC if q[0]==k)
        n=128 if k[0]=='S'else 102
        src=shapeH(genesisH('all'if k[0]=='S'else 'reset',False),kind)
        use=[z for z in (k,prev) if z in SUPPORT]
    else:
        fam,l,r,mode,kind=WAVES[k]
        src=synchronizeH(l,r,kind)
        n=(128 if fam=='XA'else 102)-l;use=[fam]
    cc=redH(src)
    need(sh(f)==data['output']and data['source']==digestH(cc.encode())==sh(BASEH/(k+'.cpp')),k+' source')
    need((data['stage'],data['n'],data['mode'])==(k,n,mode)and sorted(data['using'])==sorted(use),'header')
    a=f.read_text().splitlines()
    rows=stripH(k,'\n'.join(a))
    need(len(rows)==n and all(b[1]==c[4]for c,b in zip(rows,rows[1:])),'chain '+k)
    if k in WIRE or k in baseKeys:need(rows[0][1]==(1 if k in ('B0','XB')else 68),'initial')
    else:need(a[0].startswith('Seeds ')and int(a[0].split()[2])==rows[0][1],'pressure')
    count=dict(zip(a[-1].split()[::2],map(int,a[-1].split()[1::2]),strict=True))
    need(count==data['audit']and count['Cleared']>=sum(rows[-1][15:18]) and
         bool(count['terminal'])==bool(count['red'])==(k in SUPPORT),'proof role')
    for q in use:
        need(sh(BASEH/(q+'.gz'))==data['using'][q][2],'support sha')
    return data
def sizesH(entries):
    p={}
    for key in sorted(SUPPORT|set(WIRE)):
        f=BASEH/(key+'.gz')
        raw=gzip.decompress(f.read_bytes())
        need(entries[key]['using'][key][:2]==[len(raw),digestH(raw)],'deposit')
        if key in SUPPORT:
            n=list(pagesH(raw))
            totals=sum(x for x,_,_ in n)
            need(len(n)==128 and totals==entries[key]['audit']['support'],'payments')
            p[key]=dict(count=totals,x116=n[115][0],lastNonempty=max(i for i,(x,_,_)in enumerate(n,1)if x))
            continue
        count=collections.Counter();slot=collections.defaultdict(lambda:[0,0,0,0,0])
        X=collections.Counter()
        for t,k,*v in formH.iter_unpack(raw):
            x=k&511;y=(k>>9)&255;q=k>>17&15
            need(k>>61&1==0 and 324<=x<=340 and (y==136 and x>324 or x==324 and 137<=y<=178),'activation position')
            need((q<=1 or q==2 and v[16]==0 or 3<=q<=9 and 1<=v[16]<=10)and int(v[28]>=128)==(k>>62&1),'activation signature')
            count[t]+=1
            ids=[(h,l,r)for h,(g,l,r,_,_)in WAVES.items() if g==key and l<=t<=r]
            need(len(ids)==1,'cover')
            h,l,r=ids[0]
            u=slot[h]
            u[0]+=1;u[1]=max(u[1],XX+x);u[2]=max(u[2],YY-y)
            u[3]=max(u[3],max(v[1],v[12]));u[4]+=v[26]
            if v[26]:X[t]+=1
        paid=stripH(key,(BASEH/(key+'.out')).read_text())
        cap=128 if key=='XA'else 102
        need([z[18]for z in paid]==[count[t]for t in range(1,cap-18)]and len(paid)==cap-19,'feed count')
        need(set(count)==set(range(51 if key=='XA'else 53,cap-18)),'no timing hole')
        for h,(src,lo,hi,mode,z) in WAVES.items():
            if src!=key:continue
            seed=(BASEH/(h+'.out')).read_text().splitlines()[0].split()
            need(int(seed[1])==slot[h][0]and 0<entries[h]['n']==cap-lo<=77 and hi<=cap-19,'buyer')
        p[key]=dict(count=sum(count.values()),first=min(count),last=max(count),charge=min(X),cuts=dict(slot))
    return p
def docketH(entries):
    prior=prefixH()
    tickets=cert('gantry12a')
    need(tickets['common']==237 and tickets['core']==426 and tickets['first']==[376,458]
        and tickets['second']==[575,511]and prior['lower']==2351 and prior['first9']==1549,'basis')
    need(all(not entries[k]['audit']['terminal'] for k in ('S3','B0','H0','H1','H2','HB')),'direct')
    a=entries['S3']['n']+1
    b=26+entries['B0']['n']+1
    cases=[a,b]
    for h,(g,x,y,_,_)in WAVES.items():
        cases.append((26 if g=='XB'else 0)+x+entries[h]['n']+1)
    pre,wide=18,31
    loops=[80+pre+wide,80+86,3*37+wide]
    bill11=min(*loops,*cases)+40
    price=bill11+237+47
    arms=[[u+price,u+549,u+654,v+price,v+475,v+654,g[6]]
        for u,v,g in zip(tickets['first'],tickets['second'],tickets['arms'],strict=True)]
    for k,old in zip(arms,tickets['arms'],strict=True):
        need([x-y for x,y in zip(k,old,strict=True)]==[27,0,0,27,0,0,0],'change')
    after=[min(x)for x in arms];cls=[prior['first9']+t for t in after]
    low,west=min(cls),cls[1]
    need(cls==[2378,2460]and max(cls)<=2886,'reprice')
    x=read(ROOT/'fork1/race_resume/result.json')
    need([x[k]for k in ('map','side','slot','paid_game_ticks','native_ticks_100ns')]==
         ['Celeste/1-ForsakenCity','A',14,2887,2887*170000]and x['valid'] and x['completed'] and x['recorded_from_start'],'upper')
    B=dict(**{k:v for k,v in prior.items()if k not in ('after9','lower','west','ms','westMs','gap')},
          after9=after,lower=low,west=west,ms=17*low,westMs=17*west,gap=2887-low)
    return dict(prices=cases,loops=loops,door=bill11,common=237,core=price,arms=arms,prior=prior,bill=B)
def verifyH(write=False,movie=False):
    sources=engineH();geo=shapeCheckH();r=rateH()
    x={p:readPassH(p)for p in checksH}
    sizes=sizesH(x)
    signed=read(HARP/'canary.json')
    if movie:
        a=rehearseH(False,True);keep(HARP/'canary.json',a,False)
    reports=chan.panes.proofs(write,HARP,'Plumb.lean','Harp')
    need(len(reports)==32,'logic')
    k=estimateH()
    need(sum(y[4]for y in k)==536,'scope')
    summary=docketH(x)
    data=dict(parents=parentsH,engine=sources,grid=geo,chronology=r,claims=x,volume=sizes,official=k,
        scripts={q.name:sh(q)for q in sorted(HARP.iterdir())if q.suffix in ('.py','.lean')},
        tests=signed,canary={q.name:sh(q)for q in sorted(VIG.iterdir())if q.is_file()},
        logic=reports,**summary,gameAdvanced=False)
    keep(HARP/'certificate.json',data,write)
    print(sh(HARP/'certificate.json'),data['bill']['lower'],data['bill']['west'])
    return data
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--full',action='store_true');arg.add_argument('--write',action='store_true')
    arg.add_argument('--movie',action='store_true');arg.add_argument('--test',action='store_true')
    arg.add_argument('--job',choices=checksH)
    a=arg.parse_args()
    if a.job:runJobH(a.job)
    elif a.test:foulH()
    else:
        if a.full:
            for p in checksH:runJobH(p)
            foulH()
        verifyH(a.write,a.movie or a.full)
~~~~~~
