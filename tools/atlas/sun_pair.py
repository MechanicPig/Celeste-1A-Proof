"""Retimed Crossbar operators. The historical P body is never rewritten."""
from . import crosskern as ck
from .pier import replace
from .store import require

GAIN = 3


def refunds(s):
    # union90 at the first crossing, dive at the bar catch: convert
    # the binary hop to a three-valued permission once on each chain.
    s=replace(s,'p.refund=fromGrip?12:0;p.nojump();',
              'p.refund=fromGrip?12:0;if(fromGrip&&!p.hop)p.hop=1;p.nojump();')
    s=replace(s,'s.reverse(100*XS);s.hop=1;', 's.reverse(100*XS);s.hop=2;')
    require(s.count("shortWall;z.refund=12;")==2,"neutral jumps")
    s=s.replace("shortWall;z.refund=12;","shortWall;z.refund=12;z.hop=max<int>(z.hop,k);")
    s=replace(s,"if(b.refund&&b.refund!=12)b.reverse(130*XS);",'''if(b.refund&&b.refund!=12){
        b.r=max<int>(b.r,130*XS);b.l=max<int>(b.l,b.hop?130*XS:-130*XS);
    }''')
    s=replace(s,'if(b.hop){','if(b.hop==2){')
    s=replace(s,'if(!t.can1[0]&&!t.can1[1])b.hop=0;', 'if(!t.can1[0]&&!t.can1[1])b.hop=1;')
    s=replace(s,'if(CB_TRIPLE)a.hop=a.hop?2:(a.refund?1:0);','')
    s=replace(s,'            z.a.kick=0;', '            z.a.kick=0;z.a.hop=z.a.hop?2:(z.a.refund?1:0);')
    s=replace(s,'w.refund=11;w.hop=0;','w.refund=11;w.hop=1;')
    return replace(s,'w.hop=1;req(!b.ok','w.hop=2;req(!b.ok')


def motion(s):
    # Exact grace, next-read refund exclusion and downward snap rules.
    s=replace(s,'if(!cell.in[1]&&!(a.ground&1))for(int k:{0,1})',
              'if(!cell.in[1]&&!grace)for(int k:{0,1})')
    s=replace(s,'if((a.ground&1)&&(q==F||q==R))break;',
              'if(grace&&(q==F||q==R))break;')
    s=replace(s,'if(b.refund)b.reverse(130*XS);',
              'if(b.refund&&b.refund!=12)b.reverse(130*XS);')
    s=replace(s,'    int lo=-down(dn),hi=down(up);','''    int lo=-down(dn),hi=down(up);
    if(a.d<=0)lo=max(lo,0);
    if(a.u<=0)hi=min(hi,0);''')
    s=replace(s,'        if(n<0)w.u=cl(w.u,0);','''        w.u=cl(w.u,Q*n+a.by+1);w.d=cl(w.d,-Q*n+a.ay+1);
        if(n<0)w.u=cl(w.u,0);
        if((n<0&&a.d<0)||(n>0&&a.u<0))continue;''')
    return replace(s,'if((q==F||a.extra||q==R)&&!(a.ground&1)&&at(x,f).snap){','''if((q==F||q==R||((q==N||q==C)&&a.extra))&&!(a.ground&1)&&at(x,f).snap){
        if(q==N||q==C){
            a.d=cl(a.d,106*YS);
            if(a.d+a.u<0)return;
        }''')


def build(net,k):
    code=ck.build(net,k).decode("ascii")
    cut=code.index("namespace R{")
    s=code[cut:]
    s=replace(s,'constexpr int SCALE=5;',f'constexpr int SCALE={5+GAIN};')
    if k not in ck.EDGE:
        s=replace(s,'req(first<=z.t&&z.t<first+SCALE,"unexpected first date");',
                  '''req(first<=z.t,"unexpected first date");
            if(z.t>=first+SCALE)continue;''')
        s=replace(s,'req(!z.a.refund&&!z.a.hop&&!z.a.kick,"initial clocks");',
                  '''req(z.a.refund<12&&z.a.hop<=1&&!(z.a.kick&127),"initial clocks");
            z.a.kick=0;''')
        s=replace(s,'intro(inputs,"SilkW",125,true);',
                  'intro(inputs,"SilkW",125,true);intro(inputs,"lateA",121,true);intro(inputs,"lateW",125,true);')
    s=replace(s,'req(y<240&&x>=20,"shadow range");',
              '''req(20<=x&&x<240,"shadow range");
    if(157<=x&&x<=179&&y>=97&&y<=122){cerr<<"refill "<<x<<" "<<y<<" "<<day<<endl;exit(8);}
    if(y>=240)return;''')
    s=replace(s,'WIDE=206, LOW=80','WIDE=240, LOW=64')
    s=replace(s,'if(!t.poison&&b.clk>=6)a.charged=1;', 'if(!t.poison&&b.clk>=7)a.charged=1;')
    if k in ("north","k7"):
        s=replace(s,'req(x<157&&!inlet,"early refill");','req(!inlet,"early refill");')
        s=replace(s,'if(x>=157||(z.id>>63)||y<LOW)continue;', 'if(x>=WIDE||(z.id>>63)||y<LOW)continue;')
        require(s.count('(day>6?grace:(a.ground&1))')==2,"grace check")
        s=s.replace('(day>6?grace:(a.ground&1))','grace')
    else:
        s=replace(s,'if(x>=WIDE||y<LOW)continue;', 'if(x>=WIDE||y<LOW||(z.id>>63))continue;')
        s=motion(s)
        if k=="union90":
            s=refunds(s)
    if k in ("dive","north","k7"):
        s=directed(s,k)
        if k in ("north","k7"):
            s=fork(s)
    return (code[:cut]+s).encode("ascii")


def directed(s,k):
    if k=='dive':
        # First receiver of three permissions. Convert ONCE on import.
        s=replace(s,'            first=z.t;','''            first=z.t;
            req(z.a.hop<=1&&!z.a.kick,"binary input");
            z.a.kick=0;''')
        s=refunds(s)
    if k=='north':
        s=replace(s,'        req(z.a.hop<=1&&z.a.refund<=12,"old binary");','        req(z.a.hop<=2&&z.a.refund<=12,"ternary");')
        s=replace(s,'        z.a.hop=z.a.hop?2:(z.a.refund?1:0);','')
    block=ck.BUCKET if k=='dive' else ck.BUCKET.replace('a.ground','(a.ground&1)')
    s=replace(s,block,block.replace('if(x<150){','if(x<240){').replace('        k*=', '''        if(x>=80 || day>=14){
            f(a.wl[0]/160);f(a.wr[0]/72);f(a.r/60);f(a.l/102);
            f(a.ax/1220);f(a.ay/1220);f(a.jump/4);f(a.half/4);
            f(a.refund/5);f(a.hop);f(a.clk/2);f(a.attack/3);
        }
        k*='''))
    # Use every necessary page. Preserve the incoming clock phase, exact
    # grace and refund phase. The eight joint constraints survive limit().
    step = 2 if k=="k7" else 3
    s=replace(s,"end<=48","end<=53")
    guard = 'if(i>0&&P::screen(i)&&!P::inL.allowed(x,y,q,bit_cast<P::Sky>(z.a))){miss++;continue;}'
    gap = " "*16 if k!="dive" else ""  # preserve the captured source bytes
    return replace(s,guard,f'''if(i>0&&i%{step}==0){{
                auto a=bit_cast<P::Sky>(z.a);
                if(!P::inL.limit(x,y,q,a)){{miss++;continue;}}
                a.grace=z.a.grace;a.clk=z.a.clk;a.refund=z.a.refund;
{gap}
                z.a=bit_cast<Sky>(a);
            }}''')


KEEP = r'''        if(i==end){
            req(i==53&&paid==inputs.size(),"all roots");
            ofstream pending("trunk",ios::binary);
            for(auto &z:src->z){
                int x=X(z.id),y=Y(z.id),q=phase(z.id);
                req(!(z.id>>63)&&!z.a.kick,"pending body");
                Port p{i,x,y,q,z.a};
                pending.write((char*)&p,sizeof(p));
            }
            pending.close();req(pending.good(),"pending");
            fo.close();req(fo.good(),"delivered");
            cout<<"Fork "<<paid<<" "<<added<<" "<<skipped<<" "<<i<<" "<<num<<endl;
            return 0;
        }
'''


def fork(s):
    return replace(s,'        if(i==end)break;',KEEP)
