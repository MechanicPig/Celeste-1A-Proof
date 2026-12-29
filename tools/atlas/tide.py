"""Tide: certify a deadline for each shipment, then enforce delayed refunds."""
from __future__ import annotations
from pathlib import Path
from collections import Counter
import argparse
import json
import subprocess
import tempfile

from .store import ROOT, require, sha
from . import plumb as p, shoal as w, span
from .. import towpath as t

FOLDER=ROOT/"cases"/"tide"
INDEX="8782578a8177f03412ba00c6ae76f1ef79f56339fb95c38fb24fb1670c54782a"
STAGES=("due","control","west")


def receiver(n):
    """Use Towpath's finer C3 key; same restricted arrivals as bank."""
    s=w.trim(w.receivers(w.move(),71,71+n))
    ref=t.program("c3").decode("ascii")
    return p.block(s,"K address(","int X(K",ref[ref.index("K address("):ref.index("int X(K")])


def make(s,role):
    g=role=='offer'
    a=role=='check'
    rep=w.replace
    s=rep(s,"struct Cargo {","struct Cargo { unsigned slot;")
    s=rep(s,"delivered[j].push_back({x,","delivered[j].push_back({count,x,")
    s=rep(s,"struct Spot{",'''vector<uint8_t> issued;
vector<pair<unsigned,unsigned>> purchases[72];
unsigned account;
struct Spot{''')
    intro="    introduce(1);"
    insert="        src->put(address(unit.x,unit.y,unit.q,unit.a,0),unit.a,0);"
    if g:
        s=rep(s,intro,'''    issued.assign(count,stopAt+1);
    introduce(1);''')
        s=rep(s,"            auto &b=z[head[i]-1];","            account=head[i]; auto &b=z[head[i]-1];")
        s=rep(s,"        head[i]=z.size();order", "        account=z.size();head[i]=z.size();order")
        s=rep(s,insert,'''        account=0;
'''+insert+'''
        req(account>0,"identifier");
        purchases[turn].push_back({unit.slot,account});''')
        # The inserted rows are sources, not edges from the last drive.
        s=rep(s,"        if(day>1)introduce(day);","        if(day>1){introduce(day);tape.clear();}")
        s=rep(s,"        cur.swap(pr);",'''        if(!kind)for(auto [slot,i]:purchases[d])issued.at(slot)=pr.at(i);
        cur.swap(pr);''')
        s=rep(s,"    ofstream writer(file,ios::binary);",'''    ofstream money("claims",ios::binary);
    money.write((const char*)issued.data(),issued.size());
    money.close();req(money.good(),"charge");
    ofstream writer(file,ios::binary);''')
    elif a:
        s=rep(s,intro,'''    issued.resize(count);
    ifstream prices("claims",ios::binary);
    prices.read((char*)issued.data(),count);
    req(prices.good()&&prices.peek()==EOF,"payment");
    introduce(1);''')
        s=rep(s,insert,'''        unsigned fee=issued.at(unit.slot);
        req(fee>=unsigned(turn)&&fee<=unsigned(stopAt+1),"deposit");
        src->put(address(unit.x,unit.y,unit.q,unit.a,0),unit.a,fee);''')
    else:raise KeyError(role)
    return s


def constrain(s,life=10):
    require(1<=life<=11,"Tide duration")
    rep=w.replace
    s=rep(s,"            if(b.id==key&&b.score==cut){",
          "            if(b.id==key&&b.score==cut&&b.a.stub[10]==a.stub[10]){")
    s=rep(s,"    if(b.refund){",'''    if(b.stub[10]==20){
        req(q==N,"lease exit");
        b.vx(130*XS);
        b.refund=0;
        b.stub[10]=0;
    }
    if(b.refund){
'''.rstrip())
    s=rep(s,"        Sky r=b;r.refund=0;","        Sky r=b;r.refund=0;r.stub[10]=0;")
    s=rep(s,"void normal(int x,int y,Sky a,int q,bool grace){",'''void normal(int x,int y,Sky a,int q,bool grace){
    int lease=a.stub[10];
    a.stub[10]=0;''')
    s=rep(s,"    airborne(x,y,b);",'''    if(lease&&q==N&&!a.ground){
        Sky coast=b;
        coast.stub[10]=lease-1;
        coast.r=min<int>(coast.r,max(90*XS,int(xslope[HI+a.r].quiet)));
        airborne(x,y,coast);
        Sky right=b;right.stub[10]=20;
        airborne(x,y,right);
    }else airborne(x,y,b);''')
    s=rep(s,"    if(bouncing(x,y)&&a.d>=0){","    if(bouncing(x,y)&&a.d>=0){\n        a.stub[10]=0;")
    for z in ["z=b;z.i1=shortWall;z.refund=12;", "z=active;z.i1=shortWall;z.refund=12;"]:
        s=rep(s,z,z+"z.stub[10]=k?0:"+str(life)+";")
    return s


def details(s):
    # Fixed sector on insertion; same base identity always required.
    require(".score" not in s and "int score;" in s,"Tide free field")
    body="""static int extra(K k,const Sky &a){
    int r=clamp((int(a.r)+30)/12,0,511);
    int l=clamp((int(a.l)+6144)/128,0,63);
    int ax=a.ax/241,ay=a.ay/241,bx=a.bx/301,by=a.by/301;
    \n    (void)k;
    return r+(l<<9)+(ax<<15)+(ay<<19)+(bx<<23)+(by<<27);
}
static K bucket(K k,int what){return k^(K(what)*0x9e3779b97f4a7c15ULL);}"""
    for a,b in [
    ("struct Tank{",body+"\nstruct Tank{"),
    ("int i=mix(z[j].id)&mask;", "int i=mix(bucket(z[j].id,z[j].score))&mask;"),
    ("int i=mix(key)&mask;", "int cut=extra(key,a); int i=mix(bucket(key,cut))&mask;"),
    ("if(b.id==key){","if(b.id==key&&b.score==cut){"),
    ("{key,prev,a.r+a.wr[0]/2+a.ay/10+a.u/10,a}","{key,prev,cut,a}")]:
        s=w.replace(s,a,b)
    return s


def prices(k):
    """Decode canonical runs. No unquoted slot, not even an unused one."""
    return release(json.loads((FOLDER/(k+".json")).read_bytes()),
                   60 if k=="due" else 58,1040024 if k=="due" else 517)


def release(pairs,n,m):
    data=bytearray()
    for amount,asking in pairs:
        require(type(amount)==type(asking)==int and 0<amount<=m-len(data)
                and 1<=asking<=n+1 and (not data or data[-1]!=asking),"Tide entry")
        data.extend(bytes([asking])*amount)
    require(len(data)==m,"Tide count")
    return bytes(data)


def select(arm,due,bound):
    require(len(arm)==len(due)*t.SIZE,"Tide ledger width")
    return b"".join(row for row,b in zip(t.rows(arm),due) if b<=bound)


def pitch(k):
    require(k in STAGES,"Tide name")
    n=60 if k=="due" else 58
    g=t.geometry("posta")
    a=w.early()
    s=receiver(n)
    if k!="due":
        a=select(a,prices("due"),n)
        s=details(s)
    apps=({"close":constrain(s)} if k=="west" else
          {"offer":make(p.survey(s),"offer"),"check":make(p.audit(s),"check")})
    return {r:v.encode("ascii")for r,v in apps.items()},g,a,n


def previous(k):
    return "bank" if k=="due" else "due"


def path(cache,k,item):
    if k=="bank":
        require(item=="bid","Tide data")
        return w.plan("bank-bid",cache)
    return cache/("tide-"+k+"-"+item)


def descriptor(k):
    apps,g,arm,n=pitch(k)
    info=w.build(k,apps,g,arm,n)
    for v in info["apps"].values():
        v["args"][-1]="prev"
    if k!="west":
        info["claims"]=sha(prices(k))
    return info

def index():
    data=(FOLDER/"index.json").read_bytes()
    require(sha(data)==INDEX,"Tide index")
    return json.loads(data)


def run_one(k,role,info,cache,*,control=False):
    rec=info["jobs"][k]
    print("Starting",k,role,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        srcs,g,a,n=pitch(k)
        fresh=descriptor(k)
        step=fresh["apps"][role]
        require(all(rec[q]==fresh[q] for q in fresh if q!="apps"),"Tide offer")
        expected=(FOLDER/(k+"-"+role+".out")).read_bytes()
        require(dict(step,log=sha(expected))==rec["apps"][role],"Tide executable")
        prev=previous(k)
        source=w.index() if prev=="bank" else info
        span.material(root/"prev",path(cache,prev,"bid"),source["jobs"][prev]["bid"])
        if role=="check":
            for item in ("bid","claims"):
                span.material(root/item,path(cache,k,item),rec[item])
        (root/"g").write_bytes(g)
        (root/"g.arm").write_bytes(a)
        src=root/"unit.cc"
        src.write_bytes(srcs[role])
        walk=root/"walk"
        subprocess.run(["g++",*step["compiler"],str(src),"-o",str(walk)],
                       cwd=root,check=True,timeout=240)
        log=p.process(walk,root,step["args"],limit=5400)
        require(log==expected,"Tide discrepancy "+k+":"+role)
        if role=="offer":
            require((root/"claims").read_bytes()==prices(k),"Tide issued prices")
            for item in ("bid","claims"):
                span.keep(root/item,path(cache,k,item),rec[item])
        print("Verified",k,role,sha(log),flush=True)
        if role=="check" and k=="control" and control:
            premium(root,walk,step["args"],log)

def premium(root,walk,args,log):
    """Make only the very first delivery of the paired control unaffordable."""
    import os
    dest=root/"claims"
    original=prices("control")
    require(dest.read_bytes()==original and original[0]==58,"Tide pressure setup")
    dest.write_bytes(bytes([59])+original[1:])
    require(sha(dest.read_bytes())==
            "c4f97edf70c399a0e537266ab18c39b79a0901a4b8be7681de9d7a5c2114e33a",
            "Tide single slot")
    test=subprocess.run(["prlimit","--as=14800000000","--",str(walk),*args],
                        cwd=root,capture_output=True,timeout=600,
                        env={**os.environ,"MALLOC_ARENA_MAX":"6"})
    require(test.returncode==5 and test.stderr==b"failed clearance 58 59 1191\n"
            and test.stdout==b"".join(log.splitlines(keepends=True)[:58]),
            "Tide failed to detect one inflated price")
    print("Pressure:",test.stderr.decode("ascii").strip(),flush=True)


def roles(k):
    return ("close",) if k=="west" else ("offer","check")


def inspect(info):
    slots=info["jobs"]
    require(set(slots)==set(STAGES),"Tide calendar")
    sizes={"due":(1040024,58,55875,27845),"control":(517,58,1541,1230),
           "west":(517,None,None,0)}
    for k in STAGES:
        data=slots[k]
        expected=descriptor(k)
        require(all(data[q]==v for q,v in expected.items()if q!="apps"),"Tide origin")
        require(set(data["apps"])==set(expected["apps"]),"Tide roles")
        width,first,length,events=sizes[k]
        for role in roles(k):
            report=(FOLDER/(k+"-"+role+".out")).read_bytes()
            require(data["apps"][role]==dict(expected["apps"][role],log=sha(report)),
                    "Tide digest")
            view,extra=w.receipt(report,"bank",data["n"],role)
            require(view[-1][0]==width and view[-2]==events and not view[1],
                    "Tide obligations")
            if role=="offer":
                prior=view
                require(extra==dict(first=first,length=length) and data["length"]==length,
                        "Tide backing")
            if role=="check":
                require(view==prior and extra==dict(length=length),"Tide paired output")
    require(slots["control"]["issuer"]==slots["west"]["issuer"] and
            slots["control"]["grid"]==slots["west"]["grid"],"Tide unpaired control")
    due=prices("due")
    control=prices("control")
    require(Counter(due)=={58:517,59:2995,60:6681,61:1029831}
            and Counter(control)=={58:45,59:472},"Tide price distribution")
    chosen=select(w.early(),due,58)
    observations=Counter()
    for packet in t.rows(select(chosen,control,58)):
        tau,x,g,q,clk,r,l,*_=t.row_fields(packet)
        require(l<=-3956 and (q==0 or (q==4 and 1<=clk<=2)),"Tide testimony")
        observations[tau]+=1
    require(observations=={71:16,73:22,76:2,77:5},"Tide intake dates")
    return len(due),len(control),sum(observations.values()),events,130


def ticks(count=10):
    """Previous-input checks after a west-facing neutral climb jump."""
    from struct import Struct
    single=Struct("<f")
    def f(x):
        return single.unpack(single.pack(x))[0]
    require(type(count)==int and 1<=count<=11,"Tide lease length")
    dt=f(166667/10000000)
    left=f(.2)
    require(dt*268435456==4473933 and left*1000000000>=199999990,"Tide dt")
    readings=[]
    for _ in range(count+1):
        after=f(left-dt)
        require(left>0 and 0<(left-after)*1000000000<=16666800,"Tide truncated lease")
        readings.append(left)
        left=after
    return readings


def check():
    ticks()
    return inspect(index())


def branches(amount):
    from . import vault
    require(type(amount)==int and 129<=amount<=134,"Tide supported increase")
    # 9b resets on both sides of t=91; charge the final rebuild once.
    rebuilt=min(69+26+40,69+14+26+25,92+26+25,100+26+8)
    plain=min(amount,87+47,92+42,100+36)
    cases=[80+min(plain,rebuilt),4*37+(12-2)+(20+12-2)+26,232,228,255,232]
    g=min(cases)
    require(rebuilt==134 and g==amount+80,"Tide cameras")
    east,west=vault.tails(141)
    require(east==[957,1133,1079,1135,1239,1259,1122] and
            west==[1008,1186,1132,1061,1165,1185,1048],"Tide previous terms")
    # The same gate occurs only in the first three words.
    east[:3]=[x-209+g for x in east[:3]]
    return cases,east,west


def settlement(prior,amount):
    require(prior["gate10"]==212 and prior["room11"]==181 and prior["K9"]==777
            and prior["first9"] in (1732,1733) and prior["upper"]==2887
            and [prior[k]-prior["first9"] for k in ("lower","west")]==[957,1008],
            "Tide prior ledger")
    cases,east,west=branches(amount)
    low=prior["first9"]+min(east)
    other=prior["first9"]+min(west)
    return dict(prior,gate9=min(cases),lower=low,west=other,ms=low*17,westMs=other*17,
                gap=prior["upper"]-low)


def choose(items):
    terms={k+":"+role:(k,role)for k in STAGES for role in roles(k)}
    require(len(items)==len(set(items))and all(item in terms for item in items),
            "Tide command")
    return [terms[item]for item in items] if items else list(terms.values())


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--run",action="store_true",help="compile and recompute")
    cli.add_argument("--cache",type=Path,help="use the same directory as Shoal")
    cli.add_argument("--pressure",action="store_true",help="overcharge one control packet")
    cli.add_argument("stages",nargs="*",help="name:offer, name:check or west:close")
    flags=cli.parse_args()
    todo=choose(flags.stages)
    require(not flags.pressure or (flags.run and ("control","check")in todo),
            "pressure needs control:check")
    require((not flags.stages or flags.cache)and flags.run==bool(flags.cache),
            "reruns require --run --cache PATH after Shoal")
    print("Shoal:",w.check(),flush=True)
    print("Tide:",check(),flush=True)
    if flags.run:
        for k,r in todo:
            run_one(k,r,index(),flags.cache,control=flags.pressure)


if __name__=="__main__":
    main()
