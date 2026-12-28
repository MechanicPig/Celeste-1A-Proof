"""Independent ledger for the 2/3 and 4/3b paired price arguments."""
from __future__ import annotations

from .chain import certificate
from .layers import summary, COLUMNS
from .network import records
from .store import raw, require


def scalar(name,job,days,meter):
    """A reverse proposal never authorizes a cut.

    Compare the full forward closure, including the zero layers implicit
    after an early stop. A leaf, unlike a refinement, must be empty.
    """
    log,states=records(job,"source")
    check,replays=records(job,"audit")
    require(len(replays)==days and len(check)==days+1 and
            0<len(states)<=days and states==replays[:len(states)],"controller trace "+name)
    require(all(not any(row[1:5]) for row in replays[len(states):]),"implicit nonempty tail")
    peak=reads=entered=0
    roots=states[0][1]
    expected=roots
    for t,r in enumerate(replays,1):
        require(r[0]==t and len(r)==23 and min(r[1:5])>=0 and r[1]==expected,
                "day continuity "+name)
        expected=r[4]
        peak=max(peak,max(r[1:5]))
        reads+=r[1]
        entered+=sum(r[2:5])
    cost=summary(check[-1])
    values=[cost[k] for k in COLUMNS]
    tested,red,taint,n,out=values
    require(tested>=entered+out+roots and red<=tested and taint<=reads,"counts")
    joins=replays[-1][20:23]
    require(sum(joins)==(reads-roots if job["parents"] else 0),"intersections")
    available=[int(z.split()[1]) for z in log if z.startswith("Goal ")]
    if job["outputs"]:
        require(available and n>0 and out>0 and log[-1].startswith("root ") and
                int(log[-1].split()[-1])==roots,"empty link")
        require(job["outputs"]["bank"]["size"]==4*days+32*n,"supply volume")
    else:
        require(not any([n,red,taint,out,available]) and log[-1]=="excluded "+str(days),
                "unsettled leaf")
    require(roots==meter["roots"] and reads==meter["visits"] and peak==meter["peak"]
            and meter["tally"]==values, "different layer sums "+name)
    if "meet" in meter:
        require(joins==meter["meet"] and available==meter["daysFound"],"different pruning")
    if "pages" in meter:
        pages=meter["pages"]
        require((not pages and n==0) or (len(pages)==days and pages[-1]==0 and sum(pages)==n),
                "wrong number of issued records")
    return values


def components(j):
    draw=j["programs"]["source"]
    check=j["programs"]["audit"]
    return [draw["kernel"]["id"],check["kernel"]["id"],j["inputs"]["cells"]["id"],
            draw["ledger"]["id"],check["ledger"]["id"]]


def family(group,key,jobs,r):
    j=jobs[key]
    _,spec,_,prev=r["recipe"].split(":")
    has=bool(j["outputs"])
    require(has==key.endswith("b"), "missing producer")
    ref=j["outputs"].get("bank",{}).get("id")
    links=j["parents"]
    bind=links.get("guide")
    frozen=j["inputs"].get("cut",{}).get("id")
    n=r["days"]
    require(bool(frozen)==prev.startswith("@") and bool(bind)==bool(prev and not frozen),
            "wrong parent class")
    if frozen:
        require(j["inputs"]["cut"]["lens"]>=n,"short projection")
    if bind:
        require(bind["key"]==prev and bool(bind["id"]),"wrong supplier")
        require(int(jobs[prev]["programs"]["source"]["args"][1])>=n,"horizon mismatch")
    args=["cells",str(n),str(r.get("mode",320)),"0","bank" if has else "-",
          "cut" if frozen else "-","guide" if bind else "-"]
    require(all(v["args"]==args for v in j["programs"].values()),"wrong budget")
    scan=raw(j["inputs"]["cells"])
    require(scan,"empty geometry")
    prior=(bind or {}).get("id")
    if group=="lamina":
        files=r["disks"]
        if frozen:
            module="prism2" if prev=="@2x2" else "helix3"
            name="stages" if module=="prism2" else "admission"
            require(frozen==certificate(module)[name]["pins"][prev[2:]+".bin"],"Lamina root")
        require(components(j)==[r["source"],r["audit"],r["terrain"],files["forward"],files["audit"]]
                and files["request"]==(prior or frozen) and ref==files.get("atlas"),"Lamina identity")
        return scalar(key,j,n,r)
    if group=="gable4":
        a=r["anchors"]
        require(components(j)==[a[k] for k in ("producer","reviewer","board","release","receipt")]
                and (a["incoming"],a.get("output"))==(prior,ref),"Gable identity")
        meter=dict(r,roots=75,tally=r["counts"],pages=r["claims"])
    else:
        if frozen:
            ids=certificate("shatter3b")["closure"]["pins"]
            require(ids[prev[1:]+".bin"]==frozen,"3b ancestor")
        require(components(j)==r["code"]+r["evidence"] and
                (r["table"],r["paper"],r["prior"])==(ref,frozen,prior),"Vane identity")
        meter=dict(r,roots=r["inputs"],tally=r["levels"])
    return scalar(key,j,n,meter)


def lamina(jobs):
    doc=certificate("lamina")
    claims=doc["tables"]
    require(list(jobs)==list(claims),"unlisted root")
    cost=0
    for key,x in claims.items():
        fee=family("lamina",key,jobs,x)
        cost+=fee[0]
    require(cost==doc["stats"]["cost"] and
            {k for k,j in jobs.items() if not j["outputs"]}==
            {"roof2","pass2","signed3","atrium3"},"leaf coverage")
    return cost


def moving(job,name,old,dates,holder=False):
    """Both programs consume the full handover. They enumerate in different orders."""
    p=job["programs"]
    for side in ("source","audit"):
        require(list(map(int,p[side]["args"][3:9]))==[*dates,0,0,1],"motion calendar")
    require(p["source"]["ledger"]["id"]==p["audit"]["ledger"]["id"]==
            (old["daily"] if holder else old["digest"]),"order dependence")
    programs=[p[k]["kernel"]["id"] for k in ("source","audit")]
    expect=[old["regular"],old["review"]] if holder else old["code"]
    require(programs==expect,"motion programs")
    raw(p["audit"]["kernel"])
    lines,rows=records(job,"source")
    require(lines[-1].startswith("OK ") and
            list(map(int,lines[-1].split()[1:]))==(old["final"] if holder else old["stats"]),
            "failed moving comparison")
    require([r[0] for r in rows]==list(range(dates[0]+1,dates[2]+1)) and
            all(len(t)==18 and min(t[1:5])>=0 for t in rows),"days not covered")
    require(sum(r[1] for r in rows)==old["count" if holder else "visits"] and
            max(max(t[1:5]) for t in rows)==old["peak"], "moving counts "+name)
    return lines,rows


def stairs(chart,h,deep):
    links=chart["inputs"]["links"]
    supplied=chart["outputs"]["chart"]
    require(links["id"]==h["arcs"] and supplied["id"]==h["table"] and
            supplied["size"]==49*31*13*144*4 and
            h["clearance"]=="safe 48 58032 1044810","height data")
    if deep:
        from .skylift import chart_input
        n,m,data=chart_input(h["movement"])
        require((n,m)==(58032,1044810) and data==raw(links),"motor-height arcs")
    for i,side in enumerate(["source","audit"]):
        words=h["clearance"].replace("safe","wrote" if not i else "safe")
        require(chart["programs"][side]["args"]==["links","chart",str(i)]
                and records(chart,side)==([words],[]),"height induction")


def dispatched(text,where):
    """Independent reconstruction of recording-only instrumentation."""
    prefix='''struct TokenG {int date,x,y,q; Sky a;};
static_assert(sizeof(TokenG)==64);
ofstream postG("PORT",ios::binary);
void writeG(int x,int y,int q,Sky a){
    TokenG z{day,x,y,q,a};
    postG.write((char*)&z,sizeof(z));req(bool(postG),"output");
}
'''.replace("PORT",where)
    mark="int gauge[10];"
    record="writeG(x,y,q,a);"
    emit="if(y<=EV){\n        terminal();"
    extra="\n            terminal();"
    require(text.count(mark)==text.count(emit)==text.count(extra)==1,"both discharge sites")
    return (text.replace(mark,prefix+mark).replace(emit,"if(y<=EV){\n        "+record+"terminal();")
            .replace(extra,"\n            "+record+extra))


def sender(jobs,tag,supply,feeds):
    trunk=tag=="trunk4b"
    j=jobs["out"+tag]
    base=jobs[tag]
    labels=["ports"] if trunk else ["ports","again"]
    require(j["inputs"]==base["inputs"] and j["parents"]["guide"]==base["parents"]["guide"],
            "sender inputs")
    if trunk:
        require(j["parents"]["bank"]==base["outputs"]["bank"],"trunk claim")
    else:
        require(j["outputs"]["bank"]["id"]==base["outputs"]["bank"]["id"],"rise claim")
    for i,marker in enumerate(labels):
        a=j["programs"][["source","audit"][i]]
        b=base["programs"]["audit" if trunk or i else "source"]
        original=raw(b["kernel"]).decode()
        require(a["args"]==b["args"] and raw(a["ledger"])==raw(b["ledger"])
                and raw(a["kernel"]).decode()==dispatched(original,marker),"instrumentation")
        require(j["outputs"][marker]["size"]==64*supply["records"]
                and j["outputs"][marker]["id"]==feeds[i],"source digest")
    require(sum(supply["supplied"].values())+sum(supply["hits"].values())==supply["records"],
            "unallocated packets")
    if not trunk:
        require(j["programs"]["same"]["args"]==labels and
                records(j,"same")==(["same "+str(supply["records"])],[]),"dual feed")


def inventory(items,receipt):
    t=sum(x[1]for x in receipt)
    require(all(l<=r for l,r in items) and
            [u for l,r in items for u in range(l,r+1)]==sorted(int(k) for k,_ in receipt),
            "omitted or overlapping date range")
    return t


def cohort(jobs,key,stats,supply,band,until,is_gable):
    j=jobs[key]
    lo,hi=band
    arg="cells" if is_gable else "g"
    expected=[arg,"chart","ports"]+list(map(str,[lo,hi,until,0,0,1]))
    if not is_gable:
        expected+=["cut"]
    require(all(x["args"]==expected for x in j["programs"].values())
            and j["inputs"][arg]["id"]==certificate("gable4")["geometry"]["grid"] and
            j["parents"]["ports"]["key"]==("outrise4b" if is_gable else "outtrunk4b")
            and j["parents"]["chart"]["key"]=="chart","incoming cohort")
    lines,rows=moving(j,key,stats,(lo,hi,until),is_gable)
    n=sum(supply["supplied"][str(x)] for x in range(lo,hi+1))
    total,early,routed,merged,work,debit=stats["final" if is_gable else "stats"]
    require(total==supply["records"] and early==routed==n>=merged>0 and work>0
            and [merged,work]==rows[-1][15:17],"unpaid feed "+key)
    if is_gable:
        require(len(lines)==len(rows)+1 and debit>=0,"live exit")
    else:
        require(debit==0,"unexpected special route")
        cut=j["outputs"]["cut"]
        pages=[list(map(int,l.split()[1:])) for l in lines if l.startswith("page ")]
        require(pages==stats["pages"] and cut["id"]==stats["cup"] and
                cut.get("both") and cut["size"]==80*stats["size"],"packet stream")
        used=0
        prev=60
        for day,size,end in pages:
            require(prev<day<=71 and size>0 and used+size==end,"out of order")
            prev=day
            used=end
        require(used==stats["size"],"incomplete cut")
    return n,debit


def gable(jobs,d,deep):
    birth=d["cold"]
    require([x["days"] for x in birth.values()]==[80]*3+[76]*5+[75] and
            [x["recipe"].split(":")[0] for x in birth.values()]==list(birth) and
            all(x["recipe"].split(":")[-1]==y for x,y in
                zip(birth.values(),[""]+list(birth)[:-1],strict=True)),"cold horizon")
    for k,x in birth.items():
        family("gable4",k,jobs,x)
        require(x["anchors"]["board"]==d["geometry"]["old"]["grid"],"terrain")
    require(not any(birth["flat4"]["counts"][1:]) and not birth["flat4"]["available"],
            "cold exit")
    s=d["feed"]
    full=s["report"]
    require(full["records"]==birth["rise4b"]["counts"][-1]==4488353 and
            full["hits"]=={"74":22,"75":326,"76":918},"handover")
    sender(jobs,"rise4b",full,[s["tape"],s["review"]])
    stairs(jobs["chart"],d["height"],deep)
    bands=[a["range"] for a in d["live"].values()]
    counts=inventory(bands,full["supplied"].items())
    rows=[cohort(jobs,k,r,full,r["range"],74,True) for k,r in d["live"].items()]
    require(sum(v for v,t in rows)==counts==4487087 and
            [t for v,t in rows]==[0,0,50,130,364],"motion costs")
    # The cold refinement also excludes the residual terminal stream <=74.
    return min(74,birth["flat4"]["days"])+1


def parse_doors(lines,coupled):
    daily={}
    caps={}
    spent=set()
    for line in lines[:-1]:
        token,*fields=line.split()
        if token.isdigit():
            continue
        d,m,x,amount,*res=map(int,fields)
        date=str(d)
        require(62<=d<=80,"date not in handoff")
        if token=="loan":
            require(coupled and 0<=m<4 and x>0 and (d,m) not in spent and
                    len(res)==8 and 0<amount<=25 and min(res)>=0,"loan data")
            caps.setdefault(date,[0]*4)[m]=x
            spent.add((d,m))
            continue
        require(token=="door" and m in (0,1) and 172<=x<=196 and amount>0 and
                len(res)==15 and min(res)>=0,"outgoing door")
        require(res[8]==0 and (x>=193 or not res[0]),"unsupported horizontal resource")
        v=daily.setdefault(date,[0,0])
        v[0]+=amount
        v[1]=max(v[1],res[0])
    if coupled:
        require(all(d in caps or x[1]==0 for d,x in daily.items()),"missing loan day")
    cost=[]
    for day in range(75,81):
        value=daily.get(str(day),[0,0])[1]
        if coupled:
            value=min(value,max(caps.get(str(day),[0])))
        cost.append(value)
    return daily,caps,cost


def final_receipt(jobs,source,claim,coupled):
    key,parent,lo,hi,stop,which=claim["tag"].split(":")
    j=jobs[key]
    expected=["g","chart","ports","61","71","80","0","0","1"]
    require(j["parents"]["ports"]["key"]==parent and j["parents"]["chart"]["key"]=="chart"
            and j["inputs"]["g"]["id"]==certificate("gable4")["geometry"]["grid"]
            and (lo,hi,stop,which)==("61","71","80","base")
            and all(x["args"]==expected for x in j["programs"].values()),"cut dates")
    lines,rows=moving(j,key,claim,(61,71,80))
    total,seen,union,work=claim["stats"]
    require(source["size"]==total==seen>=union>0 and work>0 and
            rows[-1][15:17]==[union,work],"missed packet")
    tallies=parse_doors(lines,coupled)
    require(tallies==(claim["data"],claim["caps"],claim["bill"]),"unmatched loans")
    return tallies[-1]


def feeds(jobs,v):
    a=v["source"]
    offered=a["stream"]
    require(a["source"]==jobs["trunk4b"]["programs"]["audit"]["kernel"]["id"]
            and a["dates"]==[39,66] and offered["records"]==9372572
            and offered["hits"]=={d:x[0] for d,x in a["terminal"].items()},
            "wrong starting stream")
    sender(jobs,"trunk4b",offered,[a["anchor"]])
    origin=certificate("gable4")["cold"]["trunk4b"]
    require(origin["counts"][-1]==offered["records"],"unoffered exit")
    bands=[]
    weights={}
    packets=0
    for marker in "ABCDEF":
        spec=v["early"][marker]
        k,p,stop,lo,hi,rule=spec["tag"].split(":")
        require((k,p,stop,rule)==("north"+marker,"trunk4b","80","base"),"cohort")
        band=(int(lo),int(hi))
        bands.append(band)
        n,_=cohort(jobs,k,spec,offered,band,80,False)
        packets+=n
        last=v["late"][marker]
        require(last["tag"].startswith("ledger"+marker+":"+k+":"),"wrong parent")
        weights[marker]=final_receipt(jobs,spec,last,True)
    sent=inventory(bands,offered["supplied"].items())
    require(sent==packets==v["purchases"] and sum(x["size"] for x in v["early"].values())==
            v["offered"],"moving coverage")
    require(v["second"]["tag"].startswith("lensA:northA:"),"second computation")
    direct=final_receipt(jobs,v["early"]["A"],v["second"],False)
    top=[max(a["terminal"][str(75+i)][3],min(weights["A"][i],direct[i]),
             *(weights[k][i]for k in "BCDEF")) for i in range(6)]
    require(weights["A"][1]>direct[1] and weights["A"][2]<direct[2],
            "two independent covers of the A stream")
    require(top==v["gate"] and max(top[:2])<=1336 and max(top[2:])<=1430,
            "overpriced upper provider")
    return top


def downstream(jobs,v,floor,reset):
    suppliers=feeds(jobs,v)
    post=v["successor"]
    for key,block in post.items():
        family("vane3b",key,jobs,block)
    require([p["inputs"] for p in post.values()]==[75,50,50] and
            post["capv230b"]["recipe"]=="capv230b:80_chain_31_1381_3:2:@b80" and
            post["t80x"]["recipe"]=="t80x:77_chain_1336_1336_1_6_1:2:capv230b"
            and post["t75x"]["recipe"]=="t75x:75_chain_1430_1430_1_6_1:2:@g75",
            "wrong threshold")
    independent=certificate("shatter3b")["bill"]["thirdB"]
    require(independent==[113,128,148],"independent 3b")
    first,second=[post[k]["days"]+1 for k in ("t80x","t75x")]
    require(max(first,second)+40<=min(independent[1:]),"reconstruction")
    tiers=[[floor,76,first],[77,80,second],[81,None,independent[0]-40]]
    legs=[a+c+80 for a,_,c in tiers]
    legs.extend([reset+min(independent),3*37+min(28,7)+7-2+min(independent)])
    require(tiers==v["tiers"] and legs==v["branches"] and
            max(suppliers[:2])<=1336 and max(suppliers[2:])<=1430 and
            first>=second>=independent[0]-40,"unsettled route")
    return min(legs),suppliers


def pair(claims,prism,helix):
    fast={"pane3b","quad3b","eve3b","stern3b","signed3"}
    for key,l in claims.items():
        head,exercise,_,parent=l["recipe"].split(":")
        room,horizon,*_=exercise.split("_")
        roots=99 if room=="2" else 50 if head in fast else 75
        require(room in ("2","3") and key==head and int(horizon)==l["days"]
                and l["roots"]==roots and l["mode"]==320 and
                l["peak"]<1<<24 and max(l["tally"])<1<<63,"receiver domain")
        if parent.startswith("@"):
            require(parent==("@2x2" if room=="2" else "@3alpha"),"projection base")
        else:
            require(claims[parent]["roots"]>=roots and
                    claims[parent]["recipe"].split(":")[1].split("_")[0]==room,
                    "narrow predecessor")
    direct=claims["roof2"]["days"]+1+40
    cheap=claims["pass2"]["days"]+40
    floor=min(direct,*prism[1:])
    require(prism[0]<=direct<=cheap<min(prism[1:]) and cheap-prism[0]<=10 and
            claims["pass2"]["recipe"]=="pass2:2_108_air_8_0_0:0:@2x2" and
            claims["pass2"]["days"]==108, "rebuild used in cheap tier")
    fast_bill=min(claims["signed3"]["days"]+1+40,*helix)
    full_bill=min(claims["atrium3"]["days"]+1+40,*helix)
    tiers=[[floor,cheap,fast_bill],[cheap+1,None,full_bill]]
    require(tiers==certificate("lamina")["levels"],"joint first arrival")
    return min(a+b for a,_,b in tiers)


def opening(groups,deep=False):
    prism,helix,sky,shatter,checked=backup(groups)
    root=groups["lamina"]["jobs"]
    ticks=lamina(root)
    doc=certificate("lamina")
    cost=pair(doc["tables"],prism,helix)
    g=groups["gable4"]["jobs"]
    reaches=gable(g,certificate("gable4"),deep)
    bill,prices=downstream(g,certificate("vane3b"),reaches,sky)
    # No consumer can inherit an unsigned fixture, even across a DAG.
    required={("@2x2","prism2","x2"),("@3alpha","helix3","alpha"),
              ("@b80","shatter3b","b80"),("@g75","shatter3b","g75")}
    for owner,target,key in required:
        ref=groups[target]["jobs"][key]["outputs"]["bank"]
        pred=[j["inputs"]["cut"] for j in list(root.values())+list(g.values())
              if "cut" in j["inputs"] and j["inputs"]["cut"]["id"]==ref["id"]]
        require(pred and all(j["size"]==ref["size"] for j in pred),"inter-group supply "+owner)
    iris=certificate("iris1")
    a=iris["passes"]["active"][-1]+1+40
    require(a==iris["bill"]["items"][0],"wrong lip charge")
    require(shatter==[113,128,148] and [a,cost,bill]==[120,274,233],"prefix")
    return dict(earliest5=a+cost+bill,inputs=prices,second=cost,fourth=bill,
                flag_tests=checked,lamina_checks=ticks)


def backup(groups):
    from .pigment import SETS, history
    fees={}
    account=0
    for key in SETS:
        fees[key],n=history(groups[key]["jobs"],key,certificate(key))
        account+=n
    re2,*by2=fees["prism2"]
    re3,*by3=fees["helix3"]
    re3b,*by3b=fees["shatter3b"]
    re4,=fees["skylift4"]
    def recovery(t):
        return 28-2+t+40
    prism=[max(by2)+40,recovery(re2),3*37+7+33-2]
    helix=[recovery(re3),3*37+39-2]
    sky=recovery(re4)
    shatter=[max(by3b)+40,recovery(re3b),3*37+39-2]
    require(prism==certificate("prism2")["bill"]["alternatives"] and
            [re2,re3,re4,re3b]==[84,72,56,62],"second backup")
    hb=certificate("helix3")["bill"]
    require(helix==[hb["thirdReset"],hb["thirdReturn"]] and
            min(*helix,max(by3[:4])+40)==hb["any3"],"third backup")
    require(sky==certificate("skylift4")["bill"]["four"][1],"fourth backup")
    require(shatter==certificate("shatter3b")["bill"]["thirdB"],"last backup")
    return prism,helix,sky,shatter,account
