"""Dependency checks for multi-program receipts. No external inputs."""
from .chain import doc,certificate
from .network import networks,order,pathkey
from .store import require,raw,manifests
from .validate import check_index

SOCKET={"escapement5":6,"dovetail5":10,"casement6":8}
OPEN={"prism2":6,"helix3":7,"shatter3b":6,"skylift4":1,"lamina":21,"gable4":33}
RIDGE={"cleft12":10,"gantry12a":17,"slalom12":28}
CABLE={"viaduct8":21,"gondola8":23}
CROSS={"wafer8":4}
LOCKS={"arbor6":26,"watershed6":41,"strake6a":66}
BASE6={"ridge6c":6,"portico6":8,"vault6":6,"quarry6":2,"chicane6c":1,"foundry6":28}
GROUPS={**SOCKET,**OPEN,**RIDGE,**CABLE,**CROSS,**LOCKS,**BASE6,"passage":2}


def inventory(sections,deep,expected):
    studies=doc("data/studies.json")
    require(set(expected)==set(sections),"missing or extra network")
    seen={}
    units=jobs=0
    for group,limit in expected.items():
        item=sections[group]
        require(group==item["name"] and item["witness"]==studies[group]["original"],
                "archive identity "+group)
        for owner,tag in item.get("import",{}).items():
            if owner.startswith("@"):
                require(tag in expected,"missing root")
            else:
                require(tag==studies[owner]["original"],"wrong root "+owner)
        nodes=item["jobs"]
        require(len(nodes)==limit and order(nodes,list(nodes))==list(nodes),"lost stage")
        for name,j in nodes.items():
            jobs+=1
            programs=j["programs"]
            require("source" in programs and not set(j["inputs"]) & set(j["parents"]),
                    "double input")
            for ref in j["inputs"].values():
                check_index(ref,deep,seen)
            for ref in j["outputs"].values():
                pathkey(ref)
                require(ref["key"]==name and ref.get("after","source") in programs and
                        (not ref.get("both") or "audit" in programs),"unavailable output")
            for task in programs.values():
                units+=1
                require(raw(task["kernel"]) and raw(task["ledger"]),"empty program")
    return jobs,units,len(seen)


def check(deep=False):
    from . import dove,exchange,receiver,return12,upper8,support8,crystal10,bell11,toll6,north6,ferry6,crest
    groups=networks()
    counts=inventory(groups,deep,GROUPS)
    first=exchange.opening(groups,deep)
    entry=receiver.verify(groups,manifests())
    socket=dove.check(groups,manifests())
    ledger=doc("data/ledger.json")
    require(socket["legs"]==ledger["joint"] and socket["minimum"]==ledger["bill"]["fiveK"],
            "physical and chapter ledger disagree")
    require(first["earliest5"]==ledger["bill"]["first5"] and
            first["earliest5"]+socket["minimum"]==ledger["bill"]["firstK"],
            "opening and chapter ledger disagree")
    bridge=upper8.check(groups,manifests(),ledger)
    fares=support8.check(groups,bridge)
    north=north6.check(groups)
    ferries=ferry6.check(groups)
    lock=toll6.check(groups,bridge,ledger,fares)
    east=crystal10.check(manifests(),deep)
    tower=bell11.check(manifests())
    ridge=return12.check(groups,manifests())
    return12.chapters(ledger,min(ridge["prices"]))
    summit=crest.check(groups,manifests())
    require(summit["due"]==47,"terminal bill")
    return {"jobs/programs/packed":counts,"1-5":first,"rise":entry,
            "5-K6":socket,"K6-feed":north,"C":ferries,"K6-7":lock,"7-9":bridge,"bypass":fares,"10a":east,
            "11:E":tower,"12-end":ridge,"end":summit}
