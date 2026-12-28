"""Optional offline comparison against an owned 1A map.

No files are emitted. Only the reference version is accepted. With no
arguments, the index of projected inputs is checked, NOT their map origin.
"""
import argparse
from collections import Counter,defaultdict
from copy import deepcopy
from dataclasses import replace
from pathlib import Path

from .. import towpath
from . import mapfile,ports,detours
from .chain import certificate,doc
from .network import networks
from .store import location,manifests,raw,require,sha


INDEX = "5f70c987169634d69d6c319167d1d494db963a468075ec30c6d6b97fd2ec1380"
TAGS = {"grid","ground","city","cells","land","g"}


def captures():
    """No common name is sufficient for identity; compare actual bytes."""
    keep, owners = {}, defaultdict(set)
    invoices = Counter()
    absent = []
    for kind, groups in (("audit",manifests()),("flow",networks())):
        for k,g in groups.items():
            for name,task in g.get("tasks",g.get("jobs")).items():
                fields = [(label,ref) for label,ref in task["inputs"].items() if label in TAGS]
                if not fields:
                    absent.append((k,name))
                    continue
                require(len(fields)==1,"multiple foreground inputs")
                _,ref = fields[0]
                n = ref["id"]
                if n not in keep:
                    keep[n] = raw(ref)
                require(sha(keep[n])==n,"board identity")
                owners[n].add(k)
                invoices[kind] += 1
    for k in towpath.names():
        board = towpath.geometry(k)
        n = towpath.docket(k)["world"]
        require(sha(board)==n and keep.setdefault(n,board)==board,"Towpath survey")
        owners[n].add("tow")
        invoices["tow"] += 1
    require(Counter(k for k,_ in absent)=={"mull":5,"passage":2,"gable4":1}
            and ("gable4","chart") in absent, "unclassified priced node")
    require(invoices == {"audit":305,"flow":384,"tow":71}, "board user count")
    return keep,owners,invoices


def inventory():
    boards,owners,scopes = captures()
    file = "data/board-index.json"
    require(sha(location(file).read_bytes())==INDEX,"input index version")
    plans = doc(file)
    require(plans.keys()==boards.keys() and len(plans)==32,"unlinked board")
    pages,tests = 0,0
    for n,p in plans.items():
        q,h,w = p["shape"]
        require(q in (1,16) and h>0 and w>0 and p["users"]==sorted(owners[n]),"grid census")
        lines = boards[n].splitlines()
        field = [row for row in lines if len(row)==w and not set(row)-{48,49}]
        require(len(field)==q*h, "wrong number of rows")
        pages += q
        tests += q*h*w
    require(pages==47 and tests==93049, "truncated board")
    return boards,plans,dict(users=dict(scopes),distinct=len(plans),pages=pages,
                             tile_tests=tests,bytes=sum(map(len,boards.values())))


def rect(b, ox, oy):
    return [b.x-ox,b.y-oy,b.width,b.height]


def vector(items):
    return " ".join(str(v) for v in [len(items),*(v for row in items for v in row)])


def header(plan, rooms):
    """Header policies are fixed by the versioned controller, not guessed.

    Numeric action windows and sentinels in the first line of the two special
    grammars are *parameters*, not physical assertions derived from the map.
    """
    x,y = [(a+3)*8 for a in plan["origin"]]
    mode = plan.get("rule")
    if not mode:
        words = [plan["line"]] if "line" in plan else []
        spikes = plan.get("spikes",[])
        words.append(str(len(spikes)))
        for k,s in spikes:
            b = rooms[k].bodies[s]
            require(b.tag=="spikesUp","unexpected upward hazard")
            words.append(f"{b.x-x} {b.y-y-3} {b.width} 3")
        return words
    require(mode in ("receiver","quarry"),"unknown header")
    zone = rooms["9b" if mode=="receiver" else "6a"]
    bars = [[b.x-x,b.y-y,b.width,5] for b in zone.bodies.values() if b.tag=="jumpThru"]
    if mode=="quarry":
        spikes = [[b.x-x,b.y-y-3,b.width,3] for b in zone.bodies.values() if b.tag=="spikesUp"]
        (gem,) = [q for q in zone.bodies.values() if q.tag=="refill"]
        return [f"7 {x} {y} 4 389 14 0 239 {gem.x-x} {gem.y-y}",
                vector(bars),vector(spikes),"0","0"]
    (car,) = [q for q in zone.bodies.values() if q.tag=="zipMover"]
    (pad,) = [q for q in zone.bodies.values() if q.tag=="crumbleBlock"]
    require(len(car.nodes)==1 and car.nodes[0][1]==car.y, "vertical car in 9b")
    positions = [[i-x,car.y-y,car.width,car.height] for i in range(car.x,car.nodes[0][0]+1)]
    positions.append([pad.x-x,pad.y-y,pad.width,8])
    return [f"1 {x} {y} 20 332 0 64 201 -1000 -1000",vector(bars),"0","0",vector(positions)]


def grid(plan,rooms,rock):
    x,y = plan["origin"]
    count,h,w = plan["shape"]
    solids = [rooms[k].bodies[ident] for k,ident in plan.get("solid",[])]
    require(count==1 or (count==16 and len(solids)==4 and
            all(b.tag=="crumbleBlock" for b in solids)), "wrong disappearance selector")
    start = header(plan, rooms)
    added = 0
    output = []
    for m in range(count):
        extra = set()
        for i,b in enumerate(solids):
            if m>>i&1:
                continue
            if b.tag=="crumbleBlock":
                x0,y0,dx,dy = b.x,b.y,b.width,8
            else:
                require(b.tag in ("zipMover","fallingBlock"), "not a solid piece")
                x0,y0,dx,dy = rect(b,0,0)
            extra.update(ports.tiles(x0,y0,dx,dy))
        require(not extra.intersection(rock),"piece already in foreground")
        added += len(extra)
        output.extend(start)
        for v in range(y,y+h):
            output.append("".join("1" if (u,v) in rock or (u,v) in extra else "0"
                                  for u in range(x,x+w)))
    return ("\n".join(output)+"\n").encode("ascii"),added


def compare(boards,plans,rooms,rock):
    count = 0
    for n,rules in plans.items():
        got,gain = grid(rules,rooms,rock)
        require(got==boards[n],"different projection for "+", ".join(rules["users"]))
        count += gain
    return count


def nodes(obj):
    return [list(p) for p in obj.nodes]


def actors(rooms):
    """Independent once-per-room selectors, not inputs extracted from a movie."""
    terms = certificate("gateway")["geometry"]
    require(sorted(set(b.tag for r in rooms.values() for b in r.bodies.values()))==
            terms["entityTypes"],"unknown class")
    old = certificate("spindle")["sections"]["facts"]
    for k,claim in old.items():
        observed = sorted([b.tag,b.x,b.y,b.width or None,b.height or None,nodes(b)]
                          for b in rooms[k].bodies.values() if b.tag in
                          ("jumpThru","zipMover","crumbleBlock","spring","fallingBlock"))
        require(observed==claim, "Spindle object: "+k)
    for k,claim in certificate("fairlead12")["actors"]["actors"].items():
        observed = sorted([b.tag,b.ident,b.x,-b.y,nodes(b)] for b in rooms[k].bodies.values()
                          if b.tag in ("jumpThru","zipMover","fallingBlock"))
        require(observed==sorted(claim), "Fairlead object: "+k)
    # Fairlead's list above is for supports, not all objects. In
    # particular the 12a spring is independently included in Ridge.
    active = certificate("ridge")["terrain"]["moving"]
    for t,v in active.items():
        observed = sorted([b.x,b.y,b.width,b.height,*nodes(b)]
                          for k in ("11","12","12a") for b in rooms[k].bodies.values()
                          if b.tag==t)
        require(observed==v, "Ridge motion: "+t)
    nine = certificate("switch9")["terrain"]
    shifts = [dict(type=b.tag,id=b.ident,x=b.x,y=b.y,width=b.width,
                   height=b.height,nodes=nodes(b)) for b in rooms["9b"].triggers.values()]
    require(rooms["9b"].spawns==nine["respawns"] and shifts==nine["changes"], "9b restart")
    for k,v in detours.entries().items():
        r = rooms[k]
        require(v["spawns"]==r.spawns and v["types"]==sorted({b.tag for b in r.bodies.values()})
                and v["triggers"]==sorted({q.tag for q in r.triggers.values()}),"late room: "+k)
        if k=="10":
            require(v["platforms"]==[[b.tag,b.x,b.y,b.width,b.height,nodes(b)]
                    for b in r.bodies.values() if b.tag in ("jumpThru","zipMover","crumbleBlock")],
                    "west platforms")
        if k=="11z":
            require(v["launch"]==[[b.x,b.y,nodes(b)] for b in r.bodies.values()
                    if b.tag=="cassette"], "launch nodes")
    end = rooms["end"]
    final = list(end.triggers.values())+[b for b in end.bodies.values() if b.tag=="jumpThru"]
    require([[b.tag,b.x,b.y,b.width,b.height,b.event] for b in final] ==
            doc("data/crest.json")["goal"],"city boundary")
    return (sum(len(v.bodies) for v in rooms.values()),sum(len(v.triggers) for v in rooms.values()),
            sum(len(v.spawns) for v in rooms.values()))


def cut_check(rooms, rock):
    port = doc("data/port-slices.json")
    bounds, walls = ports.projection_input(port)
    openings = {(i,int(row)) for row,parts in port["empty"].items()
                for lo,hi in parts for i in range(lo,hi+1)}
    require({k:v.bounds for k,v in rooms.items()}==bounds,"changed chamber bounds")
    require(max(x for x,y in rooms["10"].spawns)==port["tenRespawnMax"]
            and sorted(rooms["11"].spawns)==port["westRespawns"], "portal respawn")
    require(walls <= rock and not openings & rock,"counterfactual side wall")
    lock = doc("data/lock-cuts.json")
    bars = {(i,j) for j,row in lock["rows"] for i in row}
    require(bars<=rock and all(not rooms[k].triggers for k in lock["emptyTriggers"]),
            "middle segment screen")
    high = doc("data/upper-cuts.json")
    count = 0
    for y,spans in high["bands"].items():
        for a,b,c in spans:
            require(a<=b and c in (0,1) and
                    all(int((i,int(y)) in rock)==c for i in range(a,b+1)), "upper crossing")
            count += b-a+1
    require(count==high["count"],"missing cut")
    table = detours.broad.Board(manifests()).data
    require(all((k in rock)==bool(s) for k,s in table.items()),"late assembled board")
    return (len(walls),len(openings),len(bars),count,len(table))


def probes(boards, plans, rooms, rock):
    """Damage in-memory proposals only, never the reference file."""
    def reject(fn, message, *args):
        try:
            fn(*args)
        except towpath.Invalid as e:
            require(message in str(e), "wrong refusal: "+str(e))
            return 1
        raise ValueError("damage not detected: "+message)

    # A cropped seam is not a substitute for the actual solid scene.
    name = next(k for k,t in plans.items() if t.get("rule")=="receiver")
    p = {name:plans[name]}
    cuts = rock - {(484,-266)}
    n = reject(compare, "different projection", boards,p,rooms,cuts)
    changed = deepcopy(plans[name])
    changed["origin"][0] += 1
    n += reject(compare, "different projection", boards,{name:changed},rooms,rock)
    # Merely obtaining all 16 masks in the wrong order does not suffice.
    multi = next(k for k,t in plans.items() if t["shape"][0]==16)
    wrong = deepcopy(plans[multi])
    wrong["solid"].reverse()
    n += reject(compare, "different projection", boards,{multi:wrong},rooms,rock)
    copies = deepcopy(rooms)
    obj = next(b for b in copies["end"].triggers.values() if b.tag=="eventTrigger")
    copies["end"].triggers[obj.ident] = replace(obj,event="")
    n += reject(actors, "city boundary", copies)
    frozen = deepcopy(rooms)
    frozen["12"].spawns = list(reversed(frozen["12"].spawns))
    n += reject(actors,"late room: 12", frozen)
    return n


def check(path, exported=None, controls=False):
    boards, plans, summary = inventory()
    rooms,filler,rock = mapfile.read(path)
    report = dict(index=summary,rooms=len(rooms),solid=len(rock),objects=actors(rooms),
                  cuts=cut_check(rooms,rock),extra=compare(boards,plans,rooms,rock))
    if controls:
        report["refused"] = probes(boards,plans,rooms,rock)
    if exported:
        report["export"] = mapfile.compare_export(exported,rooms,filler)
    return report


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--map",type=Path,help="original 1-ForsakenCity.bin")
    ap.add_argument("--export",type=Path,help="optional pinned JSON export")
    ap.add_argument("--controls",action="store_true",help="check five deliberate discrepancies")
    arg = ap.parse_args()
    if (arg.export or arg.controls) and not arg.map:
        ap.error("--export and --controls need --map")
    if not arg.map:
        print("Index only (no game map read):", inventory()[2])
    else:
        print("Compared against the local map:", check(arg.map,arg.export,arg.controls))
