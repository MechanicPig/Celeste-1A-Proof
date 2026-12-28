"""Reconcile packaged byte streams, archived claims and the handoff graph."""
from __future__ import annotations

import hashlib
import lzma
from .chain import certificate, doc
from .layers import intervals, parse
from . import iris, shaft
from .transfer import links, seller, supplied, pressure, early_motor, pressure_days
from .store import extract, location, manifests, raw, require, sha, undelta


def unpack_mask(item):
    """Check count and strict sorting per page as well as the uncompressed ID."""
    encoded=location(item["file"]).read_bytes()
    require(sha(encoded)==item["compressed"],"mask archive")
    h=hashlib.sha256()
    hashes=[]
    stamps=0
    for n,a,b in undelta(lzma.decompress(encoded)):
        h.update(a);h.update(b)
        values=memoryview(b).cast("I")
        require(all(x<y for x,y in zip(values,values[1:])), "mask ordering")
        stamps+=n
        hashes.append(sha(a+b))
    require(len(hashes)==item["lens"] and stamps==item["stamps"] and
            hashes[-1]==sha(bytes(4)) and h.hexdigest()==item["id"], "mask body")
    return hashes


def check_index(record,heavy,seen):
    if "compressed" not in record:
        extract(record)
        return
    old=seen.get(record["id"])
    if old is not None:
        require(old[0]==record,"conflicting package")
        return
    require(sha(location(record["file"]).read_bytes())==record["compressed"],"compressed ID")
    detail=None
    if "lens" in record:
        require((record["stamps"]+record["lens"])*4==record["size"],"mask size")
        if heavy:
            detail=unpack_mask(record)
    elif heavy:
        extract(record)
    seen[record["id"]]=(record,detail)


def sockets(k,j,tables,heavy,seen):
    """Verify lenses between color refinements, including shortened budgets."""
    needs = j.get("requires",[])
    require(len(needs)==int("keep" in j["inputs"]), "missing prior "+k)
    for prev in needs:
        group,name=prev.split("/") if "/" in prev else (k,prev)
        old=tables[group]["tasks"][name]
        require(j["inputs"]["g"]==old["inputs"]["g"], "different handoff world")
        src=old["inputs"]["test"]
        dst=j["inputs"]["keep"]
        require(src["lens"]>=dst["lens"], "short producer")
        if src["lens"]==dst["lens"]:
            require(src==dst, "wrong inherited mask")
        elif heavy:
            a,b=(seen[x["id"]][1] for x in (src,dst))
            require(a[:len(b)-1]==b[:-1],"changed mask prefix")


def scalar(name,j,entry):
    rec=entry
    u=j["inputs"]
    require(name==rec["q"] and j["days"]==rec["n"] and
            u["g"]["id"]==rec["world"] and j["kernel"]["id"]==rec["code"] and
            j["ledger"]["id"]==rec["report"], "origin "+name)
    require(j["args"][:6]==["g",str(rec["n"]),str(rec["m"]),"0",
                           "test" if name in rec["masks"] else "-",
                           "keep" if rec["prior"] else "-"], "request "+name)
    require(j["args"][6:] in ([],["1",str(rec["n"]),"a","b"]), "unexpected suffix")
    require([x.split("/")[-1] for x in j.get("requires",[])]==
            ([rec["prior"]] if rec["prior"] else []),"prior label")
    require(set(rec["masks"])==set([name] if "test" in u else []) |
            set([rec["prior"]] if "keep" in u else []),"mask correspondence")
    for q,(_,v,n) in rec["masks"].items():
        item=u["test" if q==name else "keep"]
        require((item["lens"]==j["days"] or
                 (name=="issue23" and q=="hot22zb" and item["lens"]==56 and j["days"]==55) or
                 (name=="last" and q=="cam" and item["lens"]==80 and j["days"]==77))
                and item["id"]==v and
                item["stamps"]==n,"mask projection "+name)
    stream=raw(j["ledger"])
    if name in {"XA","XB","ordered"} and "g.arm" in j["outputs"]:
        rows,stats=parse(stream,rec["n"],sensors=pressure_days(j))
    elif "supplier" in j:
        rows,stats=supplied(name,j,stream)
    else:
        rows,stats=parse(stream,rec["n"])
    require(stats==rec["summary"] and stats["Cleared"]>0 and
            max(max(line[1:5]) for line in rows)==rec["peak"], "layer totals "+name)
    require(not rec.get("roots") or rows[0][1]==rec["roots"],"launch size")
    if "layers" in rec:
        require(rec["layers"]==sum(z[4] for z in rows), "layer count")
    if "split" in j:
        require(rec["stages"]==j["split"],"changed splits")
        intervals(j,stream)
    # A nonempty alarm set is never a rejection. It needs either further
    # refinement or a different explicitly identified discharge proof.
    if "test" in u:
        require(j["role"]=="colour" and stats["support"]==u["test"]["stamps"] and
                stats["terminal"]>0, "unsupported red "+name)
    else:
        require(j["role"]=="closed" and all(stats[t]==0 for t in
                ("support","terminal","tainted","red")),"open exit "+name)
    return stats["Cleared"]


def cold_roots(name):
    # Derived from the two walls and the four possible credit lifetimes.
    width=6 if name=="gap6" else 3
    bits={"pure15":15,"pure23":23,"gap6":0}[name]
    out=[]
    for x in range(3892,3909):
        for d in [-1,0,1]:
            gap=x-3892 if d<0 else 3908-x
            if d and gap>width:
                continue
            if name=="gap6" and (not d or gap<=3):
                continue
            for life in range(1,5) if d else (0,):
                out.append([0,x,0,10+bits,0,d*650,life,0])
    return out


def end_case(name,j,c):
    input_data=raw(j["stdin"])
    report=raw(j["ledger"]).decode("ascii").strip()
    if name=="hot":
        profile=doc("derivations/arch/terminal.json")["hot"]
        roots=[[0,x,18,0,0,0,0,0] for x in range(3892,3909)]
        require(report.splitlines()==profile["records"] and
                sha(input_data)==profile["inputSHA"],"uphill history")
    else:
        profile=c["profiles"][name]
        roots=profile["origins"]
        require(sha(report.encode())==profile["report"] and
                sha(input_data)==profile["inputs"], "end digest")
        if name!="positive":
            require(roots==cold_roots(name),"missing end label")
    require(j["kernel"]["id"]==profile["solver"] and
            j["args"]==list(map(str,profile["args"])),"end program")
    rows=str(len(roots))+"\n"+"".join(" ".join(map(str,v))+"\n" for v in roots)
    require(input_data.startswith(rows.encode()) if name=="positive" else
            input_data==rows.encode(), "wrong root encoding")
    keys="level first cells peak keep visits accepted digest traced".split()
    passes=[]
    for i,l in enumerate(report.splitlines(),1):
        z=("level "+l).split()
        require(z[::2]==keys,"end column names")
        p=dict(zip(keys,map(int,z[1::2]),strict=True))
        require(i==p["level"] and i<profile["args"][1] and
                p["traced"]==(4 if name=="positive" else 0), "end pass")
        passes.append(p)
    if name!="hot":
        require(profile["passes"]==passes,"end pass contents")
    if name=="positive":
        require(j["role"]=="control" and passes[-1]["first"]>0,"positive witness")
    else:
        require(j["role"]=="end" and j["days"]==46 and
                passes[-1]["first"]==passes[-1]["keep"]==passes[-1]["digest"]==0,
                "terminal before deadline")


def entries(k,c):
    if k=="harp11":
        return c["claims"]
    if k=="balcony9":
        return c["scans"]["rows"]
    if k=="harbor9":
        return c["jobs"]
    if k=="archway10":
        return {**c["jobs"],"ladder":c["witness"]["ladder"]}
    if k=="casement6":
        return {v["origin"]["q"]:v["origin"] for v in c["prices"]}
    if k=="linchpin6":
        return c["red"]
    if k=="ramp8":
        return c["ledger"]["items"]
    if k=="oriel12":
        return c["ledger"]["tables"]
    return c["runs"]["cases"]


def check(heavy=False):
    packages=manifests()
    studies=doc("data/studies.json")
    count=arcs=0
    seen={}
    require(set(packages)=={"archway10","needle12a","mull","ramp8","derrick7",
                            "oriel12","linchpin6","casement6","balcony9","harbor9","harp11","vernier11","cam9","iris1"}, "package set")
    schedule=shaft.check(packages)
    for k,group in packages.items():
        c=certificate(k)
        require(group["name"]==k and group["witness"]==studies[k]["original"],"base "+k)
        if k in ("cam9","iris1"):
            if k=="iris1":
                forward,small_margin=iris.check(group["tasks"],heavy)
            for j in group["tasks"].values():
                for spec in [j["kernel"],j["ledger"],*j["inputs"].values(),*j["outputs"].values()]:
                    check_index(spec,heavy,seen)
                if k=="cam9":
                    check_index(j["record"],heavy,seen)
                count+=1
            continue
        expected=({"hot","pure15","pure23","gap6","positive"}
                  if k=="mull" else entries(k,c))
        require(set(group["tasks"])==set(expected),"missing task "+k)
        for name,j in group["tasks"].items():
            for spec in [j["kernel"],j["ledger"],*j["inputs"].values(),*j["outputs"].values()]:
                check_index(spec,heavy,seen)
            if k=="mull":
                end_case(name,j,c)
            else:
                if k in {"balcony9","harbor9"}:
                    links(k,name,j,expected[name],packages)
                if k in {"harp11","vernier11"}:
                    pressure(name,j,expected[name],packages)
                if k=="harp11":
                    arcs+=scalar(name,j,early_motor(name,j,expected[name]))
                elif "launches" in j:
                    arcs+=seller(name,j,expected[name])
                else:
                    arcs+=scalar(name,j,expected[name])
            count+=1
    for k,group in packages.items():
        for j in group["tasks"].values():
            sockets(k,j,packages,heavy,seen)
    return {"jobs":count,"packed":len(seen),"scalar checks":arcs,
            "Iris forward":forward,"micropixel gap":small_margin,"shaft":schedule}
