"""Materialize verification DAGs without publishing multi-gigabyte frontiers.

A consumer receives a parent's actual output, not a union reconstructed from
its small receipt. An optional compressed cache is checked on *every* read.
No cache entry certifies a producer: a complete verification requests every
job and executes it even if identical intermediate data exist.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import struct
import subprocess
import tempfile
import time

from .store import ROOT, require, raw, sha
from .physical import write, local, process


def records(job, side):
    spec=job["programs"][side]
    raw(spec["kernel"])
    lines=raw(spec["ledger"]).decode("ascii").splitlines()
    state=[list(map(int,z.split())) for z in lines if z[:1].isdigit()]
    return lines,state


def networks():
    return {f.stem:json.loads(f.read_bytes()) for f in sorted((ROOT/"networks").glob("*.json"))}


def order(jobs, names):
    result=[]
    seen=set()
    def trace(n):
        if n in result:
            return
        require(n in jobs,"unavailable parent "+n)
        require(n not in seen,"dependency cycle "+n)
        seen.add(n)
        for origin in jobs[n]["parents"].values():
            ref=origin["key"]
            trace(ref)
            require(origin in jobs[ref]["outputs"].values(),"nonmatching producer "+ref)
        result.append(n)
    for n in names:
        trace(n)
    return result


def pathkey(ref):
    k=ref["id"]
    require(re.fullmatch("[a-f0-9]{64}",k) and ref["size"]>=0, "intermediate")
    return k+".gz"


def transfer(src,dest,record):
    size=0
    h=hashlib.sha256()
    while block:=src.read(1<<20):
        size+=len(block)
        require(size<=record["size"],"oversize supply")
        h.update(block)
        if dest is not None:
            dest.write(block)
    require(size==record["size"] and h.hexdigest()==record["id"],
            "frontier altered: "+record["key"])


def load_frontier(store,recipe,path):
    wire=store/pathkey(recipe)
    require(wire.is_file() and not wire.is_symlink(),"not a ledger file")
    with gzip.open(wire,"rb") as src,path.open("xb") as dst:
        transfer(src,dst,recipe)


def save_frontier(store,recipe,path):
    target=store/pathkey(recipe)
    require(not target.is_symlink() and path.is_file() and not path.is_symlink(),"not a file")
    if target.is_file():
        with path.open("rb") as src:
            transfer(src,None,recipe)
        with gzip.open(target,"rb") as src:
            transfer(src,None,recipe)
        return
    with tempfile.TemporaryDirectory(dir=store,prefix="deposit-") as temp:
        pending=Path(temp)/"layer.gz"
        with path.open("rb") as src, gzip.open(pending,"wb",compresslevel=1) as dst:
            transfer(src,dst,recipe)
        os.link(pending,target)


def compile_program(prog,work):
    src=work/"law.cc"
    exe=work/"law"
    kernel=prog["kernel"]
    if isinstance(kernel,bytes):
        # A locally reconstructed, digest-checked source. JSON manifests
        # cannot select this branch; their file verification is unchanged.
        src.write_bytes(kernel)
    else:
        write(src,kernel)
    flags=prog.get("flags",[])
    require(all(f in ("-fopenmp","-ffp-contract=off","-march=x86-64-v3",
                      "-Wno-unused-variable","-Wno-unused-parameter") or
                re.fullmatch(r"-D[A-Za-z0-9_]+=[0-9]+",f) for f in flags),"compiler flags")
    cmd=["g++","-std=c++20","-O3","-msse4.1","-Wall","-Wextra","-Werror",
         "-fmax-errors=3",*flags,str(src),"-o",str(exe)]
    subprocess.run(cmd,check=True,cwd=work,timeout=240)
    return exe


def compare(tag,result,proof):
    expected=raw(proof)
    if result!=expected:
        for i,(a,b) in enumerate(zip(result.splitlines(),expected.splitlines()),1):
            require(a==b,f"{tag} row {i}: {a[:82]!r} vs {b[:82]!r}")
        require(False,f"{tag} different output {len(result)} vs {len(expected)}")


def shorten(src,dst,depth):
    """Earlier expiry: copy layers 1..depth-1, then use an empty stop page."""
    require(1<=depth<=500,"invalid depth")
    with src.open("rb") as f, dst.open("xb") as out:
        for _ in range(depth-1):
            size=f.read(4)
            require(len(size)==4,"missing layer")
            n,=struct.unpack("<I",size)
            require(n<=1<<26,"infeasible layer")
            data=f.read(4*n)
            require(len(data)==4*n,"truncated field")
            out.write(size)
            out.write(data)
        require(len(f.read(4))==4,"no final page")
        out.write(bytes(4))


def first_pages(src,dst,n):
    """Keep the full first n pages, including all last-day observations."""
    require(1<=n<=500,"invalid depth")
    with src.open("rb") as f,dst.open("xb") as out:
        for _ in range(n):
            header=f.read(4)
            require(len(header)==4,"no page")
            size,=struct.unpack("<I",header)
            require(size<=1<<26,"unbounded page")
            payload=f.read(4*size)
            require(len(payload)==4*size,"missing member")
            out.write(header)
            out.write(payload)


def run_one(group,key,j,store):
    # Resolve phase helpers before launching a long C++ pass. Use an
    # immutable checkout for the complete run, including subsequent jobs.
    if group=="dovetail5":
        from .dove import prefix, riders, negative
    if group=="casement6":
        from .quotes import rerun
    if group=="foundry6" and j["parents"]:
        from .ferry6 import deliver
    if group=="watershed6":
        from .valley import intake, emit
        from .echo import check as echo
    if group=="arbor6":
        from .valley import arbor_buy, verify_output
        from .toll6 import flip
    if group in ("arbor6","watershed6"):
        from .valley import paired
    if group=="strake6a":
        from .dock import supply, release
        from .account6 import issue as inspect6, reject as control6
        from .toll6 import rail_headroom
    if group=="gondola8":
        from .cable import prepare, issue
    if group=="gable4":
        from .packets import inspect
        from .critical import negative as gable_probe
    begin=time.monotonic()
    print("Flow",group,key,flush=True)
    with tempfile.TemporaryDirectory(prefix="receiver-") as tmp:
        work=Path(tmp)
        for label,spec in j["inputs"].items():
            write(local(work,label),spec)
        for label,recipe in j["parents"].items():
            load_frontier(store,recipe,local(work,label))
        if group=="foundry6" and j["parents"]:
            deliver(work,key)
        if group=="arbor6" and j["parents"]:
            arbor_buy(work,key)
        if group=="watershed6" and not j["outputs"]:
            intake(work,key)
        if group=="strake6a":
            supply(work,key)
        if group=="gondola8":
            prepare(work,key)
        for role,prog in j["programs"].items():
            print("Run",group,key,role,flush=True)
            for name,r in j["outputs"].items():
                if role=="audit" and r.get("both"):
                    local(work,name).unlink()
            exe=compile_program(prog,work)
            args=prog["args"]
            require(all(re.fullmatch(r"[-\w+.]+",a) for a in args),"unsafe argument")
            if group=="casement6":
                data=rerun(exe,work,key,j,args,prog["ledger"])
            else:
                data=process(exe,work,args,limit=2400)
            compare(key+"/"+role,data,prog["ledger"])
            for name,r in j["outputs"].items():
                if r.get("after","source")==role or r.get("both"):
                    f=local(work,name)
                    if "prefix" in r:
                        shorten(local(work,"bank"),f,r["prefix"])
                    if "copy" in r:
                        first_pages(local(work,"bank"),f,r["copy"])
                    if group=="dovetail5" and "through" in r:
                        prefix(work,f,r)
                    if group=="gondola8":
                        issue(work,key,name)
                    if group=="watershed6":
                        emit(work,key)
                        if key=="echoA":
                            print("Spring return",echo(f.read_bytes()),flush=True)
                    if group=="arbor6":
                        verify_output(work,key)
                        flip(key,f.read_bytes())
                    if group in ("arbor6","watershed6"):
                        paired(work,group,key)
                    if group=="strake6a":
                        release(work,key,name)
                        inspect6(key,name,work)
                        if key=="year":
                            rail_headroom(f.read_bytes())
                    save_frontier(store,r,f)
                    if group=="gable4":
                        inspect(key,name,f)
            if group=="strake6a" and role=="audit":
                control6(key,work,exe,args)
            if group=="gable4" and key in ("chart","five") and role=="audit":
                gable_probe(key,exe,work,prog)
            if group=="dovetail5":
                if role=="audit" and "riders" in j["outputs"]:
                    riders(work,key)
                if key=="hot1":
                    negative(exe,work,args)
                    print("Damaged mask rejected",group,key,flush=True)
            print("Compared",group,key,role,sha(data),round(time.monotonic()-begin,2),flush=True)
        require(all(spec.get("after","source") in j["programs"]
                    for spec in j["outputs"].values()),"unaccounted output")
    print("Rebuilt",group,key,round(time.monotonic()-begin,2),flush=True)


def run(group,jobs,requested,store):
    require(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    require(requested and len(set(requested))==len(requested),"job selection")
    todo=order(jobs,requested)
    store=store.resolve()
    store.mkdir(parents=True,exist_ok=True)
    for name in todo:
        obj=jobs[name]
        # An unrequested ancestor can be supplied by a cached exact byte
        # string. It is not counted as rebuilt. A requested node never is.
        if name not in requested and obj["outputs"] and all(
                (store/pathkey(r)).is_file() for r in obj["outputs"].values()):
            print("Supplied",group,name,flush=True)
            continue
        run_one(group,name,obj,store)
    print("OK",group,len(requested),flush=True)
