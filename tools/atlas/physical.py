"""Independent, fixed-command runner for the upstream C++20 calculations."""
from __future__ import annotations

import os
import hashlib
from .layers import intervals
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import time

from .store import extract, manifests, raw, require, sha


def write(target, spec):
    with target.open("wb") as f:
        extract(spec,f)


def local(root, label):
    require(re.fullmatch(r"[\w.-]+",label) and not label.startswith("."), "task slot")
    return root / label


def process(exe, root, args, feed=b"", limit=510):
    cmd=["prlimit","--as=14800000000","--",str(exe),*args]
    proc=subprocess.run(cmd,cwd=root,env={**os.environ,"MALLOC_ARENA_MAX":"6"},
                        input=feed,stdout=subprocess.PIPE,timeout=limit,check=True)
    return proc.stdout


def split(exe, root, args, job, key, before):
    require(args[6:]==["1",str(job["days"]),"a","b"],"stage arguments")
    for leg, data in intervals(job,before):
        start,end = leg["lo"],leg["hi"]
        src, dest = "slot"+str(start-1),"slot"+str(end)
        print("Layer",key,start,end,flush=True)
        actual=process(exe,root,args[:6]+[str(start),str(end),src,dest])
        require(actual==data, "restart output "+key+" "+str(end))
        if leg["to"]:
            f=root/dest
            require(f.stat().st_size==8+64*leg["last"], "cut width")
            with f.open("rb") as stream:
                require(hashlib.file_digest(stream,"sha256").hexdigest()==leg["to"],
                        "frontier mismatch")
        if start>1:
            (root/src).unlink()
    # intervals() proves that the checked chunks reconstruct before exactly.
    return before


def offered(exe,root,args,job,key):
    """80-byte player states; each stage sells a disjoint chunk of the wire."""
    require(args[6:]==["1",str(job["days"]),"a","b"],"seller arguments")
    records=[]
    packets=[]
    last=0
    for part in job["launches"]:
        start,end=part["lo"],part["hi"]
        require(start==last+1 and start<=end,"seller gap")
        src,dest="round"+str(last),"round"+str(end)
        print("Launch",key,start,end,flush=True)
        actual=process(exe,root,args[:6]+[str(start),str(end),src,dest])
        require(sha(actual)==part["report"],"seller counts")
        records.append(actual)
        packets.append((root/"g.sold").read_bytes())
        (root/"g.sold").unlink()
        if end!=job["days"]:
            f=root/dest
            require(f.stat().st_size==8+80*part["last"], "seller frontier length")
            with f.open("rb") as stream:
                require(hashlib.file_digest(stream,"sha256").hexdigest()==part["sha"],
                        "seller frontier")
        if last:
            (root/src).unlink()
        last=end
    require(last==job["days"],"partial relay")
    (root/"g.sold").write_bytes(b"".join(packets))
    return b"".join(records)


def canonical(data,order):
    if order is None:
        return data
    require(0<order<=1024 and len(data)%order==0, "split record")
    return b"".join(sorted(data[i:i+order] for i in range(0,len(data),order)))


def run(group, key, j):
    require(platform.system()=="Linux" and platform.machine()=="x86_64", "Linux x86-64")
    start = time.monotonic()
    print("Start", group, key, flush=True)
    flags = j.get("flags",[])
    require(all(f in ("-fopenmp","-ffp-contract=off","-march=x86-64-v3","-O2","-msse4.1",
                      "-Wall","-Wextra","-Werror","-Wno-unused-variable") or
                re.fullmatch(r"-D[A-Za-z0-9_]+=\d+", f) for f in flags), "unrecognised compiler flag")
    with tempfile.TemporaryDirectory(prefix="1a-") as tmp:
        root=Path(tmp)
        code=root/"law.cc"
        exe=root/"law"
        write(code,j["kernel"])
        for label, spec in j["inputs"].items():
            write(local(root,label), spec)
        cmd = ["g++", "-std=c++20", "-O3", "-msse4.1", "-Wall", "-Wextra", "-Werror",
               "-fmax-errors=3", *flags, str(code), "-o", str(exe)]
        subprocess.run(cmd,check=True,cwd=root,timeout=180)
        args = j["args"]
        require(all(re.fullmatch(r"[-\w+.]+",a) for a in args), "unexpected argument")
        before=raw(j["ledger"])
        if "launches" in j:
            actual=offered(exe,root,args,j,key)
        elif "split" in j:
            actual=split(exe,root,args,j,key,before)
        else:
            # Three older scalar searches are indivisible and inspect over
            # 2.5 billion edges each. They get a separate wall budget. The
            # byte tests and address-space cap are identical for all runs.
            long=(group=="harbor9" and key in ("hot22zb","issue25","issue28"))
            actual=process(exe,root,args,raw(j["stdin"]) if "stdin" in j else b"",
                           limit=1500 if long else 510)
        if before!=actual:
            for i,(a,b)in enumerate(zip(actual.splitlines(),before.splitlines()),1):
                require(a==b,f"{group}/{key} line {i}: {a[:100]!r} != {b[:100]!r}")
            require(False,f"{group}/{key}: byte length {len(actual)} != {len(before)}")
        for label, spec in j["outputs"].items():
            value=canonical(local(root,label).read_bytes(),spec.get("row"))
            require(value==raw(spec),"external result "+label)
        print("Verified",group,key,sha(actual),round(time.monotonic()-start,2),flush=True)
