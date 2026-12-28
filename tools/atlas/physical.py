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


def process(exe, root, args, feed=b""):
    cmd=["prlimit","--as=14800000000","--",str(exe),*args]
    proc=subprocess.run(cmd,cwd=root,env={**os.environ,"MALLOC_ARENA_MAX":"6"},
                        input=feed,stdout=subprocess.PIPE,timeout=510,check=True)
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
        if "split" in j:
            actual=split(exe,root,args,j,key,before)
        else:
            actual=process(exe,root,args,raw(j["stdin"]) if "stdin" in j else b"")
        if before!=actual:
            for i,(a,b)in enumerate(zip(actual.splitlines(),before.splitlines()),1):
                require(a==b,f"{group}/{key} line {i}: {a[:100]!r} != {b[:100]!r}")
            require(False,f"{group}/{key}: byte length {len(actual)} != {len(before)}")
        for label, spec in j["outputs"].items():
            require(sha(local(root,label).read_bytes())==spec["id"], "external result " + label)
        print("Verified",group,key,sha(actual),round(time.monotonic()-start,2),flush=True)
