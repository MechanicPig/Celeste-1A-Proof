"""Recompile Sundial entries and all 26 pairs; authenticate both residual streams."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import platform
import struct
import tempfile

from . import crossbar as cb, crosskern as ck, cross_play, network, sundial as sun
from .physical import process
from .store import require, sha


def link(net,cache):
    for k in cb.SPECIAL:
        r = sun.index()[k]
        with tempfile.TemporaryDirectory(prefix="publisher-") as temp:
            dest = Path(temp)/"original"
            network.load_frontier(cache,cb.parent(net,k),dest)
            piece = cb.extract(net,k,dest.read_bytes(),r["end"])
            require(piece==sun.prior(net,k,r),"incorrect extension "+k)
            print("Complete publisher matched",k,len(piece),flush=True)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def initial_speed(chunk):
    # 16 bytes of header, then 16 shorts and a 16-byte control field.
    from array import array
    import sys
    require(sys.byteorder=="little" and array("h").itemsize==2 and
            len(chunk)%64==0,"expected 16-bit fields")
    v=array("h")
    v.frombytes(chunk)
    for i in (8,9,*range(16,24)):
        require(max(v[i::32])<=462*6,"unbounded horizontal input")


def inspect_port(k,r,p):
    require(digest(p)==r["targets"],"missing or changed port")
    with p.open("rb") as f:
        counts = Counter()
        while chunk:=f.read(64*65536):
            require(len(chunk)%64==0,"incomplete alarm")
            initial_speed(chunk)
            for field in (7,8,12):
                require(not any(chunk[48+field::64]),"unlicensed initial rights")
            counts.update(a[0] for a in struct.iter_unpack("<i60x",chunk))
        require([list(v) for v in sorted(counts.items())]==r["dates"],"different dates "+k)


def check_roots(cache):
    for k in ck.BASE:
        inspect_port(k,cb.index()[k],cache/k)
        inspect_port(k,sun.index()[k],cache/("late"+k))


def head(net,cache):
    for k in ck.BASE:
        print("Earlier",k,flush=True)
        cross_play.execute(net,k,cache,False)
    for k in sun.SPARE:
        print("Entry",k,flush=True)
        execute(net,k,cache,cache,False)
    check_roots(cache)
    print("All four sources matched",flush=True)


def execute(net,k,cache,roots,control):
    rec = sun.index()[k]
    code = sun.fetch(net,k)
    require(rec["code"]==sha(code),"unexpected physical law "+k)
    data,args = sun.inputs(net,k,rec)
    with tempfile.TemporaryDirectory(dir=cache) as temp:
        path = Path(temp)
        for name,body in data.items():
            (path/name).write_bytes(body)
        if k in ck.EDGE:
            p = cache/ck.EDGE[k]
            require(digest(p)==rec["incoming"],"different parents")
            os.link(p,path/"seed")
        elif k in ck.STEPS:
            for name in ck.BASE:
                os.link(roots/name,path/("Silk"+name))
                os.link(roots/("late"+name),path/("late"+name))
        exe = network.compile_program({"kernel":code},path)
        out = process(exe,path,args,limit=2400)
        require(sha(out)==rec["out"] and out==(sun.HERE/(k+".out")).read_bytes(),
                "different dated output "+k)
        if k in ck.BASE:
            os.link(path/"port",cache/("late"+k))
        if k not in ck.STEPS:
            return
        cross_play.checkfile(k,rec,path/"catches",out)
        if k in ("north","k7"):
            p = path/"trunk"
            require(digest(p)==rec["last"] and p.stat().st_size==80*int(out.split()[-1]),
                    "changed remainder")
        if k in ck.EDGE.values():
            os.link(path/"catches",cache/k)
        if k=="b" and control:
            (path/"catches").unlink()
            cross_play.reject(exe,path,args,out)
            cross_play.checkfile(k,rec,cache/k,out)


ORDER = ("b","late","c","d",*ck.EARLY,"e","f","g",*ck.RISE,*ck.STR)


def pairs(net,cache,roots,control):
    check_roots(roots)
    require(sorted(ORDER)==sorted(ck.STEPS),"query list")
    for i,k in enumerate(ORDER):
        print("Pair",k,flush=True)
        execute(net,k,cache,roots,control)
        for prev in set(ck.EDGE.values()):
            p = cache/prev
            if p.is_file() and all(ck.EDGE.get(u)!=prev for u in ORDER[i+1:]):
                p.unlink()
        print("Matched",k,flush=True)
    print("26 transfers checked; still need the 434 residuals",flush=True)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--parents",type=Path,help="seven full flow.py publishers")
    a.add_argument("--control",action="store_true",help="shorten b by one date")
    mode = a.add_mutually_exclusive_group()
    mode.add_argument("--run",action="store_true",help="entries then pairs")
    mode.add_argument("--write-head",type=Path,help="entries only, save initial streams in a new directory")
    mode.add_argument("--read-head",type=Path,help="pairs only, check initial streams from --write-head")
    o = a.parse_args()
    require(not o.control or o.run or o.read_head,"need b for control")
    print(sun.transfer(),flush=True)
    net = network.networks()
    if o.parents:
        link(net,o.parents)
    if not (o.run or o.write_head or o.read_head):
        return
    require(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    if o.write_head:
        o.write_head.mkdir()
        head(net,o.write_head.resolve())
        return
    with tempfile.TemporaryDirectory(prefix="sundial-") as t:
        cache = Path(t).resolve()
        if o.run:
            head(net,cache)
        pairs(net,cache,o.read_head.resolve() if o.read_head else cache,o.control)


if __name__=="__main__":
    main()
