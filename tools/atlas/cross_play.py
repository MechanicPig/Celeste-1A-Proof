"""Serial Crossbar replay and linkage to the compressed flow.py cache."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile

from . import crossbar as cb, crosskern as ck, network
from .physical import process
from .store import require, sha


def link(net,cache):
    for k in cb.SPECIAL:
        rec = cb.index()[k]
        with tempfile.TemporaryDirectory(prefix="publisher-") as temp:
            dest = Path(temp)/"original"
            network.load_frontier(cache,cb.parent(net,k),dest)
            piece = cb.extract(net,k,dest.read_bytes(),rec["end"])
            require(piece==cb.packed(net,k,rec),"prefix disagrees "+k)
            print("Full publisher matched",k,len(piece),flush=True)


def artifacts(k):
    if k in ck.BASE:
        return "port6"
    if k in ck.STEPS:
        return "catches"
    return None


def checkfile(k,rec,f,log):
    with f.open("rb") as stream:
        digest = hashlib.file_digest(stream,"sha256").hexdigest()
    require(digest==rec["targets"],"different catches "+k)
    if k in ck.BASE:
        values = Counter(row[0] for row in struct.iter_unpack("<4i16h16B",f.read_bytes()))
        require([list(pair) for pair in sorted(values.items())]==rec["dates"],"different roots")
    else:
        width = 80 if k in ("north","k7") else 64
        require(f.stat().st_size==width*int(log.splitlines()[-1].split()[2]),"short output")


def reject(exe,path,args,log):
    # On the actual first ledger, challenge the immediately preceding date.
    # No error other than a completed, nonempty last layer is accepted.
    n = int(args[1])
    short = [args[0],str(n-1),*args[2:]]
    proc = subprocess.run(["prlimit","--as=6800000000","--",str(exe),*short],
                          cwd=path,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=600)
    tail = proc.stdout.splitlines()
    require(proc.returncode==3 and proc.stderr==b"uncaught\n" and
            tail==log.splitlines()[:-2] and tail and int(tail[-1].split()[4])>0,
            "not the expected unfinished bridge")
    print("Rejected shortened b at",n-1,"still pending",int(tail[-1].split()[4]),flush=True)


def execute(net,k,cache,control):
    rec = cb.index()[k]
    code = ck.build(net,k)
    require(sha(code)==rec["code"],"unexpected execution source")
    data,args = cb.inputs(net,k,rec)
    with tempfile.TemporaryDirectory(dir=cache) as temp:
        here = Path(temp)
        for name,v in data.items():
            (here/name).write_bytes(v)
        if k in ck.EDGE:
            os.link(cache/ck.EDGE[k],here/"seed")
        elif k in ck.STEPS:
            for label in ck.BASE:
                os.link(cache/label,here/("Silk"+label))
        exe = network.compile_program({"kernel":code},here)
        actual = process(exe,here,args,limit=1800)
        require(sha(actual)==rec["out"] and actual==(ck.HERE/(k+".out")).read_bytes(),
                "different dated output "+k)
        output = artifacts(k)
        if output:
            checkfile(k,rec,here/output,actual)
            if k in ck.BASE or k in ck.EDGE.values():
                os.link(here/output,cache/k)
        if k=="b" and control:
            # The challenge also opens catches for writing. Never overwrite
            # the authenticated file already linked into the outgoing cache.
            (here/output).unlink()
            reject(exe,here,args,actual)
            checkfile(k,rec,cache/k,actual)


def selection(request):
    if not request:
        return list(cb.ALL)
    want = set(request)
    for key in request:
        if key not in ck.STEPS:
            continue
        k = key
        while k in ck.EDGE:
            k = ck.EDGE[k]
            want.add(k)
        want.update(ck.BASE)
    return [k for k in cb.ALL if k in want]


def replay(net,request,control):
    require(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    sequence = selection(request)
    require(not control or "b" in sequence,"control requires b")
    with tempfile.TemporaryDirectory(prefix="crossbar-") as dirname:
        cache = Path(dirname)
        for i,k in enumerate(sequence):
            print("Simulate",k,flush=True)
            execute(net,k,cache,control)
            for name in (*ck.BASE,*ck.STEPS):
                if (cache/name).is_file() and all(
                        ck.EDGE.get(u)!=name and not (name in ck.BASE and u in ck.STEPS and u not in ck.EDGE)
                        for u in sequence[i+1:]):
                    (cache/name).unlink()
            print("Matched",k,flush=True)
    print("Crossbar OK",len(sequence),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parents",type=Path,help="check all seven excerpts with a flow.py cache")
    parser.add_argument("--run",action="store_true")
    parser.add_argument("--only",nargs="+",choices=cb.ALL)
    parser.add_argument("--control",action="store_true")
    args = parser.parse_args()
    require(not(args.only or args.control) or args.run, "--run required")
    print(cb.check(),flush=True)
    net = network.networks()
    if args.parents:
        link(net,args.parents)
    if args.run:
        replay(net,args.only,args.control)


if __name__=="__main__":
    main()
