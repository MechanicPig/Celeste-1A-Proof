"""Cantor full replay. Rebuild the first-rider streams in a private temporary directory."""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import platform
import subprocess
import tempfile

from . import cantor as t, cantor_code as code, dove
from .store import require, sha


def compare_riders(name, data, streams):
    pair = (name, name+"Check")
    geometry = t.STOCK[name][0]
    excerpt = code.reference(geometry)["outputs"]["riders"]
    size = excerpt["size"]
    for k in pair:
        b = streams[k]
        counts = Counter()
        last = 0
        for d,x,y,q in dove.RIDER.iter_unpack(b):
            require(last<=d and 117<=x<=155 and y==200 and 0<=q<=9, "Cantor row")
            counts[d] += 1
            last = d
        require(last==t.STOCK[k][1] and [counts[j] for j in range(last+1)]==data[k]["volume"]
                and sha(b)==data[k]["stream"], "Cantor stream "+k)
    def sort(k):
        b = streams[k]
        return sorted(b[i:i+64] for i in range(0,len(b),64))
    require(sort(name)==sort(name+"Check"),"Cantor two stock orders")
    old = streams[name][:size]
    require(sha(old)==excerpt["id"],"Cantor Dovetail prefix")
    if name=="normal":
        streams["short"] = old


def mutation(b):
    rows = t.pages(b,100,16000000)
    p = rows[24]
    require(tuple(p)==(1,116+(1040-793)*512+(1<<25)), "Cantor unique square")
    rows[24] = memoryview(bytes(4))
    return b"".join(rows)


def reject(work,exe,args,report):
    # Same invocation and mask except one required field at d=25.
    p = work/"test"
    p.write_bytes(mutation(p.read_bytes()))
    proc = subprocess.run([*exe,*args],input=b"",cwd=work,capture_output=True,timeout=1500)
    good = report.splitlines(keepends=True)
    require(proc.returncode==7 and proc.stdout==b"".join(good[:35])
            and proc.stderr==b"alarm 36 163 204\nrejected 36 1 1\n","Cantor damaged mask")
    print("Rejected",proc.stderr.decode("ascii").strip(),flush=True)


def execute(k,data,tables,streams,control=False):
    row = data[k]
    job = t.build(k,tables)
    require(t.ticket(job,t.feed_info(data))==row["job"], "Cantor inputs "+k)
    s,files,args,feed = job
    if feed:
        files["feed"] = streams[feed]
    report = t.read(k,row)
    print("Start",k,*args,flush=True)
    with tempfile.TemporaryDirectory(prefix="cantor-") as tmp:
        work = Path(tmp).resolve()
        exe = str(work/"replay")
        subprocess.run(["g++",*t.FLAGS,"-x","c++","-","-o",exe],
                       input=s,cwd=work,timeout=240,check=True)
        for name,b in files.items():
            (work/name).write_bytes(b)
        prefix = ["prlimit","--as=8100000000","--fsize=45000000","--",exe]
        proc = subprocess.run([*prefix,*args],input=b"",cwd=work,capture_output=True,
                              check=True,timeout=1500)
        require(proc.stdout==report, "Cantor replay mismatch "+k)
        if k in t.STOCK:
            streams[k] = (work/args[-1]).read_bytes()
            require(sha(streams[k])==row["stream"], "Cantor rider digest")
            if k.endswith("Check"):
                compare_riders(k[:-5],data,streams)
        if control:
            require(k=="needle","Cantor control target")
            reject(work,prefix,args,report)
        print("Verified",k,sha(proc.stdout),row.get("stream","-"),flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run",action="store_true",help="Compile and compare the selected jobs")
    p.add_argument("--control",action="store_true",help="Also demand rejection of a lost state")
    p.add_argument("keys",nargs="*")
    a = p.parse_args()
    data = t.index()
    require(set(a.keys)<=data.keys() and len(a.keys)==len(set(a.keys)), "Cantor job set")
    if not a.run:
        require(not a.keys and not a.control,"use --run")
        print("Cantor:",t.check(),flush=True)
        return
    require(platform.system()=="Linux" and platform.machine()=="x86_64",
            "Cantor replay requires Linux x86-64")
    tables = t.supports(data)
    names = set(a.keys or data)
    if a.control:
        names.add("needle")
    for k in list(names):
        if k in t.STOCK or k in t.MOTION:
            root = k.removesuffix("Check") if k in t.STOCK else (
                "left" if k=="infant" else "normal")
            names.update((root,root+"Check"))
    streams = {}
    for k in data:
        if k in names:
            execute(k,data,tables,streams,k=="needle" and a.control)


if __name__=="__main__":
    main()
