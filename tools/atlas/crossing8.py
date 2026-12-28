"""Rebuild the last low crossing, two lost-information controls, and the
first dates of *all* side approaches from 7.  No saved game / viewport.
"""
from __future__ import annotations
import itertools
import json
import platform
from pathlib import Path
import subprocess
import tempfile

from .store import require as need, raw, sha
from .chain import certificate
from .crane7 import solid


BASE = "derivations/aqueduct/units/"
LANES = {"east":"D,26", "noClock":"N,25", "all":"F,25",
         "main":"A,65", "retained":"W,65", "reset":"R,34"}


def terrain(loose):
    facts=certificate("spindle")["sections"]["facts"]["8"]
    plates=[]
    soft=[]
    for kind,x,y,w,h,nodes in facts:
        need(not nodes,"moving fixture")
        if kind=="jumpThru":
            plates.append((x-2696,y+1856,w,5))
        elif kind=="crumbleBlock":
            soft.append((x-2696,y+1856,w,8))
        elif kind=="fallingBlock":
            need([x,y,w,h]==[2808,-1800,16,56],"slab")
        else:
            need(kind=="spring" and (x,y)==(2944,-1680),"spring")
    need(len(facts)==9 and len(soft)==2 and len(plates)==5,"fixtures")
    # In the controller file the narrow upper plank is listed second.
    plates=[plates[i] for i in (0,2,1,3,4)]
    if loose:
        soft.extend((112,56+i,16,56) for i in range(146))
    def line(arr):
        return " ".join(map(str,[len(arr),*itertools.chain.from_iterable(arr)]))
    v=["2 2696 -1856 20 36 175 24 152 184 184",line(plates),"0",
       "1 240 170 16 6",line(soft)]
    for j in range(-235,-202):
        nums=[]
        for i in range(334,380):
            falling=351<=i<353 and -225<=j<-218
            fixed=solid(i,j)
            need(not (fixed and falling),"blocked shaft")
            nums.append("1" if fixed or (falling and not loose) else "0")
        v.append("".join(nums))
    return ("\n".join(v)+"\n").encode("ascii")


def inputs():
    ink=certificate("aqueduct")["files"]
    spec=json.loads(raw({"file":BASE+"flow-east.json","id":ink["flow-east.json"]}))
    codes=spec["source"]
    a=raw(dict(file=BASE+"kernel.inc",id=codes[0],pad={"511":12}))
    b=raw(dict(file=BASE+"eight.cpp",id=ink["eight.cpp"]))
    seq=[a,terrain(False),terrain(True),b]
    need(list(map(sha,seq))==codes,"A/D terrain digests")
    return dict(zip(("kernel.inc","fixed","loose","eight.cpp"),seq,strict=True))


def totals(name,z):
    head=z["head"]
    k,cut,mode,switch=z["key"].split(",")
    need(z["key"]==LANES[name]+",393248,0" and
         len(head)==14 and head[:4]==[ord(k),int(cut),int(mode),int(switch)] and
         head[4]>0,"wrong run")
    a=z["rows"]
    end=a[-1]
    days=[r[0] for r in a]
    need(all(len(row)==14 for row in a) and
         days==list(range(6 if k=="W" else 1,end[0]+1)) and end[0]<=int(cut),
         "incomplete read interval")
    need(all(not r[10] and (r is end or not r[9]) for r in a),"early acceptance")
    for c in (1,2,3,7,9,11,12,13):
        need(all(r[c]==(0 if r[0]<end[c] else end[c]) for r in a),"non-causal event")
    for c in (4,5,6,8):
        need([r[c] for r in a]==sorted(r[c] for r in a),"prefix range")
    need((head[5]>0 and end[9]==end[0]) or
         (not head[5] and end[0]==int(cut) and not end[9]),"truncated end")
    return [end[c] for c in (0,1,2,3,7,9,11,12)]


def tables(files):
    a=certificate("aqueduct")
    out={}
    for key in LANES:
        name="flow-"+key+".json"
        z=json.loads(raw({"file":BASE+name,"id":a["files"][name]}))
        need(z["source"]==list(map(sha,files.values())) and
             totals(key,z)==a["scans"][key],"Aqueduct record "+key)
        out[key]=z
    return out


def live():
    need(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    files=inputs()
    results=tables(files)
    with tempfile.TemporaryDirectory(prefix="east8-") as tmp:
        root=Path(tmp)
        for f,b in files.items():
            (root/f).write_bytes(b)
        subprocess.run(["g++","-msse4.1","-std=c++20","-O3","-Wall","-Wextra",
                        "-Werror","-I.","eight.cpp","-o","eight"],
                       cwd=root,timeout=300,check=True)
        for name,z in results.items():
            cmd=["./eight","fixed","loose",*z["key"].split(",")]
            lines=subprocess.check_output(cmd,cwd=root,timeout=1200).splitlines()
            a=[list(map(int,row.split())) for row in lines]
            need(a==[z["head"],*z["rows"]],"complete D ledger "+name)
            print("Verified",name,len(a)-1,"rows, last read",a[-1][0],flush=True)
    print("OK aqueduct",len(results))


if __name__=="__main__":
    live()
