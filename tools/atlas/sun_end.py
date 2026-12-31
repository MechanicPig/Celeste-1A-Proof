"""Remainders after read 53. One checked necessary mask, then a second sweep."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import platform
import struct
import subprocess
import tempfile

from . import crossbar as cb, crosskern as ck, dock, network, sun_ray, sundial as sun
from .physical import process
from .store import raw, require, sha

FINGERPRINT = "6c2098413bb0ff81ff2df3b2669a9729614fe11ca69a72ec462796264fa310c7"
KEYS = ("trunk","seq","tags")
PASSES = ("red","fine")
SIZES = (234,200)
U = struct.Struct("<I")


def catalogue():
    b = (sun.HERE/"finish.json").read_bytes()
    require(sha(b)==FINGERPRINT,"tail catalogue")
    r = json.loads(b)
    require(tuple(r)==KEYS+PASSES,"tail keys")
    return r


def trunk(b):
    a = 0
    for k,n in zip(("north","k7"),SIZES):
        part = b[a:a+80*n]
        require(len(part)==n*80 and sha(part)==sun.index()[k]["last"],"unpaid remainder "+k)
        for t,x,y,q in struct.iter_unpack("<4i64x",part):
            require(t==53 and 20<=x<240 and 64<=y<240 and 0<=q<10,"residual layout")
        a+=80*n
    require(a==len(b),"trailing residuals")


def layout(b,last,stride):
    i=total=0
    for t in range(54,last+1):
        require(i+4<=len(b),"short page count")
        n, = U.unpack_from(b,i)
        require((n>0)==(t%stride==0) and n<=30000000,"page alignment")
        i+=4+32*n
        total+=n
        require(i<=len(b),"truncated date")
    require(i==len(b),"extra dates")
    return total


def read(rec):
    data={}
    for k in KEYS:
        spec = rec[k]
        require(spec["file"]=="cases/sundial/"+k+".xz","unexpected source")
        data[k] = raw(spec)
    trunk(data["trunk"])
    layout(data["seq"],63,3)
    layout(data["tags"],109,2)
    return data


def publisher(net,cache):
    with tempfile.TemporaryDirectory(prefix="full-dive-") as temp:
        f=Path(temp)/"warrant"
        network.load_frontier(cache,cb.parent(net,"north"),f)
        b=f.read_bytes()
        require(sha(b)==sun.index()["north"]["parent"],"dive source")
        v=dock.pages("dive",b,dock.books())
        seq=b"".join(v[i] for i in range(54,64))
        require(seq==raw(catalogue()["seq"]),"incomplete fourth block")


def verify_log(k,lines):
    require(k in PASSES and len(lines)==58,"short continuation")
    old = 144 if k=="red" else 173
    count=prev=marked=cross=0
    events=[]
    for t,row in enumerate(lines[:-1],54):
        a=list(map(int,row.split()))
        require(len(a)==10 and min(a)>=0 and a[:2]==[t,old],"broken tail "+k)
        _,_,keep,removed,x,y,z,speed,bad,reached=a
        require(0<=bad-marked<=old-prev and reached>=cross,"red or crossing history")
        require(max(y,z)<=x<=404 and speed<=30000 and (x>0)==bool(keep),"position report")
        require(not removed or t<=63 and t%3==0 or k=="fine" and t%2==0 and t<110,
                "off-date rejection")
        if reached!=cross:
            events.append((t,reached-cross))
        count+=old-prev
        old,prev=keep+removed,removed
        cross,marked=reached,bad
    require(old==0 and lines[-1]==f"Accepted 434 {marked} {cross}","tail not empty")
    if k=="red":
        require(events==[(108,28),(109,1147),(110,16886)] and marked==39726603,
                "projection untested")
    else:
        require(not events and not marked,"early passage")
    return count,events


def check():
    net=network.networks()
    r=catalogue()
    a=read(r)
    used = {}
    for k in PASSES:
        require(sha(sun_ray.build(net,k=="fine"))==r[k]["code"],"tail program "+k)
        used[k]=verify_log(k,sun.text(k,r[k]))
    return dict(discharged=sum(SIZES),proposals=layout(a["tags"],109,2),traffic=used)


def remove_one(b):
    n,key=struct.unpack_from("<II",b)
    require(n==76 and key&0xffffff==152+(126<<9),"first label")
    return U.pack(n-1)+b[36:]


def run(k,control=False):
    require(k in PASSES and (not control or k=="red"),"unknown validation mode")
    net=network.networks()
    r=catalogue()
    code=sun_ray.build(net,k=="fine")
    require(sha(code)==r[k]["code"],"unverified source")
    with tempfile.TemporaryDirectory(prefix="rays-") as root:
        d=Path(root).resolve()
        pieces=read(r)
        pieces["cells"]=raw(ck.node(net,"b")["inputs"]["cells"])
        for name,data in pieces.items():
            (d/name).write_bytes(data)
        args=["cells",*KEYS]
        exe=network.compile_program({"kernel":code},d)
        print("Running continuation",k,flush=True)
        output=process(exe,d,args,limit=1400)
        require(sha(output)==r[k]["out"] and output==(sun.HERE/(k+".out")).read_bytes(),
                "different physical continuation")
        if control:
            (d/"tags").write_bytes(remove_one(pieces["tags"]))
            reject(exe,d,args,output)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--parents",type=Path)
    p.add_argument("--run",action="store_true")
    p.add_argument("--control",action="store_true")
    a=p.parse_args()
    require(not a.control or a.run,"--control needs --run")
    print(check(),flush=True)
    if a.parents:
        publisher(network.networks(),a.parents)
        print("Full dive continuation matched",flush=True)
    if a.run:
        require(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
        for k in PASSES:
            run(k,k=="red" and a.control)
        print("All residuals checked",flush=True)


def reject(exe,d,args,out):
    p=subprocess.run(["prlimit","--as=6800000000","--",exe,*args],
                     cwd=d,capture_output=True,timeout=1400)
    require(p.returncode==7 and p.stderr==b"unexpected transfer 108 405 116\n"
            and sha(p.stdout)=="a5cae7e52f22fa8f5f436ea6bca4eda852c1bf6741759ae7543fa1eaee6701c3",
            "expected the supported passage, not a different failure")
    base=out.splitlines()[:54]
    cut=p.stdout.splitlines()
    require(len(cut)==len(base) and all(x.split()[:8]==y.split()[:8] for x,y in zip(base,cut))
            and int(cut[1].split()[8])==int(base[1].split()[8])+1,"negative control movement")
    print("Removing one item at 54 loses a real audit branch at 108 (not a game route).",flush=True)


if __name__=="__main__":
    main()
