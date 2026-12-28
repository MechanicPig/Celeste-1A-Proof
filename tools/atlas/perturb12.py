"""Controlled counterfactuals. A passing test does not establish a fee.

Commands compile deliberately weakened copies outside the repository and
require the archived outcomes. Merely crashing is not a positive control.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import time

from .chain import certificate
from .network import networks
from .store import manifests, raw, require, sha
from .physical import write, local


def edit(src,a,b):
    require(src.count(a)==1,"non-unique mutation")
    return src.replace(a,b)


def gate(src):
    z=edit(src,"    if(143-1-l<=20&&height<=2744&&u<=325)lift=false;","")
    x,y=z.index("void terminal(){"),z.index("void early(")
    require(x<y,"missing diagnostic site")
    z=z[:x]+"void terminal(){++exits;}\n"+z[y:]
    z=edit(z,"    if(victory<0){victory=parent;finalKey=address(x,y,q,a,0);finalA=a;}",
           '''    cout<<"Bid "<<l<<" "<<height<<" "<<u<<" "<<left<<" "<<neck<<" "<<lift<<" ";
    print(address(x,y,q,a,0),a);
    cout<<" "<<int(a.d)<<" "<<int(a.leg)<<" "<<int(a.i1)<<" "<<int(a.extra)<<endl;''')
    z=edit(z,"thread_local int victory=-1;","[[maybe_unused]] thread_local int victory=-1;")
    require(sha(z.encode())==certificate("slalom12")["controls"]["shadow"]["shadow"],
            "wrong release")
    return z


def pressure(lines,normal):
    hit=sorted(s for s in lines if s.startswith("Bid "))
    ordinary=[s for s in lines if not s.startswith("Bid ")]
    require(ordinary[:-1]==normal[:-1] and ordinary[-1]==
            edit(normal[-1]," terminal 0"," terminal 128"),"run changed before cutoff")
    a=[list(map(int,s.split()[1:])) for s in hit]
    require(len(a)==128 and all(r[3:6]==[0,0,1] and r[8]==6 for r in a),"wrong type")
    triples=Counter(tuple(row[:3]) for row in a)
    require([[*k,n] for k,n in sorted(triples.items())]==
            certificate("slalom12")["controls"]["shadow"]["trips"],"wrong heights")
    require(sha(("\n".join(hit)+"\n").encode())==
            "bcc183269466830c5535ac117fd6083246c670646637099bb957124b32f29bfa","altered deposit")
    return len(a)


def plans():
    d=networks()["slalom12"]["jobs"]["dwon"]
    spec=d["programs"]["source"]
    require(spec["args"]==["cells","140","64","0","-","keep"] and not d["parents"],"dwon inputs")
    yield ("dwon",gate(raw(spec["kernel"]).decode()),d["inputs"],spec["args"],
           raw(spec["ledger"]).decode().splitlines())
    q=certificate("needle12a")["negative"]
    jobs=manifests()["needle12a"]["tasks"]
    require(len(q)==12,"missing branch")
    for name,a in q.items():
        cur=jobs[a["owner"]]
        require(cur["kernel"]["id"]==a["base"] and cur["args"]==
                ["g",str(a["horizon"]),cur["args"][2],"0","-","-"],"mutant base")
        t=raw(cur["kernel"]).decode()
        for x,y in a["changes"]:
            t=edit(t,x,y)
        require(sha(t.encode())==a["edited"] and name==a["control"],"mutant digest")
        yield (name,t,cur["inputs"],cur["args"],a["reason"])


def run(key,source,inputs,args,expected):
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="compare12-") as path:
        root=Path(path)
        src,exe=root/"compare.cpp",root/"compare"
        src.write_bytes(source.encode("utf8"))
        for name,item in inputs.items():
            write(local(root,name),item)
        flags=["-fopenmp","-ffp-contract=off","-march=x86-64-v3","-DLANES=1"] if key=="dwon" else []
        subprocess.run(["g++","-std=c++20","-O3","-msse4.1","-Wall","-Wextra","-Werror",
                        "-fmax-errors=3",*flags,str(src),"-o",str(exe)],cwd=root,check=True,timeout=240)
        p=subprocess.run(["prlimit","--as=14800000000","--",str(exe),*args],input=b"",
                         cwd=root,capture_output=True,env={**os.environ,"MALLOC_ARENA_MAX":"6"},
                         timeout=2400)
        lines=p.stdout.decode("ascii").splitlines()
        err=p.stderr.decode("ascii").strip()
        if key=="dwon":
            require(not p.returncode,"pressure runtime")
            result=pressure(lines,expected)
        else:
            if expected.startswith("failed"):
                require(p.returncode==5 and re.fullmatch("failed clearance [0-9]+ 0 1",err),
                        "not an alarm")
                result=err
            else:
                require(not p.returncode and lines,"missing control end")
                result=lines[-1]
            require(result==expected,"control drift "+key)
        print("Counterfactual",key,result,round(time.monotonic()-start,2),flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tests",nargs="*")
    ap.add_argument("--all",action="store_true")
    m=ap.parse_args()
    tasks={p[0]:p for p in plans()}
    if not m.tests and not m.all:
        print(" ".join(tasks))
        return
    require(platform.system()=="Linux" and platform.machine()=="x86_64","linux x86-64")
    require(not (m.tests and m.all) and len(set(m.tests))==len(m.tests) and
            set(m.tests)<=tasks.keys(),"select controls")
    todo=tasks if m.all else m.tests
    for k in todo:
        run(*tasks[k])
    print("OK perturb12",len(todo))


if __name__=="__main__":
    main()
