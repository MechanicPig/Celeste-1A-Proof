"""Recreate the unrestricted horizontal-lift control and both dry controls.

The older negative controls that turn off a physical case are not needed
to reconstruct these three sufficient bounds.
"""
import json
from pathlib import Path
import platform
import subprocess
import tempfile

from .chain import certificate
from .store import manifests,raw,require as need,sha


UNITS="derivations/hem/units/"
TAGS={"A":"A","W":"U","I":"I"}


def terrain():
    tasks=manifests()["archway10"]["tasks"]
    field=tasks["low"]["inputs"]["g"]
    need(all(q["inputs"]["g"]==field for q in tasks.values()),"separate fields")
    data=raw(field)
    need(sha(data)==certificate("shuttle10")["closure"]["map"],"different survey")
    rows=data.decode("ascii").splitlines()
    n=int(rows[0])
    tiles=rows[n+1:]
    need(n==11 and len(tiles)==39 and
         all(len(r)==62 and set(r)<={"0","1"} for r in tiles),"tile extent")
    up=[list(map(int,s.split()))for s in rows[1:n+1]]
    need(all(len(r)==4 and r[-1]==3 for r in up),"spike extent")
    return tiles,up


def sheet():
    cells,spikes=terrain()
    t=certificate("shuttle10")["cuts"]
    p=t["boards"]
    need(p==[[3720,2320,16],[3816,2216,16],[3960,2336,16]] and
         t["items"]==[[3928,2320]],"sources")
    def line(a):
        return " ".join(map(str,[len(a)]+[i for x in a for i in x]))
    grid=["1 3672 -2416 140 156 219 152 200 0 0",
          line([(x-3672,2416-g,w,5)for x,g,w in (p[1],p[2],p[0])]),
          line([(x-8,y-8,w,h)for x,y,w,h in spikes]),"0","0"]
    grid.extend(row[1:47]for row in cells[1:38])
    return ("\n".join(grid)+"\n").encode("ascii")


def load(tag):
    f="grid-through"+tag+".json"
    claim=certificate("hem")
    ref=json.loads(raw(dict(file=UNITS+f,id=claim["files"][f])))
    broad=tag=="I"
    inc="lift.inc" if broad else "both.inc"
    pads={"572":12} if broad else {"381":8,"472":20,"572":12}
    code=raw(dict(file=UNITS+inc,id=ref["source"][0],pad=pads))
    driver=raw(dict(file=UNITS+"beam.cpp",id=ref["source"][2]))
    inputs=[code,sheet(),driver]
    need(list(map(sha,inputs))==ref["source"],"nonidentical inputs")
    return inputs,ref


def claim(tag,ref):
    summary=certificate("hem")["scans"]["through"+tag]
    header,rows=ref["header"],ref["rows"]
    need(ref["key"]=="through"+tag and header==[ord(TAGS[tag]),9,142,
           summary["expanded"],summary["firstWrites"]],"window")
    n=len(rows)
    need(1<n<=header[2] and all(len(r)==15 and r[0]==i and
         r[11]>0 and r[-1]==int(i==n)for i,r in enumerate(rows,1)),"daily signals")
    checkpoints=[]
    for col in (3,4,6,13):
        event=rows[-1][col]
        need(0<event<n and [z[col]for z in rows]==[0]*(event-1)+[event]*(n+1-event),
             "missed first crossing")
        checkpoints.append(event)
    need(all(i<j for i,j in zip(checkpoints,checkpoints[1:])) and
         checkpoints+[n]==summary["cut"] and rows[-2][-3]==summary["before"]<2411,
         "through scans")
    return n


def prices():
    proof={t:claim(t,load(t)[1])for t in TAGS}
    need(list(proof.values())==[139,138,134],"unsorted diagnostics")
    return proof


def live():
    need(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    with tempfile.TemporaryDirectory(prefix="early10-")as tmp:
        root=Path(tmp)
        built=None
        for t,origin in TAGS.items():
            files,ref=load(t)
            n=claim(t,ref)
            if files!=built:
                for f,b in zip(("warp.inc","ten","beam.cpp"),files,strict=True):
                    (root/f).write_bytes(b)
                subprocess.run(["g++","-msse4.1","-std=c++20","-O3","-Wall","-Wextra",
                      "-Werror","-I.","beam.cpp","-o","beam"],cwd=root,check=True,timeout=300)
                built=files
            data=subprocess.check_output(["./beam","ten",origin,"9","142"],
                                         cwd=root,timeout=1800)
            rows=[list(map(int,l.split()))for l in data.splitlines()]
            need(rows==[ref["header"],*ref["rows"]],"day conflict "+t)
            print("Verified",t,n,"days,",rows[0][3],"expanded",flush=True)
    print("OK hem",len(TAGS))


if __name__=="__main__":
    live()
