"""An independent re-entry guard. Do not require the entire historic
86-read moving proof: the two-camera branch has paid 80 already.
"""
from __future__ import annotations
import json
from pathlib import Path
import platform
import struct
import subprocess
import tempfile

from .chain import certificate
from .store import raw,manifests,sha,require as need


UNITS="derivations/cleft11/units/"


def data(k):
    old=certificate("cleft11")["files"]
    def get(name,path=None,**kwargs):
        return raw(dict(file=UNITS+(path or name),id=old[name],**kwargs))
    b=get("frozen.inc",pad={"389":8,"481":20,"583":12})
    board=get("frozen.txt","frozen.grid")
    src=get("frozen.cpp")
    row=json.loads(get("seats-"+k+".json"))
    need(row["key"]==k and row["src"]==list(map(sha,(b,board,src))) and
         row["payload"]==old["seats-"+k+".bin"],"cold receipt")
    g=board.decode("ascii").splitlines()
    need(g[:5]==["2 3408 -2704 300 316 8 312 303 -1000 -1000","1 296 272 24 5",
                 "0","1 256 242 16 6","1 248 88 40 8"] and len(g)==52,"cold fixtures")
    v=raw(manifests()["vernier11"]["tasks"]["root"]["inputs"]["g"])
    tiles=v.decode("ascii").splitlines()[10:]
    for j,s in enumerate(g[5:]):
        need(len(s)==51 and set(s)<={"0","1"},"row width")
        if not j:continue
        for i,bit in enumerate(s):
            static=467<=423+i<469 and -320<=-341+j<-316
            need((bit=="1")== (static or tiles[j-1][i]=="1"),"frozen car")
    return {"t.inc":b,"board":board,"go.cpp":src},row


def dates(k,c):
    refs=certificate("cleft11")["receipts"][k]["scans"]
    z=c["rows"]
    maxday={"wide":97,"respawn":74}[k]
    need(len(z)==maxday and
         all(len(r)==29 and r[0]==i and not r[6] and r[10]>=2401 and
             (i>=44 or not r[-1])for i,r in enumerate(z,1)),"cold span")
    for col in [7,11,12,*range(14,28)]:
        a=[r[col]for r in z]
        need(a==sorted(a),"cumulative")
    need(c["size"]==4*len(z)+14*sum(r[-1]for r in z) and
         sum(r[-1]for r in z)==refs["count"],"payload extent")
    need(z[40][:11]==refs["first"] and z[-1]==refs["last"] and
         [r[1]for r in z]==[0]*40+[41]*(len(z)-40) and
         not any(r[5]for r in z[:58]),"early heat or exit")
    return z[40][1]


def decode(c,payload):
    need(sha(payload)==c["payload"] and len(payload)==c["size"],"frozen packets")
    p=0
    curve=[]
    for r in c["rows"]:
        n,=struct.unpack_from("<I",payload,p)
        p+=4
        need(n==r[-1],"page")
        old=-1
        mx=hi=0
        for key,v,b,clk,gr,attack in struct.iter_unpack("<IHHHHH",memoryview(payload)[p:p+14*n]):
            col,sub=divmod(key,240)
            x,y=divmod(col,160)
            code,leg=divmod(sub,3)
            need(old<key and x<29 and y<=151 and (1<=code<=34 or 59<=code<=78)
                 and (not leg or 25<=code<=34) and max(v,b)>205 and
                 1<=clk<=12 and gr<=5 and attack<=18,"cold packet")
            need(v<=r[16+x//6]and b<=r[21+x//6]and y+2507<=r[27],"envelope")
            old=key
            mx=max(mx,v,b)
            hi=max(hi,y+2507)
        p+=14*n
        curve.append([n,mx,hi])
    need(p==len(payload) and
         curve==certificate("cleft11")["receipts"][c["key"]]["scans"]["curve"],
         "page measurements")


def live():
    need(platform.system()=="Linux" and platform.machine()=="x86_64","Linux x86-64")
    with tempfile.TemporaryDirectory(prefix="frozen11-") as tmp:
        folder=Path(tmp)
        for k in ("wide","respawn"):
            files,c=data(k)
            dates(k,c)
            for f,content in files.items():
                (folder/f).write_bytes(content)
            if k=="wide":
                subprocess.run(["g++","-O3","-msse4.1","-std=c++20","-Werror","-Wall","-Wextra",
                                "go.cpp","-o","phase"],cwd=folder,check=True,timeout=300)
            out=subprocess.check_output(["./phase","board",str(len(c["rows"])),k,k+".bin"],
                                        cwd=folder,timeout=1400)
            need([list(map(int,row.split()))for row in out.splitlines()]==c["rows"],
                 "static clock "+k)
            decode(c,(folder/(k+".bin")).read_bytes())
            print("Verified",k,len(c["rows"]),"days,",sum(z[-1] for z in c["rows"]),
                  "packets",flush=True)
    print("OK frozen11 2")


if __name__=="__main__":
    live()
