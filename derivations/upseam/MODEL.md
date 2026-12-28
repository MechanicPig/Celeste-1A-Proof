# upseam · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[JumpBoundary.lean](JumpBoundary.lean)

- [check.py](#src-check-py)
- [upseam.py](#src-upseam-py)

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Fresh checked imports in a temporary directory; no live game, no remote."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
root=here.parents[1]
lean=root/"host_port/toolchain/lean-4.24.0-windows/bin/lean.exe"
def checked(args,env):
    r=subprocess.run([str(lean),"-DwarningAsError=true",*map(str,args)],env=env,cwd=root,
                     capture_output=True,text=True,encoding="utf-8",timeout=120)
    if r.returncode or any(x in r.stdout+r.stderr for x in ("sorryAx","Lean.ofReduceBool")):
        raise ValueError(r.stdout+r.stderr)
    return r.stdout

if __name__=="__main__":
    env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
    subprocess.run([sys.executable,str(here/"upseam.py")],env=env,check=True,timeout=120)
    with tempfile.TemporaryDirectory(dir=here) as d:
        env["LEAN_PATH"]=d
        checked(["-o",Path(d)/"End52.olean",root/"optimality/end52/End52.lean"],env)
        out=checked([here/"JumpBoundary.lean"],env)
        if "UpSeam.distinguishes" not in out:raise ValueError("missing declarations")
        print(out,end="")
~~~~~~

<a id="src-upseam-py"></a>
## upseam.py

[回到本节](README.md)

~~~~~~python
"""Observe authentic 12a -> end entries; test the input-boundary quotient.

Uses only documented C# 'serve' on a saved chapter start (not any game bridge).
No human TAS, state patching, or kernel launched. The archived input heads are
witnesses/counterexample opportunities, never a cover of chapter routes.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/"host_port"))
from oracle import join, rows_from_receipt, sha, sim

def need(x,msg):
    if not x: raise ValueError(msg)
def read(p):return json.loads(p.read_text(encoding="utf-8-sig"))
def wslpath(p):
    p=p.resolve();return "/mnt/"+p.drive[0].lower()+"/"+p.as_posix().split(":/",1)[1]
def compact(a):return json.dumps(a,ensure_ascii=False,separators=(",",":"))

REPO=ROOT.parents[2]/"simulator"
EXE=REPO/"build/cuda-smoke-d204b63/csharp/celeste-sim"
START=ROOT/"continuation/fresh.state"
def runs(requests):
    cmd=["wsl.exe","--exec","env","CELESTE_SIM_MAPS="+wslpath(REPO/"maps"),
         wslpath(EXE),"serve","--state",wslpath(START)]
    out=subprocess.run(cmd,input="".join(compact(r)+"\n" for r in requests),encoding="utf-8",
                       stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=100)
    res=[json.loads(line) for line in out.stdout.splitlines() if line.strip()]
    need(len(res)==len(requests) and all(r["ok"] and not r.get("warnings") for r in res),
         "unexpected or incomplete simulator result")
    return res
def req(inputs):
    return dict(inputs=inputs, stop_on_room=False,rows="last",player=True,time=True,digest=True)
def final(r):return r["frames"][-1]
def checksame(r,q):
    planvars=[k for k in r["player"] if r["player"][k]!=q["player"][k]]
    return {"visibleEqual":final(r)==final(q),"timeEqual":r["time"]==q["time"],
            "worldDigestEqual":r["digestWorld"]==q["digestWorld"],
            "differentExportedPlayerFields":sorted(planvars)}
def run():
    archive=ROOT/"fork1/kemap"
    heads=sorted(archive.glob("*.head"))
    need(len(heads)>0,"missing authentic chapter-start heads")
    raw={}
    for h in heads:
        rooms=rows_from_receipt(h); need(len(rooms)==19,"wrong head")
        raw[h.stem]=sim.expand(join(rooms,enter_after_last=True))
    # First compare ready states under the SAME last five neutral samples.
    seq=[]; keys=[]
    def add(key,frames):
        keys.append(key);seq.append(req(sim.compress(frames)))
    for tag,frames in raw.items():add(("census",tag),frames[:-5]+[""]*5)
    walltags=["3900_0_-1_0","3900_0_1_0"]
    for who in walltags:add(("wall",who),raw[who][:-5]+[""]*5+["R"])
    # One identical room word through its exit. All 40 actor-frozen
    # transition samples below have the same horizontal input; the only
    # difference is the history of J/K. Always compare the SAME suffix.
    tag="3896_1_0_0"; before=raw[tag][:-40]
    for label,word in (("long",["R,J"]*40),("fresh",["R"]*39+["R,J"])):
        for suffix in ([],["R,J"]):add(("canary",label,len(suffix)),before+word+suffix)
    # In the 16-setting constructive certificate, a neutral sample clears
    # the jump binding, it need not clear the movement/aim axes. Run each
    # setting from three different head-of-transition held histories.
    masks=["R","R,J","R,K","R,J,K"]
    for init in (0,1,3):
        for m,mask in enumerate(masks):
            for c in (range(5) if m else (0,)):
                w=([masks[0]]*c+[mask]*(5-c)) if m else [mask]*5
                add(("set",init,m,c),before+[masks[init]]*35+w)
    rs=dict(zip(keys,runs(seq)))
    ref=rs["canary","long",0]
    def ready(r,expected_frame=None):
        f=final(r)[0]
        need(r["stop"]=="done" and r["room"]=="end" and not r["transitioning"] and
             any(e==[f,"entered","end"] for e in r["events"]),"not exactly at entered")
        if expected_frame is not None:need(f==expected_frame,"not same absolute frame")
        need(r["time"]%170000==0 and r["chapterTime"] is None,"old snapshot time contract")
    for tag in raw:ready(rs["census",tag])
    need(ref["time"]==2841*170000,"time control")
    ready(ref); ready(rs["canary","fresh",0],final(ref)[0])
    pair=checksame(ref,rs["canary","fresh",0])
    need(all(pair[k] for k in ("visibleEqual","timeEqual","worldDigestEqual")),"bad same-seam setup")
    permitted={"Input.Jump.bufferCounter","MInput.Previous"}
    need(set(pair["differentExportedPlayerFields"])==permitted,
         ("unexpected same-protocol diffs",pair))
    need(ref["player"]["DashDir"]==[0,-1] and ref["player"]["dashAttackTimer"]>0 and
         final(rs["canary","long",1])[3:5]==[10.833354,-105] and
         final(rs["canary","fresh",1])[3:5]==[170,-160],"no wallbounce discrimination")
    # Counterexample independent of chosen last key or jump-buffer edge:
    # same prepared neutral seam inputs, same X, attack, direction, posture
    # evidence, old movement direction AND wall-boost time. Opposite boost dir.
    common=("Position","Speed","movementCounter","StateMachine.State","Stamina","Dashes",
            "dashAttackTimer","DashDir","Facing","wasDucking","moveX","wallBoostTimer",
            "wallSpeedRetentionTimer","MInput.Current","MInput.Previous","Input.Jump.bufferCounter",
            "Input.Jump.consumed","Engine.FreezeTimer")
    wcase=[]
    for who in walltags:
        a=rs["census",who];p=a["player"];b=rs["wall",who]
        need(b["time"]-a["time"]==170000 and b["room"]=="end","wrong first step")
        wcase.append({"head":who,"sha256":sha(archive/(who+".head")),"entryPaid":a["time"]//170000,
                      "common":{k:p[k] for k in common},"wallBoostDir":p["wallBoostDir"],
                      "firstRight":final(b),"firstStamina":b["player"]["Stamina"]})
    need(wcase[0]["common"]==wcase[1]["common"] and
         [w["wallBoostDir"] for w in wcase]==[-1,1] and
         [w["firstRight"][3] for w in wcase]==[-119.16665,10.833354],
         "opposite wallboost receipt")
    def credit(v):
        import struct
        f=lambda a:struct.unpack("<f",struct.pack("<f",a))[0]
        count=0
        for _ in range(5):
            v=f(v-f(0.0166667))
            count+=v>0
        return count
    for k,r in rs.items():
        if k[0]!="set":continue
        _,init,m,c=k; ready(r,final(ref)[0]);p=r["player"]
        need(credit(p["Input.Jump.bufferCounter"])==c and final(r)==final(ref) and
             r["digestWorld"]==ref["digestWorld"] and r["time"]==ref["time"],
             ("failed to set free entry credit",k))
    fields=("Position","Speed","movementCounter","AutoJump","varJumpSpeed","varJumpTimer",
            "Dashes","Stamina","jumpGraceTimer","forceMoveXTimer","dashCooldownTimer",
            "dashAttackTimer","DashDir","Facing","wallSpeedRetentionTimer","wallSpeedRetained",
            "wallBoostTimer","hopWaitX","currentLiftSpeed","liftSpeedTimer","Engine.FreezeTimer")
    lists={k:Counter() for k in fields}
    buckets=defaultdict(list)
    for tag in raw:
        p=rs["census",tag]["player"]
        for k in fields:lists[k][compact(p[k])]+=1
        buckets[p["Position"][0],p["dashAttackTimer"],tuple(p["DashDir"])].append(tag)
    examples={}
    for label in ("long","fresh"):
        r=rs["canary",label,0];p=r["player"]
        examples[label]={k:p[k] for k in ("Position","DashDir","dashAttackTimer","MInput.Current",
                                           "MInput.Previous","Input.Jump.bufferCounter")}
        examples[label].update(firstRJ=final(rs["canary",label,1]),time=r["time"],readyFrame=final(r)[0])
    return {"reference":"C# offline simulator; world digest is a control, not a proof of state equivalence",
            "binarySHA256":sha(EXE),"startSHA256":sha(START),
            "testPrefixSHA256":sha(archive/"3896_1_0_0.head"),"entryHeads":len(raw),
            "fixedTailForCensus":"last 5 raw inputs neutral","byField":lists,
            "xAttackDirBuckets":len(buckets),"jumpCanary":examples,
            "canaryComparison":pair,"wallBoostCanary":wcase,
            "constructiveClassChecks":sum(k[0]=="set" for k in rs)}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--write",action="store_true")
    args=ap.parse_args(); r=run();target=HERE/"receipt.json"
    if args.write:target.write_text(json.dumps(r,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    need(r==read(target),"version/receipt changed")
    print("heads",r["entryHeads"],"distinct X+attack+dir",r["xAttackDirBuckets"],"interfaces",r["constructiveClassChecks"])
    for name,e in r["jumpCanary"].items():
        print(name,e["dashAttackTimer"],e["Input.Jump.bufferCounter"],e["firstRJ"][3:5])
    print("wallBoostDir and same R",[(w["wallBoostDir"],w["firstRight"][3]) for w in r["wallBoostCanary"]])
~~~~~~
