# end52 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[End52.lean](End52.lean)

- [chamber.py](#src-chamber-py)
- [check.py](#src-check-py)
- [landmark.py](#src-landmark-py)

<a id="src-chamber-py"></a>
## chamber.py

[回到本节](README.md)

~~~~~~python
"""Source-bound, nondestructive checks for the last-eight-updates cut.
No enumeration of sample controls is used as a completeness argument.
"""
import argparse
import json
from pathlib import Path
import tempfile
from landmark import HERE, ROOT, clock, join, need, obs, read, rows_from_receipt, sha, sim

KB = ROOT.parents[1]/"local/kb_views/<local-view>/reference/celeste-source"
FILES = {
    "Celeste": ("Celeste","Input","Player","Actor","Level","Trigger","EventTrigger","CS01_Ending",
                "CutsceneEntity","ScreenWipe","AngledWipe","AreaData","PlayerDeadBody",
                "Bonfire","Memorial","GoldBerryCollectTrigger","WindController","JumpthruPlatform"),
    "Monocle": ("Engine","Scene","Calc","Coroutine","Hitbox","Tween"),
}

def test_map():
    a=read(ROOT/"game/map/Celeste_1-ForsakenCity_A.json")
    r=next(r for r in a["rooms"] if r["name"]=="end")
    old=read(ROOT/"fork1/race_resume/end.state")
    native=old["solids"]
    need(native["cellWidth"]==native["cellHeight"]==8,"native tile width")
    def native_solid(x,y):
        x=(x-native["origin"][0])//8
        y=(y-native["origin"][1])//8
        return native["rows"][y][x]=="1"
    tops=[]
    xlo=3936
    for x in range(xlo,4088,8):
        cells=[]
        for y in range(-3136,-3040,8):
            filled=r["solids"][(y-r["y"])//8][(x-r["x"])//8]!="."
            need(filled==native_solid(x,y),"chapter map does not match native collision grid")
            if filled: cells.append(y)
        need(cells and cells==list(range(min(cells),-3040,8)),"not a height field")
        tops.append(min(cells))
    need(min(tops)==-3080 and all(h in (-3080,-3072,-3064,-3056,-3048) for h in tops),
         "roof height changed")
    i=(4016-xlo)//8
    need(tops[i]==-3080 and tops[i:]==sorted(tops[i:]) and
         tops[(4000-xlo)//8:(4024-xlo)//8]==[-3080]*3,
         "ground rises again to the east of the committed dash")
    need([(e["type"],e["x"],e["y"]) for e in r["entities"]]==[
         ("memorial",4000,-3080),("jumpThru",3888,-3048),("bonfire",4096,-3056),
         ("memorialTextController",3944,-3120)],"new movement entity")
    wc=next(e for e in old["entities"] if e["type"]=="Celeste.WindController")["f"]
    need(wc["pattern"]==0 and wc["targetSpeed"]==old["level"]["wind"]==[0,0],"wind")
    return {"xCells":[xlo,4088],"topsByColumn":tops,"rangeY":[-3136,-3040],
            "alsoComparedTo":"fork1/race_resume/end.state:solids"}

def build():
    d=read(HERE/"landmark.json")
    nativeRoot=ROOT/"fork1/race_resume/end.state"
    nativePlan=ROOT/"fork1/race_resume/end.plan"
    head=join(rows_from_receipt(ROOT/d["origins"][0]["head"]),enter_after_last=True)
    nativeInputs=read(nativePlan)["inputs"]
    paths=[("2834-challenge",ROOT/d["root"],head,d["controlTail"]),
           ("recorded-room-replay",nativeRoot,[],nativeInputs)]
    scripts={}
    for folder,names in FILES.items():
        for n in names:
            rel=folder+"/"+n+".cs"
            scripts[rel]=sha(KB/rel)
    report={"sourceSHA256":scripts,"terrain":test_map(),"cases":[],
            "clock":"g=2834+n in challenge; measure first end_city overlap, native receipt separate"}
    for name,root,prefix,tail in paths:
        with sim.Sim(str(root)) as s,tempfile.TemporaryDirectory(dir=HERE) as t:
            raw=sim.expand(tail)
            earlier=sim.compress(raw[:54])
            z=s.run(prefix+earlier,stop_on_room=False)
            f=z.frames[-1]
            roomtrace=z.frames[-54:]
            need(clock(roomtrace,(3896 if prefix else 3897,-3033,0,-105,"Normal",1,False))[0]==45,
                 "wrong relative clock")
            need(z.stop=="done" and z.room=="end" and not z.transitioning and
                 abs(f.x-4019.0396)<0.001 and f.y==-3080 and abs(f.vx-431.1999)<0.001 and
                 (f.vy,f.state,f.dashes,f.on_ground)==(0,"Dash",0,True), "wrong chamber")
            # Last horizontal contact/return precedes the final cast. The
            # final cast is NEW, ground-converted RIGHT+DOWN, not retained
            # horizontal dash attack from room 12a.
            need(roomtrace[42].vx>340 and roomtrace[42].y<-3080 and
                 roomtrace[48].vy==-105 and roomtrace[48].dashes==1 and
                 all(o.state=="Dash" and o.vx==o.vy==0 and o.y==-3080
                     for o in roomtrace[49:53]) and "D" in raw[53] and "R" in raw[53],
                 "unexpected dash setup")
            # Anchor one tick earlier: after the paid button press, before
            # the three unpaid freeze updates and before direction sampling.
            start_raw=50
            begin=roomtrace[start_raw-1]
            need(round(begin.x)==4012 and abs(roomtrace[48].vx-359.333)<0.01 and
                 begin.y==-3080 and begin.state=="Dash" and begin.dashes==0,
                 "pre-direction cut")
            ck0=Path(t)/"cast-start"
            z.save(str(ck0),len(z.frames)-54+start_raw)
            with sim.Sim(str(ck0)) as c:
                w9=c.run(["12,R,D"],stop_on_room=False)
                need(w9.stop=="cutscene" and w9.detail=="end_city" and len(w9.frames)==12 and
                     all(obs(g)==obs(begin) for g in w9.frames[:3]) and
                     4076.5<w9.frames[-1].x<4077,"pre-direction witness: three freeze plus nine paid")
                all_aims=["R","L","U","D","R,U","L,U","R,D","L,D"]
                controls=c.run_many([["11,"+d] for d in all_aims]+[["11,R,J"]],stop_on_room=False)
                need(all(r.stop=="done" and len(r.frames)==11 and
                         all(round(g.x)+4<=4080 and abs(g.vx)<=432 for g in r.frames)
                         for r in controls),"pre-direction source cases")
                need(controls[3].frames[-1].x==begin.x and controls[-1].frames[3].vx==325,
                     "pure down and pre-buffered hyper canaries")
                receipt={"paid":2878,"roomRawCut":start_raw,"pose":obs(begin),
                         "rawWitness":["12,R,D"],"unpaidFreeze":3,"paidToTrigger":9,
                         "firstPaidControls":[[a,*obs(r.frames[3])] for a,r in
                                              zip(all_aims+["R,J"],controls)]}
            ck=Path(t)/"from-unchanged-prefix"
            z.save(str(ck))
            with sim.Sim(str(ck)) as b:
                q=b.run(["8,R"],stop_on_room=False)
                need(q.stop=="cutscene" and q.detail=="end_city" and
                     len(q.frames)==8 and all(o.y==-3080 and o.vx==f.vx and o.state=="Dash" for o in q.frames)
                     and 4069.34<q.frames[6].x<4069.36 and 4076.50<q.frames[7].x<4077.0,
                     "shortest witness must hit on paid update eight")
                u=s.run(prefix+earlier+["8,R"],stop_on_room=False)
                need((u.stop,u.detail)==(q.stop,q.detail) and
                     [obs(o) for o in u.frames[-8:]]==[obs(o) for o in q.frames],
                     "unbroken prefix control")
                # Counterfactuals guard the source case split; they are not
                # the proof of coverage. Include reversal, cancel, attempted
                # recast and arbitrary analog. First failure is not retried.
                probes=[["1,L,G,J","6,R"],["1,R,G,J","6,L,D"],
                        ["3,R","1,L,J","3,D"],["7,A:155,G,Y"]]
                check=b.run_many(probes,stop_on_room=False)
                need(all(r.stop=="done" and len(r.frames)==7 and
                     all(round(o.x)+4<4080 and round(o.y)<=-3080 and abs(o.vx)<=432
                         for o in r.frames) for r in check),"counterfactual falsified envelope")
                need(check[0].frames[0].vx==-325 and check[1].frames[0].vx==325,
                     "both cancellation directions must actually work")
                report["cases"].append({"name":name,"root":root.relative_to(ROOT).as_posix(),
                    "roomRawCut":54,"roomPaidCut":45,"absolutePaidCut":2879,
                    "frame":f.frame,"pose":obs(f),"positionsOf8R":[o.x for o in q.frames],
                    "endEvent":q.detail,"terminalFrame":q.frames[-1].frame,"witness":["8,R"],
                    "boundsCheckedCounterfactuals":probes,"latchedInputs":earlier,
                    "beforeAim":receipt})
    return report

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    data=build()
    target=HERE/"chamber.json"
    if args.write:
        target.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    need(json.loads(json.dumps(data))==read(target),"source/replay manifest changed")
    for a in data["cases"]:
        print(a["name"],a["absolutePaidCut"],"center",round(a["pose"][0]),
              "7R then 8R",a["positionsOf8R"][-2:],a["endEvent"])
~~~~~~

<a id="src-check-py"></a>
## check.py

[回到本节](README.md)

~~~~~~python
"""Read-only reproduction of the published invoices, arithmetic and Lean checks."""
import hashlib
from fractions import Fraction as F
from math import comb
import os
from pathlib import Path
import struct
import subprocess
import sys

from landmark import HERE, ROOT, need


def f32(x):
    return struct.unpack("<f",struct.pack("<f",x))[0]


def arithmetic():
    dt=f32(0.0166667)
    def left(seconds):
        x=f32(seconds); s=[]
        while x>0 and len(s)<100:
            s.append(x); x=f32(x-dt)
        need(x<=0,"countdown did not end")
        return len(s)
    def right(duration):
        inc=f32(dt/f32(duration)); x=0.; n=0
        while x<1 and n<100:
            x=min(1.,f32(x+inc)); n+=1
        need(x==1,"progress did not end")
        return n
    # Independent (binary32 operations rounded by standard struct), not the
    # Lean rational implementation or a discounted count of replay rows.
    vals=[left(.2),right(.65),right(.5),left(.6)]
    need(vals==[12,39,30,36],"clock lengths")
    # d_i -> d_i-11*i (1-indexed): strictly increasing positive ordinary
    # subset of {1,...,52-11*k}. Count the chronologies, not physical paths.
    hist=[comb(52-11*k,k) for k in range(5)]
    need(hist==[1,41,435,969,70] and sum(hist)==1516,"independent schedule count")
    half=F(1,2)
    dtq=F.from_float(dt)
    need(F(16666,10**6)<dtq<F(16667,10**6),"dt enclosure")
    need(f32(f32(f32(432)*dt)+f32(.5))<7.702,"displacement+residue bound")
    # Guard the margins used in the vertical induction. 'slack' covers
    # single-precision rounding of v+gravity, v*dt and residual summation.
    # At most one gravity update per step. v-rise check below includes a
    # 2^-15 allowance (larger than a full ULP at |v|<=240).
    need(F(900)*dtq+F(1,2**15)<F(15001,1000),"gravity step enclosure")
    partial=F(2,1000)
    for i in range(7):
        vmax=-F(105,2)+F(15001,1000)*i
        bound=F(-874+251*i,1000)
        need(vmax*dtq+F(1,2**18)<bound,"rounded MoveV proposal")
        partial+=bound
        need(partial<-half,"possible recontact of top tile")
    # Deliberate edge case: replacing STRICT Hitbox.Intersects by touching
    # invalidates the 8-update position argument. A changed abstraction may
    # not be silently accepted as proof for the same game.
    upper=4012+8*8
    need(upper+4==4080 and not upper+4>4080 and upper+4>=4080,
         "contact vs overlap guard")
    print("cooldown,camera,wipe,revive",vals,"dash dates",hist,"sum",sum(hist),flush=True)

def run():
    env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
    for n in ("landmark","chamber"):
        subprocess.run([sys.executable,str(HERE/(n+".py"))],cwd=ROOT,env=env,check=True,timeout=90)
    arithmetic()
    lean=ROOT/"host_port/toolchain/lean-4.24.0-windows/bin/lean.exe"
    script=HERE/"End52.lean"
    cmd=[str(lean),"-DwarningAsError=true",str(script)]
    ver=subprocess.check_output([str(lean),"--version"],encoding="utf-8",timeout=20).strip()
    out=subprocess.run(cmd,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       timeout=120,encoding="utf-8")
    print(ver); print(out.stdout,end="")
    need(out.returncode==0 and all(x not in out.stdout for x in ("sorryAx","Lean.ofReduceBool","error:")),
         "kernel check failed")
    need("End52.noLaunchGoalInEight" in out.stdout and "End52.allDirectSchedules" in out.stdout,
         "missing checked declarations")
    print("Lean source sha256",hashlib.sha256(script.read_bytes()).hexdigest())

if __name__=="__main__":
    run()
~~~~~~

<a id="src-landmark-py"></a>
## landmark.py

[回到本节](README.md)

~~~~~~python
"""Identify the end52 initial state by chapter-start replay, not by a pose key.

Only the public offline sim API. --write is explicit (default = compare with
the published report). Creates no live game input, edited savestate, or TAS.
"""
import argparse
import hashlib
import json
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "host_port"))
from oracle import DIST, join, obs, rows_from_receipt, sha, sim
from corridor_dp import clock, unload


def read(p):
    return json.loads(p.read_text(encoding="utf-8-sig"))


def need(test, message):
    if not test:
        raise ValueError(message)


def record():
    root = ROOT / "continuation/fresh.state"
    market = read(ROOT / "host_port/finish/terminal-market.json")
    # Known reachable paths are controls only. Do not use this dictionary as
    # the language of the exclusion problem.
    tail = next(x["row"] for x in market["groups"] if x["activeWord"] == 0)
    result = read(ROOT / "fork1/race_resume/result.json")
    need(result["native_ticks_100ns"] == 2887 * 170000 and
         all(result[k] for k in ("completed", "recorded_from_start", "valid")),
         "native upper bound receipt")
    own = ROOT / "fork1/race_resume/end.state"
    real = read(own)
    pos = next(e["f"]["Position"] for e in real["entities"] if e["type"] == "Celeste.Player")
    need(pos == [3897, -3033], "this native receipt is NOT the test origin")
    board = ROOT / "game/map/Celeste_1-ForsakenCity_A.json"
    room = next(r for r in read(board)["rooms"] if r["name"] == "end")
    trigger = next(t for t in room["triggers"] if t.get("attrs", {}).get("event") == "end_city")
    need(room["spawns"] == [[3896,-3048]] and
         (trigger["x"], trigger["y"], trigger["width"], trigger["height"]) ==
         (4080,-3088,64,32) and not trigger["attrs"].get("onSpawn",False),
         "terminal spawn/goal changed")
    def stamp(r):
        return [[f.frame, *obs(f)] for f in r.frames]
    def digest(a):
        return hashlib.sha256(json.dumps(a, separators=(",", ":")).encode("ascii")).hexdigest()
    report = {"definition":"chapter-start snapshot + raw inputs; not a native end save",
              "root":str(root.relative_to(ROOT).as_posix()),"rootSHA256":sha(root),
              "mapSHA256":sha(board),"simulatorVersion":(DIST/"VERSION").read_text().strip(),
              "simulatorSHA256":sha(Path(sim.EXE)), "simMapSHA256":sha(DIST/"1-ForsakenCity.bin"),
              "nativeComparisonOnly":{"file":"fork1/race_resume/end.state","frame":real["frame"],
                                      "position":pos,"sha256":sha(own)},
              "cleanRespawn":room["spawns"][0],"finish":trigger,
              "controlTail":tail, "origins":[]}
    expected_pose = (3896,-3033,0,-105,"Normal",1,False)
    with sim.Sim(str(root)) as s, tempfile.TemporaryDirectory(dir=HERE) as tmp:
        for alias,fee,vx,vy in (("3896_0_0_0",2834,10.833354,-105),
                                 ("3896_1_0_0",2841,170,-160)):
            head = ROOT / ("fork1/kemap/"+alias+".head")
            rows = rows_from_receipt(head)
            need(len(rows)==19, "head length")
            word = join(rows, enter_after_last=True)
            z = s.run(word, stop_on_room=False, track=["DashBlock"])
            f = z.frames[-1]
            doors = [(n,name) for n,e,name in z.events if e=="entered"]
            exits = [(n,name) for n,e,name in z.events if e=="room"]
            need(len(z.frames)==len(sim.expand(word)) and len(doors)==len(exits)==19 and
                 all(b-a==40 and x==y for (a,x),(b,y) in zip(exits,doors)) and
                 doors[-1]==(f.frame,"end") and z.stop=="done" and z.room=="end" and
                 not z.transitioning and obs(f)==expected_pose, "wrong replay boundary")
            trace = unload(z,0,f.frame)
            need(trace is not None and clock(z.frames,trace=trace)==(fee,0),"prefix projection")
            a = s.run(word+tail, stop_on_room=False)
            ck=Path(tmp)/(alias+".checkpoint")
            z.save(str(ck))
            with sim.Sim(str(ck)) as b:
                delta = b.run(["1,R,J"], stop_on_room=False)
                taps=["1,R,"+("X" if i%2==0 else "Y") for i in range(12)]
                earliest=b.run(taps,stop_on_room=False)
                need([o.state for o in earliest.frames]==["Normal"]*11+["Dash"],
                     "standard upward transition should allow dash on update twelve")
                q = b.run(tail,stop_on_room=False)
                need(abs(delta.frames[0].vx-vx)<0.00001 and delta.frames[0].vy==vy,
                     "RJ: aliased latent state")
                need(q.stop==a.stop=="cutscene" and a.detail==q.detail=="end_city" and
                     stamp(q)==stamp(a)[len(z.frames):] and clock(q.frames,obs(f),0)[0]==53,
                     "checkpoint must reproduce unbroken witness through the actual trigger")
            report["origins"].append({"purpose":"challenge" if fee==2834 else "noninterchangeable control",
                "head":str(head.relative_to(ROOT).as_posix()), "headSHA256":sha(head),
                "rawWordSHA256":digest(sim.expand(word)), "rawLength":len(z.frames),
                "enterEvent":list(doors[-1]),"observedPose":list(obs(f)),
                "projectedPaid":fee,"freezeDebt":0,"firstRJ":list(obs(delta.frames[0])),
                "controlSuffixPaid":53,"controlSuffixRaw":len(q.frames),
                "controlTraceSHA256":digest(stamp(q))})
    return report


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args=p.parse_args()
    target=HERE/"landmark.json"
    data=record()
    if args.write:
        target.write_text(json.dumps(data,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    need(data==read(target),"landmark/engine fingerprint differs; review rather than rebaselining")
    for x in data["origins"]:
        print(x["purpose"],x["projectedPaid"],x["enterEvent"],x["observedPose"],
              "firstRJ(vx,vy)",x["firstRJ"][2:4],"controlSuffix",x["controlSuffixPaid"])
~~~~~~
