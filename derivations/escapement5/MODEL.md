# escapement5 · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

Lean 模板是生成输入，可能缺少填入的表格或未闭合命名空间；实际检查：[Escapement.lean](Escapement.lean)

- [Incoming.lean](#src-incoming-lean)
- [pinproof.py](#src-pinproof-py)
- [verify_set.py](#src-verify-set-py)

<a id="src-incoming-lean"></a>
## Incoming.lean

[回到本节](README.md)

~~~~~~lean
import Init
set_option maxHeartbeats 6000000
namespace Escapement
theorem remote (x y b : Int) (hit : -3 ≤ x-b ∧ x-b ≤ 3)
    (steps : -33 ≤ y-x ∧ y-x ≤ 33)
    (separate : y-b< -36 ∨ 36<y-b) : False := by omega
-- motion scaled by 100000; away is negative
theorem round (r move cols : Int) (pos : r ≥ 0)
    (away : move ≥ -216668) (nearest : 100000*cols+50000 ≥ r+move) :
    -2 ≤ cols := by omega
theorem hold (r next dx : Int) (h : r ≥ 0) (d : dx ≥ 0)
    (wall : next=0 ∨ next=r+dx) : next ≥ 0 := by omega
theorem interior (x dir : Int) (reach : x = 68+dir) (lo : -2 ≤ dir) : 66 ≤ x := by omega
theorem small (old : Nat) (small : old ≤ 170) : old ≤ 180 := by omega
theorem collision (x f : Int) (origin : x≥66) (fast : f-x ≥ 3) (edge : f≤68) : False := by omega
theorem main_cap (x y : Nat) (same : y≤x+40) (no : x≤180) : y ≤ 220 := by omega
theorem coarse_cap (x y : Nat) (same : y≤x+40) (no : x≤210) : y ≤ 250 := by omega
theorem expiry (d : Nat) (s : d+4>5) : 2 ≤ d := by omega
theorem risk : ¬(2+4 ≤ (5:Nat)) := by omega
theorem prior (u k : Nat) (x : 17 ≤ u) (y : k ≥ u+7+1) : k ≥ 25 := by omega
theorem branch (d k : Nat) (p : d≥92) (t : d+40 ≤ k) : k ≥ 132 := by omega
~~~~~~

<a id="src-pinproof-py"></a>
## pinproof.py

[回到本节](README.md)

~~~~~~python
"""Extra incoming-column proof obligations for the paid 3b-to-5 transfer."""
from pathlib import Path
import sys,struct
A5=Path(__file__).resolve().parent
sys.path.insert(0,str(A5.parent/'pinion5'))
from arm5 import *
import verify_pin as inherited
def throat():
    _,r,_,F=atlas()
    source=r['3b'];t=-736
    need(source['y']==t and source['x']==872 and
         not any(q['y']<t+40 for q in source['entities']),'dry throat')
    def rock(x,y,h):
        return any((k,j)in F for k in range((x-4)//8,(x+3)//8+1)
                  for j in range((t+y-h)//8,(t+y-1)//8+1))
    states=faces=0;check=[]
    for y in range(-4,26):
        for h in (6,11):
            for x in range(876,1189):
                if rock(x,y,h):continue
                states+=1
                need(not rock(x,y+1,h),'no support')
                if 1052<=x<=1076:
                    need(not rock(x,y-1,h),'no forced shift')
                for s in (1,-1):
                    if not rock(x+s,y,h):continue
                    faces+=1
                    b=1076 if s==1 else 1052
                    if x!=b:
                        need(abs(x-b)>3+3*(6+5),'remote')
                        check.append([x,s,abs(x-b)])
                    if y<=13:need(x==b,'final wall')
    q=cert('abutment')
    def fl(x):return struct.unpack('f',struct.pack('f',x))[0]
    step=fl(.0166667);timer=fl(.06)
    net=[]
    for i in range(4):
        need(timer>0,'expires early')
        timer=fl(timer-step);net.append(timer)
    need(timer<0 and fl(130*step)<2.5 and fl(325*step)<6,'float')
    # Diagnostic, not claimed to come from the start. A prior 3-column
    # gap alone is insufficient to cut all four slots at 220.
    u=fl(210-fl(fl(400*.65)*step))
    v=fl(fl(u-fl(fl(400*.65)*step))+40)
    need(round(fl(u*step))==3 and v>220 and net[2]>0,'premature cash')
    cols=sorted(set((x,s)for x,s,_ in check))
    return dict(states=states,faces=faces,remote=cols,timer=net,last=fl(130*step),test=[u,v])
def all_stages():
    base=stages()
    return base[:3]+[gentle(),strict(),base[-1]]
def check_arcs(ts,l,r,san):
    need(0<=l<r<=len(ts),'arcs')
    with tempfile.TemporaryDirectory(dir=A5) as tmp:
        folder=Path(tmp)
        for k,v,b in ts[l:r]:
            data=hall.ledger(B5,k,v,B5/(b+'.bin')if b else None,grid=scenery if k=='winter94'else map5,
                     at=folder,no_sanitize=not san)
            need(sh(folder/(k+'.bin'))==sh(B5/(k+'.bin'))==data['projection'],'transfer')
def shots(films):
    proof=audit(films)
    a=sound5.cases()['pairs']
    proof['anchor']=sound5.check(strict()[1],a,'anchor')
    proof['reserve']=sound5.check(gentle()[1],a,'reserve')
    need(proof['first']==proof['port']==proof['anchor']==proof['reserve']=='tested 3710 miss 0 terminal 45'and
       proof['dates']==[21,31,79,83]and proof['cold']=='tested 2115 miss 0 terminal 0','samples')
    return proof
def main_logic(tab):
    need(tab['first']==[15,15,16,17,19,0],'dates')
    for k,v in zip(tab['data'],[[75,75,50],[1,1,1],[75,75,50],[75,75,50],[75,75,50],[0,75,0]],strict=True):
        need(tab['data'][k]['entry']['data']['roots']==v,'roots')
    # Intentional remapping to the two premises of inherited.align. Its
    # first field is the older coarse direct threshold, now supplied by
    # port. Neither it nor the reset is charged twice.
    cold=tab['first'];demand=[cold[i]for i in (2,1,4,5)]
    step=inherited.align(demand)
    need(step[0]['moved']==6 and step[1]['moved']==9,'shift')
    return dict(column=throat(),map=scene5(),shaft=high_shaft(),static=no_lift(),
          shifted=step,older=panes.proofs(False,Z,'Clock5.lean','Pinion'))
if __name__=='__main__':
    y=validate(B5,all_stages())
    print(y['checks']);print(main_logic(y)['column'])
~~~~~~

<a id="src-verify-set-py"></a>
## verify_set.py

[回到本节](README.md)

~~~~~~python
"""Active verifier for fifth room. Never use ROOT/pinion5/ledger or its trial as a premise."""
from pinproof import *
import argparse
def verify(write=False,films=False,motion=False,arcs=None,sanitize=False):
    dest=A5/'certificate.json'
    need(not write or not dest.exists(),'published')
    par=inherited.parents()
    files={k:sh(A5/k)for k in ('pinproof.py','verify_set.py','Incoming.lean','Escapement.lean')}
    code={k:sh(Z/k)for k in inherited.FILES+['arm5.py','guard5.py','loose5.py','safe-start.log']}
    plans=all_stages()
    if arcs:check_arcs(plans,*arcs,sanitize)
    tab=validate(B5,plans)
    for name,sch,prev in plans:
        if name!='home':
            need('if(inlet&&day==5)'in sch.source,'check day')
            if name in ('listen','port','winter94'):
                need('a.wr[i]=cl(a.wr[i],280*XS+1);'in sch.source and
                     'a.wl[i]=cl(a.wl[i],280*XS+1);'in sch.source,'open')
            if name=='anchor':
                need('x==65?170*XS:HI' in sch.source and 'x==47?170*XS:HI' in sch.source,'third column')
        if name=='winter94':need(sch.ticks==59 and prev is None,'cold scope')
    pro=main_logic(tab)
    pro['lean']=panes.proofs(False,A5,'Incoming.lean','Escapement')
    need(validity(92,24)==validity(94,26)[:1]+(25,) and
       all(grade(92,k)>=grade(94,k)for k in range(58)),'weak sensor price')
    pro['reserve']=[604+132+708+u for u in [755,791]]
    test=A5/'calibrated.json'
    if films or motion or write:keep(test,shots(films or write),write)
    files[test.name]=sh(test)
    bill=inherited.price(tab,pro['shifted'])
    keep(dest,dict(parents=par,files=files,carrier=code,logic=pro,closure=tab,bill=bill,
       liveGameAdvanced=False,scope='First 5 to first 6. Carrier files and safe/ ledger rooted in ../pinion5.'),write)
    print('Escapement',bill['lower'],bill['west'],bill['gap'],tab['checks'],sh(dest))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for name in ('write','films','motion','sanitize'):a.add_argument('--'+name,action='store_true')
    a.add_argument('--arcs',nargs=2,type=int)
    verify(**vars(a.parse_args()))
~~~~~~
