# interlock · 公式与生成程序原文

[本节论证](README.md) · [总索引](../README.md)

> 本页供逐行查式子，不是安装脚本。保留当时的变量名、前置模块引用和试验分支；依赖本机游戏、旧观测或模拟器的实验不在复算入口中。环境路径已去标识化。是否被现价采用，要按[来源表](../../book/sources.md)和实际验收程序核对。

- [portfolio.py](#src-portfolio-py)

<a id="src-portfolio-py"></a>
## portfolio.py

[回到本节](README.md)

~~~~~~python
"""Study proof obligations, NOT actual prices. Symbolic substitutions are not payable.
Use only local certificates and the old ledger. Never advances the game."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import sys,json
D=Path(__file__).resolve().parent
P=D.parent
pins={}
def load(room):
    f=P/room/'certificate.json'
    v=f.read_bytes()
    pins[room]=sha256(v).hexdigest()
    return json.loads(v)
G=load('landmarks')['projection']
A=load('aqueduct')
B=load('arcade6')
W=B['walk']
F=load('stair5')['bill']
T=load('tidelock')
U=load('viaduct')['bridge']
V=load('causeway6')
assert __debug__
assert F['mid']==W['mid']==691 and F['lower']==2064 and F['after9']==[710,791]
assert T['routes']['deep']==W['deep']==[700,699] and W['legs']==[123,140,147,146]
assert A['bill']['body']==[69,56,35]and A['bill']['from7']==280
assert B['movement']['joint']==168 and W['other']['minimum']==460
assert A['walks']['long']==362
H={('7','7a'),('7','8z'),('7','8zb'),('8z','7'),('8zb','8b'),('7a','8b'),('9z','8b')}
def pred(omit):
    seen={'1'}
    for _ in G:
        seen|={v for u in seen for v in G[u]if (u,v)not in omit and v!='9'}
    return {v:sorted(k for k in seen if v in G[k] and (k,v)not in omit)for v in ('8','8b','9')}
def histories():
    openq=[('6c',())];visited=set(openq);out=set()
    for k,h in openq:
        for r in G[k]:
            if (k,r)in H:continue
            w=h if r=='1'else h+(r,)
            if len(w)>8:continue
            if r=='9':
                out.add(w);continue
            if (r,w)not in visited:openq.append((r,w));visited.add((r,w))
    paths=sorted(out,key=lambda z:(len(z),z))
    assert len(paths)==124 and paths[0]==('7','8','8b','9')
    records=A['walks']['paths']
    assert [tuple(p)for p,b,c,u in records]==paths[1:]
    assert pred(H)['9']==['8b']and pred(H)['8b']==['8']
    assert pred(set())['8b']==['7a','8','9z'] and all(pred(H-{e})['8b']!=['8']for e in [('7a','8b'),('9z','8b')])
    out=[]
    for path,b,c,u in records:
        assert path[-3:]==['8','8b','9']
        if c=='return':
            assert len(path)in (6,7) and path[-5:]==['6c','7','8','8b','9'] and u>=361
            group='reentry';old=42+35
        else:
            group='wide';old=23
        out.append([path,c,group,u,u-old])
    assert Counter(x[2]for x in out)=={'wide':115,'reentry':8}
    return out
rows=histories()
def bridge(n,cut):
    # first 6b direct to 6c on a deep source. Do not form min u + min v.
    joints=[]
    for j,a,b,c,x,y,*_ in U['rows']:
        joints.append(min(u+40+min(cut,min(v,31)+40+n)for u,v in [(a,x),(b,y),(c,y)]))
    assert len(joints)==102
    return min(joints)
def replace(clean=91,reentry=77,wide=23):
    # Model: change only the marked bodies on paths where they were previously
    # assigned; require an explicit proof of each substitution in its original domain.
    assert clean>=91 and reentry>=77 and wide>=23
    val={'wide':wide,'reentry':reentry}
    other=min([base+val[k]for p,c,k,u,base in rows]+[7*37+80+wide])
    main7=69+120+clean
    gain=min(other-360,main7-280)
    main=[n+168+120+280+gain for n in W['legs']]
    # Bypass starts after 77 at 6a and one normal transition.
    # Keep the old 4-door prices, do not assume regular origins on s1.
    short=min(other,15+40+main7)
    long=min(302,4*40+12+36+28+wide)
    bypass=[]
    for p,c,x in W['other']['rows']:
        if x==None:continue
        base=len(p)*37
        if len(p)==3:bill=base+(14 if c=='6a'else 16)+short
        elif len(p)==4:bill=x
        elif c=='s0':bill=base+16+long
        else:bill=base+short
        bypass.append(max(x,bill))
    bypass=min(*bypass,6*37+long)
    turns=[n+77+40+bypass for n in W['legs']]
    first=bridge(main7,other)
    # For deep origins a 3/4/5+ edge suffix keeps the old 443/480/444
    # (already enough at +20); no assumptions of better states there.
    deep=[n-412+min(first,443,480,444)for n in W['deep']]
    low=min(main+turns+deep)
    return dict(ask=[clean,reentry,wide],direct=main7,nonstandard=other,commonGain=gain,main=main,turns=turns,
                deep=deep,mid=low,change=low-691)
def study():
    base=replace()
    assert base['main']==W['main']and base['turns']==W['bypass']and base['deep']==W['deep']
    assert base['change']==0
    goals=[]
    for delta in [1,5,8,10,12,17,20,21]:
        target=360+delta
        # Jointly sufficient new inequalities at the same clipping threshold.
        x=91+delta
        y=max([77]+[target-q for p,c,k,u,q in rows if k=='reentry'])
        z=max([23,target-339]+[target-q for p,c,k,u,q in rows if k=='wide'])
        c=replace(x,y,z)
        need=[i for i,w in enumerate(rows)if w[3]<target]
        amt=Counter(rows[i][0][-4] for i in need)
        goals.append(dict(testOnly=c,rare=need,prior=sorted(amt.items()),long=target>362))
    k=goals[-2];v=k['testOnly']
    assert len(k['rare'])==118 and v['ask']==[111,96,43] and v['change']==20
    ablate=[replace(110,96,43),replace(111,95,43),replace(111,96,42),
            replace(111,77,23),replace(111,96,23),replace(111,77,43),replace(91,96,43)]
    assert [r['change']for r in ablate]==[19,19,19,0,0,1,0]
    assert all(2064+r['testOnly']['change']<2192 for r in goals)
    groups=[]
    for cat in ['7','7a','8b','8zb','9z']:
        s=[x for x in rows if x[0][-4]==cat]
        groups.append([cat,len(s),min(x[3]for x in s),sum(x[3]<380 for x in s)])
    # Price of the just studied subfamily, IF B lies on or after D and
    # both standard cameras are included in B..R. This comparison needs
    # no lower price from 6c itself.
    bill=V['empirical']['examples']['exam'][0]['cuts'][1][0]-1022-80
    assert bill==195 and 195-168==27
    return dict(status='COUNTERFACTUAL ONLY. No new chapter lower bound.',inputs=pins,prevRaw=pred(set()),
      prevNarrow=pred(H),nominal=base,upperRoute=[bill,168,bill-168],paths=rows,goals=goals,
      leaveOneOut=ablate,priorGroups=groups)
if __name__=='__main__':
    if not __debug__:raise ValueError('do not disable assertions')
    report=study()
    raw=(json.dumps(report,ensure_ascii=False,separators=(',',':'))+'\n').encode()
    f=D/'review.json'
    if '--write'in sys.argv:f.write_bytes(raw)
    if f.read_bytes()!=raw:raise ValueError('record mismatch')
    print(report['priorGroups'])
    print(report['goals'][-2]['testOnly'])
    print('ablation',[r['change']for r in report['leaveOneOut']])
    print('checked',sha256(raw).hexdigest())
~~~~~~
