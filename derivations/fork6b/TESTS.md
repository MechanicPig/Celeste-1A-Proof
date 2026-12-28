> **推导档案 · fork6b**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# 复验、修订与证据范围

工作区 PowerShell，使用现有 Python、WSL 中的项目模拟器和 host_port 中的 Lean；不连接游戏，不改变存档。

```powershell
$py='..\..\.venv\Scripts\python.exe'
& $py optimality/fork6b/verify_fork.py
& $py optimality/fork6b/verify_fork.py --full
```

默认检查入口档、A 的证据、源码指纹和若干关键有序片段、地图、数值常量、纵向表、水平正反两种计算、抓墙修订及旧表重建、5477 实际重放、Lean 和证书逐字节匹配。`--full` 还从同一份原始章首把所有输入重跑：18,909 条 A 和过门记录、18,909 次入口附加字段核对、2,901 个原始上方候选与对照、63 个抓齐检验。标签有重合，**不加总为独立样本**。`--write` 是证书维护命令，复验不要加。最终生成和 `--full` 均得到：

```text
calendar 75207548 claim IDs 1284
closed 4973 unknown 13936 exact 1284 3221e7dc451cdfb17285d61b21c23ca779dd6523e3cc19fcdad7aad111fc4d70
```

[证书](certificate.json) 的 `files` 绑定本目录程序、Lean 和压缩数据；文字说明不在哈希之内。`sources` 给旧档、相关源码行号和摘要、几何及单精度误差检查。复验依赖同版本的项目模拟器、原始输入、章首快照和地图。没有把可见终态写回模拟器当起点。

## 最小的错误重现

在根目录执行。比较的是从同一份章首输入走到同一次 6b 接手，再采用两个不同的后缀。无需重生或额外过门。

```powershell
@'
import sys
sys.path.insert(0,'optimality/fork6b')
from grip6 import *
i=13368
old=next(q for q in promises() if q[0]==i)
s=probe([(i,plan(old)),(i,grip(i,(2,5,0)))])
for c,t,hit,tail in s:
    print(c,t,hit[:6])
need([(c,t,hit[0]) for c,t,hit,tail in s]==[(149,27,27),(149,25,25)],'same history')
'@ | & $py -
```

独立运行结果：c=149，旧输入在 27 读到达 (2020.1084,−1254)，新输入在 25 读到达 (2019.9305,−1254.0834) 并处于 Climb。两条都能到，首版错在把最早的**自由**命中当成最早的**任意**命中，不在原始计时。获益只到 H，不能把两读直接从正式通关中扣掉。

## 审计索引

* ID 是 [west-roots.gz]（旧档：`west-roots.gz`） 的零基行号。`edge(i)` 构造章首到 6b 接手，`gate_data()` 给 [i,c,g,u,w,模式,附加字段]。`extra.gz` 是 [reach6.capture](MODEL.md#src-reach6-py) 另取的变跳速度、现有和上次升力、升力计时和强制横移计时。A 用 [low.gz]（旧档：`low.gz`） 的真实首次到达。不是把所有同坐标入口当成这行。
* `ledger.accepted` 每行 [i,c,判别类型,右移宽放量,确切 d 或 null]。宽放量以 1/60 像素计，含末段折算；未能到达中间线时可为零，不是轨迹最大 x。`ledger.unresolved` 给 [i,c,未决原因]。`ledger.equalityExtended` 给各个 d−1 的右支检查。`ledger.reverse` 收独立反算的交叉检查，`ledger.weakClock` 是人为缩短间隔的敏感性对照。`ledger.down` 检查 488,515 个直下空中报价，最远 4436<4470，没有把直下后可转向的玩家以零速送过中间线。
* `air` 是未主动抓齐的自由上升条件表；`ledger.signed` 是 27 条末速约束诊断，不是 27 个最优时长都必须加一。`grip.audit` 才覆盖提前抓齐的另一分支。`local.rows` 是最终 [i,c,d,b,j,命中(x,y,vx,vy),前一读(x,y,vx)]。坐标 y 向下。`local.fromA` 和 `local.costs` 分别按 c+d、d 汇总。`lowerControl` 专留横向 5477，属于未决。
* 重建输入：取 `r=next(v for v in promises() if v[0]==i)`。一般用 [attain.plan(r)](MODEL.md#src-attain-py)。若 i 在 `grip.changes` 的 [i,c,旧日期,新日期,b,k,w] 内，用 [grip6.grip(i,(b,k,w))](MODEL.md#src-grip6-py)，由抓齐替代，w 是是否还要接普通墙跳。`dates.gz` 保留原始 1,284 份到达记录和三组对照，`grips.gz` 另存全部 63 份主动抓齐记录。59 条迟到的自由候选中 22 条获得更早交付，另外 37 条抓后仍差一点；另四项是不同转向、提前试抓或重复的固定控制。
* [Fork.lean](Fork.lean) 核验 12 个声明，其中 5 个闭合算术检查无公理，脚本检查无 `sorryAx` 和 `ofReduceBool`。它证明给定表的极值、速度支配的部分不等式、转向和对齐等算术，**不证明 C# 语义被完整翻译**。Python 两种表实现共享动作归约。手工核查的具体义务在 [HEIGHT](HEIGHT.md)、[EAST](EAST.md)，这是本证明最值得攻击的部分。

## 为什么保留失败而不是重跑到通过为止

1. 首版 `e64426f130a4570ed20bd354c584215c541389ef047fe0ae6e9fd72f25049fc8` 也通过了当时的全量重放。其[错误的日期表]（旧档：`certificate.json`）、[旧验算入口]（旧档：`verify_fork.py`）和[旧算术检查]（旧档：`Fork.lean`）均保留作证据，不作现行入口。问题是没要求反证动作覆盖抓齐；正向见证只能证明“最迟”，不是“最早”。新核验每次重建首版 `local` 并按相同 ID 复现 12 次 27→25、1 次 27→26、9 次 29→28，重新查实际 d−1。首版重建时 Python 元组与解压后 JSON 数组直接比较曾报 `recreate first failure`，只在 costs/fromA 的容器类型不同；改为双方逐项同一 JSON 序列化比较，保留了数值、顺序和摘要检查。
2. 入口 14043 实际下落速度为 175，不能统一说不超过 170；单独核对这一行。上冲相关检查未把这一低入口强改成 170。近车阈值从整数 2087 处分流，不能拿普通墙跳探测距离代替纯上攻击的 5。屋底从 1256 起，不能把东边全部视作底高 1264。
3. 直接用同一种横向对齐，有 65 个旧候选不到；对 A+170 的 324 条只发 X 而非 X、Y 两键，有 111 个失败，例如 15674 转场末仍按 X。另九次转向对照也不命中。这些失败均由 `corner6.audit_data` 保持检查；对照失败只证明原输入不足，不能当作不可达结论。

以后测试新切面时，至少要区分 **计算一致、能到达、所有提前到达手段都被排除** 三项。对第一读触及阈值的程序，除了逐段重放，还要反向查谁能直接改 Position、MoveExact、速度和动作状态；优先测试改变顺序、清余数和不必已上升到目标的路径。否则回放数量再大也只会稳定复现同一个漏项。
