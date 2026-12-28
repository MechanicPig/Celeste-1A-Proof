> **推导档案 · iris1**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# 复核说明

[证书](certificate.json) SHA-256 `cbf724e08915c5b33ef2131284f85b6c5ff5d6af2f793f823cb9b3a1cd931879`。根目录下离线执行，不恢复游戏。

~~~powershell
$py='..\..\.venv\Scripts\python.exe'
$env:PYTHONUTF8='1'
& $py optimality/iris1/verify_iris.py
& $py optimality/iris1/verify_iris.py --films
& $py optimality/iris1/suite.py check 0 7
& $py optimality/iris1/suite.py check 7 14
& $py optimality/iris1/suite.py sanitize 11 14
& $py optimality/tumbler/verify_bore.py
~~~

* 第一项检查所有层的摘要、地图、原版来源、合价、Lean、14 个条件突变、3 个破坏验色的反例、横速曲线、最后的必要条件及独立的一维算例。只有后面两条 `check`（半开区间）合起来才从零重建完整 14 层并逐边验色。全部已执行；末三层另用未定义行为检查编译通过。`--films` 重作原始 C# 输入复算、两种起冲边界、故障和扩大盒的单步包含。没有依赖调试命令、外部录像或手填玩家状态。上游证明的重算见各自说明。
* 生成：每个 `passes/r*.colour.gz` 为从末日至首日，每天按扫后、准备、读前顺序，写 little-endian 32 位数量，再写从低位到高位的标记位。每层用的分格在 [suite.py](MODEL.md#src-suite-py)，只有低位的强制字段决定对外投影。生产者用 [frame.cc](MODEL.md#src-frame-cc) 的有向边反推。验证者由 [ledger.py](MODEL.md#src-ledger-py) **删除**反图代码，插入 [permit.cc](MODEL.md#src-permit-cc)、[review.cc](MODEL.md#src-review-cc)，改为标量最大、不同哈希和单向遍历；每个相等键必须核对完整值而非只比哈希。不信任反图算法或其前驱选择。核对每一笔传递及两端投影，并按字节摘要核对 [下一层输入]（旧档：`r13.row.json`）。一轮可能换来不同的假到达时间，无须随轮次单调。
* 每个 `.bin` 是按日期 1…79，每日一个 little-endian 32 位条数，随后同样宽度的有序去重观测字。第 79 日没有必需的中途状态。按 `X + (F<<9) + (k<<17)` 解读；N、C、起冲为 0、1、2；其后是 7 个方向/碰撞模式各 10 个年龄；另有 73、74 为 N/C 带斜下标记。[读取程序](MODEL.md#src-inspect-lens-py)。调用 `inspect_lens.py passes/r13 62 66` 查看最后一个关键窗口。
* [各轮](certificate.json) 从 6,533,131 项缩为 1,128 项，末轮尚有 14 笔成功贡献。初始表和这些数字都不是玩家状态数。共验 1,362,568,371 笔分阶段传递，其中来自未标节点 906,117,776 笔。将最后一轮源点抹黑、去掉末日出口前全部标记、插入多余字节，分别确实触发 colour leak、unmarked goal、extra bytes。14 个挑战对相位、日界、额外抓墙、地面、起冲、斜向和时长误差作破坏，必须被拒。
* [首次漏动作]（旧档：`counter-1797759906511025100.json`）：原始 2254 对里有 16 对没被覆盖。Climb 姿态中性跳交出新的 wallBoostTimer，但公共跳后处理又清了它；样本 `12,L,G;1,G,J` 等。修正为在**清理后**保留本次许可，复跑同一批原始数据和附姿态更严的 2276 对，再删回这一条，恰好同 16 个真实前缀失败。官方前缀另有 353 对、扩充组 8572 对。对后两组每对再构造四次不缩小的前置区间，连原对共 44625，在三种分格模式逐对检查。扩大盒只是给外包的单步测试，不会送进实机或 C#。详见 [moves.json]（旧档：`moves.json`）、[replay.py](MODEL.md#src-replay-py)。
* [探测误判]（旧档：`initial-snap.json`）：旧检查把 +3 后的边相切当成重叠。最早几何反例 (277,16,6,3)。严格版另从同一章首按出整数 (248,54) 和 (246,53)，落脚范围均与目标台阶重叠。普通、蹲姿起冲两种都前者吸到 56，后者仍在 53。[逐笔记录]（旧档：`video-test.json`）。后者较晚，且不是一个合乎 79 时限的新路线。真正排除 53 必须看 [PITCH](PITCH.md)。另有 4 个原先未标出的可触发地面起身预挪点，程序本来即给机会，现逐个核列。第 44 读还可以**向上离台却与台面同高**，只按支撑几何的旧断言失败，见 [初始记录]（旧档：`initial-support.json`）。
* [最早的 Lean 失败]（旧档：`lean-1797762205580972200.txt`）：7 步为 84 而非 91，余数应按商两侧分支。修正后 18 项检查通过，逐项排除 sorryAx、ofReduceBool；`Check` 结尾的常数定理无公理依赖。试验分格时另一次 C++ 编译把 int16 和 int 混给 max，原日志 [在此]（旧档：`initial-1797760925423051900.log`），显式扩大到 int 后用同一个分格复验。反例或开发用旧文件不是有效层；复现只认证书列出的依赖。
