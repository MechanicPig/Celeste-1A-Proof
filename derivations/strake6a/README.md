> **推导档案 · strake6a**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# Strake：哪一侧把不相容的动作拼在了一起

结论：K 到首次接手 9 的共同费用从 743 提到 **748**。按 [Parapet 修正后的证据](../parapet6a/README.md)，首次 K 至少 946，首次 9 至少 1694。此后两类最小费用 936、968，故整章 **≥2630 个计时更新（44.710 秒）**；在 9b 先向西去 10 的 ≥2662（45.254 秒）。[正式可行上界](../../data/native-summary.json)是 2887（49.079 秒），差 **257**。没有新实机成绩，**不是最优性结论**。

[联合证书](certificate.json) · [交接、方向和日期](DOOR.md) · [车辆先后、重建及门序](CLOCK.md) · [复核入口](MODEL.md#src-verify-strake-py) · [条件引理](Strake.lean)

## 方法审查：控制变量比反复加强同一个求解器有用

* 问的是同一件事：在 K 后第 115…120 日进 6b，能否在第 137 日以前（含）给竖车 V 作首位乘客。先处理尚未真正受横车 H 影响的前史。把同一个后房程序（含聚合顺序、地形和截止日）作用在两批不同的**前房证明输出**上：

  |上游交接|64 字节去重后|原样的标量 V 程序|
  |---|---:|---|
  |surf|26,780|相对早日 105 的第 32 读不能排除|
  |glint|38,917|仍不能排除|
  |frost|3,577|32 读无接触|

  第一项与最后一项是 [同码检验](MODEL.md#src-matched-py)，第二项还在 [其他检验](MODEL.md#src-treatment-py) 中。`surf` 上另加正负两个方向的余数、速度联合约束，改分区专门拆横车底的跳和上升余额，仍未闭合。这个额外实现是诊断，不用它证明任何路径不可达。有效的改变是：先把后房真有用的过门日和必要运动条件退回 6a，把第 90 日的约束再退到第 66 日，重算到第 90 日给同一张订单，再重新正推到出口。第 90 日还须能兑现那种横速、在途时间与跳的组合。`glint` 的数目反而增加，说明记录数量、搜索体积、最早一次外包报警都不能单独表示进展。

* 如果 H 已动仍拿静态价格删除后缀，证明不成立。在同 243,766 个可能 H 登记和同样的 12 步、力、几何下，只动一个“可能受过实际影响”的标志。把所有攀附都算作可能挂载，在第 9 步报警；限为足龄近车攀附但每个子步都记近车，至第 12 步报警；区分主移前后的查询日才拒绝这批早乘客。见 [相同源程序对照](MODEL.md#src-micro-py)。又把碰见未标记 V 也继续的分支重开，发现输出层**确实不相同**，所以改用 [更强的六张复核表](MODEL.md#src-berth-py)，数字见 [首次差异](CLOCK.md)。消融结果不能当作实际路线。
* 最终只动门图三条根边，按上行、西退、返 6b 的次序作位掩码，八种总价依次为 **743、745、743、748、743、745、743、748**。在此图单独把上行再加五只值二，西行单独值零，但两者同时值五。不能把某一路的局部进展当成整章收益。
* 在低处重建分支，按“普通低入口还要 22、末段还要 29”拆开只有 26+22+29=77，少于所需 80。改用同一个站点的 **重建高度**重新发射。条件算术第一次漏了板的 1 格，Lean [拒绝原等式]（旧档：`lean-1798367980590685800.log`）；沿实际模型让第 24 次再送 1 之后，结论仍成立。不能因末位不影响结果就保留错误等式。

## 如何核验

从本工作区用项目 Python（NumPy），WSL 的 C++20 和 [已有 Lean 工具链]（旧档：`toolchain`）：

```powershell
$py = '..\..\.venv\Scripts\python.exe'
& $py optimality/strake6a/verify_strake.py
```

默认核对已固定的分日条件、原料及产物、编解码和编译源摘要，运行 31 个有前提的 Lean 引理，检查三段日期的覆盖、H→V 各日覆盖、重建与全部 435 条边，并逐字核对证书。加 `--check` 是完整长复算，从已有且不必信任的提议重新编译每个正向检查和所有反例对照，不枚举某一组已选按键。相同的核可逐组运行，避免单条长指令超时：

```powershell
$e = 'optimality/strake6a'
& $py $e/stake.py test wake beamt head pulse jet oar sea
& $py $e/stake.py test north k7
& $py $e/stake.py test harp watch
& $py $e/sledger.py test union
& $py $e/sledger.py test bay
& $py $e/sledger.py test redcape
& $py $e/sledger.py test jetty tide surf
& $py $e/sledger.py test eddy glint foam frost Vfrost
& $py $e/sledger.py test Aco Bco fore aft
& $py $e/spay.py test A_67_111_118_167_1_96_1 B_67_111_117_151_1_84_1 H_67_111_114_127_48_3 H_67_115_121_127_48_3
& $py $e/spay.py test V_67_111_113_138_60_1 V_67_114_121_138_60_1
& $py $e/spay.py test Es Zs As Bs Hs Vs Ae Be Ve3 Aw0 Bw0 Vw0
& $py $e/spay.py test whole ship wout quay topsail yard gib rook
& $py $e/berth.py test
& $py $e/sprung.py test
& $py $e/micro.py test
& $py $e/treatment.py test
& $py $e/matched.py test
& $py $e/verify_strake.py
```

`--write` 只用于首次封存，拒绝覆盖。诊断反例期望子进程以指定错误拒绝，复核会检查首个错误以及对应日期，崩溃、超时、复算不一致都不能顶替。保留最初把普通全覆盖表的最后一行数错的 [错误]（旧档：`markspay.log`） 与 [纠正]（旧档：`markspay2.log`）：只有分日承诺多一行 Bills。也保留旧到 114 日的入口读取器 [拒绝超范围]（旧档：`veil2.log`），改用对 115…120 范围显式检查坐标、冲刺相位、有无未还墙速等的新读取器，未放宽旧读取器。重算日志是辅助材料，复核用逐层数据与程序。上次的[编码更正](../parapet6a/HANDOFF.md)仍是依赖，旧的争议后缀不参与计算。

覆盖依据是源码到动作外包的人工包含论证、数值重算和条件推论。并非 Lean 已验证 C# 或 C++ 的语义。所有比较服从[主问题](../../README.md)中的正式规则与计时域；本次仅离线。
