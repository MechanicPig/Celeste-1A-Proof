> **推导档案 · oriel12**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

初测记录（不作账本）。or_cross.py 第一次调用 ch0h、cc0h 的生成器在 chan.inject 抛 ValueError: a.grace=5;。A 骨架有两条匹配（818 地面重新发放，886 入口）；改为专认 a.refund=12;a.grace=5;，不改地面逻辑，不去掉唯一性检查。生成前没有执行数值表。
or_motor 首次运行 pump0h/1h 见 tmp/run-pump{0,1}h-*.log，两者首次写入第一中间表时，续供专用哨兵初值 Sky{} 无任一合法姿势，posture 拒绝；将哨兵也显式置 either，三处表都保留原断言。
or_fan.py 入口首次加载 NameError: name 'bandO' is not defined；显式引入构造器模块再按原组生成。or_split 的试探算过 D（纯下）误带 S（斜下）的倍速标志；因落地时会强制转平并乘速，不能当作外包。验证版逐类匹配 S 和 D，保留此前的失败试算，不予入账。
or_dates.py 首次核对时间定值时 AttributeError: module 'gate_top12' has no attribute 'b'。改为局部逐次 struct 单精度扣除，另独立核对 dt 的二进制分数；.1/.16/.25/.5/.3/.06 得 6/10/15/30/18/4。
新实证第一次报 ValueError: peel，保留 samples.json 全部原始输出（SHA-256 74e0e0285a4477b7ef4926f852f86730a6a22336af6c820168b577bcaceda041）。沿用旧短试验的裸升力预期，在等车 21 次、读到原始 -130.56126 时首次失败：原版 LiftBoost.Y 封在 -130，蹬出为 -235 而非 -235.56126；原数值证明取 min(130,上界)，错在新对照计算。按源公式改，仍逐条保留未封顶错误命中且仅命中 21…38 的负断言；未改 .001 阈值。
随后汇总来源哈希时报 int 没有 read_bytes：局部路径 t 被读号遮住，读号更名为 tick，不改输出。
Lean 的首个严格运行拒绝 Rules.lean 中 holdTime 的未用假设 z（lean-1798256898382058300.log），移去冗余假设，不关警告。最后源码锚第一次报 substring not found；Actor.IsRiding(Solid) 行 129 在 Update 行 166 前，修正顺序，保留所有锚。数值表只读 44 项 9825840861 次表贡献，逐表重编译复跑一致，C# 原观测两遍一致，三个敏感性对照均在首轮和复验落在相同日期。
