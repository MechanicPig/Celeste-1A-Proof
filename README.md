# Celeste 1A 最短原生章节时间：证明工作簿

**最优值仍未知。** 在下述游戏与计时前提下，目前把整数候选区间缩到 **2709…2887** 个计时更新，即 **46.053…49.079 秒**。

| 量 | 计时更新 | 秒 | 证据 |
|---|---:|---:|---|
| 整章条件下界 | 2709 | 46.053 | [剩余分支续证](book/sundial.md) · [组合定理](lean/Sundial.lean) · [原账](book/prices.md) |
| 先去 10 而非 10a | **2757** | 46.869 | [先西的条件加强](book/west.md)、[后程合价](book/fret.md)、[低口联合计价](book/sundial.md)、[中段提价](book/chime.md)、[4→5 交接](book/cleat.md)、[末段合价](book/reed.md)与[车井双切面](book/cantor.md)；不能用作一般下界 |
| 既有正式通关上界 | 2887 | 49.079 | [原生计时摘要](data/native-summary.json)，不含录像与按键 |
| 待排除的更短时长 | 178 | 3.026 | 2709…2886 内有无合法整章通关？ |

[Sundial](book/sundial.md) 把 **5→9** 从 1103 提到 **1106**。把绕路费用按首次入口分开，再把旧证明来不及覆盖的 434 个状态包单独推进到相关出口的截止时刻。它们不必和某个旧状态等价；只要证明来不及改变这项费用就够了。

[Crossbar](book/crossbar.md) 把 **5→9** 从 1099 提到 **1103**。不再追问“原切点本身能不能推迟”。让早到的整批状态继续活动，只在旧后程能覆盖**全部相关能力**时才停。不同历史可在不同时刻被接住，既不要求最优余时相同，也不把后来碰到的整数位置当成原入口。

**[勘误](book/plinth.md)：撤回 Weir 后移切点额外收取的一帧。** 旧算式保证整数脚位，却没有保证后程最低一行所需的亚像素余数。原记录保留；以原切点 K 为保底，新交接不恢复这条推论。

[Cantor](book/cantor.md) 的 5 号房增量 **+3** 保留；与原 K 合价从 319 提高到 **322**。从后段赶得上所需的最低右速倒推，分别排除两次速度不足的历史。剩下的反例必须在同一段七像素的自由横移中，同时保住足够的脚高和下一步的速度；墙边余数的符号使两者不相容。

[Reed](book/reed.md) 把 **12→登记** 从 358 提高到 **360**。先查一条更快的路线在各帧必须满足的位置和冲刺阶段，再从同一入口重新算。每次都把“曾经漏过状态”这个标记传到底，不让不同的前史在合并时抵消。可独立检查[删去单个状态的负例](tools/atlas/reed_control.py)。

[Ogee](book/ogee.md) 把 **12→登记** 从 357 提高到 **358**。按过门时间、列和攻击给末房续费。对竖车最后一次上托偏晚、仍带库存的一组，若还能少付一帧，就必须在指定时刻通过 X=3940 的四个脚位之一；单独细查这段，无法再走到下一个必经范围。这是分支内的必要条件，不是整章必经点。

[Lancet](book/lancet.md) 把 **12→登记** 从 356 提高到 **357**。普通首次上切想在 47 读内结束，入口只剩 X=3895 或 3896，且必须还带有效的正上攻击。给到 48 读也只剩 3892…3897。没有把这几列都视为可行。

[Diadem](book/diadem.md) 把 **12→登记** 从 355 提高到 **356**。12、12a 单算至少 308，终点房单算至少 47，但这两个底价不能同时取到：赶上前面的期限，就带不出足够快的终点入口。若不采用这次交接，仍有 **2695**。

[Cleat](book/cleat.md) 把 4→5 从 237 提高到 238。赶上最后一次起跳就得提前结束攀跳加速；墙速最晚能写入的时刻，比最早能恢复的位置早了太久。撤回这一步仍有 [Jib](book/jib.md) 的 **2694**；只保留此前的 [Keel](book/keel.md) 则为 **2693**。

**[中段门序的必要条件](book/ford.md)**：若 K′ 至首次 9 的计时少于 779，从首次 6c 后只能走 `7 → 8 → 8b → 9`。这不限定 K′ 到第一次进入 6c 的走法，也不声称所有整章最优路线都得在这段低于 779。[对照十二读入口](book/chime.md)把这个词的费用提高到 777，所以不论门序，中段都至少付 777。

## 只拿到仓库，从这里开始

**[底账复算](book/replay.md) · [774 项运行记录及异常](book/runs/README.md) · [章首两次交接](book/pier.md) · [短入口的攀墙时钟](book/rise.md) · [斜冲速度分带](book/skew.md) · [穿井的速度与日期](book/sill.md) · [抓跳后的高度债](book/arch.md) · [延迟退款与过门时钟](book/relay.md) · [高板与竖车](book/fret.md) · [6a 的可移动接缝](book/weir.md) · [10a 西井的分档](book/plumb.md) · [10a 终结日与制动](book/span.md) · [11 东首触和过门](book/vault.md) · [7 的短程动力学](book/chime.md) · [9b 的延迟退款](book/shoal.md) · [反求触发帧](book/dory.md) · [双轴回传](book/keel.md) · [从必要观察排除残余候选](book/jib.md) · [墙速时限与过门](book/cleat.md) · [最后三房的资源交接](book/diadem.md) · [两列必要入口](book/lancet.md) · [按入口回传与必经窄口](book/ogee.md) · [逐帧必要条件和高台时钟](book/reed.md) · [返速与车井双切面](book/cantor.md) · [入口余数勘误](book/plinth.md)** · [对照本机原版地图](book/map.md) · [时钟与源码版本](book/time.md) · [每个数怎么来的](book/sources.md) · [没有证明的前提](book/assumptions.md)

~~~sh
python3 replicate.py --plan              # 不运行，只列九段分工
python3 verify.py                        # 快查账本、图和证据
python3 replicate.py --proofs --lean lean # 含测试、全部压缩表、Lean 4.24.0
# 以下需要 Linux x86-64、g++ 15.2、OpenMP 和 prlimit
python3 replicate.py --smoke             # 实编三个代表任务
python3 replicate.py 47                  # 按数字点名一段或几段
python3 replicate.py --all --work /var/tmp/one-a   # 774 个底账命令，长时，先读资源说明
python3 -m tools.atlas.pier --run --direct --cache /var/tmp/one-a/cache/lamina
TMPDIR=/var/tmp python3 -m tools.atlas.rise --run --cache /var/tmp/one-a/cache/lamina
TMPDIR=/var/tmp python3 -m tools.atlas.skew --run --cache /var/tmp/one-a/cache/lamina
TMPDIR=/var/tmp python3 -m tools.atlas.sill --run --cache /var/tmp/one-a/cache/gable4
TMPDIR=/var/tmp python3 -m tools.atlas.arch --run --cache /var/tmp/one-a/cache/lamina
TMPDIR=/var/tmp python3 -m tools.atlas.relay --run --cache /var/tmp/one-a/cache/lamina
TMPDIR=/var/tmp python3 -m tools.atlas.fret --run
TMPDIR=/var/tmp python3 -m tools.atlas.weir --cache /var/tmp/one-a/cache/casement6
TMPDIR=/var/tmp python3 -m tools.atlas.plumb --run
# 下一行临时磁盘建议至少留 30 GiB，勿用小内存盘
TMPDIR=/var/tmp python3 -m tools.atlas.span --run --control
# 以下追加 11 东的 39 次，建议临时盘留 32 GiB
TMPDIR=/var/tmp python3 -m tools.atlas.vault --run --cache /var/tmp/one-a/cache/vault
TMPDIR=/var/tmp python3 -m tools.atlas.chime --run --cache /var/tmp/one-a/cache/chime
# 后三份 9→10a 的交接按 book/keel.md 及其前件复算；以下单独重做 4→5 的增量。
python3 -m tools.atlas.jib --run  # Linux，需 libzstd.so.1
python3 -m tools.atlas.cleat --run  # 复算必要的 Jib 前缀和 Cleat 增量；复用缓存见 book/cleat.md
python3 -m tools.atlas.diadem --run  # 12a 的 42 个窗口和末房 9 项（含 3 项早期检查）
python3 -m tools.atlas.diadem --loose  # 单独复算放宽入口的反向对照
python3 -m tools.atlas.lancet --run  # 43 份到达表、11 组终点交接和 1 项对照
python3 -m tools.atlas.ogee --run    # 32 份到达与窄口检查、7 组终点交接和 3 项对照，另有 1 份越界检查
python3 -m tools.atlas.ogee_screen   # 刻意封死四个脚位，核对越界报警
python3 -m tools.atlas.reed --run    # 27 份必要条件核验、33 份收束和 7 组终点交接
python3 -m tools.atlas.reed_control  # 只删中间一遍时间位 63 的一个编号
python3 -m tools.atlas.cantor_play --run --control  # 25 项、首触多重集及删格对照
python3 -m tools.atlas.cross_play --run --control   # 30 项；另按 Crossbar 的 --parents 核对父表摘录
python3 -m tools.atlas.sun_play --run --control     # 延期与转交；另按 Sundial 核对完整父表
python3 -m tools.atlas.sun_end --run --control      # 434 包的余程及删去一项的反检验
~~~

未指定 `--lean` 不会调用 Lean。`--all` 可加 `--work` 指定新目录；中断时保留日志，可按[恢复说明](book/replay.md)核实后续算。

## 交付清单：现在拿到这个仓库能查什么

九段的文字推导、原研究程序文本和脱敏数表**均已入库**。下表只把能从本库给出的起点和碰撞数据重新编译、跑出逐层结果的部分列作“可复算”。每段的入口、计算范围和没有机器化的环节分列，不能把交接图的计算当成对游戏的直接穷举。各行都还须人工核对[原版到计算模型的包含](book/assumptions.md)。

|段和条件价|本库可复算|仍需人工核对|
|---|---|---|
|[章首→5 · 638](book/cleat.md)|[原 627](book/opening.md) 的 28 项和 74 个交接节点；[Pier](book/pier.md) 和 [Rise](book/rise.md) 各 9 个节点、[Skew](book/skew.md) 20 个、Sill 25 个、[Arch](book/arch.md) 18 个、[Relay](book/relay.md) 20 个（含对照），Jib 32 层和 Cleat 16 层，400+238|体力与侧墙、脚位余数、标记、未付墙速、初次攀入与固定车分支的覆盖|
|[5→K′ · 320](book/weir.md)|[原 319](book/socket.md)，两类乘客及板尾，上游基础表和 24 个交接节点；另验同日的两种入口|低穿后换接、带刺板、余速跨房条件|
|[5→K′ · 323](book/cantor.md)（替代 320）|静场与晚启动、观察回查、两个速度门槛和最后一次横扫|上切旧墙速与退款、挤压顺序、物理到分案的覆盖|
|[5→9 · 1106](book/sundial.md)|分入口改算绕路与重建、延期、未接手者的必要条件和余程|早窗适用范围、继承能力、未触发补充和原有车钟|
|[5→9 · 1103](book/crossbar.md)（改为联合价）|首次低穿逐日、26 个有条件的包含、独立延期宽表|真实输入的逐步包容，原后程的投影与车钟假设|
|[5→原 K · 322](book/plinth.md)（替代 323）|原低穿与推迟一帧的竖余数区别；单独从 5 的新交接重算|不对之前的整数带声明未证实的亚像素结论|
|[K′→7 · 396](book/locks.md)|[51 个前件](book/locks-input.md)与 133 个主节点；核对两种最小支撑的另 9 项|从 K₆ 到 K′ 的适用性、旧指针、夹墙与热跳覆盖|
|[7→9 · 381](book/chime.md)|[原 379](book/viaduct.md)、[图的支撑](book/switches.md)，另验两组十二读约束、落石时钟及完整的末层价表|6c 余力、冷入口、上切姿态、舍入与延迟墙速的覆盖；侧入口不能借用直达价|
|[9→10a · 212](book/keel.md)|[上井与宽入口](book/shaft.md)、[旧联合检查](cases/towpath/CHECK.md)、[逐入口最早日和中性攀跳](book/shoal.md)、[83 条同日条件](book/dory.md)和 1102 条带日期条件|车体接触、上井、回访覆盖、方向更新和同时性|
|[10a→11 东 · 212](book/span.md)|[原 210](book/crystal.md)、[井内 49 与重建、回访 219](book/plumb.md)，另验 8 层终结日报价、1 个收尾、22 页取等条件和单点破坏对照|旧车力的最后写入、井口动作、库存互斥、重建覆盖及转身后的水平制动|
|[11 东→12 · 181](book/vault.md)|[原 179](book/tower.md)、2 个宽入口；另算 24 层、15 组价格和交接、短回程|实际乘客与检测时间、亚像素回程、跨日替代和首段退房的物理覆盖|
|[12→end · 308](book/fret.md)|[原 305](book/chamber.md) 的 55 个交接节点、86 个基础任务、13 组对照与 110 个短绕行词，另加 Fret 42 项|末次低穿、移动物时序、回落后旧跳和攀入锁的覆盖|
|[end→登记 · 47](book/crest.md)|17 列、升力到期、全井四项拒绝、一项正对照、加宽攻击及重建|转场状态、存速分组与读数、中断的原生语义|
|[12→登记 · 356](book/diadem.md)（替代前两行之和）|42 次新求解、7,454 条到达记录、131 个末房入口及单字段对照|末次移动、上切残余权利、低处弹簧与高位折返的时序|
|[12→登记 · 360](book/reed.md)（替代 358）|允许反复重分组的必要条件、旧冲时钟、首上高板的 46 种请求时间和整章组合|无力通道、板面与重力、供给相位、原核的覆盖和观测对应|
|[12→登记 · 358](book/ogee.md)（替代 357）|逐列后续价格、过门时限及标志传播，外检与内检共用同一组矩形|最后一跳的宽限、竖车追及条件、存冲跨线高度与回落幅度|
|[12→登记 · 357](book/lancet.md)（替代 356）|43 张新表、137 个末房入口，含单独的宽松分组对照|全井口延期翻沿、未兑现退款、早到但尚未过门的动作|

统一入口见[复算手册](book/replay.md)，单项执行见[分层说明](book/replication.md)；默认 `verify.py` 不跑长时 C++。**能复算某一行不等于证明了整章。** 另须核对回 1、先西后东、提前放飞等[非直达历史](book/prices.md)。

[Towpath](cases/towpath/README.md) 把 9→10a 的下界从 203 提至 209。后房需要同时满足一组速度、位置和动作时龄；前房不能同时提供。原本同价的回返也另外检查。[Shoal](book/shoal.md) 再把 209 提至 210。[Dory](book/dory.md) 用最早余时反推精确发车日，得到 211。[Keel](book/keel.md) 让同一条路再支付前房的双轴限制，得到 212。这些是下界，不是可行路线的提速。

[为什么可以按有符号的主横移来算](book/range.md)另有一份短证：保留 `6→5a`、不依赖 s0 的双车相位，用五张单车势表和 13 个房间标签。`python3 -m tools.atlas.pressure` 同时复算两版；[33 条 Lean 条件命题](lean/Shadow.lean)核验新方法的核心不等式。这里的 2886 是适用范围，不是通关下界。

## 查一笔费用的证据

先读 **[原九项逐笔推导](book/sources.md)**，再用 [Pier](book/pier.md)、[Rise](book/rise.md)、[Skew](book/skew.md)、[Sill](book/sill.md)、[Arch](book/arch.md) 和 [Relay](book/relay.md) 把章首的 627 换成 636，用 [Fret](book/fret.md) 把 305 换成 308，在 6a 保留原计费切口，[Span](book/span.md) 与 [Vault](book/vault.md) 替换先东直行价，[Ford](book/ford.md) 和 [Chime](book/chime.md) 重新合并中段，最后用 [Shoal](book/shoal.md)、[Dory](book/dory.md) 与 [Keel](book/keel.md) 加强 9→10a，另按 [Jib](book/jib.md) 和 [Cleat](book/cleat.md) 更新 4→5，用 [Diadem](book/diadem.md)、[Lancet](book/lancet.md)、[Ogee](book/ogee.md) 和 [Reed](book/reed.md) 替换最后三房，再用 [Cantor](book/cantor.md) 更新 5 号房，并依 [Plinth](book/plinth.md) 退回原切点；最后用 [Crossbar](book/crossbar.md) 和 [Sundial](book/sundial.md) 整笔替换 5→9：638 + 1106 + 212 + 212 + 181 + 360 = 2709。这个式子展示最便宜的普通分支，不能取代对所有其它门序的覆盖。9→10a 的前提（69、43、12、36、41 和高度表）在[同一页](book/sources.md#trunk)单列。

- [从开口和障碍重建 38 室、180 边及 11 东西分区](book/geometry.md)。[9、9b 的主要时间条件](book/shaft.md)另有从 252 列开始的反向核查。
- [章首到 5 的 627](book/opening.md)：从第一个起点、末段脚位和上切日期，算到活动车与固定车的两个分支，包含交给 3b 的整批资源。
- [5 → K₆ 的 319](book/socket.md)：从最早乘客日、两类上切分别算到板尾，含 [24 项交接计算](book/flow.md)及故意删格、改价对照。[Weir](book/weir.md) 另验旧日取等者下一步的去向。
- [K₆→7 的 396](book/locks.md)：从[旧门票和返回宽价](book/locks-input.md)开始，分离首次 6c、上切、第一次回退；重建双车动作和分时的收费，复核短词和再次上井的分摊。
- [7→9 的 379](book/viaduct.md)：从 7 的出口期限，到 8 和 8b 的联合入场、两车启动和返回 7a 的分摊。再[检查最快门序的入口](book/chime.md)得到 381。
- [10a 的 210](book/crystal.md)：重新切出高脊和低梁，按时钟判断水晶是否可能用两次，再分别给直接、重建和回访计价。
- [11 东的 179](book/tower.md)：逐批核对感应日期和余期，另给一条不用旧 86 读运动表的回返证明。[普通直行的 181](book/vault.md) 另核初次退房、回程和原入口。
- [12 与 12a 的 305](book/chamber.md) 和[上区加强至 308](book/fret.md)：从三个同时成立的条件推到直通、重建、绕行，含[损坏对照](tools/atlas/perturb12.py)。
- [非直达费用](book/detours.md)：计时 278、首趟 135/185、重返 213/71、[放飞后 225+18](book/broad.md)和 54 种历史逐项复查。
- [先西的 179](book/west.md)：将 9 的新门槛和只用于 W 的竖向逆表配对，补齐五门内的十个房序。不是 11 东室的另一笔 179。
- [末房的 47](book/crest.md)：重建井宽、旧升力和四类根，另跑原说明比实际输入更宽的攻击分支及同房保存退出。
- [97 条中段规则](book/rates.md)逐条链接到各期论证。固定门图、相机和基础步后，**48 条足以、47 条不够**保持抽象费用 775；[最小集合恰有两种](book/switches.md)，都给出逐边证书，另有 51+6 条必要性反例。
- [研究档案](derivations/README.md)按模块给出前置引理、控制器公式、原始分组和数表。历史总价、试验和撤回结论不按现价使用。
- [复算范围](book/replication.md)区分数表重计、Lean 编译、[逐项物理计算](book/controllers.md)和仍须人工证明的步骤。**不能把有原程序原文的每一项都当成本库已有从头复跑入口。**

## 阅读顺序

1. [命题与计时](book/problem.md)：什么叫一次有效结果，为什么 2887 不是按 60 除。
2. [合并原则](book/method.md)：什么时候可删慢前缀，什么时候只能取区间外包。一个拼接会死的反例。
3. [整章推导](book/prices.md)：三段付费，如何同时覆盖回环与先西后东。冻结底账的核心式是 **946 + 775 + min(950,989)**，不是本页上方的更新值。
4. [前件与欠账](book/assumptions.md)：可重算的检查、人工对应、历史数表与撤回项。
5. [完整案例](cases/towpath/CHECK.md)：从一个警报开始，追查哪个输入真的必须到达那一格。

Lean 检查的是条件命题，**没有**把游戏引擎全部形式化。这里不是“已证明 49.079 最优”的仓库，也不依靠阅读现成速通输入给出下界。

## 复核

快速检查只需标准库，已在 Python 3.14 验证。仓库不访问游戏、不联网、不修改证据。

~~~sh
python verify.py
python -m unittest discover -s tests -v
~~~

这会重建 935 组首次激活日期与后程分配，检查门图、全部 470 条中段价格边、54 种尾程历史、每批跨门数据、两处推车碰撞和对照记录。默认只检查 Lean 文件与已发布账本一致；**不会编译 Lean 或重跑数十亿次物理枚举**。

另有 Lean 4.24.0 时：

~~~sh
python verify.py --lean
# 或 --lean /path/to/lean
python -m tools.atlas.proofs --workers 3   # 另编译历史核验单元
~~~

要重跑 C++ 物理证明，在 Linux x86-64（含 WSL）、支持 x86-64-v3 的 CPU、带 OpenMP 的 g++ 15.2、prlimit 上执行。单项临时使用数 GB 内存，建议 16 GB 以上。并发度可用 `--lanes` 调整。先看同一程序不同输入的短对照：

~~~sh
python3 flow.py                          # 列出多级交接图
python3 flow.py gable4 chart             # 建高度表，另改一格、改一页测试查漏
python3 audit.py                         # 列出上游可独立运行的组
python3 audit.py archway10 low ladder     # 低口与独立对照
python3 audit.py mull --all               # 末房 47 的全井计算与对照
python3 flow.py passage --all             # 另验扩大攻击和同房重建
python3 reproduce.py unaskedQ j3
python3 reproduce.py --list
python3 reproduce.py --all
~~~

Towpath 的 unaskedQ、j3 对照末端应为 **182 次报警 → 0**。跑这两项只验证相同末层输入差异，不能替代验证上游。全部包括 64 项主计算和 7 项对照；任一项可按名字独立运行，输出逐层比较，交接包计重不计序。详见[档案说明](cases/towpath/CHECK.md)。

## 目录

- `derivations/`、`packages/`、`tables/`：历史论证、上游计算清单和独立复核数据。
- `book/`：按论证依赖书写，不按试验时间罗列。
- `data/`：脱敏实机摘要、门图、条件价和有限图。
- `lean/`：可单独核验的组合证明和 Towpath 抽象定理。
- `cases/towpath/`：案例、区间控制器、碰撞数值、输入输出表、必要观察与原始证书。
- `tools/`、`tests/`：独立检查器和破坏性反例的内存测试，不调用旧工作区。

仓库不附带原版游戏、游戏源码、图像、录音、存档或外部 TAS。原版规则、碰撞与抽象控制器间的对应需要另行审查。
