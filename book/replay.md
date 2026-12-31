# 在新副本重做九段计算

> [Sundial](sundial.md) 在 Crossbar 之后另做两组：`python3 -m tools.atlas.sun_play --run --control` 以及 `python3 -m tools.atlas.sun_end --run --control`。第二组不能省略。父表缓存用 `--parents` 分别查到移交前、移交后。

> 本页的 774 条命令只算冻结底账。最新合价还须在底账完成后跑 [Pier](pier.md)、[Rise](rise.md)、[Skew](skew.md)、[Sill](sill.md)、[Arch](arch.md)、[Relay](relay.md)、[Fret](fret.md) 和 [Weir](weir.md)，再跑 [Plumb](plumb.md) 和 [Span](span.md) 核对 10a 西井、回访和直行报价。再跑 [Vault](vault.md) 核对 11 东的额外日期和回门。新版各项均单列，不计入这 774 条。[Ford](ford.md) 的两张中段势表由 `verify.py` 同时重建和核对，不替换旧监视器。[Chime](chime.md) 从新的入口必要条件恢复门图的一般下界。其北返分支的 8b 站点可用 `python3 flow.py gondola8 reset` 单独重放。最后重放 [Shoal / Tide](shoal.md#复算)，两步共用缓存：先 12 项，再 5 项和一个调价反例。保留该缓存，[Dory](dory.md#复算) 再用 11 项回查发车日，[Keel](keel.md#合章与复算) 用 33 项校验有余量的报价、双向回查和交集后的完整后程。另以 [Jib](jib.md#五复算及边界) 的 64 条命令复算 4→5 的 32 层，只有反向提议用到内存压缩库 libzstd.so.1。再做 [Cleat](cleat.md) 的 32 条增量命令；若不用已有缓存，默认会先补做 34 条 Jib 前件命令。最后用 `python3 -m tools.atlas.diadem --run` 重做末段 51 项，`--loose` 另跑一项放宽对照，不需要缓存。[Lancet](lancet.md) 的 `python3 -m tools.atlas.lancet --run` 再用 55 项（含对照）收紧末三房。[Ogee](ogee.md) 的 `python3 -m tools.atlas.ogee --run` 验 43 项，另以 `python3 -m tools.atlas.ogee_screen` 核对指定的负例。无需保存先前的边图。后续 [Reed](reed.md) 用 `python3 -m tools.atlas.reed --run` 验 67 项，再用 `python3 -m tools.atlas.reed_control` 检验删一项后是否拒绝。只要库内的压缩观测，不要求重新生成倒查图。另从库根用 `python3 -m tools.atlas.cantor_play --run --control` 做 [Cantor](cantor.md) 的 25 项及单格破坏对照，原首触流从头重建，不需要运行者持有额外快照。

> [Crossbar](crossbar.md) 另跑 `python3 -m tools.atlas.cross_play --run --control`。这重算了新的交接，不是重建此前全部发布者。按该页的 `--parents` 说明，用 `flow.py` 的两组缓存再核实七份前缀的字节身份。

[本页入口](../replicate.py) · [完整运行记录、一次中断和一处时钟异常](runs/README.md) · [逐项推导](sources.md) · [底层工具](replication.md) · [哪些仍是前提](assumptions.md)

问题分两层：

* **能否从公布的起点、碰撞片段和裁剪条件重做同一批运算？** 用下面的命令；它不读取游戏目录、游戏存档、原作者的工作区或运行中的服务，不下载数据，也不需要 Git 历史。
* **这些条件是否涵盖原版中的每一种合法通关？** 需要逐项核对[物理模型](controllers.md)、[门序](prices.md)和[前提表](assumptions.md)。程序不会从“复算成功”推出这件事。复算的终点仍是 **条件下界**，不是找到了 45.407 秒通关，也不是证明 49.079 最优。

[地图比对](map.md)可以从持有的原图重新生成控制器网格，[版本与计时核对](time.md)可以额外对照本机游戏源码与补丁，`--all` 不读取这些非仓库材料。

## 选一条命令

在仓库根运行。Python 只用标准库（建议 3.14，小端；最低 3.11）。没有参数只列清单，**不会启动长计算**。

~~~sh
python3 replicate.py --plan                 # 九段、任务数和阅读入口
python3 replicate.py --plan 209 47          # 只预览这两段
python3 replicate.py --json 209 > ../fee209.json
python3 verify.py                           # 轻量核对，不编译
python3 replicate.py --proofs               # 测试、门图、账本、全部压缩表，不跑 C++
python3 replicate.py --proofs --lean lean   # 再经 Lean 4.24.0 内核验证组合和历史文件
~~~

以下需要 Linux x86-64（WSL 可用）、支持 x86-64-v3 的 CPU，g++ 15.2、OpenMP、util-linux 的 prlimit。命令在临时目录编译并运行仓库自带的 C++，该目录应允许执行。建议可用内存至少 16 GB，将工作目录和 `TMPDIR` 放在有足够余量的本地磁盘。示例在 **/var/tmp** 下创建新目录；如果它是内存盘，请换盘。

~~~sh
export TMPDIR=/var/tmp
python3 replicate.py --smoke                # 轻量核查 + 三个真正的 C++ 任务
python3 replicate.py 47                     # 一整段，含宽攻击和重建
python3 replicate.py 209 210                # 两段，含前件、对照和车体计算
python3 replicate.py --all --work "$TMPDIR/city-run"
python3 -m tools.atlas.pier --run --direct --cache "$TMPDIR/city-run/cache/lamina"
python3 -m tools.atlas.rise --run --cache "$TMPDIR/city-run/cache/lamina"
python3 -m tools.atlas.skew --run --cache "$TMPDIR/city-run/cache/lamina"
python3 -m tools.atlas.sill --run --cache "$TMPDIR/city-run/cache/gable4"
python3 -m tools.atlas.arch --run --cache "$TMPDIR/city-run/cache/lamina"
python3 -m tools.atlas.relay --run --cache "$TMPDIR/city-run/cache/lamina"
python3 -m tools.atlas.fret --run
python3 -m tools.atlas.weir --cache "$TMPDIR/city-run/cache/casement6"
# 以下是 10a 的额外分支，顺序执行。Plumb 单项另留 6 GB；Span 另留 30 GiB 临时磁盘
python3 -m tools.atlas.plumb --run --control
python3 -m tools.atlas.span --run --control
# 11 东 39 次计算；另留 32 GiB 临时磁盘
TMPDIR=/var/tmp python3 -m tools.atlas.vault --run --cache /var/tmp/one-a/cache/vault
# 7 另作 33 次计算；建议另留至少 20 GiB
TMPDIR=/var/tmp python3 -m tools.atlas.chime --run --cache /var/tmp/one-a/cache/chime
~~~

**整批远比测试昂贵**。按之前分散重跑的耗时相加，仅前两种任务就约 15 小时；这不是承诺的墙钟时长，机器、并行和内存都会影响结果。所有交接文件在压缩前合计约 15.4 GB，另需程序工作空间；建议工作盘和临时盘合计留 30 GB 以上。默认串行。一台空闲的多核机器可加 `--jobs 2` 或 `--jobs 3`（最多 4）。调度器会按旧表层宽估计相对用量，**不是**保证不会耗尽内存；只调度运行顺序，不裁剪任何状态。不会同时写同一组交接缓存。

`--all` 可加 `--lean /path/to/lean`。若 Lean 在另一台机器，分开跑 `--proofs --lean …` 即可。未指定时只检查源文件与已发布的内核报告匹配，**不**报告重编成功。

## 做了哪些工作

[分配表和拓扑检查](../tools/replay_plan.py)直接读 [14 组任务](../packages/)、[25 个交接图](../networks/)及 [Towpath](../cases/towpath/)。增加或漏掉组、重复任务、无生产者、环路、交接记录不符、单段清点不符都会失败。`--json` 给出每项的参数数组（运行时在前面加 Python，`cache/…` 相对于工作目录）、任务 ID、执行前件、终止行和预期标记。这里是**运行依赖**而非“每个引理只依赖这些程序”的逻辑断言。选单段时会静态核对全章，但**不会**偷偷把其他段的长计算也当成已重做。

|阅读入口|audit|flow|Towpath|补充命令|补充内容|
|---|---:|---:|---:|---:|---|
|[627](opening.md)|28|74|0|0|章首至首次进 5|
|[319](socket.md)|13|24|0|0|含两项重复编译取交接，不作两个独立论据|
|[396](locks.md)|0|184|0|0|含[上游 51 项](locks-input.md)|
|[379](viaduct.md)|22|48|0|3|三项改坏、两车、[六条低口分支](switches.md)|
|[209](shaft.md)|108|0|71|0|69、43、12、36、41 的适用条件和联合价|
|[210](crystal.md)|12|0|0|1|三个分域 411 行|
|[179](tower.md)|36|0|0|1|两组回访|
|[305](chamber.md)|86|55|0|1|十三组扰动|
|[47](crest.md)|5|2|0|0|井口与末端，含原程序之外的宽放|
|合计|310|387|71|6|**774 次独立命令**|

* [audit](../audit.py) 每次运行一个任务，比较所有字节，含交接与阶段记录。部分任务内部会分段运行，并逐段核对。见[压缩表规则](replication.md)。
* [flow](../flow.py) 要重建 **387 个节点、533 个程序角色**。多出的角色是同一节点上的独立检查，不是 533 条新不等式。父节点完成以后，逐个子节点会打印 `Supplied`，从已重建的缓存读取前件，并重新校验解压长度及摘要；本次点名的节点必须有 **Rebuilt** 和每个角色的 **Compared**，不可用父节点或旧表冒充。详见[交接流程](flow.md)。
* [Towpath](../reproduce.py) 的 64 项和 7 项对照分别运行，逐日比对和交接计重规则不改。`verified` 尾行的摘要必须等于本项公开值。
* 六个补充命令内部合计 **29 个子项**，逐命令检查全部子项标记。不能把扰动对照多算成物理下界。各段的计算之外，另作测试、表检查等，不计入 774。
* `--smoke` 只跑 `archway10.low`、`chicane6c.top` 及 `reservelow`，覆盖三类执行器，包含源程序与独立检查共用交接的情况。**不是**任一段的完整证明，也不解压全部表。

## 复查与恢复

首次运行请使用不存在的 `--work` 路径。不指定时使用本库忽略的 `build/run-…`。程序先给出目录、计划摘要和输入树摘要，再逐个报告开始和结束。可从另一终端读取完成数；这不是最终复核。

~~~sh
export TMPDIR=/var/tmp
python3 replicate.py --status "$TMPDIR/city-run"
# 上次整批已经退出、原因核查完毕之后：
python3 replicate.py --all --work "$TMPDIR/city-run" --resume
~~~

[收据实现](../tools/replay_log.py)写出：

1. `plan.json`：本次选项、所用程序和原始数据的内容摘要、Python、编译器、平台和任务清单。仅记录与复跑相关的字段，不含个人身份。
2. 根目录的检查日志，`logs/` 中按任务分开的物理日志，以及 `cache/` 下按组分开的交接数据。保留失败日志，没有自动重试。缺可执行文件、进程失败、超时、内存不足、字节不符都**不是**“证明不可达”。
3. `done/`：仅在子进程返回成功且标记、摘要和终止行正确后，才为一个任务发布记录。若中断时只写出了一部分日志或缓存，没有完成记录就不能抵账。
4. `report-….json`：复查所有预期记录和交接文件后才写，列出这次真的重跑和沿用上次结果的两组 ID、额外尝试和日志摘要。必须看到程序以 0 结束且有对应报告。多次续跑保留前次报告。若有失败历史，要检查首次错误，不能以重跑成功抹去它。

续跑限**自己的同一份计算**。保留同一段选择、源码和数据、工具链及工作目录；并发数可调整。不在正在运行的目录里另开一次写入。程序核对任务身份和父项，重读完整成功日志，解压既有缓存逐件复核，然后再做前置检查、执行缺项。已完成的任务记为 `resumed` 而非 `fresh`。记录是本地工作凭据，不是签名或他人确已执行的证明。外部审查应使用干净副本和新目录，不接收别人的缓存或成功标记。

若要人工核对某个数，从[九段主线](sources.md)进入相应推导，按[复核分层](replication.md)直接运行底层命令即可。`replicate.py` 只负责列清单、执行、查漏和分清新旧结果，不替代证明。
