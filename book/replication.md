# 复核分层与边界

[从分项开始](sources.md) · [历史资料目录](../derivations/README.md) · [为何仍是条件下界](assumptions.md)

所有命令在本库根目录运行。`python` 指 Python 3.14（有的系统叫 `python3`）。无需运行游戏或连接网络。**查到了同一个数、重新推导出同一个数、证明控制器涵盖游戏，是三件不同的事。**

## 第一层：几秒内核对分段、入口、收据

~~~sh
python verify.py
python -m unittest discover -s tests -v
~~~

- [chain.py](../tools/atlas/chain.py) 读取公开的各期数表，按 [sources.md](sources.md) 的分支重新计价。它检查每个归一化文本与数表的指纹，再把 `ledger.parents` 接回原档标识；指纹只防漂移。真正用到的单价、组界、触发时间、最晚拒绝读等，另核对与各原表的字段相容。尚未程序化的推论在各节写明。
- [monitor.py](../tools/atlas/monitor.py) 从房名图和收费词重新构造全部有向边，而非只算已给出的图。它还检查[最小 48 条规则证书](rates.md)：上界用边势，下界用具体游走；没有调用整数规划器。这并不重新证明同一词的物理解释。
- [validate.py](../tools/atlas/validate.py) 对程序、轴表、调用参数、输出和原证书作交叉核对。`red` 或 `terminal` 不为零的宽表**不能**直接作排除。`role=colour` 保留了后续要细查的集合；`role=closed` 要求最后未偿集合为空。`Cleared` 统计内部提交检查，既非抽象状态数，也非真实轨迹数。阶段可有很多有利的空投根，不能由其正结果推出实机可行。
- [原案例检查器](../tools/validation.py) 负责 Towpath；它与本页新增的上游收据检查器分开。`python verify.py --tables` 还真正解压上游投影包、按页核对升序、长度、摘要和截短交接；首次使用时建议执行，约需数分钟。不接触编译器。

## 第二层：实际编译 Lean

用 Lean 4.24.0，不用 Mathlib。总账两份文件和旧章独立核验。

~~~sh
python verify.py --lean
python -m tools.atlas.proofs --only iris1,lamina,vernier11
python -m tools.atlas.proofs --workers 3
~~~

两条入口均可用 `--lean /path/to/lean`。最后一条编译历史核验单元，临时构建依赖，警告视作错误，比对 [135 个文件、3708 行依赖检查](../data/kernels.json)。后者不是 3708 个互不依赖的物理定理；它包含历史版本、重复和条件结果。`--workers` 限制同时编译的单元数；个别大型文件在多任务负荷下会花数分钟。未给旧脚本的 200 秒封顶作为正确性标准。证明脚本的模板可在各章 `MODEL.md` 读到，模板自身不是编译目标。**Lean 没有证明原游戏代码等价于宽模型。**

## 第三层：重新算物理层

环境：Linux x86-64（可用 WSL），小端，支持 x86-64-v3，g++ 15.2、OpenMP、prlimit。建议内存 ≥16 GB。一次跑一项，临时目录留出数 GB；整组串行可运行数小时。程序从库内打包的碰撞数值和入口集出发，不读安装目录、旧工作区或预计算游戏状态。请先看相应的数学条件。下面各条独立运行：

~~~sh
python3 audit.py
python3 audit.py archway10
python3 audit.py archway10 low ladder
python3 audit.py mull --all
python3 audit.py needle12a --all
python3 reproduce.py unaskedQ j3
python3 reproduce.py --all
~~~

`audit.py 组名` 列出任务，后接一个或数个名字定点跑；`--all` 指这一组的全部任务。成功行 `Verified` 给出重新产生的输出摘要和耗时，必须看到该命令的 `OK`。只跑末层会把上游交接作为给定表；要追溯到根，应重跑生产该表的每个任务。`reproduce.py` 专用于 [Towpath 的 64 项主表和 7 项对照](../cases/towpath/CHECK.md)。不把案例对照计作独立价格。

|可重编译的组|项数|作用和未包含的部分|
|---|---:|---|
|[linchpin6](../packages/linchpin6.json)|11|6 的冷热基础、回返和直接两臂的早期表；不含上游 5|
|[casement6](../packages/casement6.json)|2|上表派生的 `awake/night` 两臂。只是入口前向层；不是后续的三个计价截面，也不能代替 [CUT](../derivations/casement6/CUT.md)|
|[derrick7](../packages/derrick7.json)|16|7 的落石和绕行义务。其适用的房序由词典给定|
|[ramp8](../packages/ramp8.json)|6|早期 8 入口与返回；不等于把 Viaduct 和 Gondola 的末价跑完|
|[archway10](../packages/archway10.json)|12|低口、梯子对照、重建、9 级直接链。时限和水晶领取前提见 [CUT](../derivations/archway10/CUT.md)|
|[oriel12](../packages/oriel12.json)|44|12 区上游的 112 种日期交接及静态分支；不是 Slalom 全部计算|
|[needle12a](../packages/needle12a.json)|42|后房冷、热、初动和回落。使用已有的入口域，另查 [Needle](../derivations/needle12a/README.md)|
|[mull](../packages/mull.json)|5|普通末房的四组全井拒绝及一个带轨迹数值的保留对照。不重放原生录像，也不将固定木板结论偷换为所有入口|

### 文件与复现约定

- 组内每个 `tasks` 项说明 `kernel`、`args`、`inputs`、`outputs` 和 `ledger`；`id` 是恢复后的 SHA-256。`.out` 的尾空格属于旧程序的字节输出。控制器源码以 LF 存放，若旧源码行尾有填充，`pad` 记录需补回的空格数，行号从 0 起。`.grid` 是检查器需要的数值表，不是截图。
- [store.py](../tools/atlas/store.py) 的 `.lx` 无损编码：先解开 XZ。每页先取小端 uint32 的 n，再看 n 字节差分；遇 255 从这一页差分区**之后**的 uint32 队列取原差分。模 2³² 累加，每页清零，保留空页。截短交接只取原表前 n−1 页，末页为 0；不能拿新算的近似表替代。
- [layers.py](../tools/atlas/layers.py) 将单张账还原为连续区间，不用重开前沿猜测下一份入口。每个断点对照读数、条数、实际写出的全行指纹及接续；末五个累计计数器只减去之前的前缀，其余字段不改。旧脚本如把一次计算拆成多个进程，本库亦可在同一进程走到终点比较总账。
- [physical.py](../tools/atlas/physical.py) 在全新临时目录编译，逐字节核对标准输出和交接表，不比较进度或耗时。无法重新计算、报错、随意改表、只取碰巧成功的一次，都不算通过。

## 第四层：仍需审查什么

**第一层不是第三层，第三层也不是游戏语义的全称证明。** 未列入可执行组的旧研究有论证、生成程序文本、条件引理或历史数表，不据此声称能在本库从原始地图重跑其全部实验。还须核查原版更新顺序与 CPU 数值、投影是否漏合法动作、几何开口和重建费用、被计价各组是否穷尽以及所有未闭合末层的人工引理。本库不带存档与游戏源码，真实游戏到抽象表的对应由[原版前件](assumptions.md)约束。
