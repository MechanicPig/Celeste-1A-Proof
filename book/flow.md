# 大表怎样从头生成

[整章一次运行与断点续跑](replay.md) · [常规核查](replication.md) · [交接图执行器](../flow.py) · [依赖与字节检查](../tools/atlas/network.py)

`verify.py` 核对发布的逐日收据、数表、关键不等式与图的连接；它**不会**重新展开所有交通状态。`flow.py` 负责后一件事。两者用途不同。这里的“从头”是从**所述抽象入口、公开的几何数据和候选剪枝表**算起，不是从游戏生产构建重新提取关卡。往年草稿中的脚本名是来源说明，不是当前命令。

## 运行

用 Python 3.11 或更高版本（实际验证为 3.14），只用标准库。物理计算使用 Linux x86-64、g++ 15.2 C++20、OpenMP、支持 x86-64-v3 的 CPU 及 util-linux 的 prlimit。WSL 可用。建议串行、16 GB 以上可用内存，预留足够的临时磁盘；若临时目录用内存盘，应把 TMPDIR 指向磁盘。命令行不下载资料或依赖。

~~~sh
python3 flow.py                         # 已提供的组
python3 flow.py casement6               # 这一组有哪些任务
python3 flow.py dovetail5 smallD         # 一次短的双遍交接核查
python3 flow.py casement6 specW          # 默认连同所需祖先一起跑
python3 flow.py casement6 --all          # 连同不在上述路径上的任务
~~~

[末房](crest.md)先运行 `python3 audit.py mull --all`，再运行 `python3 flow.py passage --all`，后者只含加宽上攻和重建两项，不重复前者的五项。

[章首 → 5](opening.md)的顺序为 `audit.py iris1`，再按节末所列顺序执行六个 `flow.py` 组。`prism2` 和 `helix3` 的投影交给 `lamina`，`shatter3b` 的两张不同期限的表交给 `gable4`；`skylift4` 在此只重建需要的重生根。不要漏掉任一上游组。

[5 → K₆](socket.md)的完整顺序为 [escapement5](../networks/escapement5.json)、[dovetail5](../networks/dovetail5.json)、[casement6](../networks/casement6.json)。在同一固定版本运行。每个 `--all` **只覆盖指定组**，并不过界续算，不覆盖 `audit.py` 里的基础任务。完整的物理核查还要在[入口列表](controllers.md)里跑相应前件。某道题输出非空有时是预期的，不能忽略后继或只数通过的命令。

[K₆ → 7](locks.md) 先跑[入场和宽价](locks-input.md)的 `ridge6c`、`portico6`、`vault6`、`quarry6`、`chicane6c` 和 `foundry6`。主计算再跑 `strake6a`，再跑 `arbor6` 和 `watershed6`。每组分别 `python3 flow.py 组名 --all`。它们用相同的年龄和日期口径，不是用第一组的某个坐标启动后面两组。旧宽价前件及其覆盖范围在该页单列。

[7 → 9](viaduct.md) 在 `audit.py` 的 `derrick7` 和 `ramp8` 之外还有 `flow.py` 的 `viaduct8`、`gondola8`。后一组有次序恢复文件，但必须从实际生成的车体记录恢复，请勿用一次摘要核对替代实际传递。另行运行 `python3 -m tools.atlas.beam8`、`python3 -m tools.atlas.perturb7`。

[12 → end](chamber.md) 先做 `cleft12` 再 `slalom12`，还要做 `gantry12a`、两组基础任务和 `python3 -m tools.atlas.perturb12 --all`。`left1` 和 `left2` 是一份计算的两个断点。前者写出的 1,217,753,348 字节不打包上传，按实际口径重算，后者必须完整读入。单项接力时确保临时目录、缓存分别有数 GB 空间。

## 中间表和缓存

1. 每个组有有向图。`parents` 各项标明哪一个节点产生、字节数和 SHA-256，必须对应生产者的实际输出项。依赖环、缺生产者、不同日期用同一标签或同长不同内容的替换不能靠文件名过关。
2. 默认新建临时目录，不要求任何缓存。根节点编译公开程序并送入其输入，逐字节比较标准输出；需要跨进程交接时，实际产生的投影、乘客或截面也必须与登记值吻合。透明压缩只减少传输体积。核查发布数据可用 `python verify.py --tables`。
3. 多次开发复算可自行传 `--cache <自己选的空目录>`。明确点名的节点总是重算；未点名的前件若已命中缓存会打印 `Supplied`。缓存每次解压均重新核对长度和原始摘要。`Supplied` **不是**本次重算；要证明从根重跑过，就用空目录或 `--all`。不要并发写同一个缓存。
4. `Compared` 表示相应程序与发布输出吻合；`Rebuilt` 表示节点的所有程序及输出项都通过，`OK` 才表示整次请求通过。超时、内存不足、编译失败、部分输出、缺少一个父节点都不是通过。一次完整核查可能需要数小时。
5. `.lx` 与 `.pack` 是受约束的辅助输入，不是签名证明。压缩后的和展开后的摘要各有用途；例如只凭摘要不能知道候选掩码是否错误删除了路径。落实这个逻辑的是前向程序的污染传播、闭包检查、日期账本及对应的包容性论证。

## 保留反例

[删格和改价对照](socket.md)在新建的临时目录执行。预期拒绝要匹配**特定**违规与退出码；程序崩溃或卡住不算发现反例。发布前一次开发重算在 hot0 的计算之后加载了编辑中的不同版本模块，出现 `ImportError`，不计为完成。已改为先加载必要辅助程序，在隔离的固定副本内重算；[测试](../tests/test_joins.py)另覆盖截断、缓存内容和依赖方向。隔离的是执行代码，不是被检验的物理条件。

[西来 8zb](switches.md) 用 `python3 flow.py wafer8 --all`。`thin46` 要求 `firm` 的前 46 页原样拷贝，末页非空；它不是原先的提前到期规则。另一路低口重放（`python3 -m tools.atlas.crossing8`）从同一格网重建固定及松动两版地形，一次检查六份输出。
