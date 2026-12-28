> **推导档案 · tidelock**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# 复算 Tidelock

工作区根目录、PowerShell，用本机 Python、离线 WSL g++、预置 C# 模拟器、Lean 4.24。脚本不需要运行中的游戏，不接控制桥，不联网。读的是整章地图、原版代码和本项目从原始存档得到的输入及快照。默认比对而不重新发行证书。

~~~powershell
$py='..\..\.venv\Scripts\python.exe'
$env:PYTHONUTF8='1'
function CheckTide {
    & $py @args
    if ($LASTEXITCODE -ne 0) {throw "tidelock failed: $args"}
}
CheckTide optimality/tidelock/verify_tidelock.py
~~~

正常结束为 **verified 34221 36125 35 23 269003 2439**，后接证书 SHA-256。检查包括 34 项父来源、地形和物理代码锚点、二进制记录、逐日表结构、上游合价、冷启动与车程正逆表、C# 控制与 C++ 单步、Lean 和 23 个反例。完整父表的复算另见 [Siphon](../siphon/TESTS.md)。每个父级的文件校验不代替所有祖先耗时搜索。自含 Lean 文件可独立运行：

~~~powershell
& host_port/toolchain/lean-4.24.0-windows/bin/lean.exe -DwarningAsError=true optimality/tidelock/Tidelock.lean
~~~

**三张收费主表**的全量重编和逐字节复算（各运行数分钟，分开发起，保留完整标准输出）：

~~~powershell
CheckTide optimality/tidelock/tide.py
CheckTide optimality/tidelock/harbor.py
CheckTide optimality/tidelock/pier6.py 41
~~~

本轮对三个计算均做过无写回重算。首个还逐字节核对 gate.dat（13988572 字节，SHA-256 为 bbe1daa0d8200e695d49599c8a27d784b4deeac5a949ec33bafc5630d6374dc5）。交接表、6b 主表、西夹后表的竖向展开分别为 267881162、214273363、176243312 次，并不代表不同真实路线的数目。其他表只用于观察误差或对照：

~~~powershell
CheckTide optimality/tidelock/still.py --days 109 chron flat
CheckTide optimality/tidelock/still.py --days 144 chron
CheckTide optimality/tidelock/slot.py 42
CheckTide optimality/tidelock/turnpike.py chron
~~~

## 文件接口

* [door.json]（旧档：`door.json`）：每行依次为日期、实际键数、需要给夹回的接触数、原始送出数、首次 D 日期、最大接收 X、最大 g、最大 2000−g、横向额度最大值、下一层待展开数、累计竖向展开、累计初段表写入尝试。[gate.dat]（旧档：`gate.dat`） 每日先一个小端 int32 数量，随后每项 int32 键和 48 字节 A。键 = ((X'−2012)×300 + (g−1000))×256 + 3q + leg。A 的精确布局见 [from6a.inc](MODEL.md#src-from6a-inc)。[Python](MODEL.md#src-accounts-py) 用独立解码器核对明细极值与逐日表；不是从中取一个“最快代表”。
* [harbor.json]（旧档：`harbor.json`） 和 [quay-41.json]（旧档：`quay-41.json`）：每行从下标 0 起为日期、最早横车/竖车 rider 区、最早东触、首次 X≥2197、疑难夹回、过高西夹、初次西界、最早网格外沿、最高边界事件、东触最高 g 和 2000−g、东触最远格内 X、全表最西 X、累计初始交接项、下一层数量、累计竖向展开、累计初段表写尝试。没有该事件时日期为零。后表的日期从重开点重新编号；只有在已选最后一次失败西夹时才可把西界直接丢弃，不能把两张表的前提交换。各探索对照表列 1、2、5、6 的语义依文件版本有别，绝对不能用删车的接近时间代替发动时间。
* 生成器 [tide](MODEL.md#src-tide-py)、[harbor](MODEL.md#src-harbor-py)、[pier6](MODEL.md#src-pier6-py) 复用旧转移，通过带个数检查的替换生成三套完整源码及地图，随证书保留。样本只检验转移包含，不是价格来源。Lean 的两个冷逆表、两个起点检查、运动报价表和西夹余时表直接由内核 decide 核对；其余证明检查单调性、分流、冷却、计时与合价等推论。**没有**从 C# 自动形式化出整套更新。数值下界仍以文中地图和控制器覆盖论证为前提；若发现真实漏边必须撤回相关部分。

## 有意尝试推翻结论

1. 同一份 gate.dat、同一套初版静态场，把所有日期的资源提前到 77。按日注入时最早接近横/竖车 rider 的日期是 85/93；全提前为 82/87。后者没有对应的合法前缀，不能解释成找到更早输入。初版静态 109 和 144 的前 32 层完全一致。最终主表另放宽转场时近零竖速、取消靠西侧容易误删的异向记录削减，并把发生争议的夹回移出，仍为 85/93。删去车、只看原位周边靠近的试验是 85/95，反而可能漏掉站在静止车上的更早方案。未拿 95 代替 93。
2. [实测](MODEL.md#src-docktest-py)：完整章首原输入重放到 end_city，2887 计时更新；另从 6a 快照产生 181 个后程，150 个实际过门，26 种所列运动记录。原方案在 6a 第 164 个原始读、146 个付费读，X=2005、F=−1205，余数约 (0.06943,0.48034)，速度 (91.47037,−24.852692)，无冲。40 次相机以后 X=2012，F 不变，余数清零、速度 (91,−25)、满冲。检查状态、变跳、墙速、冲刺方向和五类相关计时。这是校准，不把正式方案误当成前 104 日的入口。
3. 6b 的 256 组输入、4198 个实际前缀形成 2439 对不同的带日期相邻状态；还检查无 rider 先行污染样本。主表按可兑现的墙速通过全部。要求原始失效记录也逐项保留，第一次应拒绝第 1271 对（从零计），实际主速 −130，待返 +249.16653，退款计时零。另有四处相同性质，记录在 controls.positive.loss。删减规则关闭后，所有原始样本也得通过。只丢无权兑现的墙速，不因主速相同就合并真实后续。
4. 23 项破坏试验逐一核对拒绝原因，包括错日注入、状态丢失、夹回越界、岩壁变化、借错交接高度、逆价交集和数值范围。原先通过 2122 的早磁带界，直接代入新的先西反证预算，第一段余量为 −53200648。改为在第一次到 11 东室后预留独立的 225。若只给旧的三门价 111，仍要求检查拒绝。

## 首次失败和修正

* 初版把西夹墙误画成宽 16、高 48 的整矩形，格图检查报 wall。格 (252,−160)、(252,−159) 是空格，X=2020 已能站到 1274。改查真实连续阻挡中心列 **2005…2019**，仍够拦住从 2012 出发的 ±5。加一条填死 X=2020 的负例。第一次挖墙测试删了 y=−1264 往下本来就是空气的一格，报 unnoticed break x2012。现在明确验证空格和实体格，再以 y=−1272 的格子为破坏对象。
* 初版照搬大房的“主干大于 100”守卫，6b 的真实身体读只有 98，报 trunk。用独立的 [正式分段]（旧档：`native_splits.tsv`） 核对 1159→1297，扣 40 正好 98；专用检查严格要求全数、最后切 6c 的帧和时间一致，不修改原父表。首次路径检查从下标 1 起找 5→6，漏掉以该对起头的序列，报 expensive first；改为检查所有相邻对。
* 初版模块名与旧 Gantry 的 quay 撞名，父模块的路径断言报 import。新西夹模块改名 pier6 并显式检查父模块路径。诊断时曾把闭包列表当对象，且把 Aqueduct.moves 误查成 Flume.into6c；现在按各自证书结构读取。Lean 初版出现未使用的列参数和 noNineteen 的自动算术失败；补全列区间前提，并把请求数按零、一次和更多分开证明。未关闭警告，禁止 sorryAx 与 ofReduceBool。
* 第一次复算交接用 PowerShell 的 Select-Object -First 1 提前关掉输出管道，虽已看到末行计数，Python 刷新 stdout 时仍报 OSError 22、退出 1。该次不算通过。保留这个失败条件的说明，复核使用同一个 deliver(False) 完成字节核对后才输出摘要，不截断写端，退出 0。
