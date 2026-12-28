> **推导档案 · cam9**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# 重算 Cam9 和失败留档

项目工作区下用原 Python 环境、WSL g++ 和项目随附的 Lean 4.24。均为离线读取旧输入、游戏源码和重建的前景，不连接实机。核心只读检查：

~~~powershell
$py='..\..\.venv\Scripts\python.exe'
$env:PYTHONUTF8='1'
& $py optimality/cam9/verify_cam.py
~~~

结果 [certificate.json](certificate.json) SHA-256 `2e95f7d237d4336be221d9448889d21639cd8edcfe2b9bab5518ee0484a2c271`。只读检查不是 C++ 重算；它重新核源码锚、地图、计时、逆递推、票、交接、删减敏感项、分支、既有正式上界与 Lean，验 48 个上游证书指纹及直接依赖文件。为复核逐层前向覆盖须再分别运行：

~~~powershell
& $py optimality/cam9/verify_cam.py --redo start
& $py optimality/cam9/verify_cam.py --redo middle
& $py optimality/cam9/verify_cam.py --redo last
& $py optimality/cam9/verify_cam.py --redo receiver
& $py optimality/cam9/verify_cam.py --redo films
& $py optimality/cam9/verify_cam.py --redo parent
~~~

前四项依次调用 [polarity9.debit](MODEL.md#src-polarity9-py) 的 I 静态和前两组、中两组、后两组及 R 全部、[bayq.trial](MODEL.md#src-bayq-py) 七表及反事实表。第一组会重算并比较解压票正文，其余有相同内容指纹的票，互不写回。I 的 184113 与 R 的 14244 张票，十张 9 表合计 354914656 次竖阶段检查；七张 9b 表 58528874 次。这不是状态总数或独立实机路线数。本轮已分批用上述重算函数逐行重算比对，另独立运行 [Arc12a 入口](../arc12a/MODEL.md#src-verify-arc-py)，上级 92 条条件命题与原指纹一致。用时主要在 C++，单任务应串行跑，内存峰值在 9 的四个 64 字节宽表。不要用写入开关代替重算。

## 测试边界

* [phase 证明](Cam.lean)：29 个定理，包括相邻时钟、发车分组、原始与有效账、条件拼接、重建、异序、10 组共 305 行真实表值的接收检查。指令行用 warning-as-error；逐条打印依赖，不接受 sorryAx 或 ofReduceBool，末尾 Check 的常数表命题不依赖公理。第一个版本的 Lean 解析失败留在 `proof-1797754937602883800.log`：matches 是关键字，改名 accepts，保留所有检查。没有证明 C++/C# 间的语义细化。
* [negative9.stress](MODEL.md#src-negative9-py) 33 个破坏测试，分别故意破坏发车日期、相位、边界、票、计时、升力、接收表完整性、过早出口、本地重建和绕行价。错误的合并表以实际 C++ 重算，在读 40 命中 136 次；正例关闭了接收房的符号删减。
* 两条真实反例在 [diagnose.log]（旧档：`diagnose.log`）。章首原词到 9 第 21 读、9b 第 28 读，用 L,J,K 修改，得到原生逻辑上的 X=3298、3834，均左速 −130，正的 wallSpeedRetained 仍为 209.70563、622.3336，寿命 .0433333。但单账候选误把原值按 205、520 封顶。两例各再走 21 种读都在下一检查取消。见 [repayment.json]（旧档：`repayment.json`）。内部仍存数字和未来用不上不是一件事。旧版按原始采样顺序重放，恰好分别在第 99、94 号报告失败，五行诊断逐字相符；修复后的 [抽查]（旧档：`film.json`） 两房分别覆盖 438、214 个单步对。只用于证伪，绝非对所有按键的枚举。
* 初次自动复现旧失败时，C++ 的三组记录相同，但脚本末行新增加一个方向字段，导致文本不一致（`neg-call.txt`、`regression-9-1797754952053643200.txt`）。修复为在进入旧核前明确生成原来的列宽、排序、去重，**不**在事后忽略不一致列。新版核及其输入仍读完整方向。另有试验构建期缺少 margin 的日志 `log-1797748855495345100.txt`；最终驱动明确定义，编译不忽略诊断。初次试读价表时另一批接收表尚未写完，FileNotFoundError 指向 full-40-3578-2058-1324-37.json；最终检查在全部作业返回后进行，不取缺表默认值。
* 工作目录的 cw、带 bit 8 的接收表和其它试验件不是签名所依赖的下界。`files` 列出重建所需的签名本地文件；更早祖先只按依赖列和各自入口检查，不把旧的已撤回 Stride 主结果作为前提。相同数字复现不是人工前提的证明，有新反例应保留，并回退到不依赖它的层。
