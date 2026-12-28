> **推导档案 · hem**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# 复算 Hem，不需要正在运行的游戏

在本工作区根目录 PowerShell 使用本机 Python、离线 WSL g++、预置 C# 模拟器、Lean 4.24。默认操作不修改存档的证明数据；临时目录用于编译和取样。脚本不下载影片、不写游戏状态。

```powershell
$py='..\..\.venv\Scripts\python.exe'
$env:PYTHONUTF8='1'
function CheckGrid {
    & $py optimality/hem/ledger10.py --threads 3 @args
    if ($LASTEXITCODE -ne 0) { throw 'grid' }
}
CheckGrid throughA throughW throughI
CheckGrid attack until138 large wall checkA checkW
CheckGrid checkI open mixed freePlate unbucketed
& $py optimality/hem/verify_hem.py
if ($LASTEXITCODE -ne 0) { throw 'verifier' }
```

每个同时运行的 10a 表需约 2.5 GiB；内存紧张可用 --threads 1。只读自行重算时不加 --write。维护时生成表、独立 C++ 展开体、Lean 文件、收据才用该开关。任何超时、命令失败或没有完整末行都不是拒绝证明。

## 重算范围

* [ledger10.py](MODEL.md#src-ledger10-py) 重编译，逐张重新生成所有行并按字节比对。三份 through 逐层清源，不剪井口时间和余高，按 A/W/I 分别有 308151657、297631742、309919119 次竖移展开，合计 915702518；不是等量的真实输入。编译体和网格指纹在每个 source 中。行号从一开始，记录活动层、累计最东、最高、两个高度事件、过冠后低处最西、首次入西井、首日入井高度及其信用上界、有库存高度、首日上冲或请求数、待展开数、井内最高、井内板高首次到达、是否接受。表头另存全部展开数、首次入井日写入次数。不同列可来自不同轨迹。
* attack、wall、large：额外加 [Switchback](../switchback/COVER.md) 的最后过线剪枝，分别仍是 139、138、134。until138 是单独的有限时限实验。checkA、checkW、checkI：不剪西井，合并过去各日的未支配额度，增量调度分别 138、138、134；**不拿累积表的 138 当作逐日 A 的精确值**。它会在较晚日期继续拥有较早的资源。open 同时赠攻击和墙速给 136；mixed 再把非向上类别和普通下落合并，给 133。freePlate 还原宽板对齐并取消斜下最短位移，W 入口 136；unbucketed 只取消下落分档，W 给 137。这些只作对照，差额不可相加。
* [verify_hem.py](MODEL.md#src-verify-hem-py) 检查上游指纹、9b 地形和阶段表、10a 的已存逐日记录、角度与高度条件、转场计价、数值窗口。运行两张 9b 逆表及另一个双板对照，并逐项检查所有入口高正算。用 Lean 的警告即错误设置检查 40 项声明及依赖，不允许 sorryAx 或 ofReduceBool。另有 16 个程序反例和 4 个实轨派生的负对照。结论行应为 `verified 33252 35156 40 20 4411`。**仅运行这条不等于重算全部 14 张正向表。** 上游完整复算另见 [Beam](../beam3/TESTS.md)、[Lock12](../lock12/README.md)、[Thimble](../thimble/TESTS.md) 的独立命令。
* 论证使用 [hemline.py](MODEL.md#src-hemline-py)、[spool.py](MODEL.md#src-spool-py)、[weave.py](MODEL.md#src-weave-py) 及编译出的 [turn.inc](MODEL.md#src-turn-inc)、[warm.inc](MODEL.md#src-warm-inc)，不使用探索性的 float10、gem、shuttle 对冲刺退款、补充次数或重力的额外假设。

## 实际输入检查

[draw10.py](MODEL.md#src-draw10-py) 先从本项目的已录原章首重放，核对 10a 起点 2072 和 end_city 的 2887，保留 [原 4029 对](../thimble/MODEL.md#src-loomfilm-py)；删去新增字段后必须恢复原试验的 SHA-256。未约简与仅去掉下一次已无兑现资格的墙速两种检测都执行。三个原失败（强跳误位、水晶时机、原始反向数值与可用量不同）必须仍在第 22、1066、2547 对后被拒绝。模拟器投影只做找反例的检验，不用这些轨迹定义可达集合。

[samples10.py](MODEL.md#src-samples10-py) 从同一 10a 入口保留原始按键的 14、19、26、64、91、97 帧，各接向下、右下、左下、左、右冲刺。全段与每条小前缀的末帧、原生计时逐个核对；死亡帧不作为要求普通续行的点，冻结读不重复计价。新增 30 段 382 对。两种升力解释都通过同一批可用资源检查。

* 保留原始 64 帧后，付费第 60 读，正下 X=3932、Y=−2322、速度 (0,240)，右下为 (3935,−2323)、(169.70563,169.70563)，向右为 (3936,−2326)、(240,0)。把真实右下的下落速度字段改成 240，必须在第 233 对后拒绝。不会让表中其它历史替它付款。
* 第 19 帧后左下，第 23 读在 (3853,−2217) 仍是斜下，第 24 读移到 (3851,−2216) 已转平，进度 27→28，落地只产生一次转平。全部样本中有 3 对这种转换、35 对正下连续推进。原始投影和各列值保存在 [证书](certificate.json) 的 controls.angles。

## 首次失败与处置

1. 首版改写碰到 Thimble 的 barb 字段和三轴余数合写，与原 Piston 的文本锚点不同。先匹配原结构再逐处调整。两次生成 C++ 时遇到 -Werror=misleading-indentation，分别将命中计数、down 赋值和有条件的 fall 恢复移至独立语句或花括号内，没有关闭诊断。
2. 原阳性样本检查误取末字段 down。新 leg 作为末字段后，原样本第 22 对的末项成了 0，报告 wrong specimen。现在检查每行长度 26、第 24 下标仍为 834、尾部为 0，并锁定原列的散列；再注入当时的错误强跳码，原测试仍要失败。不是仅删掉原检查。
3. 首次按累积表估计的 138 截止，A 逐日验证器报 dates：该层并未接受，最高 2409。现在 **until138 必须精确复现**当次 149376848 次展开、1496 次首日写入及完整末行；改成有足够时限的另一张 attack，接受条件仍不放松。另加不裁余时的 throughA，独立复核到 139。
4. 9b 板清单首次预期同 X 的两块板排序相反，按元组的第二坐标次序修正。最初把修正后 9 的实际交接误当旧的宽矩形，触发 days，现分别核对实际 2053/2058 和逐项包含，宽表及真表两套都算。右板分支的第 47 读宽表最初预期 31 而非实际 32；核对正算、二分阈值和两侧对照后改为精确 32，最终合价只需 ≥31。
5. Lean 初版把 best(n+1) 的数值误作重写定理，改用定义展开；组合定理在只引入 Init 时不能用 Eq.le，改为从原相等前提推不等式。所有声明仍在同样的警告和公理检查下运行。
