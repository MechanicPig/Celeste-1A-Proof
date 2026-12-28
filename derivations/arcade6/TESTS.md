> **推导档案 · arcade6**　[当前结论](../../README.md) · [费用来源](../../book/sources.md) · [档案说明](../README.md) · [生成程序原文](MODEL.md)
>
> 这里的全章数值和命令属于该次研究；只沿用现行推导注明的局部结论。

# Arcade 复核、证据边界和失败记录

工作区根目录，离线 PowerShell。用已有虚拟环境、WSL g++、项目的原版 C# 模拟器和 Lean 4.24。本阶段不调用实机接口。证书 [certificate.json](certificate.json) 由 [verify_arcade.py](MODEL.md#src-verify-arcade-py) 生成，默认只读比较，不重新签发。

~~~powershell
$py='..\..\.venv\Scripts\python.exe'
$env:PYTHONUTF8='1'
function CheckArcade {
    & $py optimality/arcade6/verify_arcade.py @args
    if ($LASTEXITCODE -ne 0) { throw "Arcade: $args" }
}
CheckArcade
~~~

默认先检查 Tidelock 的文件指纹和前置证书，重算祖先账本、地形和源码前提，核验各层时间表和公共段，重算新账，做变异检查，生成反向参数与 Lean 文件比较，重新用 Lean 核验。还会在原版 C# 模拟器里重放本项目自己的输入和扰动，从中抽取控制器单步检查；最后逐字节比较证书。运行结束的摘要应以 **verified 34323 36227 25 33 2169** 开头。

默认复核读取已存的长表。要从源重算，先按 [Tidelock 复核](../tidelock/TESTS.md) 检查其入口，再逐条运行（单个长命令环境可分开调用）：

~~~powershell
CheckArcade --replay east108
CheckArcade --replay river
CheckArcade --replay pier
CheckArcade --replay upper
CheckArcade --replay inlet
~~~

每条单独重新编译、运行、只读验证归一化输出。east108 还在临时目录重建实际交接数据，要求前 104 天与父表二进制文件完全相等。长表不应只拿最后一行比对。另有 extra、lag、brine 三个对照也可用相同命令复算；它们不供正式价格。目录中的 canopy、gallery、sill、vault 和 cap6c 早期试算不被用作 6c 终端下界；canopy.py 仅提供公共导入与读取路径。

## 哪些部分是形式验证

* [Budget.lean](MODEL.md#src-budget-lean) 定义放宽系统的单步、终止和前 32 日额外加速。它证明只要逆表的不等式对所有边成立，任何合规的后继序列都不可能花不足预算而成功。热段按日核上界覆盖，不把它等同于可播放姿态。
* [Arcade.lean](Arcade.lean) 包含三张逆表，联合两张每张 75×12，独立 6c 为 35×12。postCuts、lowerCuts、higherCuts 共检查 50+29+29 个分组，post 包含单独的 j≤1378 尾段。对每张表的每条边检查 enter(下界−1)+本步增益<下一格下界。三张 check、三组 cuts 和西侧截断表均用内核 decide，不依赖公理。33 条定理全查 axioms 日志，禁止 sorryAx 和 ofReduceBool。
* 真实游戏至允许系统的包含仍有人工论证，见[切面](OPENINGS.md)、[竖车](CLOCK.md)和[前置来源](../tidelock/README.md)；没有把整个原版 C#、C++ 位运算和所有路线分类形式化。指纹防止换源或换表，不替代运动学论证。当前成果是有明确前提的保守下界，不是全章最优证书。

## 有意破坏和独立对照

1. [arc_test.py](MODEL.md#src-arc-test-py) 首先从保存的章首和本项目的整章输入重新到 end_city，计时仍是 2887，非本轮实机跑。沿用 Tidelock 中 2439 对读，取两端都在上升区的 2169 对，全部通过 inlet 的转移核。只对 Tidelock 已审查的五个反向无用保留采用其原来区分，原始状态指纹也一并比对；没有按价格过滤。
2. 从同一真实 6b 入口产生 170 组前缀，154 组跨过 6c，35 种不同记录。其中 28 组在过门后仍有正冷却。原始例子：门前 X=2328、g=1315、余数 (0.45692873,0.49997926)，40 次后 X=2332、g=1315、余数为零；另一个实例过门后冷却 0.116666526、攻击计时 0.2166665 均未清。它们只用作可反驳测试，不证明其它输入不存在。
3. 删除上簧基座的一格、打开 7zb 的西口、堵住竖车、改变公共入口、提前终点、错用电梯日期等共 25 项破坏，要求在指定位置被指定原因拒绝。只给 pier 第 37 日的 j 多一个像素，1356 已不低于 1355.130；只把第 25 组暖段出口拔高一个像素，1379.076 已不低于 1378.813。反例不等于有同成本的真实输入。
4. 比用到的门槛再多主张一次，inlet 第 32 日和 pier 第 29 日的后程预算变为 35，超过现有独立冷表。即使在负对照里单独略去这两行，其余也有失败：inlet 第 33 日容许 1323，预算 34 的逆要求也正是 1323，不能用等号排除。正式计算保留所有行。
5. 混合不同日期的释放集合并延长初始宽限（lag）只得 66；取消反向保留判断、一直赠起步强跳等（brine）仅得 63。后者第 44 日还有 1375 的过高交接，不能用无顶夹的终端规则继续算。两者保留为对照而非删掉失败。正式入口分为早释放整批和晚释放独立整批，均从各自日期重新计旧资源，不靠借来更早的年龄。

## 首次失败的保留

* 早期试算尺寸错了一行，生成图改为 28 行；未靠这些试算签发任何终端价格。诊断时把房间的 x、y、width、height 当成 bounds 字段、误读父表键，以及 PowerShell 的 %line 拼写错误，均改为按实有字段和命令查询。一次工具回执截断后先对照文件、回收进程并核对退出码，没有据此重跑或推断得到完整图像。
* 在 upper 的写出进程还没退出时过早读全表，第一次 FileNotFoundError 指向 upper.json；实际复核先等写出成功再读。brine 首次并入正式账时有 east cap brine 报错，不扩大 1370 的验收范围，保留该越界负例。
* Lean 仅导入 Init，不提供 split_ifs，第一版报 unknown tactic。改为原生 split 与 omega 分支检查，仍用 -DwarningAsError=true。首次把所有分支相加时，西侧外框只预收六读得到 167；改为单独复算七次仍只有 1299，cropCheck 与 spill 证明需要八次，不直接把 167 改成 168。
* 初版 one more 期望 inverse entry，真实先拒绝于 post cap。分开检查预算超界的两行及尚在范围内的等号；只剔除 pier 第 29 日仍然超界，现同时断言超界集合恰为这两项。没有放松原来的核验。
