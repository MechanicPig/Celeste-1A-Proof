# 研究档案索引

[整章推理](../book/prices.md) · [分段逐项索引](../book/sources.md) · [97 项用价](../book/rates.md) · [运行说明](../book/replication.md)

建议从分段索引进入，而不是依次读完所有旧版本。本目录按研究顺序保存公式、分支解释、控制器生成逻辑、数值证书和条件引理。单篇的“最新”“整章下界”“已复跑”都指当时，可能已被更晚的勘误取代。样例输入只用于反证某种合并或作正对照，不能证明全称排除。

每行：论证及章节内分支，程序原文（含生成模板，不保证在新目录能直接执行），证书数据，Lean 核验单元。有些单元导入同一份基础文件。与实际执行相关的独立输入和控制器另见 [packages](../packages/)；没有对应命令的资料不能算已经从新环境重跑。标为“旧档”的名字是历史中提到但未作为该路径文件提交的内容，不应据此假设存在验证。

`data/studies.json` 区分原表指纹与库内数值表指纹。后者删去了不随库发布的私人运行信息或按键样例；`MODEL.md` 仅作程序阅读入口。Lean 文件去除行尾空格，两个易与证明占位符混淆的变量换名，不改命题。可由 `python -m tools.atlas.proofs` 在本库内检查正式编译的文件。

## 勘误、试验和不采用的部分

- [foundry6](foundry6/README.md)：旧交接字节不能直接沿用。改用 [Parapet 的重编码](parapet6a/HANDOFF.md)。
- [gantry](gantry/README.md)：旧的四点翻沿限制撤回。请使用 [Lock 的勘误](lock12/REPAIR9.md)。
- [interlock](interlock/README.md)：仅作反事实收益分析，绝不作为价格依据。
- [method](method/README.md)：样本审查，不作为全称价格。
- [pinion5](pinion5/README.md)：原始计价不作依据。看 [Escapement](escapement5/README.md) 的共用截止和后续新价。
- [quartet](quartet/README.md)：仅限有条件的入口域；不要把样本最优代入通用账。
- [repartition](repartition/README.md)：样本审查，不作为全称价格。
- [stride](stride/README.md)：**撤回**。wallbounce 的剩余变跳不因所有平冲而消失。只可作反例研究。

## 分节

|模块|资料|原论证题目（历史）|
|---|---|---|
|[upseam](upseam/README.md)|[MODEL](upseam/MODEL.md) · [JumpBoundary.lean](upseam/JumpBoundary.lean)|普通上切的入口：哪些能删，哪些必须先分开|
|[endvalue](endvalue/README.md)|[MODEL](endvalue/MODEL.md) · [EntryBand.lean](endvalue/EntryBand.lean)|从 12a → end 入口求余时：第一轮上下界|
|[chaptercut](chaptercut/README.md)|[MODEL](chaptercut/MODEL.md) · [数表](chaptercut/certificate.json) · [ChapterCut.lean](chaptercut/ChapterCut.lean)|一个覆盖整章、但故意很松的下界|
|[endmotion](endmotion/README.md)|[MODEL](endmotion/MODEL.md) · [Bank.lean](endmotion/Bank.lean)|12a → end：入口下界与撞墙后的精确余时|
|[gateway](gateway/README.md)|[MODEL](gateway/MODEL.md) · [数表](gateway/certificate.json) · [Gateway.lean](gateway/Gateway.lean)|1A 的最后一道门：整章下界 572，不是最优成绩|
|[landmarks](landmarks/README.md)|[CLASSIC](landmarks/CLASSIC.md) · [MODEL](landmarks/MODEL.md) · [数表](landmarks/certificate.json) · [LandmarkCuts.lean](landmarks/LandmarkCuts.lean)|1A：必经切口、竖向计价与一条实到的二选一分支|
|[forkcut](forkcut/README.md)|[MODEL](forkcut/MODEL.md) · [数表](forkcut/certificate.json) · [ForkCut.lean](forkcut/ForkCut.lean)|不是“都到了 11”就能合并：西室、东室与磁带分歧|
|[turngate](turngate/README.md)|[MODEL](turngate/MODEL.md) · [数表](turngate/certificate.json) · [TurnGate.lean](turngate/TurnGate.lean)|10a：怎么给一次横向折返计价，哪些局部状态有相同的精确余时|
|[shaftgate](shaftgate/README.md)|[MODEL](shaftgate/MODEL.md) · [数表](shaftgate/certificate.json) · [ShaftGate.lean](shaftgate/ShaftGate.lean)|10a 补冲板的精确转移价格，以及两条上层门的新下界|
|[passgraph](passgraph/README.md)|[MODEL](passgraph/MODEL.md) · [数表](passgraph/certificate.json) · [PassGraph.lean](passgraph/PassGraph.lean)|1A：把必过的岩缝、升降次序和转场带进下界|
|[bubblegate](bubblegate/README.md)|[MODEL](bubblegate/MODEL.md) · [数表](bubblegate/certificate.json) · [BubbleGate.lean](bubblegate/BubbleGate.lean)|磁带不是上层捷径；10a 必须先升、再降、再升|
|[eastmerge](eastmerge/README.md)|[MODEL](eastmerge/MODEL.md) · [数表](eastmerge/certificate.json) · [Dominance.lean](eastmerge/Dominance.lean)|用更早的东口前缀替换先西后东的前缀|
|[returngate](returngate/README.md)|[MODEL](returngate/MODEL.md) · [数表](returngate/certificate.json) · [ReturnGate.lean](returngate/ReturnGate.lean)|必须走东口，和第一次到岔口就走东，是两个命题|
|[ridge](ridge/README.md)|[MODEL](ridge/MODEL.md) · [数表](ridge/certificate.json) · [Ridge.lean](ridge/Ridge.lean)|从 11 东室爬到末房：过脊、下钻、再过门|
|[spindle](spindle/README.md)|[WEST](spindle/WEST.md) · [MODEL](spindle/MODEL.md) · [数表](spindle/certificate.json) · [Spindle.lean](spindle/Spindle.lean)|从 6 到 9b 的必经门：升降车、侧切高度与冲刺相位|
|[stride](stride/README.md)|[MODEL](stride/MODEL.md) · [数表](stride/certificate.json) · [Stride.lean](stride/Stride.lean)|章首的横移和爬升必须花同一批时间|
|[eastclock](eastclock/README.md)|[WINDOWS](eastclock/WINDOWS.md) · [MODEL](eastclock/MODEL.md) · [数表](eastclock/certificate.json) · [EastClock.lean](eastclock/EastClock.lean) · [Window.lean](eastclock/Window.lean)|最后一次进 10a：先西后东的同状态删除|
|[baton](baton/README.md)|[MODEL](baton/MODEL.md) · [数表](baton/certificate.json) · [Baton.lean](baton/Baton.lean)|把两种跨房资源分开计价|
|[passage](passage/README.md)|[MODEL](passage/MODEL.md) · [数表](passage/certificate.json) · [Passage.lean](passage/Passage.lean)|末房：从同状态删慢前缀，到排除一个完整截止期|
|[end52](end52/README.md)|[MODEL](end52/MODEL.md) · [End52.lean](end52/End52.lean)|End52：从一个明确的状态开始排除，而不是比较输入库|
|[endheight](endheight/README.md)|[CENTER](endheight/CENTER.md) · [MODEL](endheight/MODEL.md) · [Center.lean](endheight/Center.lean)|末房入口的二维 DP：高度、碰壁、同价区间与可剪掉的前缀|
|[arch](arch/README.md)|[MODEL](arch/MODEL.md) · [数表](arch/certificate.json) · [Arch.lean](arch/Arch.lean) · [Final.lean](arch/Final.lean)|12a 上拱门：把“到达”接到“能否赶上”|
|[underpass](underpass/README.md)|[WEST](underpass/WEST.md) · [MODEL](underpass/MODEL.md) · [数表](underpass/certificate.json) · [Underpass.lean](underpass/Underpass.lean)|先西后东：同状态删除从 538 类扩展至 1,036 类|
|[isthmus](isthmus/README.md)|[CUTS](isthmus/CUTS.md) · [MODEL](isthmus/MODEL.md) · [数表](isthmus/certificate.json) · [Isthmus.lean](isthmus/Isthmus.lean)|中段的三道必经门和同一高度计价|
|[keystone](keystone/README.md)|[MODEL](keystone/MODEL.md) · [数表](keystone/certificate.json) · [Keystone.lean](keystone/Keystone.lean)|什么时候可以删除「先西、再东」？|
|[viaduct](viaduct/README.md)|[COVER](viaduct/COVER.md) · [MODEL](viaduct/MODEL.md) · [数表](viaduct/certificate.json) · [Viaduct.lean](viaduct/Viaduct.lean)|必经口的横速不是免费的|
|[mull](mull/README.md)|[MODEL](mull/MODEL.md) · [数表](mull/certificate.json) · [Mull.lean](mull/Mull.lean)|12a 木板以后的最短余时是 110|
|[portico](portico/README.md)|[MODEL](portico/MODEL.md) · [数表](portico/certificate.json) · [Portico.lean](portico/Portico.lean)|先西的代价：把替换判据推回 9 和 9b 入口|
|[sash](sash/README.md)|[MODEL](sash/MODEL.md) · [数表](sash/certificate.json) · [Sash.lean](sash/Sash.lean)|最后一次东口：把仍会生效的墙跳、存速和旧冲刺纳入替换表|
|[casement](casement/README.md)|[MODEL](casement/MODEL.md) · [数表](casement/certificate.json) · [Casement.lean](casement/Casement.lean)|10a 西井：填平木板价格分界，向前推到整组墙跳余数|
|[switchback](switchback/README.md)|[COVER](switchback/COVER.md) · [MODEL](switchback/MODEL.md) · [数表](switchback/certificate.json) · [Switchback.lean](switchback/Switchback.lean)|10a 的折返下界：到西井前先付横向运动的费用|
|[sieve](sieve/README.md)|[CHECKS](sieve/CHECKS.md) · [SLOTS](sieve/SLOTS.md) · [UPPER](sieve/UPPER.md) · [MODEL](sieve/MODEL.md) · [数表](sieve/certificate.json) · [Sieve.lean](sieve/Sieve.lean)|Sieve：能替代的西绕，以及仍必须分别计价的状态|
|[abutment](abutment/README.md)|[FRONT](abutment/FRONT.md) · [LOANS](abutment/LOANS.md) · [TESTS](abutment/TESTS.md) · [MODEL](abutment/MODEL.md) · [数表](abutment/certificate.json) · [Abutment.lean](abutment/Abutment.lean)|Abutment：把进入车区所需的时间和第一次能用的升程连在一起|
|[portcullis](portcullis/README.md)|[LOW](portcullis/LOW.md) · [ORBITS](portcullis/ORBITS.md) · [RISE](portcullis/RISE.md) · [TESTS](portcullis/TESTS.md) · [WEST](portcullis/WEST.md) · [MODEL](portcullis/MODEL.md) · [数表](portcullis/certificate.json) · [Portcullis.lean](portcullis/Portcullis.lean)|从升降车上就能判定一批西绕不可能最优|
|[flume](flume/README.md)|[BILL](flume/BILL.md) · [DROP](flume/DROP.md) · [TESTS](flume/TESTS.md) · [WELL](flume/WELL.md) · [WEST](flume/WEST.md) · [MODEL](flume/MODEL.md) · [数表](flume/certificate.json) · [Flume.lean](flume/Flume.lean)|Flume：从下钻到下一口竖井|
|[quartet](quartet/README.md)|[CROSS](quartet/CROSS.md) · [FAMILY](quartet/FAMILY.md) · [TESTS](quartet/TESTS.md) · [MODEL](quartet/MODEL.md) · [数表](quartet/certificate.json) · [Quartet.lean](quartet/Quartet.lean)|4 → 3b → 5 → 6：406 是怎样凑齐的？|
|[reed](reed/README.md)|[COVER](reed/COVER.md) · [SHAFTS](reed/SHAFTS.md) · [TESTS](reed/TESTS.md) · [MODEL](reed/MODEL.md) · [数表](reed/certificate.json) · [Reed.lean](reed/Reed.lean)|Reed：从入口约束 3 和 3b，不固定动作顺序|
|[runnel](runnel/README.md)|[BILL](runnel/BILL.md) · [TESTS](runnel/TESTS.md) · [TRANSFER](runnel/TRANSFER.md) · [UPPER](runnel/UPPER.md) · [MODEL](runnel/MODEL.md) · [数表](runnel/certificate.json) · [Runnel.lean](runnel/Runnel.lean)|Runnel：给最早出口核对下一房实际能用的资源|
|[thimble](thimble/README.md)|[BILL](thimble/BILL.md) · [TEN](thimble/TEN.md) · [TESTS](thimble/TESTS.md) · [MODEL](thimble/MODEL.md) · [数表](thimble/certificate.json) · [Thimble.lean](thimble/Thimble.lean)|Thimble：让 10a 的折返和出井使用同一条状态链|
|[gantry](gantry/README.md)|[CROWN](gantry/CROWN.md) · [HAUL](gantry/HAUL.md) · [TESTS](gantry/TESTS.md) · [MODEL](gantry/MODEL.md) · [数表](gantry/certificate.json) · [Gantry.lean](gantry/Gantry.lean)|Gantry：把 9 的移动平台接到 9b 的入口区间|
|[capstan](capstan/README.md)|[BILL](capstan/BILL.md) · [PULLEY](capstan/PULLEY.md) · [SEVEN](capstan/SEVEN.md) · [TESTS](capstan/TESTS.md) · [MODEL](capstan/MODEL.md) · [数表](capstan/certificate.json) · [Capstan.lean](capstan/Capstan.lean)|Capstan：第一次受落石影响的时间|
|[winch](winch/README.md)|[COUPLING](winch/COUPLING.md) · [SPRING](winch/SPRING.md) · [TESTS](winch/TESTS.md) · [MODEL](winch/MODEL.md) · [数表](winch/certificate.json) · [Winch.lean](winch/Winch.lean)|Winch：给 5 房的上升和向右通行同时计价|
|[aqueduct](aqueduct/README.md)|[BILL](aqueduct/BILL.md) · [STONE](aqueduct/STONE.md) · [TESTS](aqueduct/TESTS.md) · [MODEL](aqueduct/MODEL.md) · [数表](aqueduct/certificate.json) · [Aqueduct.lean](aqueduct/Aqueduct.lean)|Aqueduct：8 房最后一次过低口|
|[spout](spout/README.md)|[BILL](spout/BILL.md) · [EAST](spout/EAST.md) · [TESTS](spout/TESTS.md) · [MODEL](spout/MODEL.md) · [数表](spout/certificate.json) · [Spout.lean](spout/Spout.lean)|Spout：11 房，车能启动不等于能立刻提供满额升力|
|[lock12](lock12/README.md)|[BILL](lock12/BILL.md) · [LIFT](lock12/LIFT.md) · [REPAIR9](lock12/REPAIR9.md) · [SEAM](lock12/SEAM.md) · [TESTS](lock12/TESTS.md) · [MODEL](lock12/MODEL.md) · [数表](lock12/certificate.json) · [Lock12.lean](lock12/Lock12.lean)|Lock12：两房共用到达高度，拆开移动与加速|
|[piston](piston/README.md)|[COVER](piston/COVER.md) · [TESTS](piston/TESTS.md) · [MODEL](piston/MODEL.md) · [数表](piston/certificate.json) · [Piston.lean](piston/Piston.lean)|Piston：开局两房的计时和互斥动作|
|[beam3](beam3/README.md)|[CAR](beam3/CAR.md) · [REMAINDER](beam3/REMAINDER.md) · [STATIC](beam3/STATIC.md) · [TESTS](beam3/TESTS.md) · [MODEL](beam3/MODEL.md) · [数表](beam3/certificate.json) · [Beam.lean](beam3/Beam.lean)|Beam：先支付射出的动作，再结算下一座升降台|
|[hem](hem/README.md)|[PILLAR](hem/PILLAR.md) · [TESTS](hem/TESTS.md) · [TURN](hem/TURN.md) · [MODEL](hem/MODEL.md) · [数表](hem/certificate.json) · [Hem.lean](hem/Hem.lean)|Hem：一根石柱、两种入场和三种冲刺|
|[siphon](siphon/README.md)|[CALENDAR](siphon/CALENDAR.md) · [SILL](siphon/SILL.md) · [TESTS](siphon/TESTS.md) · [MODEL](siphon/MODEL.md) · [数表](siphon/certificate.json) · [Siphon.lean](siphon/Siphon.lean)|Siphon：把 6a 的下钻日期传到 6c|
|[tidelock](tidelock/README.md)|[LIFT](tidelock/LIFT.md) · [PORT](tidelock/PORT.md) · [TESTS](tidelock/TESTS.md) · [MODEL](tidelock/MODEL.md) · [数表](tidelock/certificate.json) · [Tidelock.lean](tidelock/Tidelock.lean)|Tidelock：按到达日期传递 6a→6b 的玩家状态|
|[arcade6](arcade6/README.md)|[CLOCK](arcade6/CLOCK.md) · [OPENINGS](arcade6/OPENINGS.md) · [TESTS](arcade6/TESTS.md) · [MODEL](arcade6/MODEL.md) · [数表](arcade6/certificate.json) · [Arcade.lean](arcade6/Arcade.lean)|Arcade：6b 的绕路，和过门后仍在走的冲刺时钟|
|[cleft11](cleft11/README.md)|[COVER](cleft11/COVER.md) · [MOTOR](cleft11/MOTOR.md) · [TESTS](cleft11/TESTS.md) · [MODEL](cleft11/MODEL.md) · [数表](cleft11/certificate.json) · [Cleft.lean](cleft11/Cleft.lean)|Cleft：第 11 房东室，区分竖车影响前后|
|[sluice12](sluice12/README.md)|[CHUTE](sluice12/CHUTE.md) · [PORTALS](sluice12/PORTALS.md) · [TESTS](sluice12/TESTS.md) · [MODEL](sluice12/MODEL.md) · [数表](sluice12/certificate.json) · [Sluice.lean](sluice12/Sluice.lean)|Sluice：第 12 房、12a 与整章节下界|
|[switch9](switch9/README.md)|[BANKS](switch9/BANKS.md) · [MOTION](switch9/MOTION.md) · [TESTS](switch9/TESTS.md) · [MODEL](switch9/MODEL.md) · [数表](switch9/certificate.json) · [SwitchNine.lean](switch9/SwitchNine.lean)|Switch9：按横车启动时刻和切房时的冲刺状态合算|
|[alcove9](alcove9/README.md)|[COVER](alcove9/COVER.md) · [TESTS](alcove9/TESTS.md) · [MODEL](alcove9/MODEL.md) · [数表](alcove9/certificate.json) · [Alcove.lean](alcove9/Alcove.lean) · [CheckOne.lean](alcove9/CheckOne.lean)|Alcove9：同一段纯上冲不能同时用两端的板|
|[pulley5](pulley5/README.md)|[MOTION](pulley5/MOTION.md) · [TESTS](pulley5/TESTS.md) · [TRADE](pulley5/TRADE.md) · [MODEL](pulley5/MODEL.md) · [数表](pulley5/certificate.json) · [Pulley.lean](pulley5/Pulley.lean)|Pulley5：第 5 房的低口、车程与冲刺冷却|
|[rack5](rack5/README.md)|[MODEL](rack5/MODEL.md) · [数表](rack5/certificate.json) · [Rack.lean](rack5/Rack.lean)|Rack5：过低口以后，在哪里补下一次冲刺？|
|[stair5](stair5/README.md)|[MODEL](stair5/MODEL.md) · [数表](stair5/certificate.json) · [Stair.lean](stair5/Stair.lean)|Stair5：只合并被同一后缀上界覆盖的日历|
|[method](method/README.md)|[MODEL](method/MODEL.md)|1A 证明方法审查：先找会推翻合账的交接|
|[relay6](relay6/README.md)|[PROOF](relay6/PROOF.md) · [MODEL](relay6/MODEL.md) · [数表](relay6/certificate.json) · [Relay.lean](relay6/Relay.lean)|Relay6：给跨房证明一次可以失败的测试|
|[causeway6](causeway6/README.md)|[GIRDER](causeway6/GIRDER.md) · [HIGH](causeway6/HIGH.md) · [MODEL](causeway6/MODEL.md) · [数表](causeway6/certificate.json) · [Causeway.lean](causeway6/Causeway.lean)|Causeway6：在哪个切面上，先到不能支配晚到？|
|[interlock](interlock/README.md)|[MODEL](interlock/MODEL.md)|用删枝收益决定下一段证明：6→9|
|[keel8](keel8/README.md)|[BILL](keel8/BILL.md) · [MOTOR](keel8/MOTOR.md) · [SHAFT](keel8/SHAFT.md) · [MODEL](keel8/MODEL.md) · [数表](keel8/certificate.json) · [Keel.lean](keel8/Keel.lean)|Keel8：交接条件不同，也能一起提高整章下界|
|[notch6](notch6/README.md)|[PRICES](notch6/PRICES.md) · [TESTS](notch6/TESTS.md) · [TURN](notch6/TURN.md) · [MODEL](notch6/MODEL.md) · [数表](notch6/certificate.json) · [Notch.lean](notch6/Notch.lean)|6a：三个同入口、都能通关的反例|
|[repartition](repartition/README.md)|[METHOD](repartition/METHOD.md) · [TESTS](repartition/TESTS.md) · [MODEL](repartition/MODEL.md) · [Frontier.lean](repartition/Frontier.lean)|第二次方法审查：先让输入否决切点，再决定如何证明|
|[fork6b](fork6b/README.md)|[EAST](fork6b/EAST.md) · [HEIGHT](fork6b/HEIGHT.md) · [TESTS](fork6b/TESTS.md) · [MODEL](fork6b/MODEL.md) · [数表](fork6b/certificate.json) · [Fork.lean](fork6b/Fork.lean)|6b 的两个出口条件：固定前史后的最早到达|
|[elbow6](elbow6/README.md)|[AUDIT](elbow6/AUDIT.md) · [COVER](elbow6/COVER.md) · [TESTS](elbow6/TESTS.md) · [MODEL](elbow6/MODEL.md) · [数表](elbow6/certificate.json) · [Elbow.lean](elbow6/Elbow.lean)|Elbow6：先算整章收益，再做状态覆盖|
|[fulcrum11](fulcrum11/README.md)|[COVER](fulcrum11/COVER.md) · [TESTS](fulcrum11/TESTS.md) · [MODEL](fulcrum11/MODEL.md) · [数表](fulcrum11/certificate.json) · [Fulcrum.lean](fulcrum11/Fulcrum.lean)|Fulcrum：11 东室的真实可用墙面和借力时间|
|[keystone12](keystone12/README.md)|[COVER](keystone12/COVER.md) · [REVIEW](keystone12/REVIEW.md) · [TESTS](keystone12/TESTS.md) · [MODEL](keystone12/MODEL.md) · [数表](keystone12/certificate.json) · [Keystone.lean](keystone12/Keystone.lean)|Keystone：两房共用一次交接|
|[arc12a](arc12a/README.md)|[ARRIVAL](arc12a/ARRIVAL.md) · [HEIGHT](arc12a/HEIGHT.md) · [TESTS](arc12a/TESTS.md) · [MODEL](arc12a/MODEL.md) · [数表](arc12a/certificate.json) · [Arc.lean](arc12a/Arc.lean) · [Draft.lean](arc12a/Draft.lean)|Arc：必须有高度，还得赶得上车|
|[cam9](cam9/README.md)|[BILL](cam9/BILL.md) · [MOTOR](cam9/MOTOR.md) · [REVIEW](cam9/REVIEW.md) · [TESTS](cam9/TESTS.md) · [MODEL](cam9/MODEL.md) · [数表](cam9/certificate.json) · [Cam.lean](cam9/Cam.lean)|Cam9：按实际发车时间对齐，再把入口分组交给后房|
|[tumbler](tumbler/README.md)|[TESTS](tumbler/TESTS.md) · [MODEL](tumbler/MODEL.md) · [数表](tumbler/certificate.json) · [Bore.lean](tumbler/Bore.lean)|Tumbler：不假定一个通用的横向速度上限|
|[iris1](iris1/README.md)|[COVER](iris1/COVER.md) · [PITCH](iris1/PITCH.md) · [TESTS](iris1/TESTS.md) · [MODEL](iris1/MODEL.md) · [数表](iris1/certificate.json) · [Iris.lean](iris1/Iris.lean)|Iris：房 1 最早接手房 2 为 120 次计费更新|
|[prism2](prism2/README.md)|[COVER](prism2/COVER.md) · [TESTS](prism2/TESTS.md) · [MODEL](prism2/MODEL.md) · [数表](prism2/certificate.json) · [Prism.lean](prism2/Prism.lean)|Prism：第二房按全部入场状态计价，整章提高 19 帧|
|[helix3](helix3/README.md)|[TESTS](helix3/TESTS.md) · [TRANSFER](helix3/TRANSFER.md) · [MODEL](helix3/MODEL.md) · [数表](helix3/certificate.json) · [Helix.lean](helix3/Helix.lean)|Helix：只有带得进下一房的优势才计价|
|[shatter3b](shatter3b/README.md)|[PROOF](shatter3b/PROOF.md) · [TESTS](shatter3b/TESTS.md) · [MODEL](shatter3b/MODEL.md) · [数表](shatter3b/certificate.json) · [Shatter.lean](shatter3b/Shatter.lean)|Shatter：3b 的碎板早晚都要允许|
|[skylift4](skylift4/README.md)|[PROOF](skylift4/PROOF.md) · [TESTS](skylift4/TESTS.md) · [MODEL](skylift4/MODEL.md) · [数表](skylift4/certificate.json) · [Skylift.lean](skylift4/Skylift.lean)|Skylift：什么时候必须放掉精确的静止地图？|
|[pinion5](pinion5/README.md)|[HINGE](pinion5/HINGE.md) · [PROOF](pinion5/PROOF.md) · [MODEL](pinion5/MODEL.md) · [数表](pinion5/certificate.json) · [Pinion.lean](pinion5/Pinion.lean)|Pinion：不是“碰不到车”，而是“若还碰得到就来不及”|
|[escapement5](escapement5/README.md)|[PROOF](escapement5/PROOF.md) · [TESTS](escapement5/TESTS.md) · [MODEL](escapement5/MODEL.md) · [数表](escapement5/certificate.json) · [Escapement.lean](escapement5/Escapement.lean)|Escapement：让分支共用一个截止时间|
|[channel6](channel6/README.md)|[FARES](channel6/FARES.md) · [PROOF](channel6/PROOF.md) · [TESTS](channel6/TESTS.md) · [MODEL](channel6/MODEL.md) · [数表](channel6/certificate.json) · [Channel.lean](channel6/Channel.lean)|Channel：用必经的下降切面约束所有来路|
|[tunnel6a](tunnel6a/README.md)|[PROOF](tunnel6a/PROOF.md) · [TESTS](tunnel6a/TESTS.md) · [MODEL](tunnel6a/MODEL.md) · [数表](tunnel6a/certificate.json) · [Tunnel.lean](tunnel6a/Tunnel.lean)|Tunnel：从下钻到下一次上升，直接求这段动作的总价|
|[summit6b](summit6b/README.md)|[TESTS](summit6b/TESTS.md) · [MODEL](summit6b/MODEL.md) · [数表](summit6b/certificate.json) · [Summit.lean](summit6b/Summit.lean)|Summit：把西侧夹回点按最早可能的日期交给上半室|
|[turn9](turn9/README.md)|[MODEL](turn9/MODEL.md) · [数表](turn9/certificate.json) · [Turn.lean](turn9/Turn.lean)|Turn：先给绕路定价，再决定后面的实验|
|[gallery8](gallery8/README.md)|[PROOF](gallery8/PROOF.md) · [TESTS](gallery8/TESTS.md) · [MODEL](gallery8/MODEL.md) · [数表](gallery8/certificate.json) · [Gallery.lean](gallery8/Gallery.lean)|Gallery：只在能提前发动落石的状态里继续求解|
|[chute7](chute7/README.md)|[PROOF](chute7/PROOF.md) · [MODEL](chute7/MODEL.md) · [数表](chute7/certificate.json) · [Chute.lean](chute7/Chute.lean)|Chute：分开算能抓住与能翻沿的时刻|
|[fuse](fuse/README.md)|[MODEL](fuse/MODEL.md) · [数表](fuse/certificate.json) · [Fuse.lean](fuse/Fuse.lean)|Fuse：按首次可能借到横向升力的日期分段|
|[sluice6](sluice6/README.md)|[PLATE](sluice6/PLATE.md) · [MODEL](sluice6/MODEL.md) · [数表](sluice6/certificate.json) · [Sluice.lean](sluice6/Sluice.lean)|Sluice：不猜必做动作，改按必经的「时刻」切|
|[anchor8](anchor8/README.md)|[BAND](anchor8/BAND.md) · [TRANSIT](anchor8/TRANSIT.md) · [MODEL](anchor8/MODEL.md) · [数表](anchor8/certificate.json) · [Anchor.lean](anchor8/Anchor.lean)|Anchor：用归纳不变量跨过一整间房的任意等候|
|[ridge6c](ridge6c/README.md)|[MODEL](ridge6c/MODEL.md) · [数表](ridge6c/certificate.json) · [North.lean](ridge6c/North.lean)|North：同一条早到路线，要同时付得起高度和横程|
|[shuttle10](shuttle10/README.md)|[COVER](shuttle10/COVER.md) · [MODEL](shuttle10/MODEL.md) · [数表](shuttle10/certificate.json) · [Shuttle.lean](shuttle10/Shuttle.lean)|Shuttle · 10a 的两次反向过线|
|[delta12](delta12/README.md)|[BOUNDARY](delta12/BOUNDARY.md) · [FORK](delta12/FORK.md) · [LEDGES](delta12/LEDGES.md) · [NOTES_slices](delta12/NOTES_slices.md) · [TESTS](delta12/TESTS.md) · [MODEL](delta12/MODEL.md) · [数表](delta12/certificate.json) · [Delta.lean](delta12/Delta.lean)|Delta：限制落石影响，分开收高度和竖车的费用|
|[gantry12a](gantry12a/README.md)|[GATE](gantry12a/GATE.md) · [LEASE](gantry12a/LEASE.md) · [REPLAY](gantry12a/REPLAY.md) · [TURN](gantry12a/TURN.md) · [MODEL](gantry12a/MODEL.md) · [数表](gantry12a/certificate.json) · [GantryUpper.lean](gantry12a/GantryUpper.lean)|上井：用回程代价约束热 wallbounce|
|[wafer8](wafer8/README.md)|[MODEL](wafer8/MODEL.md) · [数表](wafer8/certificate.json) · [Wafer.lean](wafer8/Wafer.lean)|Wafer：先审查真正会影响总价的支路|
|[chicane6c](chicane6c/README.md)|[CHECK](chicane6c/CHECK.md) · [GATES](chicane6c/GATES.md) · [INVOICE](chicane6c/INVOICE.md) · [LIFT](chicane6c/LIFT.md) · [MODEL](chicane6c/MODEL.md) · [数表](chicane6c/certificate.json) · [Chicane.lean](chicane6c/Chicane.lean)|Chicane：在交接处一起结算时间、位置和速度|
|[wash6b](wash6b/README.md)|[PRESSURE](wash6b/PRESSURE.md) · [UNIT](wash6b/UNIT.md) · [MODEL](wash6b/MODEL.md) · [数表](wash6b/certificate.json) · [Wash.lean](wash6b/Wash.lean)|6b→6c 复核：保留到门时的冲刺和旧力|
|[wick](wick/README.md)|[WALL](wick/WALL.md) · [MODEL](wick/MODEL.md) · [数表](wick/certificate.json) · [Wick.lean](wick/Wick.lean)|Wick：把极端速度当成几何事件，而非反复复利|
|[surge](surge/README.md)|[PHASE](surge/PHASE.md) · [MODEL](surge/MODEL.md) · [数表](surge/certificate.json) · [Surge.lean](surge/Surge.lean)|Surge：用车的可用日历限制极端横速|
|[torch](torch/README.md)|[MODEL](torch/MODEL.md) · [数表](torch/certificate.json) · [Torch.lean](torch/Torch.lean)|Torch：余下的数域问题只剩到一个二选一截面|
|[flintlock](flintlock/README.md)|[BURST](flintlock/BURST.md) · [WALL](flintlock/WALL.md) · [MODEL](flintlock/MODEL.md) · [数表](flintlock/certificate.json) · [Flint.lean](flintlock/Flint.lean)|Flint：把保护范围推进到全部待反证预算|
|[harp11](harp11/README.md)|[COVER](harp11/COVER.md) · [MOTOR](harp11/MOTOR.md) · [TESTS](harp11/TESTS.md) · [MODEL](harp11/MODEL.md) · [数表](harp11/certificate.json) · [Harp.lean](harp11/Harp.lean)|11 东室：按第一次载客换钟，按未覆盖的路径反证|
|[terrace12](terrace12/README.md)|[COVER](terrace12/COVER.md) · [STONES](terrace12/STONES.md) · [TESTS](terrace12/TESTS.md) · [MODEL](terrace12/MODEL.md) · [数表](terrace12/certificate.json) · [Terrace.lean](terrace12/Terrace.lean)|12 → 12a：不拆开侧门和上升预算|
|[portico6](portico6/README.md)|[COVER](portico6/COVER.md) · [TIMES](portico6/TIMES.md) · [MODEL](portico6/MODEL.md) · [数表](portico6/certificate.json) · [Portico.lean](portico6/Portico.lean)|6 段：先查谁能接住侧门的速度，再确定每条路要排除到哪天|
|[balcony9](balcony9/README.md)|[CHECKS](balcony9/CHECKS.md) · [FIELD](balcony9/FIELD.md) · [TRANSFER](balcony9/TRANSFER.md) · [MODEL](balcony9/MODEL.md) · [数表](balcony9/certificate.json) · [Balcony.lean](balcony9/Balcony.lean)|两次验收：在哪个界面可以忘掉速度|
|[truss12](truss12/README.md)|[CHECKS](truss12/CHECKS.md) · [CLOCK](truss12/CLOCK.md) · [TRANSFER](truss12/TRANSFER.md) · [MODEL](truss12/MODEL.md) · [数表](truss12/certificate.json) · [Truss.lean](truss12/Truss.lean)|给真正启动竖车的路线另计时间|
|[ramp8](ramp8/README.md)|[CHECKS](ramp8/CHECKS.md) · [PASS](ramp8/PASS.md) · [MODEL](ramp8/MODEL.md) · [数表](ramp8/certificate.json) · [Ramp.lean](ramp8/Ramp.lean)|过口按最后一次算，路径按所有可能算|
|[vault6](vault6/README.md)|[CHECKS](vault6/CHECKS.md) · [PASS](vault6/PASS.md) · [MODEL](vault6/MODEL.md) · [数表](vault6/certificate.json) · [Vault.lean](vault6/Vault.lean)|6a → 6b → 6c：不要把速度取绝对值再换房|
|[oriel12](oriel12/README.md)|[CHECKS](oriel12/CHECKS.md) · [PILOT](oriel12/PILOT.md) · [PRICE](oriel12/PRICE.md) · [TURN](oriel12/TURN.md) · [MODEL](oriel12/MODEL.md) · [数表](oriel12/certificate.json) · [Oriel.lean](oriel12/Oriel.lean)|12a：给空中位置和车相位一起计价|
|[quarry6](quarry6/README.md)|[MOTION](quarry6/MOTION.md) · [PAY](quarry6/PAY.md) · [PILOT](quarry6/PILOT.md) · [MODEL](quarry6/MODEL.md) · [数表](quarry6/certificate.json) · [Quarry.lean](quarry6/Quarry.lean)|Quarry：在同一场合算上行、折返和西路|
|[lamina](lamina/README.md)|[PILOT](lamina/PILOT.md) · [PROOF](lamina/PROOF.md) · [UP](lamina/UP.md) · [MODEL](lamina/MODEL.md) · [数表](lamina/certificate.json) · [Lamina.lean](lamina/Lamina.lean)|两房一起计价：决定结果的是哪条约束？|
|[gable4](gable4/README.md)|[CHECKS](gable4/CHECKS.md) · [MOVING](gable4/MOVING.md) · [MODEL](gable4/MODEL.md) · [数表](gable4/certificate.json) · [Gable.lean](gable4/Gable.lean)|Gable4：只重算移动平台可能改变的部分|
|[vane3b](vane3b/README.md)|[CHECKS](vane3b/CHECKS.md) · [TRANSFER](vane3b/TRANSFER.md) · [MODEL](vane3b/MODEL.md) · [数表](vane3b/certificate.json) · [Vane.lean](vane3b/Vane.lean)|Vane：同样的上切，第四次运动才分开|
|[cistern5](cistern5/README.md)|[CHECKS](cistern5/CHECKS.md) · [HEIGHT](cistern5/HEIGHT.md) · [MOVE](cistern5/MOVE.md) · [MODEL](cistern5/MODEL.md) · [数表](cistern5/certificate.json) · [Cistern.lean](cistern5/Cistern.lean)|Cistern：第五房的升力从哪天来|
|[windlass8](windlass8/README.md)|[BAND](windlass8/BAND.md) · [RANGE](windlass8/RANGE.md) · [TWIN](windlass8/TWIN.md) · [MODEL](windlass8/MODEL.md) · [数表](windlass8/certificate.json) · [Windlass.lean](windlass8/Windlass.lean)|Windlass：这个改进来自保持跨读关系，而不是多跑几轮|
|[foundry6](foundry6/README.md)|[COSTS](foundry6/COSTS.md) · [MOTION](foundry6/MOTION.md) · [PASSAGE](foundry6/PASSAGE.md) · [REJECTIONS](foundry6/REJECTIONS.md) · [TARIFF](foundry6/TARIFF.md) · [MODEL](foundry6/MODEL.md) · [数表](foundry6/certificate.json) · [Foundry.lean](foundry6/Foundry.lean)|Foundry：要证“哪台车何时能用”，不能只证“哪天过门”|
|[cleft12](cleft12/README.md)|[CHECKS](cleft12/CHECKS.md) · [COLD](cleft12/COLD.md) · [COVER](cleft12/COVER.md) · [SIDE](cleft12/SIDE.md) · [MODEL](cleft12/MODEL.md) · [数表](cleft12/certificate.json) · [Cleft.lean](cleft12/Cleft.lean)|Cleft · 12 的落石如何限制 12a 的首个乘客|
|[harbor9](harbor9/README.md)|[BILL](harbor9/BILL.md) · [CHECKS](harbor9/CHECKS.md) · [MOTOR](harbor9/MOTOR.md) · [TRANSFER](harbor9/TRANSFER.md) · [MODEL](harbor9/MODEL.md) · [数表](harbor9/certificate.json) · [Harbor.lean](harbor9/Harbor.lean)|Harbor：先问这份横移是从哪儿来的|
|[archway10](archway10/README.md)|[CHECK](archway10/CHECK.md) · [CUT](archway10/CUT.md) · [MODEL](archway10/MODEL.md) · [数表](archway10/certificate.json) · [Archway.lean](archway10/Archway.lean)|Archway：到达时刻相同，能不能再领一次？|
|[linchpin6](linchpin6/README.md)|[CHECK](linchpin6/CHECK.md) · [RAY](linchpin6/RAY.md) · [SEAM](linchpin6/SEAM.md) · [MODEL](linchpin6/MODEL.md) · [数表](linchpin6/certificate.json) · [Linchpin.lean](linchpin6/Linchpin.lean)|Linchpin：能穿过这道门，和能带着什么穿过去|
|[arbor6](arbor6/README.md)|[LIFT](arbor6/LIFT.md) · [RETURNS](arbor6/RETURNS.md) · [TESTS](arbor6/TESTS.md) · [MODEL](arbor6/MODEL.md) · [数表](arbor6/certificate.json) · [Arbor.lean](arbor6/Arbor.lean)|Arbor：先给过期的能力定价，再给所有绕行合账|
|[needle12a](needle12a/README.md)|[CHECK](needle12a/CHECK.md) · [COLD](needle12a/COLD.md) · [RETURN](needle12a/RETURN.md) · [WEST](needle12a/WEST.md) · [MODEL](needle12a/MODEL.md) · [数表](needle12a/certificate.json) · [Needle.lean](needle12a/Needle.lean)|Needle：从过门到上穿，借到的速度能带多久|
|[derrick7](derrick7/README.md)|[CHECK](derrick7/CHECK.md) · [MODEL](derrick7/MODEL.md) · [数表](derrick7/certificate.json) · [Derrick.lean](derrick7/Derrick.lean)|Derrick：用上一个房间付款，把两条同时竞争的路径分开|
|[vernier11](vernier11/README.md)|[CHECK](vernier11/CHECK.md) · [MODEL](vernier11/MODEL.md) · [数表](vernier11/certificate.json) · [Vernier.lean](vernier11/Vernier.lean)|Vernier — 日期什么时候可以删|
|[dovetail5](dovetail5/README.md)|[PROOF](dovetail5/PROOF.md) · [MODEL](dovetail5/MODEL.md) · [数表](dovetail5/certificate.json) · [Dovetail.lean](dovetail5/Dovetail.lean)|Dovetail：按下间还要什么来判定上切|
|[casement6](casement6/README.md)|[CUT](casement6/CUT.md) · [MODEL](casement6/MODEL.md) · [数表](casement6/certificate.json) · [Casement.lean](casement6/Casement.lean)|Casement：不再分桶，问最后三步够不够|
|[parapet6a](parapet6a/README.md)|[HANDOFF](parapet6a/HANDOFF.md) · [MODEL](parapet6a/MODEL.md) · [数表](parapet6a/certificate.json) · [Parapet.lean](parapet6a/Parapet.lean)|Parapet：更正 6a 交接中的状态编码|
|[strake6a](strake6a/README.md)|[CLOCK](strake6a/CLOCK.md) · [DOOR](strake6a/DOOR.md) · [MODEL](strake6a/MODEL.md) · [数表](strake6a/certificate.json) · [Strake.lean](strake6a/Strake.lean)|Strake：哪一侧把不相容的动作拼在了一起|
|[knot9](knot9/README.md)|[MODEL](knot9/MODEL.md) · [数表](knot9/certificate.json) · [Knot.lean](knot9/Knot.lean)|Knot：以前算出来的瓶颈还成立吗？|
|[fairlead12](fairlead12/README.md)|[LOOP](fairlead12/LOOP.md) · [MODEL](fairlead12/MODEL.md) · [数表](fairlead12/certificate.json) · [Fairlead.lean](fairlead12/Fairlead.lean)|Fairlead：有一扇图上画出来、普通历史却下不去的门|
|[slalom12](slalom12/README.md)|[CHECK](slalom12/CHECK.md) · [SHOCK](slalom12/SHOCK.md) · [STONES](slalom12/STONES.md) · [TIME](slalom12/TIME.md) · [MODEL](slalom12/MODEL.md) · [数表](slalom12/certificate.json) · [LowStone.lean](slalom12/LowStone.lean) · [Slalom.lean](slalom12/Slalom.lean)|Slalom：从下房的最后访问日期反推上房应该保留什么|
|[viaduct8](viaduct8/README.md)|[CHECK](viaduct8/CHECK.md) · [DETOURS](viaduct8/DETOURS.md) · [MOTION](viaduct8/MOTION.md) · [MODEL](viaduct8/MODEL.md) · [数表](viaduct8/certificate.json) · [Viaduct.lean](viaduct8/Viaduct.lean)|Viaduct：先问怎样才能改变整章的最小值|
|[gondola8](gondola8/README.md)|[CHECK](gondola8/CHECK.md) · [RELAY](gondola8/RELAY.md) · [MODEL](gondola8/MODEL.md) · [数表](gondola8/certificate.json) · [Gondola.lean](gondola8/Gondola.lean)|Gondola：为交接状态标上取得日期|
|[watershed6](watershed6/README.md)|[ASCENT](watershed6/ASCENT.md) · [CHECK](watershed6/CHECK.md) · [DETOURS](watershed6/DETOURS.md) · [POCKET](watershed6/POCKET.md) · [MODEL](watershed6/MODEL.md) · [数表](watershed6/certificate.json) · [Watershed.lean](watershed6/Watershed.lean)|Watershed：从终点倒查，把变跳和车程记在同一条历史上|
|[flywheel](flywheel/README.md)|[MODEL](flywheel/MODEL.md)|早期移动物体分析的辅助程序 · flywheel|
|[liftgate](liftgate/README.md)|[MODEL](liftgate/MODEL.md)|末房入口的升力排除检查 · liftgate|
