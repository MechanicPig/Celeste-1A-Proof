# 2671 的每一笔：从分段费用往回查

> 此处列冻结底账。最新价还需[首两室配对](pier.md)、[短入口重计](rise.md)、[整段斜冲速度的分带](skew.md)、[上井日期与墙速](sill.md)、[最早交接的脚位和速度](arch.md)及[按日期排除过晚的退款](relay.md)，没有把新条件倒推到旧的宽入口。另按[竖车供给和高板返回](fret.md)在 12a 重新计价。[Weir](weir.md) 沿用原低口首次穿越的两种时钟，但将交给中段的实际起点换成 K′。10a 先用 [Plumb](plumb.md) 的局部界，再用 [Span](span.md) 排除连续通行 ≤171，重算末段的七类。[Vault](vault.md) 另把 11 东的普通直行价换为 181。以 [Ford](ford.md) 的门序分类和 [Chime](chime.md) 的 92 读替代 7 的 90，一般中段≥777。最后按 [Shoal](shoal.md)、[Dory](dory.md) 与 [Keel](keel.md) 将首次先东直达两门的 209 更新为 212。[Jib](jib.md) 另以 237 替换 4→5 的 236，[Cleat](cleat.md) 再提高到 238，不反写本页的旧公式。[Diadem](diadem.md) 将末三房合为 356，不是将 12a 再涨一读。[Lancet](lancet.md) 联立 47 与 48 的末房期限，再得 357。[Ogee](ogee.md) 对每个过门记录求后程最低费用并检查一段必经范围，合价 358。[Reed](reed.md) 在后两房反复核验同日的必要条件，按新的高板和旧冲时钟将末三房合价提高到 360。[Cantor](cantor.md) 以 25 项正向核验和车井最后的余数矛盾将 5→K′ 从 320 提到 323。**[Plinth](plinth.md) 撤回此前 Weir 的一帧，按原 K 重算为 322；不再沿用后移的入口前提。**

[整章和分支表](prices.md) · [原版规则与未决前件](assumptions.md) · [实际可执行范围](replication.md) · [研究索引](../derivations/README.md)

这页补的是“为什么能取这个数”。**不是九个房间各自的最快时间**。从首次接手某室算到首次接手另一室时，后一个镜头算在前段，接手后的第一读算在后段。K₆ 是一个房间内部的切面。多数证明先假设有一条不超过 2886 个计时更新的通关，再把它覆盖到比游戏更宽松的动作系统；如果该系统也不可能提前，才可把否定结论传回原游戏。

|项目|普通东路收费|首要核查对象|
|---|---:|---|
|[章首到 5](#first)|627|120 + 274 + 233，两个交接都按资源分组|
|[5 到 K₆](#socket)|319|上切时能不能保存纯上攻击，板尾重力|
|[K₆ 经首次 6c 去 7](locks.md)|396|直达、重建和绕返不低于 356；含离开 6c 的 40|
|[7 经 8、8b 去 9](#middle)|379|在相应前史下的 90、89、80；折返改用整个监视器|
|[9 经 9b 到 10a](#trunk)|209|69、43、12、36、41、逆高度表、改点与联合 129|
|[10a 到 11:E](#crystal)|210|水晶不能在可用日期内复用、重建与返程|
|[11:E 到 12](#east)|179|落板首次感应日期和车的内部时钟|
|[12 到 end](#pair)|305|两个房间的实际费用与上车日共用一份历史|
|[end 到登记](#hill)|47|全井 17 列，区分攻击、存速寿命和离墙距离|

**不是先规定路线再相加。** 396+379 只展示能把有限图费用压到 775 的那条抽象路径。别的词由全图不等式覆盖。9 后，西先、早到磁带房和真正放飞者不强收上表东路价；按[另 13 栏](prices.md)比较。这里的东口 E 是 9b→10a；11:E 是 11 的东室，两者不是同一条边。

## 从哪里开始信任

- [Landmarks](../derivations/landmarks/README.md) 与 [ForkCut](../derivations/forkcut/README.md) 从房间开口构造必经割；[BubbleGate](../derivations/bubblegate/README.md) 和 [ReturnGate](../derivations/returngate/README.md) 把 11 分室，处理可回访的东、西入口。图上连通只是必要条件。可逐步重建的部分见 [doors.py](../tools/doors.py)。
- [Isthmus](../derivations/isthmus/CUTS.md) 写明何时用普通镜头 40，何时只能用 37、必须让价或另计重建；[上切](../derivations/upseam/README.md) 与 [Lamina](../derivations/lamina/UP.md) 说明重置了什么、哪些资源仍存。不能把每段镜头都不加说明地定成 40。
- [Iris](../derivations/iris1/COVER.md) 说明从原版动作到有向舍入的宽包围；[Windlass](../derivations/windlass8/RANGE.md) 与 [Flintlock](../derivations/flintlock/README.md) 处理数值范围、饱和及符号。[逐阶段的数值保证](range.md)重算旧表，并用不依赖 s0 双车相位的另一套证明复核。证明只需覆盖 ≤2886 的假想反例。超出这个时限，本页不承诺同样的横移范围。
- 每份 `MODEL.md` 可查公式、分支、检查器及原程序。它不是把所有旧脚本都变成了可直接运行的命令。独立的 [chain.py](../tools/atlas/chain.py) 串联各段，现场重跑与历史证据要按[复核表](replication.md)区分。

<a id="first"></a>
## 1　章首 → 5

[从第一层、窄井和乘客包到 627 的推导与全部复算命令](opening.md)

1. **房 1**。[运行 28 个任务](../packages/iris1.json) · [逐层对应](../tools/atlas/iris.py) · [从末层重建余数式](../tools/atlas/lip.py)。[Iris 的末层](../derivations/iris1/README.md) 并不为空。若在 79 读内出门，最后起冲只能落在很窄的两种脚位。脚位 54 被吸回 56，脚位 53 则与连续脚位下界 53.500509 及取整冲突。两种理由缺一不可。因此至少 80+40=120。见[逐步外包](../derivations/iris1/COVER.md)、[程序](../derivations/iris1/MODEL.md) 和[原表](../derivations/iris1/certificate.json)。
2. **房 2、3**。取进入 2 到进入 3 的实付为 a。[Prism 的上切入口](../derivations/prism2/README.md) 和 [Lamina](../derivations/lamina/PROOF.md) 从 99 根分别检查 `roof2` 到 101、`pass2` 到 108。普通交接 a≥142，重建或退回至少 150 或 149。若 a≤148，第二份检查排除特定旧乘速等资源，于是可用 50 根的 `signed3`，拒绝 91；否则退到 75 根 `atrium3`，只拒绝 87。后房还要与重建 138、折返 148 取小。合计至少 min(142+132,149+128)=274，而不是 142+128。见[原表的 tables、levels](../derivations/lamina/certificate.json)。
3. **房 4、3b**。[Gable](../derivations/gable4/MOVING.md) 给出直过活动下界 75。按 [Vane](../derivations/vane3b/TRANSFER.md) 的最后写速日期分类：75…76 可带入的正墙额至多 1336/6，对应 3b≥78；77…80 上限 1430/6，对应 ≥76；更晚 ≥73。直通取 min(75+78,77+76,81+73)+80=233，再与重建 235、返程 236 比。参看[程序](../derivations/vane3b/MODEL.md) 与[三档数表](../derivations/vane3b/certificate.json)。**115+118 只能用来表示第一档的相加，118 不能独立套给全部历史。**

故首次接手 2、3、4、3b、5 的累计价分别 ≥120、262、394、509、627。

<a id="socket"></a>
## 2　5 → 6 → K₆

[从触发、投影、报价到板尾不等式的完整复算](socket.md) · [图执行命令](flow.md)

K₆ 是 6a 西区的最后一次合格低穿，依据是[过口](../derivations/linchpin6/SEAM.md)与[切面判据](../derivations/linchpin6/RAY.md)，不是在快路线里挑一个常出现的位置。[Dovetail](../derivations/dovetail5/PROOF.md) 把从 5 到 6 的上切分为可带纯上攻击 A 和其它 W（此处的 W 不是 9b 的西先）。前者至少 157，后者至少 153。

从 6 起，[Linchpin](../derivations/linchpin6/CHECK.md) 给出宽入口 170 和直接两臂的基础覆盖。[Casement](../derivations/casement6/README.md) 从第 51、69、42 读三处，沿有向边验证日期与未来最低代价。A 到 121、W 到 125 各剩 34 项待查；不是模拟器都没碰到出口。[板尾引理](../derivations/casement6/CUT.md) 排除剩余项：末三步的首读仍有板支撑，不能提前领重力，要求至少 4 像素而最多约 3.76。因而可计 122+40、126+40。取同一臂的和：

> min(157+162, 153+166, 153+170) = 319；首次 K₆ ≥946。

对照 [入口收据](../derivations/dovetail5/certificate.json)、[前向底表](../derivations/linchpin6/certificate.json)、[报价与剩余项](../derivations/casement6/certificate.json)。仅重跑前向底表，**不能**省去日期传递和板尾引理。

<a id="middle"></a>
## 3　K₆ → 9

[后半 379 的完整日期、物理程序和图边核对](viaduct.md)

- [396 的逐段核算](locks.md)和[它的输入与七种返回价](locks-input.md)。通过 [Parapet 的修正交接](../derivations/parapet6a/HANDOFF.md)、[Strake 的门序](../derivations/strake6a/DOOR.md) 和 [Arbor 的借力范围](../derivations/arbor6/LIFT.md) 给直接上井分组。[Watershed](../derivations/watershed6/POCKET.md) 区分早热、晚热和是否曾到上腔，[上升论证](../derivations/watershed6/ASCENT.md) 要求热量与变跳余期能在同一天兑现。直通五组动作必要价为 276、276、287、277、276；加两次镜头 80 得 356。[重建和迂回](../derivations/watershed6/DETOURS.md) 在同一终点前也逐类不低于 356。再加**离开** 6c 的镜头 40，才是 396。见 [costs 和 returns.prices](../derivations/watershed6/certificate.json)。
- [低于 779 的中段割](ford.md)在相同的 92 状态上重验两种收费及 470 条边，先得两个带前缀的必选入口，再把其余完整词一并抬到 779。单用门图割时 775 仍是直达价格；[入口动力学](chime.md)排除了多付不到两读的直达历史，取 min(396+92+169+120,779)=777。
- 匹配直接词时，[Derrick](../derivations/derrick7/CHECK.md) 按最后过井和两块落石给 7 收 90；[Viaduct](../derivations/viaduct8/MOTION.md) 给 8 收 89；[Gondola 的交接](../derivations/gondola8/RELAY.md) 要求在接手时的资源确能在这个日期买到，8 和 8b 合计 169，扣除已收 89 后，监视器记 80。**联合价不能拆来对任意侧入口征收**。含三次镜头即 379。
- [97 个条目的逐项来源](rates.md) 区分原价、可降价、绕路、空前缀及最低费用支撑。逐边只取最大，不累加同一读的不同条件。监视器还允许任意回环和免费回 1，所以直接词不是假设。这给出首次 9 ≥946+775=1721。

<a id="trunk"></a>
## 4　9 → 9b → 10a：129 里的上游条件

[补充账](detours.md)重建先西、重返和磁带相关的其余交接。放飞后不沿用普通的 179、305、47，改用[另一套 225+18](broad.md)。

[首次先到 10 的另一支](west.md)不取 129，而用不同的门价。它与东支共用房 9 的入口和基本门槛；请勿把后房两套表交叉使用。

[按收据独立验证本节](shaft.md) · [生成并检验高度逆表](../tools/atlas/apex.py)。这里把普通直接读记作 t、n，切换另计。**计费下端不是一次真实达到的时刻**。目的是否定 t+n≤128；详见 [Towpath 主推导](../cases/towpath/CLOCK.md) 和[跨门证明](../cases/towpath/JOIN.md)。

|原来略过的前提|要复核的内容|出处|
|---|---|---|
|t≥69|首入 I 各种发车日期和静态窗；若在 9 重建 R，宽让只收 24，另需至少 51，24+51 仍足够|[Balcony 低层](../derivations/balcony9/FIELD.md) · [Harbor 重新分类](../derivations/harbor9/TRANSFER.md)|
|k≥43|选最后一段连续脚高 ≥2019 的东井段，首读 K₉；2019…2023 带只可在 X=3420…3444。检查截止 42 没有到带或逃出表宽，重建另计|[通带与根](../derivations/balcony9/TRANSFER.md) · [车与低板](../derivations/harbor9/MOTOR.md)|
|K₉ 后 ≥12|从放宽了存速、升力和跟随的井口发起；第一步就从 K₉ **之后**算，查 33 读的最早可出是 12。掉回去的路径另选最后一段|[上段及全井表](../derivations/balcony9/TRANSFER.md) · [核查](../derivations/balcony9/CHECKS.md)|
|9b 剩余高度表|反向问“至少在哪个高度才赶得上”，每条允许弧检查前驱不等式；不用真实影片的最佳高度代替这张表|[Switch](../derivations/switch9/BANKS.md) · [Alcove](../derivations/alcove9/COVER.md) · [Cam 逐边核价](../derivations/cam9/BILL.md)及[实现](../derivations/cam9/MODEL.md#src-warrant9-py)|
|9b 通用 n≥36|在 Cam 表最后一行宽给至 X=3868、g=2063、速度无限哨兵和全动作域，排除 ≤35；不是用前几行的特殊入口价|[Cam 表和横切限制](../derivations/cam9/BILL.md) · [车辆上界](../derivations/cam9/MOTOR.md)|
|晚到的 41|这里 **41 是排除截止**。t=87…91 时 t−k≤48，`extend` 接 `g10`；92…99 时 t−k≤56，`canalC` 接 `reservewide`。在相应未重建入口 n≥42，不能把这个数拿去代替通用价|[Harbor 的 48 读全包](../derivations/harbor9/TRANSFER.md) · [56 读扩展](../cases/towpath/CLOCK.md)|
|重建、13 读改点和绕行|初次重建的低点、先改到高点至少要 14 或已有重建；晚入口另核 7904 个最近点。不对重建后的角色沿用未重建的速度|[Harbor](../derivations/harbor9/BILL.md) · [Cam](../derivations/cam9/BILL.md) · [重建与回头](../cases/towpath/CLOCK.md)|

于是 69…86 要做[按原日期的联合计算](../cases/towpath/CHECK.md)，其余三组至少 87+42、92+42、100+36。若在 9b 重建，按各自入口取 69+26+40、69+14+26+25、92+26+25 或 100+26+8。故两个镜头在外，普通直达至少 129+80=209。经下口退回者不能按 209 的控制器验收：[六种词](../cases/towpath/CLOCK.md)单列取小。

<a id="crystal"></a>
## 5　首次 10a → 首次 11 东

[按实际入口、时钟及回门重算 210](crystal.md)。[Archway 的西井割](../derivations/archway10/CUT.md) 从 9375 个宽根先查到 45，低口以后仍至少需要 46。一次费用 ≤169 的反例必须很早完成最后一次相关领取；水晶重置 150 读，不能再领。这个一次性条件只在该反证窗使用，不是说游戏中的水晶普遍一次性。

[控制器和消融](../derivations/archway10/CHECK.md) 中 `mistb` 等中间项的终点不为空。它们给后续精化留下了核查义务，直到 `dew` 拒绝至 169。`startR` 把重建后的上界起点另算至 143。故直达至少 min(170,26+144)+40=210。[Shuttle 回返](../derivations/shuttle10/COVER.md) 分别 ≥80+178 和 ≥111+102。三者最小仍为 210。对照 [12 个独立任务](../packages/archway10.json) 与 [jobs、witness.ladder](../derivations/archway10/certificate.json)。

<a id="east"></a>
## 6　11 东 → 首次 12

[按感应日期、动静场和回门复算 179](tower.md)。另见[首触日再分、退房和整格回程](vault.md)，用到原来的晚日组，但静车和较早的首触组从头计算。[Harp 的感应交接](../derivations/harp11/MOTOR.md) 和 [Vernier 的支配条件](../derivations/vernier11/CHECK.md) 不是把进度不同的车按位置合并。按最早感应日送尽可能长的余期，再对组内所有姿态做拒绝。正常四段分别是 53+85+1、58+80+1、61+77+1、68+70+1，迟到用 110+29+1；无感应拒绝至 138。重建用 26+53+59+1 或 26+84+29+1，无感应为 26+112+1。末尾的 1 是拒绝截止的下一读，不是多算一读。

[离开再回](../derivations/vernier11/README.md) 比较 28+80+31、80+59 和更多相机的宽价（不再要求旧 86）。故身体合计不小于 139，再付 40 得 179。[Harp 输出](../packages/harp11.json) → [Vernier 重放](../packages/vernier11.json) 按[逐日代码](../tools/atlas/transfer.py)核对，不把晚日获得的消失权卖给更早的下界。可逐项核对 [first、runs.cases、rewind](../derivations/vernier11/certificate.json)。

<a id="pair"></a>
## 7　12 → 首次 end

[从低割到三重条件、四种供给、重建与 110 条非直达短词的推导及重算](chamber.md)

[Fairlead](../derivations/fairlead12/LOOP.md) 先排除三种便宜的假门序；普通历史只能直达或在中间插入可计费的返回。设 L、r 为 12 和 12a 的身体计费，k 是后房首次达到 H≥2797 的动作，a 是首次实际成为竖车乘客的动作，没上车就不用第三项。[Slalom 的用时](../derivations/slalom12/TIME.md)、[石头](../derivations/slalom12/STONES.md) 和[宽限](../derivations/slalom12/SHOCK.md) 同时给 L≥120、L+k≥135、有 a 时 L+a≥143。

若 L+r≤224，同一历史必有 r≤104、r−k≤89、有 a 时 r−a≤81。[Needle](../derivations/needle12a/README.md) 分无车力的[冷段](../derivations/needle12a/COLD.md)、[西侧竖车](../derivations/needle12a/WEST.md) 和[回返](../derivations/needle12a/RETURN.md)。冷段要 r−k≥90；涉及车的相应分支要 r−a≥82，另有高度截止。三项不能同时满足。这里用的是 Needle 的**局部拒绝命题**，不是它当时的全局总价 297。可对照 [42 份任务](../packages/needle12a.json)、[下间证书](../derivations/slalom12/certificate.json)和[分段日历](../derivations/needle12a/certificate.json)。

故直达 ≥225+80，第二房重建 ≥120+131+80，非直达 ≥337，最低 305。先放飞者保留在 [Knot 的其它分支](../derivations/knot9/README.md)。

<a id="hill"></a>
## 8　end → 登记

[从井口到登记的逐步推导与复算](crest.md)包括 17 列几何、竖车旧升力到期、存速近远组和三种中断。历史描述中有一处输入比实际运行更宽：另做的 `extended` 用同一程序给所有上攻根开两向退款及延期登台，末档仍清零。

这里引用 [Mull **第 2 节**](../derivations/mull/README.md)，不是第 1 节的固定木板起点。由 [Passage 的最后竖井](../derivations/passage/README.md)、[未携带的升力](../derivations/liftgate/MODEL.md) 和 [Arch](../derivations/arch/README.md)，普通上切 X=3892…3908 共 17 列。上冲攻击用 `hot`。其它状态按距离分组：无存速或距相应墙 ≤3，用 `pure15`、`pure23` 分别多送平攻或待乘标记；距墙 4…6 的余组用 `gap6`。左右两墙各四个存速寿命，故前两组各 17+2×4×4=49 根，远组 2×3×4=24 根。轨迹前几读能否留在管内、速度上限为何不同，须查 Mull 的近、远两段。

[四个拒绝和一个正对照](../packages/mull.json) 中，四项都查到第 46 读，最末一轮的 `first` 和 `keep` 都为 0；根数和每一行入口由 [validate.py](../tools/atlas/validate.py) 另行构造。正对照不拿来排除任何路径。加上重进、重试和绕门的 59、65、74，普通入口尾程至少 47。这不表示从最早进 end 的历史也能接上 47。

---

[回到整章合账](prices.md) · [怎样复跑，哪些还有缺口](replication.md)
