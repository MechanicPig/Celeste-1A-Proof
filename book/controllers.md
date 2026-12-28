# 独立计算目录

[全章逐项推导](sources.md) · [运行条件与未覆盖范围](replication.md) · [独立案例 Towpath](../cases/towpath/CHECK.md)

每行的 `任务` 打开编译源文件；`结果` 打开逐层预期输出。完整参数、投影、表格和接口文件在对应清单。大写、小写和末尾字母属于任务名。命令是 `python3 audit.py 组 任务`。这个命令本身不递归重跑父项，按表中父项先执行或整组运行。可用 `python3 audit.py 组 --all`。

中间义务列出颜色表上游以及定日售出者，`—` 只表示当前调用不接这些任务的输出，不意味着没有地形、模型、较早入口域等数学前提。颜色表需要下一层继续核价；`closed` 只表示程序定义的警报在指定范围内为空，不能理解为已经证明整个房间。

共 310 个独立任务。组名：[archway10](#group-archway10) · [balcony9](#group-balcony9) · [cam9](#group-cam9) · [casement6](#group-casement6) · [derrick7](#group-derrick7) · [harbor9](#group-harbor9) · [harp11](#group-harp11) · [iris1](#group-iris1) · [linchpin6](#group-linchpin6) · [mull](#group-mull) · [needle12a](#group-needle12a) · [oriel12](#group-oriel12) · [ramp8](#group-ramp8) · [vernier11](#group-vernier11)。大表级联计算另列，不在本计数中。

<a id="group-archway10"></a>
## archway10

[清单](../packages/archway10.json) · [证明](../derivations/archway10/README.md) · [历史数表](../derivations/archway10/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-archway10-alpineb"></a>[alpineb](../derivations/archway10/checks/alpineb.cpp)|带警报的投影|169|[silverb](#calc-archway10-silverb)|[逐层](../derivations/archway10/checks/alpineb.out)|
|<a id="calc-archway10-dew"></a>[dew](../derivations/archway10/checks/dew.cpp)|局部截止|169|[irisbb](#calc-archway10-irisbb)|[逐层](../derivations/archway10/checks/dew.out)|
|<a id="calc-archway10-irisbb"></a>[irisbb](../derivations/archway10/checks/irisbb.cpp)|带警报的投影|169|[rimeb](#calc-archway10-rimeb)|[逐层](../derivations/archway10/checks/irisbb.out)|
|<a id="calc-archway10-ladder"></a>[ladder](../derivations/archway10/checks/ladder.cpp)|局部截止|45|—|[逐层](../derivations/archway10/checks/ladder.out)|
|<a id="calc-archway10-low"></a>[low](../derivations/archway10/checks/low.cpp)|局部截止|45|—|[逐层](../derivations/archway10/checks/low.out)|
|<a id="calc-archway10-mistb"></a>[mistb](../derivations/archway10/checks/mistb.cpp)|带警报的投影|169|—|[逐层](../derivations/archway10/checks/mistb.out)|
|<a id="calc-archway10-ribb"></a>[ribb](../derivations/archway10/checks/ribb.cpp)|带警报的投影|169|[velvetb](#calc-archway10-velvetb)|[逐层](../derivations/archway10/checks/ribb.out)|
|<a id="calc-archway10-rimeb"></a>[rimeb](../derivations/archway10/checks/rimeb.cpp)|带警报的投影|169|[alpineb](#calc-archway10-alpineb)|[逐层](../derivations/archway10/checks/rimeb.out)|
|<a id="calc-archway10-silverb"></a>[silverb](../derivations/archway10/checks/silverb.cpp)|带警报的投影|169|[weaveb](#calc-archway10-weaveb)|[逐层](../derivations/archway10/checks/silverb.out)|
|<a id="calc-archway10-startr"></a>[startR](../derivations/archway10/checks/startR.cpp)|局部截止|143|—|[逐层](../derivations/archway10/checks/startR.out)|
|<a id="calc-archway10-velvetb"></a>[velvetb](../derivations/archway10/checks/velvetb.cpp)|带警报的投影|169|[mistb](#calc-archway10-mistb)|[逐层](../derivations/archway10/checks/velvetb.out)|
|<a id="calc-archway10-weaveb"></a>[weaveb](../derivations/archway10/checks/weaveb.cpp)|带警报的投影|169|[ribb](#calc-archway10-ribb)|[逐层](../derivations/archway10/checks/weaveb.out)|

<a id="group-balcony9"></a>
## balcony9

[清单](../packages/balcony9.json) · [证明](../derivations/balcony9/README.md) · [历史数表](../derivations/balcony9/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-balcony9-coldi"></a>[coldI](../derivations/balcony9/audit/coldI.cpp)|局部截止|58|—|[逐层](../derivations/balcony9/audit/coldI.out)|
|<a id="calc-balcony9-coldr"></a>[coldR](../derivations/balcony9/audit/coldR.cpp)|局部截止|45|—|[逐层](../derivations/balcony9/audit/coldR.out)|
|<a id="calc-balcony9-static68"></a>[static68](../derivations/balcony9/audit/static68.cpp)|带警报的投影|68|—|[逐层](../derivations/balcony9/audit/static68.out)|
|<a id="calc-balcony9-flank68"></a>[flank68](../derivations/balcony9/audit/flank68.cpp)|带警报的投影|68|[static68](#calc-balcony9-static68)|[逐层](../derivations/balcony9/audit/flank68.out)|
|<a id="calc-balcony9-frame68"></a>[frame68](../derivations/balcony9/audit/frame68.cpp)|局部截止|68|[flank68](#calc-balcony9-flank68)|[逐层](../derivations/balcony9/audit/frame68.out)|
|<a id="calc-balcony9-z22"></a>[z22](../derivations/balcony9/audit/z22.cpp)|带警报的投影|46|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z22.out)|
|<a id="calc-balcony9-l22"></a>[l22](../derivations/balcony9/audit/l22.cpp)|带警报的投影|46|[z22](#calc-balcony9-z22) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/l22.out)|
|<a id="calc-balcony9-f22"></a>[f22](../derivations/balcony9/audit/f22.cpp)|带警报的投影|46|[l22](#calc-balcony9-l22) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/f22.out)|
|<a id="calc-balcony9-focus22"></a>[focus22](../derivations/balcony9/audit/focus22.cpp)|局部截止|46|[f22](#calc-balcony9-f22) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/focus22.out)|
|<a id="calc-balcony9-j22"></a>[j22](../derivations/balcony9/audit/j22.cpp)|局部截止|46|[f22](#calc-balcony9-f22) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/j22.out)|
|<a id="calc-balcony9-z25"></a>[z25](../derivations/balcony9/audit/z25.cpp)|带警报的投影|43|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z25.out)|
|<a id="calc-balcony9-l25"></a>[l25](../derivations/balcony9/audit/l25.cpp)|带警报的投影|43|[z25](#calc-balcony9-z25) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/l25.out)|
|<a id="calc-balcony9-f25"></a>[f25](../derivations/balcony9/audit/f25.cpp)|带警报的投影|43|[l25](#calc-balcony9-l25) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/f25.out)|
|<a id="calc-balcony9-j25"></a>[j25](../derivations/balcony9/audit/j25.cpp)|局部截止|43|[f25](#calc-balcony9-f25) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/j25.out)|
|<a id="calc-balcony9-z28"></a>[z28](../derivations/balcony9/audit/z28.cpp)|带警报的投影|40|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z28.out)|
|<a id="calc-balcony9-l28"></a>[l28](../derivations/balcony9/audit/l28.cpp)|带警报的投影|40|[z28](#calc-balcony9-z28) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/l28.out)|
|<a id="calc-balcony9-f28"></a>[f28](../derivations/balcony9/audit/f28.cpp)|带警报的投影|40|[l28](#calc-balcony9-l28) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/f28.out)|
|<a id="calc-balcony9-focus28"></a>[focus28](../derivations/balcony9/audit/focus28.cpp)|局部截止|40|[f28](#calc-balcony9-f28) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/focus28.out)|
|<a id="calc-balcony9-j28"></a>[j28](../derivations/balcony9/audit/j28.cpp)|局部截止|40|[f28](#calc-balcony9-f28) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/j28.out)|
|<a id="calc-balcony9-z31"></a>[z31](../derivations/balcony9/audit/z31.cpp)|带警报的投影|37|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z31.out)|
|<a id="calc-balcony9-l31"></a>[l31](../derivations/balcony9/audit/l31.cpp)|带警报的投影|37|[z31](#calc-balcony9-z31) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/l31.out)|
|<a id="calc-balcony9-f31"></a>[f31](../derivations/balcony9/audit/f31.cpp)|带警报的投影|37|[l31](#calc-balcony9-l31) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/f31.out)|
|<a id="calc-balcony9-j31"></a>[j31](../derivations/balcony9/audit/j31.cpp)|局部截止|37|[f31](#calc-balcony9-f31) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/j31.out)|
|<a id="calc-balcony9-z35"></a>[z35](../derivations/balcony9/audit/z35.cpp)|局部截止|33|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z35.out)|
|<a id="calc-balcony9-z40"></a>[z40](../derivations/balcony9/audit/z40.cpp)|局部截止|28|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z40.out)|
|<a id="calc-balcony9-z47"></a>[z47](../derivations/balcony9/audit/z47.cpp)|局部截止|21|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z47.out)|
|<a id="calc-balcony9-z57"></a>[z57](../derivations/balcony9/audit/z57.cpp)|局部截止|11|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/balcony9/audit/z57.out)|
|<a id="calc-balcony9-reset50"></a>[reset50](../derivations/balcony9/audit/reset50.cpp)|局部截止|50|—|[逐层](../derivations/balcony9/audit/reset50.out)|
|<a id="calc-balcony9-r17"></a>[r17](../derivations/balcony9/audit/r17.cpp)|局部截止|33|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/balcony9/audit/r17.out)|
|<a id="calc-balcony9-r25"></a>[r25](../derivations/balcony9/audit/r25.cpp)|局部截止|25|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/balcony9/audit/r25.out)|
|<a id="calc-balcony9-r34"></a>[r34](../derivations/balcony9/audit/r34.cpp)|局部截止|16|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/balcony9/audit/r34.out)|
|<a id="calc-balcony9-gauge"></a>[gauge](../derivations/balcony9/audit/gauge.cpp)|局部截止|31|—|[逐层](../derivations/balcony9/audit/gauge.out)|
|<a id="calc-balcony9-pulse"></a>[pulse](../derivations/balcony9/audit/pulse.cpp)|局部截止|31|—|[逐层](../derivations/balcony9/audit/pulse.out)|
|<a id="calc-balcony9-sale"></a>[sale](../derivations/balcony9/audit/sale.cpp)|局部截止|33|—|[逐层](../derivations/balcony9/audit/sale.out)|
|<a id="calc-balcony9-head"></a>[head](../derivations/balcony9/audit/head.cpp)|局部截止|41|[balcony9/sale](#calc-balcony9-sale)|[逐层](../derivations/balcony9/audit/head.out)|
|<a id="calc-balcony9-down"></a>[down](../derivations/balcony9/audit/down.cpp)|局部截止|11|—|[逐层](../derivations/balcony9/audit/down.out)|
|<a id="calc-balcony9-equal"></a>[equal](../derivations/balcony9/audit/equal.cpp)|局部截止|33|—|[逐层](../derivations/balcony9/audit/equal.out)|

<a id="group-cam9"></a>
## cam9

[清单](../packages/cam9.json) · [证明](../derivations/cam9/README.md) · [历史数表](../derivations/cam9/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-cam9-max41"></a>[max41](../derivations/cam9/calc/go.cpp)|入口域排除|41|—|[逐层](../derivations/cam9/calc/max41.out)|
|<a id="calc-cam9-max40"></a>[max40](../derivations/cam9/calc/go.cpp)|入口域排除|40|—|[逐层](../derivations/cam9/calc/max40.out)|
|<a id="calc-cam9-max40b"></a>[max40b](../derivations/cam9/calc/go.cpp)|入口域排除|40|—|[逐层](../derivations/cam9/calc/max40b.out)|
|<a id="calc-cam9-max39"></a>[max39](../derivations/cam9/calc/go.cpp)|入口域排除|39|—|[逐层](../derivations/cam9/calc/max39.out)|
|<a id="calc-cam9-max38"></a>[max38](../derivations/cam9/calc/go.cpp)|入口域排除|38|—|[逐层](../derivations/cam9/calc/max38.out)|
|<a id="calc-cam9-max37"></a>[max37](../derivations/cam9/calc/go.cpp)|入口域排除|37|—|[逐层](../derivations/cam9/calc/max37.out)|
|<a id="calc-cam9-max35"></a>[max35](../derivations/cam9/calc/go.cpp)|入口域排除|35|—|[逐层](../derivations/cam9/calc/max35.out)|

<a id="group-casement6"></a>
## casement6

[清单](../packages/casement6.json) · [证明](../derivations/casement6/README.md) · [历史数表](../derivations/casement6/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-casement6-awake"></a>[awake](../derivations/casement6/checks/awake.cpp)|带警报的投影|125|[linchpin6/sead](#calc-linchpin6-sead)|[逐层](../derivations/casement6/checks/awake.out)|
|<a id="calc-casement6-night"></a>[night](../derivations/casement6/checks/night.cpp)|带警报的投影|129|[linchpin6/wharves](#calc-linchpin6-wharves)|[逐层](../derivations/casement6/checks/night.out)|

<a id="group-derrick7"></a>
## derrick7

[清单](../packages/derrick7.json) · [证明](../derivations/derrick7/README.md) · [历史数表](../derivations/derrick7/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-derrick7-doora"></a>[doorA](../derivations/derrick7/checks/doorA.cpp)|局部截止|37|—|[逐层](../derivations/derrick7/checks/doorA.out)|
|<a id="calc-derrick7-doorn"></a>[doorN](../derivations/derrick7/checks/doorN.cpp)|局部截止|11|—|[逐层](../derivations/derrick7/checks/doorN.out)|
|<a id="calc-derrick7-doorw"></a>[doorW](../derivations/derrick7/checks/doorW.cpp)|局部截止|37|—|[逐层](../derivations/derrick7/checks/doorW.out)|
|<a id="calc-derrick7-fresh"></a>[fresh](../derivations/derrick7/checks/fresh.cpp)|局部截止|63|—|[逐层](../derivations/derrick7/checks/fresh.out)|
|<a id="calc-derrick7-phasea"></a>[phaseA](../derivations/derrick7/checks/phaseA.cpp)|带警报的投影|89|[primeA](#calc-derrick7-primea)|[逐层](../derivations/derrick7/checks/phaseA.out)|
|<a id="calc-derrick7-phasew"></a>[phaseW](../derivations/derrick7/checks/phaseW.cpp)|带警报的投影|89|[primeW](#calc-derrick7-primew)|[逐层](../derivations/derrick7/checks/phaseW.out)|
|<a id="calc-derrick7-pivota"></a>[pivotA](../derivations/derrick7/checks/pivotA.cpp)|局部截止|89|[phaseA](#calc-derrick7-phasea)|[逐层](../derivations/derrick7/checks/pivotA.out)|
|<a id="calc-derrick7-pivotw"></a>[pivotW](../derivations/derrick7/checks/pivotW.cpp)|带警报的投影|89|[phaseW](#calc-derrick7-phasew)|[逐层](../derivations/derrick7/checks/pivotW.out)|
|<a id="calc-derrick7-primea"></a>[primeA](../derivations/derrick7/checks/primeA.cpp)|带警报的投影|89|—|[逐层](../derivations/derrick7/checks/primeA.out)|
|<a id="calc-derrick7-primew"></a>[primeW](../derivations/derrick7/checks/primeW.cpp)|带警报的投影|89|—|[逐层](../derivations/derrick7/checks/primeW.out)|
|<a id="calc-derrick7-shutter"></a>[shutter](../derivations/derrick7/checks/shutter.cpp)|局部截止|89|[pivotW](#calc-derrick7-pivotw)|[逐层](../derivations/derrick7/checks/shutter.out)|
|<a id="calc-derrick7-toucha"></a>[touchA](../derivations/derrick7/checks/touchA.cpp)|局部截止|43|—|[逐层](../derivations/derrick7/checks/touchA.out)|
|<a id="calc-derrick7-touchw"></a>[touchW](../derivations/derrick7/checks/touchW.cpp)|局部截止|44|—|[逐层](../derivations/derrick7/checks/touchW.out)|
|<a id="calc-derrick7-westa"></a>[westA](../derivations/derrick7/checks/westA.cpp)|局部截止|46|—|[逐层](../derivations/derrick7/checks/westA.out)|
|<a id="calc-derrick7-westn"></a>[westN](../derivations/derrick7/checks/westN.cpp)|局部截止|39|—|[逐层](../derivations/derrick7/checks/westN.out)|
|<a id="calc-derrick7-westw"></a>[westW](../derivations/derrick7/checks/westW.cpp)|局部截止|46|—|[逐层](../derivations/derrick7/checks/westW.out)|

<a id="group-harbor9"></a>
## harbor9

[清单](../packages/harbor9.json) · [证明](../derivations/harbor9/README.md) · [历史数表](../derivations/harbor9/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-harbor9-j7"></a>[j7](../derivations/harbor9/checks/j7.cpp)|局部截止|30|—|[逐层](../derivations/harbor9/checks/j7.out)|
|<a id="calc-harbor9-dispatch"></a>[dispatch](../derivations/harbor9/checks/dispatch.cpp)|局部截止|68|—|[逐层](../derivations/harbor9/checks/dispatch.out)|
|<a id="calc-harbor9-extend"></a>[extend](../derivations/harbor9/checks/extend.cpp)|局部截止|48|—|[逐层](../derivations/harbor9/checks/extend.out)|
|<a id="calc-harbor9-bridge"></a>[bridge](../derivations/harbor9/checks/bridge.cpp)|局部截止|37|—|[逐层](../derivations/harbor9/checks/bridge.out)|
|<a id="calc-harbor9-g1"></a>[g1](../derivations/harbor9/checks/g1.cpp)|局部截止|49|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g1.out)|
|<a id="calc-harbor9-g2"></a>[g2](../derivations/harbor9/checks/g2.cpp)|局部截止|47|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g2.out)|
|<a id="calc-harbor9-g3"></a>[g3](../derivations/harbor9/checks/g3.cpp)|局部截止|44|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g3.out)|
|<a id="calc-harbor9-g4"></a>[g4](../derivations/harbor9/checks/g4.cpp)|局部截止|40|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g4.out)|
|<a id="calc-harbor9-g5"></a>[g5](../derivations/harbor9/checks/g5.cpp)|局部截止|45|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g5.out)|
|<a id="calc-harbor9-g6"></a>[g6](../derivations/harbor9/checks/g6.cpp)|局部截止|46|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g6.out)|
|<a id="calc-harbor9-g7"></a>[g7](../derivations/harbor9/checks/g7.cpp)|局部截止|48|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g7.out)|
|<a id="calc-harbor9-g10"></a>[g10](../derivations/harbor9/checks/g10.cpp)|局部截止|41|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/g10.out)|
|<a id="calc-harbor9-uproof"></a>[uproof](../derivations/harbor9/checks/uproof.cpp)|局部截止|43|[harbor9/bridge](#calc-harbor9-bridge)|[逐层](../derivations/harbor9/checks/uproof.out)|
|<a id="calc-harbor9-car23"></a>[car23](../derivations/harbor9/checks/car23.cpp)|局部截止|23|—|[逐层](../derivations/harbor9/checks/car23.out)|
|<a id="calc-harbor9-car24"></a>[car24](../derivations/harbor9/checks/car24.cpp)|局部截止|24|—|[逐层](../derivations/harbor9/checks/car24.out)|
|<a id="calc-harbor9-car25"></a>[car25](../derivations/harbor9/checks/car25.cpp)|局部截止|25|—|[逐层](../derivations/harbor9/checks/car25.out)|
|<a id="calc-harbor9-car26"></a>[car26](../derivations/harbor9/checks/car26.cpp)|局部截止|26|—|[逐层](../derivations/harbor9/checks/car26.out)|
|<a id="calc-harbor9-car27"></a>[car27](../derivations/harbor9/checks/car27.cpp)|局部截止|27|—|[逐层](../derivations/harbor9/checks/car27.out)|
|<a id="calc-harbor9-fixcoldb"></a>[fixcoldb](../derivations/harbor9/checks/fixcoldb.cpp)|带警报的投影|78|—|[逐层](../derivations/harbor9/checks/fixcoldb.out)|
|<a id="calc-harbor9-cf1b"></a>[cf1b](../derivations/harbor9/checks/cf1b.cpp)|带警报的投影|78|[fixcoldb](#calc-harbor9-fixcoldb)|[逐层](../derivations/harbor9/checks/cf1b.out)|
|<a id="calc-harbor9-cf2b"></a>[cf2b](../derivations/harbor9/checks/cf2b.cpp)|局部截止|78|[cf1b](#calc-harbor9-cf1b)|[逐层](../derivations/harbor9/checks/cf2b.out)|
|<a id="calc-harbor9-rev22b"></a>[rev22b](../derivations/harbor9/checks/rev22b.cpp)|带警报的投影|56|[balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/harbor9/checks/rev22b.out)|
|<a id="calc-harbor9-hot22b"></a>[hot22b](../derivations/harbor9/checks/hot22b.cpp)|带警报的投影|56|[rev22b](#calc-harbor9-rev22b) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/harbor9/checks/hot22b.out)|
|<a id="calc-harbor9-hot22zb"></a>[hot22zb](../derivations/harbor9/checks/hot22zb.cpp)|带警报的投影|56|[hot22b](#calc-harbor9-hot22b) · [balcony9/coldI](#calc-balcony9-coldi)|[逐层](../derivations/harbor9/checks/hot22zb.out)|
|<a id="calc-harbor9-issue23"></a>[issue23](../derivations/harbor9/checks/issue23.cpp)|局部截止|55|[hot22zb](#calc-harbor9-hot22zb) · [harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/issue23.out)|
|<a id="calc-harbor9-claim23"></a>[claim23](../derivations/harbor9/checks/claim23.cpp)|局部截止|54|[harbor9/issue23](#calc-harbor9-issue23)|[逐层](../derivations/harbor9/checks/claim23.out)|
|<a id="calc-harbor9-tray23"></a>[tray23](../derivations/harbor9/checks/tray23.cpp)|局部截止|23|—|[逐层](../derivations/harbor9/checks/tray23.out)|
|<a id="calc-harbor9-tray24"></a>[tray24](../derivations/harbor9/checks/tray24.cpp)|局部截止|24|—|[逐层](../derivations/harbor9/checks/tray24.out)|
|<a id="calc-harbor9-tray25"></a>[tray25](../derivations/harbor9/checks/tray25.cpp)|局部截止|25|—|[逐层](../derivations/harbor9/checks/tray25.out)|
|<a id="calc-harbor9-tray26"></a>[tray26](../derivations/harbor9/checks/tray26.cpp)|局部截止|26|—|[逐层](../derivations/harbor9/checks/tray26.out)|
|<a id="calc-harbor9-wr"></a>[wR](../derivations/harbor9/checks/wR.cpp)|局部截止|54|—|[逐层](../derivations/harbor9/checks/wR.out)|
|<a id="calc-harbor9-w17a"></a>[w17a](../derivations/harbor9/checks/w17a.cpp)|局部截止|37|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/harbor9/checks/w17a.out)|
|<a id="calc-harbor9-w21a"></a>[w21a](../derivations/harbor9/checks/w21a.cpp)|局部截止|33|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/harbor9/checks/w21a.out)|
|<a id="calc-harbor9-w25"></a>[w25](../derivations/harbor9/checks/w25.cpp)|局部截止|29|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/harbor9/checks/w25.out)|
|<a id="calc-harbor9-w34"></a>[w34](../derivations/harbor9/checks/w34.cpp)|局部截止|20|[balcony9/coldR](#calc-balcony9-coldr)|[逐层](../derivations/harbor9/checks/w34.out)|
|<a id="calc-harbor9-born"></a>[born](../derivations/harbor9/checks/born.cpp)|局部截止|13|[harbor9/extend](#calc-harbor9-extend)|[逐层](../derivations/harbor9/checks/born.out)|
|<a id="calc-harbor9-bw25b"></a>[bw25b](../derivations/harbor9/checks/bw25b.cpp)|带警报的投影|53|[harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/bw25b.out)|
|<a id="calc-harbor9-cw25b"></a>[cw25b](../derivations/harbor9/checks/cw25b.cpp)|带警报的投影|53|[bw25b](#calc-harbor9-bw25b) · [harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/cw25b.out)|
|<a id="calc-harbor9-issue25"></a>[issue25](../derivations/harbor9/checks/issue25.cpp)|局部截止|53|[cw25b](#calc-harbor9-cw25b) · [harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/issue25.out)|
|<a id="calc-harbor9-bw28b"></a>[bw28b](../derivations/harbor9/checks/bw28b.cpp)|带警报的投影|50|[harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/bw28b.out)|
|<a id="calc-harbor9-cw28b"></a>[cw28b](../derivations/harbor9/checks/cw28b.cpp)|带警报的投影|50|[bw28b](#calc-harbor9-bw28b) · [harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/cw28b.out)|
|<a id="calc-harbor9-issue28"></a>[issue28](../derivations/harbor9/checks/issue28.cpp)|局部截止|50|[cw28b](#calc-harbor9-cw28b) · [harbor9/j7](#calc-harbor9-j7)|[逐层](../derivations/harbor9/checks/issue28.out)|
|<a id="calc-harbor9-claim28"></a>[claim28](../derivations/harbor9/checks/claim28.cpp)|局部截止|54|[harbor9/issue28](#calc-harbor9-issue28)|[逐层](../derivations/harbor9/checks/claim28.out)|
|<a id="calc-harbor9-bw31b"></a>[bw31b](../derivations/harbor9/checks/bw31b.cpp)|带警报的投影|47|[harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/bw31b.out)|
|<a id="calc-harbor9-cw31b"></a>[cw31b](../derivations/harbor9/checks/cw31b.cpp)|带警报的投影|47|[bw31b](#calc-harbor9-bw31b) · [harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/cw31b.out)|
|<a id="calc-harbor9-bw35b"></a>[bw35b](../derivations/harbor9/checks/bw35b.cpp)|带警报的投影|43|[harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/bw35b.out)|
|<a id="calc-harbor9-cw35b"></a>[cw35b](../derivations/harbor9/checks/cw35b.cpp)|带警报的投影|43|[bw35b](#calc-harbor9-bw35b) · [harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/cw35b.out)|
|<a id="calc-harbor9-bw40b"></a>[bw40b](../derivations/harbor9/checks/bw40b.cpp)|带警报的投影|38|[harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/bw40b.out)|
|<a id="calc-harbor9-cw40b"></a>[cw40b](../derivations/harbor9/checks/cw40b.cpp)|带警报的投影|38|[bw40b](#calc-harbor9-bw40b) · [harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/cw40b.out)|
|<a id="calc-harbor9-bw47b"></a>[bw47b](../derivations/harbor9/checks/bw47b.cpp)|带警报的投影|31|[harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/bw47b.out)|
|<a id="calc-harbor9-cw47b"></a>[cw47b](../derivations/harbor9/checks/cw47b.cpp)|带警报的投影|31|[bw47b](#calc-harbor9-bw47b) · [harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/cw47b.out)|
|<a id="calc-harbor9-issue47"></a>[issue47](../derivations/harbor9/checks/issue47.cpp)|局部截止|31|[cw47b](#calc-harbor9-cw47b) · [harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/issue47.out)|
|<a id="calc-harbor9-pc25arcb"></a>[pc25arcb](../derivations/harbor9/checks/pc25arcb.cpp)|带警报的投影|52|[harbor9/issue25](#calc-harbor9-issue25)|[逐层](../derivations/harbor9/checks/pc25arcb.out)|
|<a id="calc-harbor9-pc25xb"></a>[pc25xb](../derivations/harbor9/checks/pc25xb.cpp)|局部截止|52|[pc25arcb](#calc-harbor9-pc25arcb) · [harbor9/issue25](#calc-harbor9-issue25)|[逐层](../derivations/harbor9/checks/pc25xb.out)|
|<a id="calc-harbor9-car28"></a>[car28](../derivations/harbor9/checks/car28.cpp)|局部截止|28|—|[逐层](../derivations/harbor9/checks/car28.out)|
|<a id="calc-harbor9-extra39"></a>[extra39](../derivations/harbor9/checks/extra39.cpp)|局部截止|39|—|[逐层](../derivations/harbor9/checks/extra39.out)|
|<a id="calc-harbor9-extra46"></a>[extra46](../derivations/harbor9/checks/extra46.cpp)|局部截止|46|—|[逐层](../derivations/harbor9/checks/extra46.out)|
|<a id="calc-harbor9-sail31"></a>[sail31](../derivations/harbor9/checks/sail31.cpp)|局部截止|47|[cw31b](#calc-harbor9-cw31b) · [harbor9/extra39](#calc-harbor9-extra39)|[逐层](../derivations/harbor9/checks/sail31.out)|
|<a id="calc-harbor9-sail35"></a>[sail35](../derivations/harbor9/checks/sail35.cpp)|局部截止|43|[cw35b](#calc-harbor9-cw35b) · [harbor9/extra39](#calc-harbor9-extra39)|[逐层](../derivations/harbor9/checks/sail35.out)|
|<a id="calc-harbor9-take35"></a>[take35](../derivations/harbor9/checks/take35.cpp)|局部截止|54|[harbor9/sail35](#calc-harbor9-sail35)|[逐层](../derivations/harbor9/checks/take35.out)|
|<a id="calc-harbor9-slim40"></a>[slim40](../derivations/harbor9/checks/slim40.cpp)|局部截止|38|[cw40b](#calc-harbor9-cw40b) · [harbor9/dispatch](#calc-harbor9-dispatch)|[逐层](../derivations/harbor9/checks/slim40.out)|
|<a id="calc-harbor9-take40"></a>[take40](../derivations/harbor9/checks/take40.cpp)|局部截止|54|[harbor9/slim40](#calc-harbor9-slim40)|[逐层](../derivations/harbor9/checks/take40.out)|
|<a id="calc-harbor9-pc31ab"></a>[pc31ab](../derivations/harbor9/checks/pc31ab.cpp)|带警报的投影|53|[harbor9/sail31](#calc-harbor9-sail31)|[逐层](../derivations/harbor9/checks/pc31ab.out)|
|<a id="calc-harbor9-pc31qb"></a>[pc31qb](../derivations/harbor9/checks/pc31qb.cpp)|局部截止|53|[pc31ab](#calc-harbor9-pc31ab) · [harbor9/sail31](#calc-harbor9-sail31)|[逐层](../derivations/harbor9/checks/pc31qb.out)|

<a id="group-harp11"></a>
## harp11

[清单](../packages/harp11.json) · [证明](../derivations/harp11/README.md) · [历史数表](../derivations/harp11/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-harp11-s0"></a>[S0](../derivations/harp11/proof/S0.cpp)|带警报的投影|128|—|[逐层](../derivations/harp11/proof/S0.out)|
|<a id="calc-harp11-s1"></a>[S1](../derivations/harp11/proof/S1.cpp)|带警报的投影|128|[S0](#calc-harp11-s0)|[逐层](../derivations/harp11/proof/S1.out)|
|<a id="calc-harp11-s2"></a>[S2](../derivations/harp11/proof/S2.cpp)|带警报的投影|128|[S1](#calc-harp11-s1)|[逐层](../derivations/harp11/proof/S2.out)|
|<a id="calc-harp11-s3"></a>[S3](../derivations/harp11/proof/S3.cpp)|局部截止|128|[S2](#calc-harp11-s2)|[逐层](../derivations/harp11/proof/S3.out)|
|<a id="calc-harp11-b0"></a>[B0](../derivations/harp11/proof/B0.cpp)|局部截止|102|—|[逐层](../derivations/harp11/proof/B0.out)|
|<a id="calc-harp11-xa"></a>[XA](../derivations/harp11/proof/XA.cpp)|局部截止|109|—|[逐层](../derivations/harp11/proof/XA.out)|
|<a id="calc-harp11-xb"></a>[XB](../derivations/harp11/proof/XB.cpp)|局部截止|83|—|[逐层](../derivations/harp11/proof/XB.out)|
|<a id="calc-harp11-h0"></a>[H0](../derivations/harp11/proof/H0.cpp)|局部截止|77|[harp11/XA](#calc-harp11-xa)|[逐层](../derivations/harp11/proof/H0.out)|
|<a id="calc-harp11-h1"></a>[H1](../derivations/harp11/proof/H1.cpp)|局部截止|71|[harp11/XA](#calc-harp11-xa)|[逐层](../derivations/harp11/proof/H1.out)|
|<a id="calc-harp11-h2"></a>[H2](../derivations/harp11/proof/H2.cpp)|局部截止|65|[harp11/XA](#calc-harp11-xa)|[逐层](../derivations/harp11/proof/H2.out)|
|<a id="calc-harp11-hb"></a>[HB](../derivations/harp11/proof/HB.cpp)|局部截止|49|[harp11/XB](#calc-harp11-xb)|[逐层](../derivations/harp11/proof/HB.out)|

<a id="group-iris1"></a>
## iris1

[清单](../packages/iris1.json) · [证明](../derivations/iris1/README.md) · [历史数表](../derivations/iris1/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-iris1-before0"></a>[before0](../derivations/iris1/runs/before0.cc)|反向提议|79|—|[逐层](../derivations/iris1/runs/before0.out)|
|<a id="calc-iris1-after0"></a>[after0](../derivations/iris1/runs/after0.cc)|全边审核|79|[before0](#calc-iris1-before0)|[逐层](../derivations/iris1/runs/after0.out)|
|<a id="calc-iris1-before1"></a>[before1](../derivations/iris1/runs/before1.cc)|反向提议|79|[after0](#calc-iris1-after0)|[逐层](../derivations/iris1/runs/before1.out)|
|<a id="calc-iris1-after1"></a>[after1](../derivations/iris1/runs/after1.cc)|全边审核|79|[after0](#calc-iris1-after0) · [before1](#calc-iris1-before1)|[逐层](../derivations/iris1/runs/after1.out)|
|<a id="calc-iris1-before2"></a>[before2](../derivations/iris1/runs/before2.cc)|反向提议|79|[after1](#calc-iris1-after1)|[逐层](../derivations/iris1/runs/before2.out)|
|<a id="calc-iris1-after2"></a>[after2](../derivations/iris1/runs/after2.cc)|全边审核|79|[after1](#calc-iris1-after1) · [before2](#calc-iris1-before2)|[逐层](../derivations/iris1/runs/after2.out)|
|<a id="calc-iris1-before3"></a>[before3](../derivations/iris1/runs/before3.cc)|反向提议|79|[after2](#calc-iris1-after2)|[逐层](../derivations/iris1/runs/before3.out)|
|<a id="calc-iris1-after3"></a>[after3](../derivations/iris1/runs/after3.cc)|全边审核|79|[after2](#calc-iris1-after2) · [before3](#calc-iris1-before3)|[逐层](../derivations/iris1/runs/after3.out)|
|<a id="calc-iris1-before4"></a>[before4](../derivations/iris1/runs/before4.cc)|反向提议|79|[after3](#calc-iris1-after3)|[逐层](../derivations/iris1/runs/before4.out)|
|<a id="calc-iris1-after4"></a>[after4](../derivations/iris1/runs/after4.cc)|全边审核|79|[after3](#calc-iris1-after3) · [before4](#calc-iris1-before4)|[逐层](../derivations/iris1/runs/after4.out)|
|<a id="calc-iris1-before5"></a>[before5](../derivations/iris1/runs/before5.cc)|反向提议|79|[after4](#calc-iris1-after4)|[逐层](../derivations/iris1/runs/before5.out)|
|<a id="calc-iris1-after5"></a>[after5](../derivations/iris1/runs/after5.cc)|全边审核|79|[after4](#calc-iris1-after4) · [before5](#calc-iris1-before5)|[逐层](../derivations/iris1/runs/after5.out)|
|<a id="calc-iris1-before6"></a>[before6](../derivations/iris1/runs/before6.cc)|反向提议|79|[after5](#calc-iris1-after5)|[逐层](../derivations/iris1/runs/before6.out)|
|<a id="calc-iris1-after6"></a>[after6](../derivations/iris1/runs/after6.cc)|全边审核|79|[after5](#calc-iris1-after5) · [before6](#calc-iris1-before6)|[逐层](../derivations/iris1/runs/after6.out)|
|<a id="calc-iris1-before7"></a>[before7](../derivations/iris1/runs/before7.cc)|反向提议|79|[after6](#calc-iris1-after6)|[逐层](../derivations/iris1/runs/before7.out)|
|<a id="calc-iris1-after7"></a>[after7](../derivations/iris1/runs/after7.cc)|全边审核|79|[after6](#calc-iris1-after6) · [before7](#calc-iris1-before7)|[逐层](../derivations/iris1/runs/after7.out)|
|<a id="calc-iris1-before8"></a>[before8](../derivations/iris1/runs/before8.cc)|反向提议|79|[after7](#calc-iris1-after7)|[逐层](../derivations/iris1/runs/before8.out)|
|<a id="calc-iris1-after8"></a>[after8](../derivations/iris1/runs/after8.cc)|全边审核|79|[after7](#calc-iris1-after7) · [before8](#calc-iris1-before8)|[逐层](../derivations/iris1/runs/after8.out)|
|<a id="calc-iris1-before9"></a>[before9](../derivations/iris1/runs/before9.cc)|反向提议|79|[after8](#calc-iris1-after8)|[逐层](../derivations/iris1/runs/before9.out)|
|<a id="calc-iris1-after9"></a>[after9](../derivations/iris1/runs/after9.cc)|全边审核|79|[after8](#calc-iris1-after8) · [before9](#calc-iris1-before9)|[逐层](../derivations/iris1/runs/after9.out)|
|<a id="calc-iris1-before10"></a>[before10](../derivations/iris1/runs/before10.cc)|反向提议|79|[after9](#calc-iris1-after9)|[逐层](../derivations/iris1/runs/before10.out)|
|<a id="calc-iris1-after10"></a>[after10](../derivations/iris1/runs/after10.cc)|全边审核|79|[after9](#calc-iris1-after9) · [before10](#calc-iris1-before10)|[逐层](../derivations/iris1/runs/after10.out)|
|<a id="calc-iris1-before11"></a>[before11](../derivations/iris1/runs/before11.cc)|反向提议|79|[after10](#calc-iris1-after10)|[逐层](../derivations/iris1/runs/before11.out)|
|<a id="calc-iris1-after11"></a>[after11](../derivations/iris1/runs/after11.cc)|全边审核|79|[after10](#calc-iris1-after10) · [before11](#calc-iris1-before11)|[逐层](../derivations/iris1/runs/after11.out)|
|<a id="calc-iris1-before12"></a>[before12](../derivations/iris1/runs/before12.cc)|反向提议|79|[after11](#calc-iris1-after11)|[逐层](../derivations/iris1/runs/before12.out)|
|<a id="calc-iris1-after12"></a>[after12](../derivations/iris1/runs/after12.cc)|全边审核|79|[after11](#calc-iris1-after11) · [before12](#calc-iris1-before12)|[逐层](../derivations/iris1/runs/after12.out)|
|<a id="calc-iris1-before13"></a>[before13](../derivations/iris1/runs/before13.cc)|反向提议|79|[after12](#calc-iris1-after12)|[逐层](../derivations/iris1/runs/before13.out)|
|<a id="calc-iris1-after13"></a>[after13](../derivations/iris1/runs/after13.cc)|全边审核|79|[after12](#calc-iris1-after12) · [before13](#calc-iris1-before13)|[逐层](../derivations/iris1/runs/after13.out)|

<a id="group-linchpin6"></a>
## linchpin6

[清单](../packages/linchpin6.json) · [证明](../derivations/linchpin6/README.md) · [历史数表](../derivations/linchpin6/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-linchpin6-ascent"></a>[ascent](../derivations/linchpin6/checks/ascent.cpp)|带警报的投影|122|[sead](#calc-linchpin6-sead)|[逐层](../derivations/linchpin6/checks/ascent.out)|
|<a id="calc-linchpin6-sead"></a>[sead](../derivations/linchpin6/checks/sead.cpp)|带警报的投影|129|[waved](#calc-linchpin6-waved)|[逐层](../derivations/linchpin6/checks/sead.out)|
|<a id="calc-linchpin6-stonea"></a>[stoneA](../derivations/linchpin6/checks/stoneA.cpp)|局部截止|119|[ascent](#calc-linchpin6-ascent)|[逐层](../derivations/linchpin6/checks/stoneA.out)|
|<a id="calc-linchpin6-stonew"></a>[stoneW](../derivations/linchpin6/checks/stoneW.cpp)|局部截止|123|[wharves](#calc-linchpin6-wharves)|[逐层](../derivations/linchpin6/checks/stoneW.out)|
|<a id="calc-linchpin6-tind"></a>[tind](../derivations/linchpin6/checks/tind.cpp)|带警报的投影|129|—|[逐层](../derivations/linchpin6/checks/tind.out)|
|<a id="calc-linchpin6-tinh"></a>[tinh](../derivations/linchpin6/checks/tinh.cpp)|带警报的投影|78|—|[逐层](../derivations/linchpin6/checks/tinh.out)|
|<a id="calc-linchpin6-tinl"></a>[tinl](../derivations/linchpin6/checks/tinl.cpp)|局部截止|103|—|[逐层](../derivations/linchpin6/checks/tinl.out)|
|<a id="calc-linchpin6-waved"></a>[waved](../derivations/linchpin6/checks/waved.cpp)|带警报的投影|129|[tind](#calc-linchpin6-tind)|[逐层](../derivations/linchpin6/checks/waved.out)|
|<a id="calc-linchpin6-waveh"></a>[waveh](../derivations/linchpin6/checks/waveh.cpp)|局部截止|78|[tinh](#calc-linchpin6-tinh)|[逐层](../derivations/linchpin6/checks/waveh.out)|
|<a id="calc-linchpin6-west"></a>[west](../derivations/linchpin6/checks/west.cpp)|局部截止|60|—|[逐层](../derivations/linchpin6/checks/west.out)|
|<a id="calc-linchpin6-wharves"></a>[wharves](../derivations/linchpin6/checks/wharves.cpp)|带警报的投影|129|[sead](#calc-linchpin6-sead)|[逐层](../derivations/linchpin6/checks/wharves.out)|

<a id="group-mull"></a>
## mull

[清单](../packages/mull.json) · [证明](../derivations/mull/README.md) · [历史数表](../derivations/mull/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-mull-hot"></a>[hot](../derivations/mull/checks/hot.cpp)|登记排除|46|—|[逐层](../derivations/mull/checks/hot.pass)|
|<a id="calc-mull-pure15"></a>[pure15](../derivations/mull/checks/pure15.cpp)|登记排除|46|—|[逐层](../derivations/mull/checks/pure15.pass)|
|<a id="calc-mull-pure23"></a>[pure23](../derivations/mull/checks/pure23.cpp)|登记排除|46|—|[逐层](../derivations/mull/checks/pure23.pass)|
|<a id="calc-mull-gap6"></a>[gap6](../derivations/mull/checks/gap6.cpp)|登记排除|46|—|[逐层](../derivations/mull/checks/gap6.pass)|
|<a id="calc-mull-positive"></a>[positive](../derivations/mull/checks/positive.cpp)|正对照|53|—|[逐层](../derivations/mull/checks/positive.pass)|

<a id="group-needle12a"></a>
## needle12a

[清单](../packages/needle12a.json) · [证明](../derivations/needle12a/README.md) · [历史数表](../derivations/needle12a/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-needle12a-a01"></a>[a01](../derivations/needle12a/checks/a01.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/a01.out)|
|<a id="calc-needle12a-a07"></a>[a07](../derivations/needle12a/checks/a07.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/a07.out)|
|<a id="calc-needle12a-a10"></a>[a10](../derivations/needle12a/checks/a10.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/a10.out)|
|<a id="calc-needle12a-a12"></a>[a12](../derivations/needle12a/checks/a12.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/a12.out)|
|<a id="calc-needle12a-a15"></a>[a15](../derivations/needle12a/checks/a15.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/a15.out)|
|<a id="calc-needle12a-a19"></a>[a19](../derivations/needle12a/checks/a19.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/a19.out)|
|<a id="calc-needle12a-alarm"></a>[alarm](../derivations/needle12a/checks/alarm.cpp)|局部截止|68|—|[逐层](../derivations/needle12a/checks/alarm.out)|
|<a id="calc-needle12a-c01"></a>[c01](../derivations/needle12a/checks/c01.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c01.out)|
|<a id="calc-needle12a-c05"></a>[c05](../derivations/needle12a/checks/c05.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c05.out)|
|<a id="calc-needle12a-c08"></a>[c08](../derivations/needle12a/checks/c08.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c08.out)|
|<a id="calc-needle12a-c11"></a>[c11](../derivations/needle12a/checks/c11.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c11.out)|
|<a id="calc-needle12a-c14"></a>[c14](../derivations/needle12a/checks/c14.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c14.out)|
|<a id="calc-needle12a-c16"></a>[c16](../derivations/needle12a/checks/c16.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c16.out)|
|<a id="calc-needle12a-c19"></a>[c19](../derivations/needle12a/checks/c19.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c19.out)|
|<a id="calc-needle12a-c22"></a>[c22](../derivations/needle12a/checks/c22.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/c22.out)|
|<a id="calc-needle12a-leaning"></a>[leaning](../derivations/needle12a/checks/leaning.cpp)|局部截止|65|—|[逐层](../derivations/needle12a/checks/leaning.out)|
|<a id="calc-needle12a-n01"></a>[n01](../derivations/needle12a/checks/n01.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/n01.out)|
|<a id="calc-needle12a-n10"></a>[n10](../derivations/needle12a/checks/n10.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/n10.out)|
|<a id="calc-needle12a-n13"></a>[n13](../derivations/needle12a/checks/n13.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/n13.out)|
|<a id="calc-needle12a-n16"></a>[n16](../derivations/needle12a/checks/n16.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/n16.out)|
|<a id="calc-needle12a-n19"></a>[n19](../derivations/needle12a/checks/n19.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/n19.out)|
|<a id="calc-needle12a-n22"></a>[n22](../derivations/needle12a/checks/n22.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/n22.out)|
|<a id="calc-needle12a-purse"></a>[purse](../derivations/needle12a/checks/purse.cpp)|局部截止|60|—|[逐层](../derivations/needle12a/checks/purse.out)|
|<a id="calc-needle12a-ridgeage"></a>[ridgeAge](../derivations/needle12a/checks/ridgeAge.cpp)|局部截止|35|—|[逐层](../derivations/needle12a/checks/ridgeAge.out)|
|<a id="calc-needle12a-ridgeempty"></a>[ridgeEmpty](../derivations/needle12a/checks/ridgeEmpty.cpp)|局部截止|36|—|[逐层](../derivations/needle12a/checks/ridgeEmpty.out)|
|<a id="calc-needle12a-ridgefresh"></a>[ridgeFresh](../derivations/needle12a/checks/ridgeFresh.cpp)|局部截止|35|—|[逐层](../derivations/needle12a/checks/ridgeFresh.out)|
|<a id="calc-needle12a-ridgeq"></a>[ridgeQ](../derivations/needle12a/checks/ridgeQ.cpp)|局部截止|37|—|[逐层](../derivations/needle12a/checks/ridgeQ.out)|
|<a id="calc-needle12a-shadow"></a>[shadow](../derivations/needle12a/checks/shadow.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/shadow.out)|
|<a id="calc-needle12a-shaft1"></a>[shaft1](../derivations/needle12a/checks/shaft1.cpp)|局部截止|61|—|[逐层](../derivations/needle12a/checks/shaft1.out)|
|<a id="calc-needle12a-shaft3"></a>[shaft3](../derivations/needle12a/checks/shaft3.cpp)|局部截止|63|—|[逐层](../derivations/needle12a/checks/shaft3.out)|
|<a id="calc-needle12a-shaft5"></a>[shaft5](../derivations/needle12a/checks/shaft5.cpp)|局部截止|64|—|[逐层](../derivations/needle12a/checks/shaft5.out)|
|<a id="calc-needle12a-shaft6"></a>[shaft6](../derivations/needle12a/checks/shaft6.cpp)|局部截止|65|—|[逐层](../derivations/needle12a/checks/shaft6.out)|
|<a id="calc-needle12a-shaft7"></a>[shaft7](../derivations/needle12a/checks/shaft7.cpp)|局部截止|66|—|[逐层](../derivations/needle12a/checks/shaft7.out)|
|<a id="calc-needle12a-shaft8"></a>[shaft8](../derivations/needle12a/checks/shaft8.cpp)|局部截止|67|—|[逐层](../derivations/needle12a/checks/shaft8.out)|
|<a id="calc-needle12a-shaft9"></a>[shaft9](../derivations/needle12a/checks/shaft9.cpp)|局部截止|69|—|[逐层](../derivations/needle12a/checks/shaft9.out)|
|<a id="calc-needle12a-stale"></a>[stale](../derivations/needle12a/checks/stale.cpp)|局部截止|69|—|[逐层](../derivations/needle12a/checks/stale.out)|
|<a id="calc-needle12a-u01"></a>[u01](../derivations/needle12a/checks/u01.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/u01.out)|
|<a id="calc-needle12a-u07"></a>[u07](../derivations/needle12a/checks/u07.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/u07.out)|
|<a id="calc-needle12a-u10"></a>[u10](../derivations/needle12a/checks/u10.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/u10.out)|
|<a id="calc-needle12a-u12"></a>[u12](../derivations/needle12a/checks/u12.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/u12.out)|
|<a id="calc-needle12a-u15"></a>[u15](../derivations/needle12a/checks/u15.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/u15.out)|
|<a id="calc-needle12a-u19"></a>[u19](../derivations/needle12a/checks/u19.cpp)|局部截止|71|—|[逐层](../derivations/needle12a/checks/u19.out)|

<a id="group-oriel12"></a>
## oriel12

[清单](../packages/oriel12.json) · [证明](../derivations/oriel12/README.md) · [历史数表](../derivations/oriel12/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-oriel12-a12to18"></a>[a12to18](../derivations/oriel12/audit/a12to18.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/a12to18.out)|
|<a id="calc-oriel12-a19to28"></a>[a19to28](../derivations/oriel12/audit/a19to28.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/a19to28.out)|
|<a id="calc-oriel12-a1to7"></a>[a1to7](../derivations/oriel12/audit/a1to7.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/a1to7.out)|
|<a id="calc-oriel12-a8to11"></a>[a8to11](../derivations/oriel12/audit/a8to11.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/a8to11.out)|
|<a id="calc-oriel12-arch"></a>[arch](../derivations/oriel12/audit/arch.cpp)|局部截止|29|—|[逐层](../derivations/oriel12/audit/arch.out)|
|<a id="calc-oriel12-archbare"></a>[archBare](../derivations/oriel12/audit/archBare.cpp)|局部截止|36|—|[逐层](../derivations/oriel12/audit/archBare.out)|
|<a id="calc-oriel12-archdiag"></a>[archDiag](../derivations/oriel12/audit/archDiag.cpp)|局部截止|36|—|[逐层](../derivations/oriel12/audit/archDiag.out)|
|<a id="calc-oriel12-archstock"></a>[archStock](../derivations/oriel12/audit/archStock.cpp)|局部截止|36|—|[逐层](../derivations/oriel12/audit/archStock.out)|
|<a id="calc-oriel12-archup"></a>[archUp](../derivations/oriel12/audit/archUp.cpp)|局部截止|36|—|[逐层](../derivations/oriel12/audit/archUp.out)|
|<a id="calc-oriel12-bank"></a>[bank](../derivations/oriel12/audit/bank.cpp)|局部截止|58|—|[逐层](../derivations/oriel12/audit/bank.out)|
|<a id="calc-oriel12-c12to14"></a>[c12to14](../derivations/oriel12/audit/c12to14.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c12to14.out)|
|<a id="calc-oriel12-c15to16"></a>[c15to16](../derivations/oriel12/audit/c15to16.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c15to16.out)|
|<a id="calc-oriel12-c17to18"></a>[c17to18](../derivations/oriel12/audit/c17to18.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c17to18.out)|
|<a id="calc-oriel12-c19to20"></a>[c19to20](../derivations/oriel12/audit/c19to20.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c19to20.out)|
|<a id="calc-oriel12-c1to5"></a>[c1to5](../derivations/oriel12/audit/c1to5.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c1to5.out)|
|<a id="calc-oriel12-c21to23"></a>[c21to23](../derivations/oriel12/audit/c21to23.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c21to23.out)|
|<a id="calc-oriel12-c24to28"></a>[c24to28](../derivations/oriel12/audit/c24to28.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c24to28.out)|
|<a id="calc-oriel12-c6to8"></a>[c6to8](../derivations/oriel12/audit/c6to8.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c6to8.out)|
|<a id="calc-oriel12-c9to11"></a>[c9to11](../derivations/oriel12/audit/c9to11.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/c9to11.out)|
|<a id="calc-oriel12-drift"></a>[drift](../derivations/oriel12/audit/drift.cpp)|局部截止|61|—|[逐层](../derivations/oriel12/audit/drift.out)|
|<a id="calc-oriel12-melt"></a>[melt](../derivations/oriel12/audit/melt.cpp)|局部截止|29|—|[逐层](../derivations/oriel12/audit/melt.out)|
|<a id="calc-oriel12-n11to12"></a>[n11to12](../derivations/oriel12/audit/n11to12.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n11to12.out)|
|<a id="calc-oriel12-n13to14"></a>[n13to14](../derivations/oriel12/audit/n13to14.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n13to14.out)|
|<a id="calc-oriel12-n15to16"></a>[n15to16](../derivations/oriel12/audit/n15to16.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n15to16.out)|
|<a id="calc-oriel12-n17to17"></a>[n17to17](../derivations/oriel12/audit/n17to17.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n17to17.out)|
|<a id="calc-oriel12-n18to18"></a>[n18to18](../derivations/oriel12/audit/n18to18.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n18to18.out)|
|<a id="calc-oriel12-n19to19"></a>[n19to19](../derivations/oriel12/audit/n19to19.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n19to19.out)|
|<a id="calc-oriel12-n1to6"></a>[n1to6](../derivations/oriel12/audit/n1to6.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n1to6.out)|
|<a id="calc-oriel12-n20to20"></a>[n20to20](../derivations/oriel12/audit/n20to20.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n20to20.out)|
|<a id="calc-oriel12-n21to21"></a>[n21to21](../derivations/oriel12/audit/n21to21.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n21to21.out)|
|<a id="calc-oriel12-n22to24"></a>[n22to24](../derivations/oriel12/audit/n22to24.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n22to24.out)|
|<a id="calc-oriel12-n25to26"></a>[n25to26](../derivations/oriel12/audit/n25to26.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n25to26.out)|
|<a id="calc-oriel12-n27to28"></a>[n27to28](../derivations/oriel12/audit/n27to28.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n27to28.out)|
|<a id="calc-oriel12-n7to10"></a>[n7to10](../derivations/oriel12/audit/n7to10.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/n7to10.out)|
|<a id="calc-oriel12-permit"></a>[permit](../derivations/oriel12/audit/permit.cpp)|局部截止|61|—|[逐层](../derivations/oriel12/audit/permit.out)|
|<a id="calc-oriel12-ray"></a>[ray](../derivations/oriel12/audit/ray.cpp)|局部截止|57|—|[逐层](../derivations/oriel12/audit/ray.out)|
|<a id="calc-oriel12-ray2"></a>[ray2](../derivations/oriel12/audit/ray2.cpp)|局部截止|58|—|[逐层](../derivations/oriel12/audit/ray2.out)|
|<a id="calc-oriel12-ray5"></a>[ray5](../derivations/oriel12/audit/ray5.cpp)|局部截止|59|—|[逐层](../derivations/oriel12/audit/ray5.out)|
|<a id="calc-oriel12-ray8"></a>[ray8](../derivations/oriel12/audit/ray8.cpp)|局部截止|60|—|[逐层](../derivations/oriel12/audit/ray8.out)|
|<a id="calc-oriel12-spent"></a>[spent](../derivations/oriel12/audit/spent.cpp)|局部截止|61|—|[逐层](../derivations/oriel12/audit/spent.out)|
|<a id="calc-oriel12-u12to18"></a>[u12to18](../derivations/oriel12/audit/u12to18.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/u12to18.out)|
|<a id="calc-oriel12-u19to28"></a>[u19to28](../derivations/oriel12/audit/u19to28.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/u19to28.out)|
|<a id="calc-oriel12-u1to7"></a>[u1to7](../derivations/oriel12/audit/u1to7.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/u1to7.out)|
|<a id="calc-oriel12-u8to11"></a>[u8to11](../derivations/oriel12/audit/u8to11.cpp)|局部截止|62|—|[逐层](../derivations/oriel12/audit/u8to11.out)|

<a id="group-ramp8"></a>
## ramp8

[清单](../packages/ramp8.json) · [证明](../derivations/ramp8/README.md) · [历史数表](../derivations/ramp8/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-ramp8-banka"></a>[bankA](../derivations/ramp8/audit/bankA.cpp)|带警报的投影|81|[stoneA](#calc-ramp8-stonea)|[逐层](../derivations/ramp8/audit/bankA.out)|
|<a id="calc-ramp8-bridgea"></a>[bridgeA](../derivations/ramp8/audit/bridgeA.cpp)|局部截止|81|[bankA](#calc-ramp8-banka)|[逐层](../derivations/ramp8/audit/bridgeA.out)|
|<a id="calc-ramp8-bridgew"></a>[bridgeW](../derivations/ramp8/audit/bridgeW.cpp)|局部截止|81|[stoneW](#calc-ramp8-stonew)|[逐层](../derivations/ramp8/audit/bridgeW.out)|
|<a id="calc-ramp8-stonea"></a>[stoneA](../derivations/ramp8/audit/stoneA.cpp)|带警报的投影|81|—|[逐层](../derivations/ramp8/audit/stoneA.out)|
|<a id="calc-ramp8-stonen"></a>[stoneN](../derivations/ramp8/audit/stoneN.cpp)|局部截止|55|—|[逐层](../derivations/ramp8/audit/stoneN.out)|
|<a id="calc-ramp8-stonew"></a>[stoneW](../derivations/ramp8/audit/stoneW.cpp)|带警报的投影|81|—|[逐层](../derivations/ramp8/audit/stoneW.out)|

<a id="group-vernier11"></a>
## vernier11

[清单](../packages/vernier11.json) · [证明](../derivations/vernier11/README.md) · [历史数表](../derivations/vernier11/certificate.json)

|任务|职责|截止|接续数据|结果|
|---|---|---:|---|---|
|<a id="calc-vernier11-peg"></a>[peg](../derivations/vernier11/checks/peg.cpp)|带警报的投影|138|[bound](#calc-vernier11-bound)|[逐层](../derivations/vernier11/checks/peg.out)|
|<a id="calc-vernier11-attic"></a>[attic](../derivations/vernier11/checks/attic.cpp)|局部截止|138|[peg](#calc-vernier11-peg)|[逐层](../derivations/vernier11/checks/attic.out)|
|<a id="calc-vernier11-bound"></a>[bound](../derivations/vernier11/checks/bound.cpp)|带警报的投影|138|[apex](#calc-vernier11-apex)|[逐层](../derivations/vernier11/checks/bound.out)|
|<a id="calc-vernier11-apex"></a>[apex](../derivations/vernier11/checks/apex.cpp)|带警报的投影|138|[slope](#calc-vernier11-slope)|[逐层](../derivations/vernier11/checks/apex.out)|
|<a id="calc-vernier11-cam"></a>[cam](../derivations/vernier11/checks/cam.cpp)|带警报的投影|80|[port](#calc-vernier11-port) · [vernier11/ordered](#calc-vernier11-ordered)|[逐层](../derivations/vernier11/checks/cam.out)|
|<a id="calc-vernier11-last"></a>[last](../derivations/vernier11/checks/last.cpp)|局部截止|77|[cam](#calc-vernier11-cam) · [vernier11/ordered](#calc-vernier11-ordered)|[逐层](../derivations/vernier11/checks/last.out)|
|<a id="calc-vernier11-rare"></a>[rare](../derivations/vernier11/checks/rare.cpp)|局部截止|80|[cam](#calc-vernier11-cam) · [vernier11/ordered](#calc-vernier11-ordered)|[逐层](../derivations/vernier11/checks/rare.out)|
|<a id="calc-vernier11-slope"></a>[slope](../derivations/vernier11/checks/slope.cpp)|带警报的投影|138|[joist](#calc-vernier11-joist)|[逐层](../derivations/vernier11/checks/slope.out)|
|<a id="calc-vernier11-arc"></a>[arc](../derivations/vernier11/checks/arc.cpp)|带警报的投影|138|[minute](#calc-vernier11-minute)|[逐层](../derivations/vernier11/checks/arc.out)|
|<a id="calc-vernier11-joist"></a>[joist](../derivations/vernier11/checks/joist.cpp)|带警报的投影|138|[arc](#calc-vernier11-arc)|[逐层](../derivations/vernier11/checks/joist.out)|
|<a id="calc-vernier11-tablet"></a>[tablet](../derivations/vernier11/checks/tablet.cpp)|带警报的投影|138|[lift](#calc-vernier11-lift)|[逐层](../derivations/vernier11/checks/tablet.out)|
|<a id="calc-vernier11-minute"></a>[minute](../derivations/vernier11/checks/minute.cpp)|带警报的投影|138|[tablet](#calc-vernier11-tablet)|[逐层](../derivations/vernier11/checks/minute.out)|
|<a id="calc-vernier11-ordered"></a>[ordered](../derivations/vernier11/checks/ordered.cpp)|局部截止|67|—|[逐层](../derivations/vernier11/checks/ordered.out)|
|<a id="calc-vernier11-root"></a>[root](../derivations/vernier11/checks/root.cpp)|带警报的投影|138|—|[逐层](../derivations/vernier11/checks/root.out)|
|<a id="calc-vernier11-reach"></a>[reach](../derivations/vernier11/checks/reach.cpp)|带警报的投影|138|[root](#calc-vernier11-root)|[逐层](../derivations/vernier11/checks/reach.out)|
|<a id="calc-vernier11-flank"></a>[flank](../derivations/vernier11/checks/flank.cpp)|带警报的投影|138|[reach](#calc-vernier11-reach)|[逐层](../derivations/vernier11/checks/flank.out)|
|<a id="calc-vernier11-slot"></a>[slot](../derivations/vernier11/checks/slot.cpp)|带警报的投影|138|[flank](#calc-vernier11-flank)|[逐层](../derivations/vernier11/checks/slot.out)|
|<a id="calc-vernier11-lift"></a>[lift](../derivations/vernier11/checks/lift.cpp)|带警报的投影|138|[slot](#calc-vernier11-slot)|[逐层](../derivations/vernier11/checks/lift.out)|
|<a id="calc-vernier11-newborn"></a>[newborn](../derivations/vernier11/checks/newborn.cpp)|局部截止|29|—|[逐层](../derivations/vernier11/checks/newborn.out)|
|<a id="calc-vernier11-early"></a>[early](../derivations/vernier11/checks/early.cpp)|局部截止|85|[vernier11/ordered](#calc-vernier11-ordered)|[逐层](../derivations/vernier11/checks/early.out)|
|<a id="calc-vernier11-again"></a>[again](../derivations/vernier11/checks/again.cpp)|局部截止|59|[harp11/XB](#calc-harp11-xb)|[逐层](../derivations/vernier11/checks/again.out)|
|<a id="calc-vernier11-late"></a>[late](../derivations/vernier11/checks/late.cpp)|局部截止|70|[harp11/XA](#calc-harp11-xa)|[逐层](../derivations/vernier11/checks/late.out)|
|<a id="calc-vernier11-port"></a>[port](../derivations/vernier11/checks/port.cpp)|带警报的投影|80|[vernier11/ordered](#calc-vernier11-ordered)|[逐层](../derivations/vernier11/checks/port.out)|
|<a id="calc-vernier11-rebate"></a>[rebate](../derivations/vernier11/checks/rebate.cpp)|局部截止|112|—|[逐层](../derivations/vernier11/checks/rebate.out)|
|<a id="calc-vernier11-unfolded"></a>[unfolded](../derivations/vernier11/checks/unfolded.cpp)|局部截止|112|—|[逐层](../derivations/vernier11/checks/unfolded.out)|
