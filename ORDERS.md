# 四种时间边界顺序的 Lean 核查

[MWZ.SyncedPast.complete](Lean/MWZ/SyncedPastBridge.lean) 已把共用同一早时下限的 BD 复轮廓与下述五种读数接在一起。对于复轮廓，先在固定共同末时和正倾角下同步撤去多顶点早时下限，之后撤倾角，再取晚时有限部。路径 04 联动的是早、晚两端。两种联动的区别见[共同早时证明](SYNCED.md)。

原有 [MWZ.CommonOrder.results](Lean/MWZ/CommonOrderReadings.lean) 用 `Route` 对应下表四行，另有 `.bd` 表示固定共同观测面，先沿倾斜轮廓取过去无穷远，再撤去倾角，最后取晚时有限部。下文说明其中实轴部分用到的逐项证明。

实轴部分的入口为 `Lean/MWZ/OrdersComplete.lean` 的 `MWZ.Orders.completeMain D p g pot hg ha hl`。在原模型与原软极限的条件下，固定充分小的非零软动量，按指定的 SK 组合和有限部处理，A、B、C 三类信号各有同一读数，四条取极限路径都收敛到它。之后再取软动量领头项。`completeMain` 同时覆盖正的参数缩放，正文大参数结果沿用原定理的 `p.m < p.l` 条件。

## 四条路径

`OrdersCore.lean` 的 `Field` 接受阻尼参数和两个有符号的共形时间。记早时为 \(-T\)，晚时为 \(-r\)，其中 \(T,r>0\)。`Twice`、`Three` 都要求各次极限存在。`Proven` 还给出正阻尼下双端的联合极限。以下按操作先后排列，有限部始终连同既定减项一起计算。

| 路径 | 先做 | 其次 | 最后 | 入口 |
|---|---|---|---|---|
| 01 | 晚时 \(r\downarrow0\) | \(T\to\infty\) | \(\varepsilon\downarrow0\) | `lateFirst` |
| 02 | \(T\to\infty\) | 晚时 \(r\downarrow0\) | \(\varepsilon\downarrow0\) | `pastFirst` |
| 03 | \(T\to\infty\) | \(\varepsilon\downarrow0\) | 晚时 \(r\downarrow0\) | `switchBeforeLate` |
| 04 | 正阻尼下 \(T=1/r,\ r\downarrow0\) | \(\varepsilon\downarrow0\) |  | `joint`、`Proven.linked` |

`Orders.Four` 记录前三条、联合极限与第四条。第四条由 `diagonal_ends` 对真正的联合极限作复合。无独立阻尼的内层用 `Orders.Ends` 与 `OrdersLine.lean` 的 `Ribbon`，共同保证两种逐端顺序、联合极限和联动路径。固定外层时间时，内层先按原处方完成，随后再处理外层。

## 与主计算相接

`MWZ.Orders.complete` 的 `.orders.general` 是原来的 `General.Verified`，包括树图构造、有限窗恒等式及三个信号的软极限。以下表中模块均位于 `Lean/MWZ`。

| 计算对象 | 何处比较 | 四顺序相等的对象 |
|---|---|---|
| A 一般坍缩 | `OrdersMain.lean` 的 `.collapsed`、`OrdersA.lean` 的 `A.Inspection` | 同一守恒路径上，`A.fromTree` 到 `General.read`。`.diff` 覆盖 98 项中央差，`.restore` 恢复两端有限部，`.recovery` 与 `.protocol` 连接有序分割和边界。 |
| A 有序校正和参考值 | `OrdersOrdered.lean`、`OrdersFixedSK.lean`、`OrdersReference.lean` | 一般动量下保留 `Sector.live`，`.reference` 比较极限构型下实际双时间有序项与已平均的树图、约化后的 `Central.joint` 及扣除整数幂参考后的波形。两种硬端排序都适用，含端点比值 1。 |
| B 外部单软 | `OrdersB.lean` 的 `B.Inspection`、`OrdersSum.lean` 的 `B.complete` | 三种循环置换，(b)、(c) 两种连线、(d)、(e) 一起恢复 `GeneralB.sum` 的读数。每一层保持原 SK 求和，(d) 带对数减项。 |
| C 挤压 | `OrdersC.lean` 的 `C.Inspection`、`OrdersSum.lean` 的 `C.complete` | 三点真实守恒路径上的非导数项、梯度对和混合项的两种硬腿取向，恢复 `ExchangeGradient.integrated` 的读数。 |
| B 源积分与附录 B | `OrdersOuter.lean`、`OrdersWindowB.lean` | `.cut` 保持源窗口固定，使用 `OuterCut.finite` 的原外层积分。`.appendixB` 给出后续 `Selection.hardSum` 的独立双端，`sync_B` 在联动路径复原 `Selection.kernels`。 |
| 附录 C | `OrdersCHard.lean`、`OrdersCSlit.lean`、`OrdersCTilt.lean`、`OrdersCSignal.lean` | `.appendixC` 同时保留软端完整模式、软端有限部和硬端平均，`sync_C` 在联动路径复原 `AppendixC.kernels`。`Windowed.all_C` 也可单独作用于两类图。 |

## 有限窗与初始时刻平均

沿用 `Clock/AbelAverage.lean` 中
\[
D_\varepsilon(x)=(1+\varepsilon x)e^{-\varepsilon x},
\qquad w_\varepsilon(x)=\varepsilon^2 x e^{-\varepsilon x}.
\]
`OrdersAverage.lean` 的单次平均是
\[
D_\varepsilon(T) F(-T,-r)
+\int_r^T w_\varepsilon(x)F(-x,-r)\,dx .
\]
`mean_eq` 给出 \(T=1/r\) 时与 `SK.observation` 的精确相等。对两臂各有独立初时的图，`OrdersShared.lean` 用两次有限平均，保持两臂各自的初时积分变量和同一晚时。`diagonal_both` 逐窗等于 `Shared.simultaneous`。`OrdersPast`、`OrdersOpening`、`OrdersJunction`、`OrdersClosing`、`OrdersFlat` 分别处理早时因子、卷积和晚时边界，`OrdersMixedA` 按原来的组合处理移动硬端与参考端之差，最后回到 `OrdersA` 中有边界修正的有限窗表达式。

`OrdersTail.lean` 的 `Test.dom` 证明在 \(-1<t<0\)、\(0\le\varepsilon\le1\) 上
\[
\lVert W_\varepsilon(t)-W_1(t)\rVert
\le e^2 \lVert W_1(t)-W_2(t)\rVert .
\]
同一末时减项在此差中消去。`OrdersRule.lean` 的 `switched` 据此证明路径 03，`OrdersDirect.lean` 把该结论用于 B、C 的对数有限部。A 的多时间差另由 `OrdersDiff.lean` 处理。`OrdersInner.lean` 的 `Branches` 连接 (e)、(c) 的原 Wick 内线和计算用的源。

## 共用晚时的协作接口

`CommonBCExtra.lean` 证明 (c) 在有限共同末时引入的附加源所需的卷积读数、可积性、晚时界与延拓。`CommonVariants.lean` 的 `vanishE`、`vanishU`、`vanishG` 把 (e)、三点混合、三点梯度对的分层读数与同末时核的差写成 `CommonTransport.Vanish`，`CommonRayVariants.lean` 给出同末时核的 `rayE`、`rayU`、`rayG`。这些是共面综合定理调用的独立引理。`Orders.completeMain` 本身沿用原有内外层次。

## 复核

构建上述模块后，在与构建相同的 Lean、LEAN_PATH 环境运行 `python3 check-orders.py`。脚本先用正确结论逐项检查，再保持证明项不变修改目标。每个错误目标必须在对应行因类型不匹配被拒绝。脚本同时逐项检查主命题和关键中间定理的 `#print axioms`，只接受 `propext`、`Classical.choice`、`Quot.sound`。记录见[整包验证日志](evidence/synced-verification.log)。

本次在 Lean 4.36.0 下编译了 57 个 Orders 模块和 5 个共同末时协作模块，均使用 `-DwarningAsError=true`。审查了 27 个定理，20 项正确目标通过，20 项修改过的目标均因类型不匹配被拒绝。对照测试两侧都使用 `with_reducible exact`，核查的是现成证明能否直接给出指定命题。每个成功证明的公理检查使用 Lean 对实际定理的输出。
