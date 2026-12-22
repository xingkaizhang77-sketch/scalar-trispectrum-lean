# 外部单软四点和挤压三点的共同观测面

本文说明分步算法及其证明依赖。将各顶点早时下限统一到同一尺度的补证见[共同早时证明](../SYNCED.md)，适用范围和运行方式见[总入口](../README.md)。

## 结论与条件

以同一个负共形时刻 b 为软端、硬端和带时序内线的积分上限。固定充分小的非零软动量 q，先比较两条 SK 支路的 BD 复轮廓积分与实轴 Abel 积分，再比较共同观测面和原先逐层撤去晚时截断的结果。两种计算给出相同的软动量领头振荡波形。直接非导数项在固定 q 时有显式有限修正，已保留到取软极限。

沿用模型、微扰阶数和信号定义。B 使用 `GeneralB.Path`，由 `BDOrderBC.opened` 得三种循环标号的 `OpenLegs`。在这一开放条件下，各硬腿和所用对角线长度为正，带电流的内外频率满足严格不等式。C 使用 `ExchangeSqueezed.Moving`，硬模长极限为正。单条线的实轴识别使用 `Physical`、非零 α 及正模长，实际路径入口通过 `External.produce` 和背景方程提供相应数据。

## 从真实收缩到共同上限

- `CommonBCWick.lean` 的 `wickB` 以及 `CommonBCWickC.lean` 的 `wickC` 将同一有限时间窗上的 Wick 收缩送到共同上限的实际核。归一化与解析项扣除由 `strip_eq` 识别。B 保留三种循环、(b) 的单一路径和 (c) 的两种接法，以及 (d)、(e)。C 保留直接项、两项导数收缩和两个硬腿次序。
- `CommonBCFinite.lean`、`CommonBCExact.lean` 在 x≤b<0 时从真实 `lineAt` 得出 `at_b`、`reversed_limit` 和 `centered_eq`。软线的共同末时读数为原先的 `Triad.centered` 减去 `correction`。后者是重场齐次解乘以 b 至 0 的源差积分，再除以软端归一化。
- `CommonBCInner.lean` 保留晚于外时刻的两支源差。`CommonBCNested.lean` 的 `Prepared.eval` 在 (c) 的内层源里再保留两条分支各自的缺失积分。`CommonBCCurrent.lean` 的 `Reached.enter` 给出有限 b 时带电流的实轴有序极限。内层 Abel 参数与外层参数独立。先完成固定外点上的叶子积分，再处理带时序的内积分，最后处理外积分。

## 解析延拓与复轮廓

`CommonBCAnchored.lean` 的 `CommonRay.verified` 对 B(b,c) 的每一接法和外支路给出下列结果。

1. `interior` 使用实际两支相反倾斜的有序积分。先固定足够小的正倾角，再允许任意负 b。最内层混合线取 `CommonA.directLine` 的极限，带电流和软混合线随后共用末时 b。既证明固定复时间点的极限，也证明随截断移动的路径上由 `BDOrderBC.insert` 计算的极限。`CommonBCAnchorAll.lean` 用两个固定函数的线性组合将倾角选择与 b 分离。
2. `real`、`diff`、`unique` 将复解限制到 x≤b，恢复同一上限的 `commonCurrent`，并证明任何符合该实轴限制的整函数都等于显式 `native`。因此由 `Has` 选择的外核也被确定。`CommonBCAnchor.lean` 的 `clipped`、`anchor_edge` 分别验证有序积分在 x 前后的分段和撤去内层实轴阻尼的结果。
3. `curve` 给出包含完整雅可比的外层复路径积分。`physical` 将该积分在过去无穷远的值与固定 b 下先撤去实轴过去截断、再撤去 Abel 阻尼的值相等这一结论写成 `BDOrderBC.Rel`。三种循环、两种接法、两支之和以及 (d)、(e)、C 各项由 `CommonRayTotal.lean` 的 `curveB`、`curveC` 汇合。

## 晚时有限部与信号

`CommonBCRows.lean` 的 `currents`、`mixed` 包含外积分后共同上限与分层读数的比较，覆盖 B(b,c,e) 和 C 导数、混合项。`CommonBCTransport.lean` 的 `vanish` 将 (b,c) 的差分解为小系数乘以具有严格负指数界的核。上层处理外积分的各种退界次序时可复用此分解。

B(d) 和 C 非导数直接项保留同一有限部扣除。两支求和后，分层读数减去共同面读数的修正由 `CommonOuterLimit.lean` 的 `adjust` 给出。相应的 `offsetB`、`offsetC` 在归一化后随 q 趋零，见 `CommonOuterSignal.lean` 的 `offB`、`offC`。该文件的 `newB`、`newC` 比较带相位的波形，保留原信号中的复系数。内层积分使用上述嵌套次序，外层退界使用相应的有序极限定理。

## 复核

本版的[整包验证日志](synced-verification.log)包含[边界依赖检查](../Lean/BoundaryAudit.lean)、[共同早时检查](../Lean/SyncedPastAudit.lean)及相关反向测试。
