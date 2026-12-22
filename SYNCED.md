# 多顶点图共用早时截断

[总入口](Lean/MWZ/SyncedPastBridge.lean) 为 `MWZ.SyncedPast.complete`。本包合并 `v3-central-orders-integrated` 和共同早时补证，沿用模型、信号定义、动量路径和有限部减项。

## 结论

固定每条允许动量路径上充分小的非零软动量，以及充分接近零的共同负末时 b。两条 SK 分支从同一个早时尺度、相反倾角出发。对每个充分小的固定正倾角，所有顶点一起撤去早时截断，所得极限与已有的逐层积分结果相同。`Same` 要求两边都实际收敛到同一个复数。`Pass.limits` 给出三层极限的存在性。`T` 在本代码中是 **带负号的实际早时下限**，趋于负无穷，对应笔记中正截断尺度趋于正无穷。

取极限的顺序为共用早时下限、倾角、共同晚时，再取动量软极限。`Combined.routes` 分别给出与原有 01、02、03、04 和逐层 BD 读数的等式。这些等式在固定非零软动量下对目标组合成立，且保留 B、C 的共同末时有限修正。只有在随后取软极限时才能丢掉已证明不影响领头波形的修正。`Combined.a/b/c` 与 `Predictions.a/b/c` 比较三组信号和给定的有限参数公式，`complete` 还包含每个正缩放以及大参数领头项。

## 为什么固定外点的证明不够

[Rate](Lean/MWZ/SyncedPastRate.lean) 和 [Calc](Lean/MWZ/SyncedPastCalc.lean) 将下限造成的差写为有限个乘积之和。每一项的系数随截断退向过去而指数衰减。乘上的全纯函数可以沿路径增长，同时记录两者的合并指数界。`Err.running` 在同一截断上保留原函数的下端点项，`Tracks.outer` 在完成外积分后再证明误差消失。因此没有把固定外点的逐点极限直接移入不断扩大的外积分。

| 对象 | 有限窗和极限的衔接 |
| ---- | ---- |
| A 坍缩四点 | [Angle](Lean/MWZ/SyncedPastAngle.lean)、[Trees](Lean/MWZ/SyncedPastTrees.lean)、[Anchor](Lean/MWZ/SyncedPastAnchor.lean) 处理选定的完整时序图和参考投影。即使有限截断下也固定同一开角。[A](Lean/MWZ/SyncedPastA.lean) 保留直接项、混合臂的差、参考加回和两种取向。 |
| B 外部单软四点 | [Ordered](Lean/MWZ/SyncedPastOrdered.lean) 保留较早、较晚、异支三部分。c 的最内层也使用同一截断。[Kernels](Lean/MWZ/SyncedPastKernels.lean) 和 [BC](Lean/MWZ/SyncedPastBC.lean) 保留三种循环、两种连线、直接项和 e 的组合。 |
| C 挤压三点 | [BC](Lean/MWZ/SyncedPastBC.lean) 包括直接项、导数项和两种硬腿次序。 |
| 有限窗核对 | [Curve](Lean/MWZ/SyncedPastCurve.lean) 将原函数表达式还原为带雅可比的同窗有序 SK 积分。原有接触项、末时匹配和分部积分恒等式保留在证明依赖中。 |
| 共同边界和值 | [Same](Lean/MWZ/SyncedPastSame.lean) 和 [Main](Lean/MWZ/SyncedPastMain.lean) 固定末时及动量比较，然后取倾角和末时极限。 |

范围只覆盖项目规定的软重场信号。B、C 按原有的选图、求和、归一化和解析项扣除来比较。没有要求未合并的每个分支都有独立的晚时极限，也没有把同一个初态截断的实轴 Abel 平均、逐顶点实阻尼和复轮廓等同。第 04 条路径联动的是同一积分的早、晚端点，不能代替多顶点共用同一早时端点的论证。

## 核验

在包顶层运行 `sh verify-central.command`。所需环境与命令见 [README](README.md)。可在 [仅读取根模块的例子](Lean/ConsumeSynced.lean) 中检查三组共同初态与分步读数的等式。

- [完整运行记录](evidence/synced-verification.log) 包含上游及本次新增的正向和反向测试。总入口调用 [证明项检查](Lean/SyncedPastAudit.lean)，追踪 11,835 个项目声明并强制检查 102 项依赖。除共同下限、移动外积分与时序核外，检查还包括 `node_jump`、`order_driven`、`order_seam`、`BoundaryFlat.reduce`、`charged_reduction`、`mixed_reduction`。总入口仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- [可再生成的逐声明依赖表](evidence/README.md) 包含类型、定义、证明与归纳类型构造子所引用的 11,882 个项目声明。输入字段与主要定义详见[展开记录](evidence/synced-inputs.log)。
- [新增的 20 项反向测试](Lean/check_synced.py) 包括单独移动最内层或最外层下限、改动倾角、SK 取向、减项或波形符号。测试检查这些变化会破坏现有证明，不声称每种改写都产生不同的物理极限。开发时另有四个试写变异触发 Lean 心跳上限，均未计入有效测试。
