# A 组坍缩四点的复轮廓与实轴处方

本文说明分步算法及其证明依赖。将各顶点早时下限统一到同一尺度的补证见[共同早时证明](../SYNCED.md)，适用范围和运行方式见[总入口](../README.md)。

共同末时版本由 `MWZ/CommonABDFinal.lean` 的 `MWZ.CommonA.full` 给出。该定理以 `General.Verified`、非零实耦合、正化学势及 `General.Path` 为前提。对每个充分小的固定正软动量，它先将同一负末时的实轴 Abel 读数与两支反向倾斜的 BD 复时间读数接起来，完成时间边界处理后，再取外部动量的软极限。`Common.atFixed` 给出两种处方在固定动量下的关系，`Common.physical` 证明复轮廓给出的 `CommonA.value` 等于 `General.read`，`Common.wave` 对每个分量证明该值与 `Central.A` 的差趋于零。

`GeneralPath.lean` 的 `Path` 要求动量守恒、指定对角线模长及两边硬动量模之和具有给定正极限。两侧硬尺度可不同，单侧两硬腿在非零软动量时也不必等长。这里追踪的是指定 12|34 中央软重场线的领头振荡。原有 `BoundaryPhysicalA.lean` 的 `BoundaryAgreement.physicalA` 提供内层混合线已完整积分的参考读数。以下先说明共同末时版本的具体衔接，再列出参考读数的证明。

## 共同末时的证明与范围

1. `CommonA.lean` 的 `line_at` 在固定外顶点时间 `x ≤ b < 0` 将混合线的过去端送至负无穷。`surface_eq` 把对应的实际实轴被积函数写成原被积函数减去一项，该项是依赖共同末时 `b` 的系数与齐次模核的乘积。`CommonAPair.lean` 的 `shared` 将此末时用于两个硬端的移动混合线，保留直接项、等长参考项和原有有限部。`CommonAFinal.lean` 的 `fromTree` 同时保留原始树图、两时间次序之差及其边界。`pair` 给出两种写法在固定正开关下完成过去端和晚时端后的相同读数。
2. `CommonABDInner.lean` 的 `ordered_fixed` 对每条 SK 支路、每个复外顶点直接计算有序轮廓内积分的过去极限，返回实末时 `b` 的部分保留在 `lineB`。该模块的 `gap_eq` 和 `fixed_lift` 由实轴边值与非零 Wronskian 确定齐次模的系数。`CommonABDLine.lean` 的 `corner_limit`、`corner_identity` 覆盖两种电荷取向，`finiteFn` 保留同一个 `b` 供外层轮廓积分使用。`CommonABDGeneric.lean` 的 `common_line` 直接给出两个取向的复轮廓极限、零型增长估计（允许任意小的正指数损失）和实轴边值。`mixed_line` 另给出与 `CommonBC.centeredAt`、`CommonBC.reversedAt` 的逐点衔接。
3. `CommonABDError.lean` 的 `ray_eq` 在固定末时比较两种复轮廓表达式。`extra_zero` 对齐次模乘项单独证明极限。`CommonABDZero.lean` 的 `split` 保留有限时间窗上的精确差项，`live_rel` 在每个固定负末时证明实轴读数与实际复轮廓相同。`extra_real_zero` 用该项在晚时的可积性和复轮廓过去端的边值证明所有规定顺序的读数为零。
4. `CommonABDArm.lean` 的 `shared_arm` 和 `linkSide` 分别将上述结论装配到每对硬腿，保持两种混合位置和参考项的相对符号。`CommonABDFinal.lean` 在 `restored` 与 `add_rel` 对两个硬端做带权张量收缩，`allOrders` 与 `joint` 将它们接回 98 项原树图求和及参考差项。`CommonA.pure` 完全使用复轮廓。
5. 在规定的求和、参考项扣除和有限部下，`Orders.Proven` 同时包含 01 晚时端、过去端、撤开关，02 过去端、晚时端、撤开关，03 过去端、撤开关、晚时端，以及固定正开关下过去和晚时端的联合极限。`BoundaryAgreement.Joint` 另给出在完成过去端后 BD 倾角与负末时的联合极限。对移动混合线，内层过去端先于外层积分处理，内外层使用同一负末时。这些顺序指外层或组合后的读数。无须假定将两层过去端以任意相对速率同时送往负无穷都能得到相同结果。固定动量时允许的倾角邻域可以依赖该动量。

## 参考读数的核查顺序

1. `SectorGraphs.lean` 的 `full` 明写二、三、四重有序积分。`BDOrderAFixed.lean` 将两支过去端倾角相反、末时相同的积分接到 `General.original`。在固定非零物理动量和固定负末时，先让过去边界趋于负无穷，再去掉实轴的辅助开关。`BDOrderAPath.lean` 的 `Comparison.noSwitch` 同时证明实轴和轮廓两侧的极限值。图 c 在此处使用按目标分割重新标号的连线，见 `SelectionOrbit.lean`、`SelectionScan.lean` 和 `WindowFamily.lean` 的 98 项清单。
2. `BDOrderAGreen.lean` 和 `BDOrderAContact.lean` 在复路径上验证运动方程、分部积分、同支传播子导数跳跃及端面通量。`BDOrderAReturn.lean`、`BDOrderALink.lean` 处理保持端点的变形及内部排序边界。`BDOrderAProjection.lean` 的几何序列只用于识别参考核，外腿和物理动量不随该序列改变。`BoundaryCollapsed.lean` 的 `finite_surface` 由此在同一末时比较原积分与参考项的差。`BDOrderAEnds.lean` 控制这项差在撤去晚时截断时的极限。
3. 对参考项按同一有限部加回两个硬端。`BDOrderANative.lean` 中的 `identify` 由负实轴上的被积函数唯一确定其对数时间的全纯延拓。`BDOrderADensity.lean` 给出实际密度的估计。`BDOrderARel.lean` 的 `flat_rel` 保留平均产生的表面修正，`direct_rel` 保留非等长硬腿的反项。`BDOrderANested.lean` 的 `inner_limit` 与 `explicit_density` 对每一个复外顶点完成内积分，含共轭取向的反支，`BDOrderAExplicit.lean` 的 `purePair` 直接使用这些复轮廓。内积分和外积分的次序与 `General.Protocol` 的混合项一致。
4. 等长参考臂从分部积分前的 `BoundaryFlatRaw.armAt` 出发。`BDOrderATurnDefs.before_at` 给实轴逐窗等式，`BDOrderATurn.turn_limit` 在任一负末时先确定上端差的普通极限，`BDOrderAFreeze.fixedMean` 证明对应平均的读数，`BDOrderALower.lower_frozen` 处理过去端。实轴的 `BDOrderAGap.before_gap` 与复轮廓的 `BoundaryFlatLimit.limit_gap` 得到相同的 `realGap`，此量在末时趋零时消失。`BDOrderAJoin.link_exact` 和 `linked_original` 整合这组结果。
5. `BoundaryPhysicalA.lean` 的 `addBack` 和 `rawSignal` 在末时仍固定时把两边的读数接到一起。`Joint` 表明完成过去端积分后，倾角和负末时可以在指定方向上共同趋零。此结论是对每个充分小的固定非零软动量成立，所需角度邻域可以依赖该动量。该参考读数的波形使用这里的 `actual`。较早的 `BDOrderAMain.main` 只作为中间比较，其 `bare` 中两硬端仍通过实轴读出。

## 共用的混合线与其余两组附录的衔接

`CommonSourceDefs.lean`、`CommonSourcePair.lean`、`CommonSourceTaylor.lean` 与 `CommonSourceMode.lean` 提供 SK 两支源之差的三次领头项、模式的两支系数及其配对。当 `k > 0`、`b < 0` 且 `k(-b) ≤ 1` 时，`CommonSourceTail.lean` 的 `tail_estimate` 将尾积分扣除 `mainTail` 后的误差控制为至多 `M k (-b)^(5/2)`，其中 `M` 只依赖模型。`CommonSourceProduct.lean` 的 `product` 证明尾项与奇异外积分的主项在 SK 两支相加后恰等于 `N * residueOuter p`。组合后保留这个有限值，因此仅凭内层尾项单独趋零不能推断该乘积趋零。

`CommonBCMixedBase.lean` 的 `Regular.mixed` 将两个混合线的有限末时改动一起放入外层积分。`CommonBCMixed.lean` 的 `mixedE` 与 `mixedU` 分别在固定正开关下证明外部单软四点图 e 和挤压三点混合图 U 的 `Stable` 结论。这两条局部引理的结论止于固定正开关，后续总读数在对应 B、C 组合模块中处理。

## 复核

本版的[整包验证日志](synced-verification.log)包含[边界依赖检查](../Lean/BoundaryAudit.lean)、[共同早时检查](../Lean/SyncedPastAudit.lean)及相关反向测试。
