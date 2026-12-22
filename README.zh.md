# 三组软重场振荡的共同早时与共同末时

总定理 [`MWZ.SyncedPast.complete`](Lean/MWZ/SyncedPastBridge.lean) 将共用同一个早时下限的 Bunch–Davies 复轮廓积分，与已有的分层 BD 积分和四种实轴边界读数直接比较。三组信号依次为坍缩四点、外部单软四点和挤压三点。

**共同早时的含义。** 取固定充分小的非零软动量，保持同一个负的观测时刻和同一个充分小的正倾角，两条支路向相反方向倾斜。所有顶点从同一早时尺度出发。先把该下限送到过去无穷远，再撤去倾角，最后按处方取共同晚时有限部。此后才取软动量极限。对每条动量路径，所需的小角度范围允许随固定动量和末时改变。

**比较到哪一层。** 在采用相同的末时减项、SK 求和与信号投影后，早时同步和分步两种 BD 计算在固定非零软动量下给出同一读数。另一个问题是能否将软端的**晚时**上限提前撤去。B、C 的非导数直接项在固定动量下仍有有限修正，修正不改变目标领头信号。路径 04 联动早、晚两个端点。对实轴上所有顶点共用一个初始时刻做一次 Abel 平均会产生不同的权重，本包不对这种额外的平均作同值断言。

[共同早时证明](SYNCED.md) · [边界与处方](evidence/boundary-analysis.md) · [输入和假设](ASSUMPTIONS.md) · [四个实轴顺序](ORDERS.md) · [坍缩四点](evidence/bd-A.md) · [外部单软四点与挤压三点](evidence/bd-BC-common-notes.md)

## 入口与调用

```lean
import MWZ
#check MWZ.SyncedPast.complete
#print axioms MWZ.SyncedPast.complete
```

- `Combined.finiteWindows` 记录有限时间窗上带雅可比的时序积分与内核之间的关系。
- `Combined.synced` 保留 [Predictions](Lean/MWZ/SyncedPastMain.lean) 的极限存在性与附录 A–C 的比较。其 `old` 字段连接 [共同末时定理](Lean/MWZ/CommonReadouts.lean)，可继续追至模型、Wick 收缩及积分约化。
- `Combined.routes` 对 [CommonOrder.Route](Lean/MWZ/CommonOrderReadings.lean) 中的每个读数给出原有的 `Signals` 和新的 `Matches`。其中 `Matches.a/b/c` 比较的是同一动量路径上充分小的非零软动量。原有的 `MWZ.CommonOrder.results` 仍可独立调用。
- `Combined.a/b/c` 把共用下限的有限参数信号分别接到 `Central.A/B/C`。总定理也为每个正缩放给出上述结论，并在 λ 大于 μ 的条件下给出正文大参数领头式。有限参数允许 λ 等于 μ。

## 复核

需要 Python 3、Git 和 Lean 4.36.0（含 Lake）。可用 elan 安装 Lean，也可通过 `SCP_LEAN_BIN` 指定工具链的 bin 目录。清单已锁定 Mathlib 版本。首次运行若尚未安装依赖，需要联网下载。本包自带用于比对的论文公式摘录、主证明的全部 Lean 源码与验证脚本，直接解压后在顶层目录运行

```sh
sh verify-central.command
```

脚本在项目外的工作目录中核对随包公式、构建根模块、检查主定理证明与输入依赖，再执行四组反向测试。可通过 `SCP_MUTATION_JOBS` 控制并发，`SCP_LEAN_CACHE_DIR` 指定可写构建目录，`SCP_AUDIT_DIR` 指定新的输出目录以保存依赖表。验证不要求另一份项目源码或之前构建的项目模块。精简版验证复用了本地 Lake 缓存。三组依赖表和三份输入报告都已重新生成，并与上一版逐字节比对一致。

- [整包验证日志](evidence/synced-verification.log) 覆盖完整运行。四组反向测试分别检查 20 个时间顺序变异、28 个边界及轮廓变异、70 个上游信号变异和 20 个共同早时变异。
- [仅导入根模块的示例](Lean/ConsumeSynced.lean) 展示逐条路径相等、共同早时与五种读数的比较，以及同一缩放下的有限参数与大参数推论。
- [共同早时的输入展开](evidence/synced-inputs.log) 与 [可再生成的逐声明依赖图](evidence/README.md) 由 [SyncedPastInputs](Lean/SyncedPastInputs.lean) 生成，覆盖显式参数、输入结构、定义与隐式依赖。[SyncedPastAudit](Lean/SyncedPastAudit.lean) 独立检查证明体和公理。包中保留了分步读数的[输入展开](evidence/boundary-inputs.log)。三张依赖表可以[按说明重新生成](evidence/README.md)。
- [上游核查](evidence/general-audit.md) 核对模型、选图、时间边界、动量路径、权重与相位及大参数极限。其 [输入展开](evidence/general-inputs.log) 和 [可再生成的依赖图](evidence/README.md) 从 `MWZ.General.main` 出发。

## 上游证明与一般动量路径

`Verified.paths.built` 保留从作用量建立的同一模型和背景。对给定模型，`verify` 先从背景定理和 `External.produce` 得到中间证明，再将相同数据用于三种动量路径。有限参数为 α 非零实数，Λ、λ、μ 为正，λ 可以等于 μ。只有最后一个大参数推论要求 λ 大于 μ。

### A　坍缩四点

1. [Path](Lean/MWZ/GeneralPath.lean) 规定动量守恒、实际软对角线和两对硬能量和的正极限。由三角不等式推出每对硬模在极限中相等。[PairSelection](Lean/MWZ/GeneralPairSelection.lean) 用切开内线后两侧的外腿标号和动量守恒确定 12|34 通道。当别的对角线也软时仍按指定分割判断。
2. [Readout.regulated](Lean/MWZ/GeneralDyson.lean) 把全部选定收缩接到带阻尼的原积分。减去的双幂项保持同样的四个外腿、软对角线、时间窗和开关。[ready](Lean/MWZ/GeneralDiffEnds.lean) 证明差项依次取完过去端、末时端和零阻尼边界值后，才令软对角线趋零，积分余项随之趋零。
3. [Protocol.hard](Lean/MWZ/GeneralPrescription.lean) 只列一次两端使用的硬核。有限窗读数通过 arm_live 和 initial 接到原树图，按处方求值通过 reduced 和 result 接到同一组积分的边界值。每个硬端把反向等模参考与直接顶点修正、两种混合摆法的修正相加。参考值按共同早时的 Abel 平均读取，直接项扣除晚时发散幂，嵌套项先按传播子定义完成内积分。有限部先于零阻尼边界值，最后取软极限。
4. [Result](Lean/MWZ/GeneralComponents.lean) 中 varying 使用四个实际模长，finite 使用极限硬模。branches 逐项比较 local 和 nonlocal。unsampled 直接接入 Central.wave。sampled 通过同一附录波形比较旧取样结果，已不需要在多个软动量间沿用相同外腿。[Uniform](Lean/MWZ/GeneralUniform.lean) 还给出硬尺度在任意正紧区间内的一致结论。
5. [同支路有序项](Lean/MWZ/GeneralOrderEdge.lean) 按论文的投影定义分离。[有限窗比较](Lean/MWZ/GeneralOrderResult.lean)针对真实四腿，[撤去调节后的比较](Lean/MWZ/GeneralOrderMoving.lean)针对用真实硬能量比和四腿归一化评估的参考核。两处都允许硬比等于一。

### B　外部单软四点

[Dimensional](Lean/MWZ/GeneralPhysical.lean) 接受有量纲的守恒四腿，归一化的能量单位为三个硬模的极限之和。硬三角形仅在极限闭合且非退化。[第四腿判定](Lean/MWZ/GeneralFourth.lean)、[重排与正则性](Lean/MWZ/GeneralBRegular.lean)和[逐项转轴](Lean/MWZ/GeneralRotationWick.lean)将实际树图积分接到 (b)–(e) 的循环代表。先完成软混合顶点，再取各项的[积分边界值](Lean/MWZ/GeneralBEndpoints.lean)。[Signal](Lean/MWZ/GeneralBSignal.lean) 通过收敛子列和单点读数还原任意方向的两支波形，并按 (B.18)–(B.19) 恢复动量归一化。

### C　挤压三点

[Third](Lean/MWZ/GeneralThird.lean) 在真实外腿上核对软线判据。[varying](Lean/MWZ/GeneralCActual.lean) 把直接与混合项的实际积分和接到含两个实际硬模的 (C.7)。[GeneralC.uniform](Lean/MWZ/GeneralCUniform.lean) 在任意正的硬尺度紧区间上统一控制归一化误差。

### 大参数结论

[bridge](Lean/MWZ/GeneralBridge.lean) 和 [verify](Lean/MWZ/GeneralMain.lean) 将物理读数与 Central.A、B、C 分别比较。固定动量，在每个正的放大倍数上重建有限参数命题，调用 [Central.asymptotic](Lean/MWZ/CentralLarge.lean)。大参数绝对误差乘放大倍数后对四点趋零，乘放大倍数平方后对三点趋零。
