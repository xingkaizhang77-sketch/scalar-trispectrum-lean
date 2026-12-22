# Abel 平均、BD 轮廓与共同末时

**结论**　坍缩四点、外部单软四点和挤压三点的目标领头振荡，用本项目规定的实轴积分或相反倾斜的两支 BD 轮廓计算，结果相同。可以固定负的观测时刻，先取真空边界值，再处理晚时有限部。软动量始终留到时间边界处理完成后才趋于零。

**一个需要保留的区别**　把各顶点统一到相同观测时刻，与先完成内层的晚时极限，在 B、C 的非导数直接项上一般会相差一个可计算的有限项。在信号归一化下，这项随软动量的 $3/2$ 次幂衰减。因此不能把共同末时的证明写成两种算法在非零动量下处处相等。

[总定理](../Lean/MWZ/SyncedPastBridge.lean) · [共同早时](../SYNCED.md) · [分步读数](../Lean/MWZ/CommonOrderReadings.lean) · [固定动量及附录公式](../Lean/MWZ/CommonReadouts.lean) · [共同观测面及覆盖范围](../Lean/MWZ/CommonMain.lean) · [四种顺序的分项依据](../ORDERS.md)

## 1　固定动量时比较什么

用 $b=\eta^\star<0$ 表示同一观测面，$-T$ 表示早时下限。内外顶点有不同的积分变量。同一支上的相对时间次序始终保留，两支在实时间 $b$ 汇合。先按原 SK 规则合并必须抵消的项，保留接触项、分部积分边界项和规定的晚时减项。表中箭头依次给出实际操作次序。

| 路径 | 操作先后 | Lean 证据 |
|---|---|---|
| 01 | 晚时有限部 → 过去无穷远 → 撤实阻尼 | `Proven.lateFirst` |
| 02 | 过去无穷远 → 晚时有限部 → 撤实阻尼 | `Proven.pastFirst` |
| 03 | 过去无穷远 → 撤实阻尼 → 晚时有限部 | `Proven.switchBeforeLate` |
| 04 | 固定正阻尼，沿 $T=1/r,\ b=-r$ 令 $r\downarrow0$ → 撤实阻尼 | `Joint.diagonal`，由 `Proven.joint` 推出 |
| 分步 BD | 沿倾斜轮廓到过去无穷远 → 固定 $b$ 取倾角趋零的边界值 → 晚时有限部 | `CommonEnd.Margin.physical` |
| 同步 BD | 固定同一倾角与同一末时，全部顶点共用一个早时截断并同步撤去 → 撤倾角 → 晚时有限部 | `SyncedPast.Pass.limits`、`SyncedPast.Matches` |

第 04 种仅是一条路径。证明给出更强的结论，即固定充分小的正阻尼时，两个时间端点有联合极限。另外，01、02、03 各自的内部极限也有存在性证明。对 BD 轮廓，`Joint.joint` 还证明了过去端完成后，倾角和晚时截断一起趋零的联合极限。固定 $b$ 先撤倾角这一步独立使用 `JointMatch`，避免单凭联合极限推断某个迭代极限存在。

四种实轴次序和分步 BD 均采用规定的求和、内积分次序和扣除。分步算法先在给定外点和共同 $b$ 下处理内线，再处理外积分。同步 BD 保留同样的时序区域，移动外点的下端边界项由 `SyncedPast.Err.running` 控制。`SyncedPast.Tracks.outer` 证明完成外积分后误差消失。该比较不涉及将实轴上的全部顶点改用单次共同初时平均。没有要求拆开的单个 SK 分支都收敛，也没有让多个过去下限以任意相对速率一起退去。所有关于倾角邻域的陈述都允许依赖固定的动量。

## 2　实轴上究竟平均了什么

令 $d=-b>0$。对同一个晚时上限，记 $F(u)$ 为从 $-u$ 起算的有限窗结果。项目使用的权重和剩余权重为

$$
 w_\varepsilon(u)=\varepsilon^2u e^{-\varepsilon u},\qquad
 D_\varepsilon(u)=(1+\varepsilon u)e^{-\varepsilon u},\qquad
 -D_\varepsilon'(u)=w_\varepsilon(u).
$$

有限 $T$ 处的平均是

$$
 D_\varepsilon(T)F(T)+\int_d^T w_\varepsilon(u)F(u)\,du.
$$

若 $F(d)=0$，分部积分给出 $\int_d^T D_\varepsilon(u)F'(u)\,du$。例如 $F(u)=\int_{-u}^{b} f(\eta)\,d\eta$ 时，所得实轴被积函数恰为 $D_\varepsilon(-\eta) f(\eta)$。这个权重在零点的一次项消失。定义见 [AbelAverage](../Lean/Clock/AbelAverage.lean) 和 [OrdersAverage](../Lean/MWZ/OrdersAverage.lean)。

若两个变量共用一个被平均的初始时刻，交换有限窗积分后权重是 $D_\varepsilon(\max(-\eta_1,-\eta_2))$。分别平均两个因子会产生两个权重的乘积。两者不能随意替代。A 的完整图减参考图还用到按顶点的实指数开关，见 [GeneralDyson.damp](../Lean/MWZ/GeneralDyson.lean)。这些不同写法分别验证，再接回同一读数。

一个说明这个区别的简单算例是 $F(T)=|\int_0^T e^{ikx}dx|^2$，其中 $k>0$。共同初始时刻平均把余弦项送到零，结果是 $2/k^2$。先对两因子各自取真空边界值再相乘，结果是 $1/k^2$。这说明处方等价需要针对实际的积分组合来证明。算例仅用于解释这一点。

## 3　为什么本项目的两种处方能接上

在对数时间变量 $z=\log(-\eta)$ 上，$d\eta=\eta\,dz$。两支的倾角相反，每支含一段回到共同实末时的圆弧。设 $P$ 为包含雅可比后全纯被积函数的原函数。有限轮廓上的积分正好为 $P(\log(-b))-P(\log T\pm i\theta)$。[BDOrderBCBridge](../Lean/MWZ/BDOrderBCBridge.lean) 中的 `contour_eq` 给出此等式。

对满足衰减估计的组合，沿倾斜方向的过去端原函数趋于一个与充分小正倾角无关的值。实轴开关的解析延拓为 $e^{\varepsilon\eta}(1-\varepsilon\eta)$。先保持正开关处理过去端，再在倾斜方向用可积界撤开关，得到同一个原函数边界值。具体是 [BDOrderBCSwitch](../Lean/MWZ/BDOrderBCSwitch.lean) 的 `Falls.toReal`、`Falls.release` 和 `Lift.ray`、`Lift.switched`。对于两端有限部，比较不同开关下的差，公共减项随差消去，再对晚时尾积分做估计，见 [OrdersRule](../Lean/MWZ/OrdersRule.lean)。

多顶点情形必须把这个比较传过约化。A 的 [BoundaryFlat.reduce](../Lean/MWZ/BoundaryFlatGreen.lean) 在有限曲线上保留两个端点的通量差。B、C 的[内线约化](../Lean/MWZ/BDOrderBCLayer.lean)在分层算法中保留混合源和带电源。B 的 [CommonRay.verified](../Lean/MWZ/CommonBCAnchored.lean) 给出实际有序内积分、实轴限制、全纯延拓唯一性和包含雅可比的外轮廓。B、C 各项依照 [CommonExtension](../Lean/MWZ/CommonExtension.lean) 中的 `Fits` 确认全纯函数确实延拓同一实轴核。随后 [CommonRayTotal](../Lean/MWZ/CommonRayTotal.lean) 恢复各循环、连线和支路权重。这样既没有把高重积分的最后答案当成输入，也不需要为所有可能的积分次序建立 Fubini 型结论。

## 4　共同晚时为何留下有限项

在固定的外点 $x\le b<0$，软混合积分完成后，分层算法与共同上限算法的差可写成齐次模式乘一个从 $b$ 到零的尾积分，再除以归一化。见 [CommonBC.centered_eq](../Lean/MWZ/CommonBCExact.lean)。对全部置换的有限窗收缩，先用 [strip_eq](../Lean/MWZ/CommonBCWickBase.lean) 核对所扣的解析项。这个尾积分在固定 $q>0$ 时为 $O(|b|^{3/2})$，但非导数直接项的外积分原函数可达 $O(|b|^{-3/2})$。所以必须计算二者的乘积。

沿用 [CommonSourceDefs](../Lean/MWZ/CommonSourceDefs.lean) 中的系数，
$$
 z_\pm=\tfrac32\pm i\mu-i\lambda,\qquad
 C=-\tfrac13+2i(1-c)\lambda\,\chi(1,\lambda,\mu).
$$
两支的求和使含不同指数的交叉项消去。保留下来的乘积见 [CommonOuter.product](../Lean/MWZ/CommonSourceProduct.lean)。写成**分层复读数减共同末时复读数**，得到

$$
 \frac{N}{q^{-3/2+i\lambda}}\,
 \frac{iC}{2\mu}
 \left(\frac{1}{z_+^2}-\frac{1}{z_-^2}\right).
$$

C 的 $N$ 是两条硬腿的 `extNorm` 之积，B 的 $N$ 是三条硬腿的 `extNorm` 之积再乘 `Triangle.norm`。每条腿的 `extNorm(k)` 为 $1/(2k^3)$。B 的 $q$ 按极限硬能量和归一化，C 的 $q$ 是软腿模长。这是恢复总体前因子和取实部之前的复读数。因硬腿模长趋于正值，$N$ 有界，且归一化分母倒数的模为 $q^{3/2}$。`offB`、`offC`、`turn_zero` 及 [CommonEnd.single 和 third](../Lean/MWZ/CommonEnd.lean) 把这个估计传到实际信号。这里没有把共面修正假设为零。

## 5　与附录和正文怎样对应

- **A**　[坍缩四点](bd-A.md)保留 12|34 通道的 98 项、两种重场取向及两类振荡。真实四条硬腿允许不等长。参考差和加回都在复轮廓上构造，中心线的辅助取样保持实际外腿不变。最终的 `appendixA` 直接比较共同末时 BD 读数和附录 A 的未取样波形。
- **B**　[外部单软四点](bd-BC-common-notes.md)保留三种循环和图 c 的两种接法。非零软动量时严格四腿守恒。对 A 与 B 的公式比较中所需的参考动量，均由原模型和运动学条件构造。
- **C**　挤压三点保留直接项、梯度收缩和混合图的两个硬腿次序。硬腿的模长和方向可以变化。`appendixB`、`appendixC` 在乘 $q^{3/2}$ 的归一化下比较完整波形。两种外部软极限都保留软混合顶点的完整早时积分。

三类结论是目标领头振荡波形的差在相应归一化下趋零，容许振荡过零。有限参数允许 $\lambda=\mu$。另在 $\lambda>\mu$ 时，`results` 在同一正比例放大族上调用有限参数定理与 `Central.asymptotic`，得到正文领头结果。这里没有对整个关联函数的所有非目标分量、所有孤立 SK 分支或任意调节方法作等价声明。

## 6　如何核对证明范围

| 核查问题 | 入口及检查结果 |
|---|---|
| 共用一个过去端能否取代分层 BD | `Same` 在固定末时比较同步与分层积分的过去端极限，`Pass.limits` 给出三层极限存在性，`Matches` 给出固定非零软动量下的读数等式。 |
| 两个处方是否作用于同一核 | A 的 `CommonA.match_at` 和 B、C 的 `curveB`、`curveC`，在负末时比较从原式构造的读数。 |
| 能否先在有限观测时刻撤倾角 | `Margin.physical` 以固定末时的共同值作中间函数，逐层给出极限存在性。 |
| 晚时校正有没有进入最终波形 | `Fourth.fixed`、`Third.fixed` 的目标中保留减去的 offset。再由 `coincide` 和各自的 `target` 得到附录公式。 |
| 结论是否直接对应论文公式 | 对任意 `MWZ.CommonOrder.Route`，`Signals.a`、`b`、`c` 直接出现 `TeX.collapsedFinite`、`TeX.singleFinite`、`TeX.squeezedFinite`。`sync.py` 将这些定义和随包论文核对。 |
| 同一模型能否同时给出各条路径的结论 | [独立调用示例](../Lean/ConsumeSynced.lean)从相应入口直接推出每组信号在充分小的正软动量下任选两条路径同值，并在同一放大族上检查与 `Central.A`、`B`、`C` 的衔接。 |
| 是否引入要求等长、固定方向或可换序的新前提 | 未发现。参见[输入和假设](../ASSUMPTIONS.md)及[定义展开](synced-inputs.log)。 |

新总定理的[证明项核查](../Lean/SyncedPastAudit.lean)遍历 11,835 个项目声明，核对 102 个指定依赖。[按说明生成的类型与定义依赖表](README.md)含 11,882 行项目声明。

分步版的[证明项核查](../Lean/BoundaryAudit.lean)从 `MWZ.CommonOrder.results` 出发，沿证明和定义的内容到达 11,666 个项目内声明，检查 47 个指定依赖。加入声明类型和归纳类型构造子后，[按说明生成的完整依赖表](README.md)含 11,713 行项目声明。主定理只使用 propext、Classical.choice 和 Quot.sound。该检查和反向测试支持源码核查，物理范围还取决于本页列出的定义和积分分组。

[整包复核记录](synced-verification.log)中的反向测试会主动构造错误命题或改错源文件。标有 REJECTED 的报错是预期结果。Lean 的建议消息可能列出某个中间 tactic 未能独立关掉目标的提示，最终构建和各项核查的退出状态单独检查。
