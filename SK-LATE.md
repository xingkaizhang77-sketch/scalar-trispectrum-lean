# 坍缩通道中内部软传播子替换的积分误差

## 结论

在旋转变量中，固定早时端点 $-L<0$，把交换动量 $s=|\mathbf k_1+\mathbf k_2|$ 对应的重场模式替换为两支晚时展开。其余模式、顶点、SK 分支和时序保持不变。对 §6.2 中指定的 $12|34$ 通道，设

$$
E(s,b) =
\sum_{\text{所选图}}
\left[I_{\text{完整软线}}(-L,b)-I_{\text{两支晚时软线}}(-L,b)\right],
\qquad -L<b<0 .
$$

这里每项的两种积分共用上下限，均已做 SK 求和。实际定义见 [residual 和 leadingOrders](Lean/MWZ/LateTotal.lean)。右边的完整软线一侧直接使用 [orders collapsed](Lean/MWZ/WindowFamily.lean) 的 Dyson 展开。另一侧使用 [approxMode](Lean/Clock/BDModeWindow.lean)，保留 $(-\eta)^{3/2}$ 和两个复幂分支，也保留硬传递线上的完整 Hankel 模式。

对固定模型、固定 $L$ 和 $0<d\leq |\mathbf k_i|\leq D$ 的守恒动量构型，存在 $M\geq0$，使所有充分小的正 $s$ 同时满足

$$
\sup_{-L<b<0}|E(s,b)|\leq M s^2,\qquad
E(s,0^-)=\lim_{b\to0^-}E(s,b)\ \text{存在},\qquad
|E(s,0^-)|\leq M s^2 .
$$

常数可依赖模型、$L,d,D$。采用原有 Model 的 $\Lambda>0$ 与 $\mu>0$ 条件和作用量定理的时间度规分量 $g_0=-1$。这里不要求 $\lambda>\mu$，也没有大参数展开。

[classes](Lean/MWZ/LateClasses.lean) 对 (a)、(b)、(c) 三类分别证明 SK 求和后的差在晚时绝对可积。[collapsed_internal](Lean/MWZ/LateTotal.lean) 覆盖原清单的 98 个求和项，含两种重场取向、导数选择和外腿排列。98 计入不同顶点单项和外腿分配，并非 98 种拓扑。[moving_cut](Lean/MWZ/LateTotal.lean) 证明在允许的物理路径上，即使 $b=b(s)$ 随 $s$ 改变，该差也趋于零。

## 旧上界为何随晚时截断变大

以最简单的非导数直接交换为例。旧的 [Window.estimate](Lean/MWZ/WindowSoft.lean) 对整个软线余项直接取时间一致上界，再逐支对其他因子取绝对值。外腿可以趋于常数，因而只看剩余权重会遇到

$$
\left(\int_\epsilon^L x^{-4}\,dx\right)^2
=\frac{(\epsilon^{-3}-L^{-3})^2}{9},\qquad b=-\epsilon .
$$

这解释了旧证明中出现的 $\epsilon^{-6}$。该式只估计去掉软线后的权重，真实的软线替换误差由下述定理控制。

## 新证明保留了哪些信息

1. [LateTools](Lean/MWZ/LateTools.lean) 从完整模式的二次余项推出，令 $x=-\eta_1,\ y=-\eta_2$，对四种分支组合均有
   $$|\Delta D_{ab}|\leq C s^2(xy)^{3/2}(x^2+y^2).$$
2. [LateLight](Lean/MWZ/LateLight.lean) 和 [LateVertex](Lean/MWZ/LateVertex.lean) 在整个硬动量区间上控制实际外腿。非导数顶点在较晚端能用两个分支的相同常数项相消，得到至少 $O(x^2)$ 的额外衰减。含导数的项直接利用顶点或轻场导数的时间因子。
3. [LateSum](Lean/MWZ/LateSum.lean) 先求外侧 mixing 的分支和，再求中间软线两端的分支和。给定时序，传播子与较晚端的分支指标无关，因而可以在取绝对值前用相消。等时归入代码定义的另一侧。以直接图 $x\leq y$ 的区域为例，包含测度的界正比于
   $$s^2 x^{-4}y^{-4}(xy)^{3/2}y^2 x^2 = s^2 x^{-1/2}y^{-1/2}.$$
   对混合图，较早的 mixing 端用时序关系分配另一端的幂次，较晚的 mixing 端用分支相消。
4. [LateKernel](Lean/MWZ/LateKernel.lean) 将原始的三种图权重精确化为上述分支和。三类图共用一个较宽的上界。写 $r_i=(-\eta_i/L)^{1/4}$，乘测度前有 $C s^2\prod_i r_i^{13}$。乘上各顶点的 $a^4$ 后，每个变量至多像 $(-\eta_i)^{-3/4}$，可积至零。这里的幂次只用于证明收敛。
5. [LateMeasure](Lean/MWZ/LateMeasure.lean) 和 [LateLimit](Lean/MWZ/LateLimit.lean) 以该上界作支配收敛，并把共同截断下的积分接回两套有限区间积分之差。最后按动量守恒和实际外腿路由求和。

## 结论边界

以下范围专指原有的差估计。合并版的 [common_replacement](Lean/MWZ/BridgeSum.lean) 已进一步证明固定初时下，补齐其余交换项和纯接触项后，替换前后的两套总和均有普通晚时极限。详见 [BridgeSum](Lean/MWZ/BridgeSum.lean)。

- 证明只针对内部软线替换引入的绝对误差。即使严格验证了这一步，仍需单独处理完整积分与领头积分可能共有的发散项。这里没有假设两者已分别收敛，也没有使用有限部处方或 shift symmetry。
- 早时端点固定。此界不能直接用于 $L\to\infty$，也没有给出有限动量下的百分比误差或相消谷附近的相对误差。
- 本次未更改外腿等模近似、时序项提取、有限部或大参数极限。此定理在 §6.2 的坍缩通道上单独成立，不宣称已从 §6.2 完整推出 §6.1。

## 核对

以上记录早期差项估计。当前整包验证见 [README](README.md) 及[运行记录](evidence/synced-verification.log)。
