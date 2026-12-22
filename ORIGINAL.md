# 原变量的晚时收敛和软极限补充

以下仅说明 `v3-original` 初版的证明范围。合并版对导数混合、接触项和相对系数的补充见 [BridgeSum](Lean/MWZ/BridgeSum.lean)，旋转变量的求和与相消见 [RotatedAudit](Lean/RotatedAudit.lean)。

这里按证明实际使用的输入和结论列出检查范围。没有改动稿件、图或合并版原有的数学定理。

## 一、原变量的三类坍缩图

**结论**　在固定的负早时端点、正外腿和内部动量大小、$\mu>0$ 下，§4 的 $(a'),(b'),(c')$ 按时间排序分区后，每个普通模式乘积都绝对可积。各顶点共用的晚时上限可以同时趋于 $0^-$，不需要 $\lambda>\mu$ 或大参数展开。

1. [OriginalAction](Lean/MWZ/OriginalAction.lean) 从 [Action.original](Lean/MWZ/Action.lean) 取混合部分。背景满足 $\dot\phi_0=\lambda\Lambda$，重场背景取常数，重场及其共轭分槽处理。分别减去无轻场涨落、无重场涨落的值，再加回纯背景。
2. [OriginalExtract](Lean/MWZ/OriginalExtract.lean) 从同一作用量取轻场梯度的奇部和双线性部分，分别选一条或两条重场腿。由于作用量对轻场梯度至多二次，对每个重场槽至多一次，这些有限差分可精确取出各项。`mix_eq`、`direct_eq`、`current_eq` 给出 §4 的系数，含导数 mixing。双线性项自动带入两种轻场排列。
3. [OriginalExchange](Lean/MWZ/OriginalExchange.lean) 的 `direct_product` 验证两端乘积中的 $4c^2|\chi_0|^2/\Lambda^4$。`action_exchange` 直接使用由作用量差分定义的顶点，按 §4 指定的三种连线构造积分核。支路符号、重场端点的电荷和正负频选择、各腿动量是参数。定理允许独立指定各端点，因而覆盖满足守恒的配对。它不枚举原变量的 Wick 收缩。
4. [OriginalModel](Lean/MWZ/OriginalModel.lean) 和 [OriginalVertex](Lean/MWZ/OriginalVertex.lean) 用外腿 $K_{\mathsf a}$ 和含 $(-\eta)^{\pm i\lambda}$ 的完整重场模式。时间导数验证到 $\dot f=-\eta f'$，包括相位的导数。由自由方程得到 $K=O(1)$、$\dot K=O(|\eta|^2)$，重场模式和宇宙时导数均为 $O(|\eta|^{3/2})$。空间梯度收缩另有 $a^{-2}=\eta^2$。

| 顶点结构 | 乘 $a^4$ 前 | 含 $a^4$ 的时间被积函数 |
|---|---|---|
| 两条轻腿、一条重腿的直接顶点 | $O((-\eta)^{7/2})$ | $O((-\eta)^{-1/2})$ |
| 一条轻腿、一条重腿的 mixing | $O((-\eta)^{7/2})$ | $O((-\eta)^{-1/2})$ |
| 一条轻腿、两条重腿的三次顶点 | $O((-\eta)^5)$ | $O(-\eta)$ |

[OriginalDecay](Lean/MWZ/OriginalDecay.lean) 的 `Falls n` 以 $\sqrt{-\eta}$ 为单位计幂。`Falls.integrable` 用 $(-\eta)^{-1/2}$ 建立可积上界。[OriginalTrees](Lean/MWZ/OriginalTrees.lean) 的 `safe` 先在时间直积上证明绝对可积，再限制到任意可测的时序区域。`common_limit` 用支配收敛定理撤去各顶点共用的上限，`sum_limit` 允许同顶点数各项的有限线性组合。不同顶点数的图各自得到极限后可直接相加。

**进一步得到的软极限**　[OriginalSoft.direct_soft](Lean/MWZ/OriginalSoft.lean) 把直接交换图的两个梯度收缩、共轭的化学势相位、两个 $a^4$ 和任意可测时序区域代入 [integrated_split](Lean/Clock/BDModeWightman.lean)。重场传播子两端使用完整模式。固定早时端点及硬端数据，已经积分到 $0^-$，令 $k_s\to0^+$，以式 (3.10) 的 local 和 nonlocal 两部分替换 Wightman 乘积所引起的积分差趋于零。反序时交换两端。该结论尚未推广到带重场导数的多顶点软线。

## 二、旋转变量的三项补充

- [硬腿等模近似](Lean/MWZ/HardPairLimit.lean)　由三维动量守恒，$|k_1-k_2|\le k_s$，另一对同理。因而 $|k_i-k_{12}/2|\le k_s/2$（$i=1,2$）。外腿多项式的二次项系数满足
  $$
  0\le\frac14-\frac{k_1 k_2}{k_{12}^2}
    =\frac{(k_1-k_2)^2}{4k_{12}^2}
    \le\frac{k_s^2}{4k_{12}^2}.
  $$
  这只控制该多项式，在固定自变量下给出极限。其他动量因子和无穷时间区间另需估计。
- [有限时间内部软线](Lean/MWZ/OriginalCheck.lean)　`Window.internal_soft` 从 `Window.from_action` 得到物理背景，并用 [WindowApply](Lean/MWZ/WindowApply.lean) 的 `softA/B/C` 连接 §6.2 的三类 Dyson 值。在指定 $12|34$ 通道内保留每个相互作用选择和两种电荷方向，求和全部 SK 分支。仅把中心重线的两端换成双幂展开，硬线保持完整。[WindowSoft](Lean/MWZ/WindowSoft.lean) 给出
  $$
    |I_{\rm Dyson}-I_{\rm soft\ line}|
     \le C k_s^2\sum_{\mathsf a}\int |F_{\mathsf a}|\,\prod_i a_i^4\,d\eta_i .
  $$
  $F_{\mathsf a}$ 是取掉中心软线后的所有因子。常数及小动量区间在固定模型和时间窗口内与其余权重无关。权重本身可以变，因而断言整个误差为 $O(k_s^2)$ 需要右侧的积分和一致有界。这里未将有限窗口的估计直接用于撤掉截断后的积分。
- [混合与有限部分](Lean/MWZ/EndpointInputs.lean)　`hard_both` 在 $y=\pm\mu$ 调用已有的共同晚时上限证明，包含两类 mixing。`soft` 对软 mixing 的两条频率、两个 SK 分支使用原有估计，给出固定外层调节下两条和三条硬腿的归一化余项趋零，也保留 $\sqrt{k}(1/(-b)+4/e^2)\to0$ 的联合极限条件。这两项实例化的是 §6.1 的约化积分。
  
  `finite_part` 明示选取的有限部处方，并验证该积分的值。对于两个 Wightman 权重相同的项，`balanced` 进一步证明时序修正和边界减项在该组合中都精确为零，直接给出未减除的轮廓积分的迭代极限。附录 A 的两个 nonlocal 分量属于这个情形。权重不等的 local 分量仍按有限部处理。

## 三、结论边界

- 原变量部分对固定早时端点成立，没有把早时 Abel 极限与软极限交换。它处理各时序区内的普通函数，未处理对时间排序阶跃函数求导可能产生的等时分布项。
- 从原作用量到顶点、从指定连线到收敛均有证明。还未从原变量的 Dyson 展开自动生成所有连线，或证明原、旋转变量完整的同截断 SK 求和相等。因此不能据此宣称已由 Lean 证明旋转变量所有同阶图的晚时发散相消。
- [SectionSix.finite](Lean/MWZ/SectionSix.lean) 的两个原有结论继续独立成立。这版没有把整个 §6.2 到 §6.1 的过渡作为假设加入该定理，也未证明这一完整过渡。

[证明依赖检查](ProofDependencies.lean) 追踪 `action_exchange` 是否实际用到原作用量、三项顶点提取与共同极限，也追踪旋转变量三类图、软线余项与端点定理。复验命令见 [README](README.md)。

