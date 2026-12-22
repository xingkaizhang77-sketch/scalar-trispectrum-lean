# 三类软重场领头信号的独立核查

以 02_核心计算/07_Lean验证/v3-central-general 中 MWZ.General.main 为准。文件名默认相对于 Lean/MWZ，Clock/ 开头的文件在 Lean/Clock。main.tex 指随包稿。已复核收敛路径和任意变向路径，以及它们与投影后波形的衔接。本文区分论文规定的输入、可直接从定理推出的结果、实际量词和仍应核实的衔接。

## 结论

**对按信号切割规则定义的投影，三类路径的领头信号都已从固定非零软模的积分读出，并接回与正文大参数结果共用的有限参数波形。** 这里采用代码给定的早、晚时处方。没有找到附录公式中的振幅、相位、频率、重数或干涉符号错误。未见新增耦合、质量层级或拟合输入。

| 核查对象 | 判定 | 决定结论的接口 |
|---|---|---|
| 模型、背景、传播子及顶点 | 已证或按论文指定 | 给出候选模式并证明在正频、正则对易关系下传播子唯一。微扰划分取自式 (2.9) 及脚注 |
| 选图 | 已证 | A 按指定 12\|34 分割，B、C 按指定外部软腿。两种外部软腿的反向排除均允许方向不收敛 |
| A 的一般路径 | 已证投影后的信号 | 非零软模时同对可不等模，任意两个正硬尺度，允许两对能量相等及另一对角线也趋零。实际四模都进入最终比较 |
| B 的外部单软 | 已证 | 非零软模时四条外腿的三动量严格守恒，三硬腿不必闭合。三硬模有极限，四腿的方向均可变化。动量以极限三硬模总和为单位 |
| C 的挤压 | 已证，并有硬尺度紧区间上的一致估计 | 任意变向、实际两硬模可漂移。最终与含实际两硬模的式 (C.7) 比较 |
| 有限参数到大参数 | 已证 | GeneralBridge 直接连接物理读数与 Central.A、B、C。仅对已经提取的领头波形再作大参数极限 |

最重要的界线在 A。lean-section.tex 10 明确先分离有序对易子，main.tex 2239、2267 还陈述有序项按硬能量比展开没有振荡幂。一般非零软模下，代码已经证明该项如何从原积分中准确分离。若需要从硬比上的幂次性质本身推出它不含 local 信号，第 8 节说明现有证据能到哪一步。这个区分直接关系到怎样表述所证明的物理命题。

## 1. 总定理和量词

- WindowVertex.lean 38–48 把 α、Λ、c、λ、M² 取成实数，要求 Λ>0 及 M²+(1−c)λ²>9/4。由此 μ 为正。ExchangeMain.lean 110、157–166 另要求 g 0 = −1、α 非零、λ 正。g 0 对应齐次背景宇宙时的逆度规分量。未见 c、α 正号、λ>μ 进入有限参数结论。M² 参数允许比实裸质量平方更宽的范围，不会排除正裸质量。
- CentralSignals.lean 16–42 的 Data 只是把三类信号数据放在一处。A 的 k、t 是两对硬腿各自的极限模，均为任意正数。B 的 x、y、z 为正且每条小于其和的一半，r 为正。C 可自由选正 k、s。任取一组有效数据后，AttachShape.lean 22–59、CentralSignals.lean 40–42 构造相应硬三角形。其他分量可以用任意允许数据补齐，因此三组数据共用字段不会造成某个观测量单独不可取。
- GeneralMain.lean 26–56 的 Verified 给出物理路径与读数比较、A 的投影、同一硬端核在两种读数下的对应和有序参考、A 和 C 在正硬模紧区间上的一致性、B 与 C 的单位归一化、B 的有量纲路径、循环代表与求和前各项的边界值，以及任意方向的外部单软和挤压三点。GeneralBridge.lean 23–33 的 Inputs 包含全部 Exchange.Verified、一般坍缩 Result，以及三条与同一个 Central 读数比较的极限。每个字段的证据在下文按物理对象列出。
- ExchangeMain.lean 76–108 的 Verified 除了旧的 tree、正阻尼的估计和代表路径，还给出 collapsedEnds、singleRead 和 squeezedRead 等更强字段。核查物理极限必须读后者。110–155 中从背景存在性取同一 f 及 f 0 = p.BG，用 External.produce 得到混合线 P 的 Physical 证书，再应用 Prepared 和其他中间条件。主定理没有接收“已取得正确积分值”的外部证明。
- main.tex 81–181、185–256、262–329 列出模型与自由理论选择。lean-section.tex 5、10、28、32 仍描述旧版等模、有限部和 projected 的范围。此处按本次指定目标核对，未把旧版的等模措辞拿来豁免一般路径。

## 2. 从原作用量到有限区间积分

### 2.1 背景和自由收缩

- Action.lean 13–62 从原拉氏量逐分量验证场重定义的导数、交叉项抵消和质量修正。66–80、95–115 把给定慢滚背景和涨落分解代入，给出二、三、四次混合项及五阶余项。用的是论文的领头慢滚背景。BackgroundSolution.lean 65、96、125–165、170–198 给重场 Euler 方程、任意初值解、齐次衰减及有界驱动解的唯一性。PastBound 选择丢弃衰减齐次模后的精确代表，bounded_solution 已构造该解，无需读者再接受附加初值。
- WindowSection.lean 11–42 用同一解得到各时刻的展开与梯度配对，WindowTaylor.lean 18–38、WindowVertex.lean 74–137 将它们与用于树图的顶点系数核对，包含不同导数位置和重场取向。自由理论的划分由第二章式 (2.9) 和脚注指定。动能、质量修正的纯轻场项可在 Classification.lean 710–742 的 contact 里找到，带两个背景或一个源与一个背景，均为源二阶。它们未被偷偷改入自由传播子。
- Quantization.lean 22–29、41–67、69–103 从自由 Fourier 模的变分式检查方程，使用明确给出的候选模式，验证正频与正则对易关系、输运和单位相位唯一性。WindowPhysical.lean 32–59 已把相位无关性落实到两条 SK 支路上的轻场外腿、时间导数和重场线。该过程不借助一个“假定传播子正确”的命题。自由二次项的选取、Fourier 约定与 SK 收缩规则属于输入。
- WindowMeasure.lean 19–49 将作用量求出的顶点与图积分所用因子对接。有限区间积分以负时间的真实权重定义，51–108 检查连续性和收敛。Spec.Regular 要求实际取用的内线模长非零。取极限时只应将 Regular 用在非零软动量及正硬模处，绝不能代入零动量重场模式。

### 2.2 生成和选择图

- Classification.lean 94–110、139–158、469–487、518–563、680–704、710–742、780–793 将涨落展开、各顶点的源次数与 Λ 次数、连通树条件、重场守恒和三四点类别联系起来。power_count 和 Data.full_expansion 可独立调用。WindowPhysical.lean 15–28 的 Families 以源次数二且多于一个顶点为前提调用 exchanges。纯轻场接触没有所指定的软重场内线。没有发现借此遗漏同阶软重场图的证据。
- SelectionProof.lean 53–122、127–151，SelectionLedger.lean 68–85 和 SelectionAllCuts.lean 87–124 按切开内线所得的外腿标签及动量守恒给出判别，配合外腿重标、带电取向和固定阶的 Wick 图。WindowFamily.lean 13–35、51–75 把坍缩、外部单软、挤压清单核至 98、112、28 个求和槽位，单软图 (c) 的两个内线接法合在同一槽内。SelectionRead.lean 36–54 把已筛选行按图和导数重新展开后与原清单相等，故这里不是以要得到的图数代替证明。
- A 的目标是指定 12|34 的重场线。SelectionSoft.lean 35–52 从分割与守恒得到这条线随软对角线趋零。排除 (d)、(e) 只需它们切开后孤立单个硬外腿，无须加入其他对角线必硬的假定。B 的 123|4 和 C 的 12|3 还可用 SelectionAllCuts.lean 95–124 在软极限构型下作双向判别。
- GeneralPairSelection.lean 15–37、41–88 对 A 的每个实际切面给出同一固定内线的四条外腿的分割及对应的三动量方向，证明该动量随软对角线取小。GeneralThird.lean 13–16、32–48、50–90 对 C 用守恒与正硬模极限证明任意变向下的反向排除。B 若限于 PhysicalPath，可直接用 SelectionAllCuts.lean 135–166。对于新 Path 中任意变向的单软四点，GeneralFourth.lean 13–16、32–52、55–96 将实际软向量填进第四个槽位。由 rigid4，被排除项的每个切面都可取一个硬外腿或一个硬外腿加软腿为一侧。在后一种情况下模长与相应硬模的差至多为 q，极限保持严格正。选中项反向由实际动量守恒推出至少一根内线的模趋零。

### 2.3 从图清单到解析计算究竟核了什么

WindowPicks.lean 28–80 的 start 和 finish 分别用 dyson 和显式 rhs，Pick.check 针对每一项把通道、SK 指标、被积函数落实到同一具体动量。WindowFamily.lean 77–101 再做有限求和。后续的 AttachSoft.lean 19–36、41–57、65–81，AttachPath.lean 51–68 和 LineEntry.lean 16–58 对待算积分采用相同 spec、wickAt，并调用 diagram 的逐点结论。由此可以追踪到相同的被积函数。不能只看总定理里用了两个分立字段就认定脱节。

## 3. A 的参考问题与相位

1. **等模参考问题**。ExchangeMain.lean 78–81 以 Probe.Geometry.quad D.k D.t 为路径。PhaseAngle.lean 8–20 的 Aligned 要求两对腿各自逐模等于极限值。SampleProject.lean 47–58 的 read 还是 PhaseSample.lean 21–59 的三点同相采样。该采样在保持复幂的同时消除硬腿夹角导致的二次和四次项，有精确的插值证明。这是实在的投影操作。即使 k、t 是任意独立正数，也不能据此单独推出非零 s 时四腿模长可变，或无投影的单个通道读数具有同样的有限部。
2. **频率、端点和加回**。SampleChannel.lean 14–27 以同一清单定义完整重场模式与 approxMode 之差。ExchangeOrderRead.lean 19–35 的 subtracted 是受同一逐顶点调节的完整模式采样减去极限硬几何上的参考通道。ExchangeOrderSignal.lean 16–32、37–66 给有限窗口 e=0 时的重建等式，扣除 Central.boundary 后精确分成 subtracted、Local.four 和 orderedBulk。CentralSeparation.lean 11–27 已把两个顶点时间相等处和积分区间两端产生的边界项单独定位。其余项是两独立时间的目标读数。该边界分离与研究范围一致。
3. **极限次序**。不应仅看 ExchangeOrderRead.lean 25–35 的 switchValue。ExchangeOrderedEnds.lean 75–90、93–135 证明对充分小的固定正 s，先在固定正 e 下处理过去无穷和末时，再撤 e，并证明与既有 endValue 相等，且 residue 随 s→0 趋零。这里保留调节的中间估计已经被接到撤调节后的极限。该项在代表路径上已闭合。
4. **局域项不会被有序项覆盖**。CentralSeparation.lean 37–55 对任意正硬比排序，包含比值一。CentralPrescription.lean 18–45、47–71、77–83 在有序核中分离到 n+4 次的整数幂，证明余下有序积分收敛到相应级数。h=1 用包含端点的级数，h<1 另有普通幂级数。CentralResult.lean 12–43、48–66 对参考积分同时给矩形及轮廓表示，证明两者取相同值和唯一性。CentralComponents.lean 52–59、67–85 由 treeFP 的读数减去已算出的有序级数；signed 两支各自保留 local，crossed 两支保留 nonlocal，端点系数各自核对。此处没有把整个 orderedBulk 设为零，也没有把关于软对角线的非解析性当成识别 local 的判据。最终读数与减去整数项的阶数无关。
5. **处方的精确范围**。代表路径上完整采样减参考的积分逐顶点阻尼，参考的矩形部分采用 MeanShared.lean 4–5、31–37 的两个独立初始时刻、同一阻尼和同一末时，有序部分按 CentralPrescription 作整数幂减法。ExchangeOrderSignal.lean 21–26 的原式重建在未加阻尼的有限窗口成立，不能把这条等式本身当成对任意共同有限调节参数的逐项恒等式。采用代码规定的分块有限部时，参考项和差项都已求值。若要主张从另一种单一调节定义出发，也要能指出两者对目标系数的相等证明。

一般路径在第 8 节单独核对。不把这条参考路径的特殊条件施加给 General.Path。

## 4. B、C 共用的软混合和参考项

- LineSource.lean 14–65 将软端两个混合顶点、两支 SK 求和及排序传播子写在同一积分中。LineLimit.lean 11–39 的 Physical.actual 是对每个正软模、每个固定负的硬端时间，先撤软混合积分的早晚时截断，produce 给出该证书。没有假设每一支原始时间积分单独在零时刻收敛。LineLimit.lean 42–59 完整保留两支复幂和余项，余项仍依赖 q 乘硬端时间。外部单软和挤压均未把软混合顶点替换成固定有限过去时刻的逐点展开。
- TriadSoft.lean 15–27、36–60 的 physical 是已撤内线截断的量乘以 q³。centered 扣除固定外点的动量无关项。这个被减量的解析表达是从 analytic_limit 推出，physical_eq 是对每个正 q 的精确分解。AttachTest.lean 15–18 的 extract 以相同方式定义目标软线部分。该扣除发生在外侧硬积分之前，保留完整余项。对已限定的软线传播信号，这一步是先从确定的内线解分离特解。无需假定将整个外侧积分与软极限交换。
- ExchangeReference.lean 34–71、ExchangeFP.lean 93–138 处理另一个性质不同的减项。非导数直接图在硬端提出的常数参考积分含末时对数。先在固定 q 扣除约定的对数，再把极限精确写成 q 的 3/2−iλ 次幂乘常数与 log q 的线性组合。ExchangeDirectFP.lean 14–16、43–65、72–83 恢复实际积分的有限值，含减去 L 倍参考读数的项，证明它在两次采样中均为软次阶。B(d) 的 L 是由三条实际硬腿决定的常数，C 的 L 随两条硬模变化。此减项有恢复和估计，未被直接按零处理。
- ExchangeAbelTerminal.lean 13–29 的 Terminal 要求在充分小的每个正 q 上先有 e→0 的极限，然后才对撤掉 e 的函数采样。ExchangeAbelReconstruct.lean 14–55 的 reconstruct 对任何复函数成立，两次伸缩采样可精确反演，Terminal.waveform 将两支极限还原为整个波形。分母条件是 μ≠0。λ=μ 时差频退化为常数，推导仍有效，未以除以 λ−μ 的方式丢掉参数点。

## 5. B 的外部单软四点

### 5.1 物理动量与范围

main.tex 999–1013、1226–1244、2615–2634 取硬腿非退化三角形的领头几何。CentralSignals.lean 36–42 和 AttachWeights.lean 9–24 定义归一化的三硬模，K 2、K 0、K 1 分别对应 r、t、u，随后循环。ExchangeBoxGeometry.lean 14–17 的 PhysicalPath 要求 X→K，并对充分小的正 q 要求 X q 0 + X q 1 + X q 2 + ray q = 0。19–38 给出可取的实例 balance，44–65 推出极限时闭合、对角线偏移界和循环后仍守恒。非零时没有先让三个硬腿闭合，亦没有强加某条硬腿的模长独自吸收全部偏移。

**真实路径与参考路径的区别。** 上一段的 PhysicalPath 只服务于沿收敛子列计算。GeneralBPath.lean 14–25 的 Path 仅要求软腿模长在足够小的正 q 上等于 q、四条外腿的三动量守恒，以及三个硬模分别趋于 D.y/T、D.z/T、D.x/T。方向不必有极限，X 的第四个及更高槽位均未当成物理信息。D 允许任意非退化三角形。对分量的固定次序只是图中外腿的命名。第 5.3 节说明怎样将物理族直接接回上面的中间引理。

### 5.2 从每一个 Wick 核到完整信号

1. 选图的结果是 Window.single 中 112 个 Item。WindowFamily.lean 16–22、61–76 定义了四类代表，图 (c) 的两个 Wick 缩并已经包含在一个 Item 中。SelectionRead.lean 44–54 的 Bundles 反向展开回选图后的全部 Item，58–89 的 Routes 核对每项所允许的重排，102–116 的 hard_eq 比对的两边都已经是循环代表。因而“有且仅有这些外腿分配、每个槽位的重数正确”有实证。第 5.3 节核对了从 Window.integrals 原样追溯总和时的数值重排。
2. 对每项 Wick 收缩，WindowPicks.lean 42–85 同时核对独立 Dyson 输入及各时空点的右端。AttachSoft.lean 13–35、36–57、58–80 的 rawD、rawB、rawE 使用同一个 wickAt 与相应 spec；这些引理精确地把两个软混合顶点和两支 SK 求和，写成硬端乘 lineAt。BoxGraphs.lean 11–24 的 dTerm、bTerm、eTerm、cPath、cTerm 从同一被积式应用 AttachTest.lean 15–18 的 extract，原式里的软动量仍为正数。固定外点扣去的初值来自 TriadSoft.lean 15–60 的解分解。它是软线目标的定义所排除的特解。在非零 q 上完整保留了该解扣除特解后的余项。
3. 图 (c) 两接法不能先把两条对角线都代成一个硬模。ExchangeBoxInnerWick.lean 24–32、56–71 的内层对象确实分别使用 K 0 + K 1 和 K 0 + ray q。ExchangeSurfaceCWick.lean 14–44 的 CEquals 把 Wick 计算的内点直接读到 cWick。ExchangeChargedWick.lean 14–44、47–67 的 raw 按 s.isSome 选 (b) 与 (c)，按布尔值区分 (c) 的两条连接。ExchangeChargedResolve.lean 15–26、28–58 将已完成混合积分的两接法和 (b) 继续积分到外点。ExchangeChargedPlaced.lean 14–22、24–56、58–77 在 Placement.reached 的右端和 terminal 的左端明确共用 physical，另有 measured 保证该积分存在。这里没有把 cWick 的值或撤阻尼后的极限作为新假设。
4. 图 (e) 的三循环经 ExchangeSurfaceEWick.lean 20–36、44–72，ExchangeSurfaceECombine.lean 30–36、45–76、84–105 给出同一 exterior 的端点读取和参考积分。图 (d) 的与软动量相关的末时对数减项在 ExchangeDirectFP.lean 14–16、43–65 处理，ExchangeDirectAbel.lean 21–39、43–74 在释放调节后的 rest_zero 中带回有限参考贡献。三重积硬端常数由 ExchangeDirectPlaced.lean 16–26 的非零 q 实际外腿给出。没有在取边界值前把它冻结到极限硬端。
5. ExchangeChargedAlign.lean 12–42 给每个循环同一复数的 Terminal 与 SK.Reads。ExchangeSingleSum.lean 44–57 把这些复数分别求和，(b) 依 x、y、z，(c) 依 y、z、x，(d) 与 (e) 的系数都在。由 s.unique h₂ 在同一参考积分上确定该和，才把其值代入 h₁。ExchangeSingleFinal.lean 44–56 实际提供三种 CEquals 和两个符号的整个 Placed，(c) 没有仅通过附录系数“反填”原积分。
6. ExchangeSingleWave.lean 28–55 的符号反转是必要的。附录分支 v 对应 q 的 −iv 次幂，另乘 q 的 iλ 次幂。57–70 以两个分支重建实际积分的实部。ExchangeAbelReconstruct.lean 14–38 的 reconstruct 对任意 H 成立，两个采样值均沿同一实际动量族评价。40–55 的误差极限只用相位模为一。含 λ=μ 的情形不会在重建中除以零，也未将实部、绝对值或相位先行丢弃。

**adjusted 的角色**。AttachShift.lean 33–39 将带有限截止的非导数积分与已完成端点极限的修正项相加。ExchangeBoxInner.lean 18–39、41–77 从 charge reversal 和物理混合解证明 rawHard 与 adjusted 在固定负外点上具有同一极限。进一步，ExchangeSurfaceFinal.lean 23–44、46–68 的 pinched 和 joint 分别对 (c) 与 (e) 证明参考混合线与物理解之差在外侧积分后的 SK 读数为零。ExchangeChargedJoin.lean 15–68 和 ExchangeSurfaceECombine.lean 45–68 显式将此差补回。因此这里既有逐点结论，也有作用在参考外积上的结论。后者用到了严格三角不等式，正由非退化三角形保证。不能将物理解与有限共同窗口的 adjusted 在每个有限窗口直接等同。

### 5.3 循环代表、尺度与方向

**循环代表。** GeneralCyclic.lean 14–34、42–84 把 (b)、(e) 两条同类外腿的对换、(d) 三条外腿的循环替换及 (c) 两个硬顶点的同步置换直接证明为相同的有限时间窗积分。对 (c) 用 WindowCross.lean 26–46 的逐点等式和 swap_sk，同时交换两顶点的时间和 SK 标号。保留两个缩并的和，避免逐项分割未验证收敛的积分。GeneralCyclic.lean 88–143、150–184 再由此证明 Window.single、按软线选出的清单与循环代表清单的数值相等。GeneralBRegular.lean 13–40、44–60 从实际三模极限和严格动量守恒推得充分小正 q 时每根必要内线的模长严格为正。故可在整条路径上应用 Dyson 到该清单的等式。GeneralMain.lean 39–42、70–75 的 cyclic 段将它接到转轴后实际使用的循环代表。

**尺度。** 归一化后的物理族为 X，软模 q 是 k₄/T，其中 T 是极限时的硬模之和。ExchangeBoxGeometry.lean 14–17 和 ExchangeSingleWave.lean 15–26 的定义一致。根据 Clock/ExternalFactors.lean 14–30、43–49 和 Clock/MomentumWave.lean 211–245、255–260，附录硬端的比值及三硬腿的外部归一化有证明，后者第 255–256 行明确将混合硬端的时间从起点量成 1/T 的单位。GeneralScale.lean 10–24 已核实，重新乘回 Triangle.norm、Attach.norm 及除去 External.pref 之后，B 的总实部前因子恰为 2/T⁹。这里取实部前已有两种取向相加产生的因子二。

GeneralPhysical.lean 14–24 的 Dimensional 接受带量纲动量，21–58 在整条路径上把软模 r 写为 Tq，所有外腿同时除以 T，证明归一化路径满足上述 Path。60–75 的 PhysicalResult 将读数以原软模和原三硬模极限写回 TeX.singleFinite。单位始终由极限时的硬模之和固定，非零 q 时没有把当下的硬模之和强行定为 T。该做法直接在这一单位下定义 SK 核并恢复外部因子，避免在两个不同时间变量下重复寻找边界值。

**朝向。** GeneralRotation.lean 25–87、90–123 逐点构造正交变换，将当前软腿置于第一坐标轴，保持每个动量模、所有内积与各对角线模。131–171 的 withSoft、cut 和 wire 把转轴前后的每根 Wick 内线逐项联系起来。GeneralRotationWick.lean 15–34、57–74、77–101 进一步对所有外腿排列和两种缩并证明输入权重、显式被积函数、有限窗口的全部积分及 Dyson 求和不变。这里的等式在每个足够小的 q 上成立，无需一个在 q→0 时收敛的坐标系。

**由收敛子列推到任意路径。** GeneralCluster.lean 16–38、40–102 从任一违背结论的序列出发，对已转轴的硬矢量取收敛子列。极限三角形按守恒闭合。patch 用真实子列上的点与其余位置的一个守恒参考路径拼成 PhysicalPath。GeneralBPath.lean 29–49 与 52–61 要求可转移的命题只依赖这一个 q 上的动量，same_point 把这一点核到每个调节量上的四类实际积分。GeneralBSignal.lean 12–28、30–59 由此分别转移固定 q 上的撤阻尼极限存在性、两支复相位与各自系数之和的误差趋零、实部波形与 TeX.singleFinite 的归一化误差趋零。采样反演先在收敛子列的补全路径中重建整个波形，再把单点波形命题转回实际路径。代码没有假定两条路径在第二个采样点也重合。

### 5.4 任意变向路径上的每项边界值

GeneralBEndpoints.lean 20–55 给出当前 q 的 EndsAt。各项内部把路径写成常值函数，只在该 q 处调用，用的是该点的真实动量，没有把不同 q 的三角形冻结成同一个极限三角形。

- 61–104 的 neutral_at、current_at、hard_at 对 (b) 和 (c) 的每个外侧 SK 符号以及 (c) 的两种内部连接分别给出内层 Wick 项到物理混合线的极限、外层对每个正阻尼的可积性和撤阻尼后的边界值。对 (c) 还包含混合顶点最内层积分到 cWick 的等式。对 (e) 分别证明两个外侧符号的内层极限、外层积分端点极限及撤阻尼后的边界值。
- 106–125 的 direct_at 针对 (d) 经 SK 求和后实行对数有限部减法的积分，先证时间端点极限。随后用三硬模均为正除去非零的 Triangle.norm，直接得到未乘该因子的撤阻尼极限。
- 128–146 调用 Path.transfer，一次获得三个循环、全部上述内积分和求和前的边界值。GeneralMain.lean 49、66 的 endsB 在同一条实际路径上给出该结论。因而在任意变向路径中，sum 的极限存在性和每个组成积分的存在性都有各自证据。

## 6. C 的挤压三点

ExchangeSqueezedPathGeometry.lean 15–53 的 Moving 给出软腿模等于 q，三矢量在充分小的正 q 上守恒，只假定一条硬模趋向 R>0。另一模趋向同一 R 由守恒推出，硬腿点积的极限也由三者模长决定。方向可整体或相对变化，不要求任一硬腿方向收敛。软腿模的全正 q 条件只固定参数化，任一充分小的正 q 路径可在远离零处按需延拓，drift 给出真实实例。

1. 新增的 GeneralThird.lean 13–16、32–48、50–90 已按实际 External.route 用软腿趋零与两硬模趋于正值证明三点选图的双向判定。它不依赖硬矢量有极限。
2. ExchangeArmFP.lean 18–26、41–62 与 ExchangeArmTerminal.lean 25–33、37–74 为 T.none 的实际双硬模归一化和有限参考值提供释放次序。ExchangeGradientWick.lean 73–90，ExchangeGradientTerminal.lean 14–28、35–71 分别为 T.some 的两种导数结构建立原 Wick 表达、带阻尼的真实积分及 Terminal。随动点积在 ExchangeSqueezedPathGeometry.lean 41–53 经守恒与两硬模的极限处理。不存在为方便积分就把实际两腿点积先定为 −R² 的步骤。
3. ExchangeSqueezedPathMix.lean 17–34、45–77 的 mixRows 包含真实的 i q、j q、s q。contract 只按软线径向性化为标准方向。surface_eq 先完成内层混合积分，再给外侧核。ExchangeSqueezedPathMixRead.lean 17–30、48–71 对每个硬交换位置及两支 SK 给出实际积分极限，在 c 与 c.swap 各调用一次。ExchangeSqueezedPathCombined.lean 23–35 通过 fixedLimit 与 pair_reduction 的同一极限唯一性取得 mixValue。此时才允许两位置共享 R 模下的值。
4. ExchangeGradientSum.lean 18–41、43–56、62–83 在相同归一化下加总三部分，先证明 vertex_total，再用 oriented_eq 复原 q 的相位和公共因子，最后加共轭并与 TeX.squeezedFinite 比较。GeneralScale.lean 25–31 直接证明还原后的外部归一化为一。旧 LineRaw.lean 23–25、32–62 的 ledger、exact_split 是在共同有限 e、x 上的恒等式，LineTotal.lean 12–28 此后采用了原顺序。新版 sumC 从原始 T、U 的正取向 Wick 核逐项积分，再显式加共轭。它不依赖先前有限窗内的软展开，也用不到对旧 ledger 的另一种积分次序作普遍等价证明。
5. 对两种取向，AttachShape.lean 61–73 与 LineCharge.lean 43–59、LineRaw.lean 32–45 给具体内线、支路反转和共轭的关系。新 sumC、observable 选一支计算并恢复其共轭。这里取实部的符号、因子二是可追溯的。若要再写一个从包含两种取向的总积分到这一正取向表达式的整体恒等式，可逐层使用 integral_conj 和连续共轭，包括对数有限部的共轭。没有发现需要独立求一个新的积分值。
6. GeneralCActual.lean 17–45 将式 (C.7) 中的 q^(3/2) 公共因子换回硬模系数。47–68 用三角恒等式将不收敛的软相位留作有界乘子，只对实际硬模依赖的两个系数取极限。70–84 给同一条 sumC 与实际硬模下 TeX.squeezedFinite 的比较。GeneralMain.lean 51–56、67–69 已接入该引理，保留此前的 R、R 参考比较。不存在仅对静止的等模硬腿求值的问题。
7. GeneralCUniform.lean 12–32、34–77 和 GeneralMain.lean 50、66 还给出对整个正硬模紧区间的一致估计。只需两硬模平均值落在给定区间、有三动量守恒且软腿模长为 q。对任意给定误差，所有足够小的正 q 与该范围内的全部三向量都满足撤阻尼极限存在及实际两硬模波形误差界。第 72 行将三点数据嵌入四个向量，仅为复用关于紧区间的 transfer_all。三点求值仍用 sumC。point 已证明恒定路径表示与任意路径在给定 q 上有相同的被积值。

## 7. 三个物理读数与后续大参数极限

- main.tex 2409–2446、2615–2634、2698–2716 对应 Clock/ManuscriptFinite.lean 10–22、24–39、41–51 的三个目标。main.tex 960–981、1226–1244、2738–2751 对应 Clock/ManuscriptWave.lean 9–19，包含 λ−μ、两种外部软腿的 −δ₀，以及三角形形状函数。Clock/FiniteMatch.lean 21–55 和 Clock/ExternalFactors.lean 25–63 给内部积分式到这些目标的归一化核对。
- CentralSignals.lean 44–55、89–92、139–140 的 Placed 在各个正动量上给投影波形和上述 TeX 函数的等式。A、B、C 的物理端点结论分别以 TeX.collapsedFinite、q^(3/2) × TeX.singleFinite 和 q^(3/2) × TeX.squeezedFinite 为目标，故可通过同一 TeX 函数接到 Placed。B 取 D.r=Tq，C 取 D.k=R、D.s=q，A 取 D.s=s。此处是比较同一领头波形。大参数极限不直接作用于尚含软动量余项的有限动量积分。
- CentralLarge.lean 12–23 的 scale 固定 α、Λ、c 并随 n 改写裸质量平方以实现 μ→nμ、λ→nλ。25–59 的 Leading 在固定动量下取 n→∞，给 A、B 的绝对误差 o(n⁻¹) 及 C 的 o(n⁻²)。没有除以振幅，包含各分量干涉导致领头系数为零的情形。λ>μ 仅在这一步进入。
- GeneralBridge.lean 15–19 只改动正动量 r 或 s，不改变理论、硬比和方向。35–60 用同一 p 的 Exchange.verify 证明 A、B、C 三个路径读数与 Central 波形的归一化差趋零。B 的归一化软参量 q 乘 T 得到 D.r，K 仍为同一归一化硬三角形。C 的正 q 直接送入 Central.C。三项都有显式等式或趋零差。GeneralMain.lean 43–48、76–91 更把 B 的对照式推广到硬矢量和软方向均无极限的路径。右侧 K 只需满足 Central.route D K，任何一个与极限硬模相符的闭合三角形都给出相同目标。
- GeneralMain.lean 95–104 为每个 n>0 构造完整的 Verified，并把该 n 的 paths.built.tree.finite 传给 CentralLarge.lean 37–60 中的 asymptotic。大参数证明以同一波形的精确有限参数等式为前提，已由上一步提供。物理软极限和同比放大参数是顺序使用的两个命题。这里没有假设软动量的余项对任意大的 n 一致。

## 8. A 的四个实际外腿动量、时间边界和投影

### 8.1 对角线和一般硬比

- GeneralPath.lean 15–18 的 Path 仅要求对充分小的正 s 守恒、第一对外腿的矢量和之模等于 s，以及两对硬能量和分别趋于两个正数。22–54 推出第二对矢量和的模也趋于零，并得到四个硬模各自的极限，56–76 推出 Config 所需的一致正下界和上界。技术区间 s<d/24 是从路径推出的充分小条件。不存在预设额外硬比或等模的条件。
- GeneralDiffConfig.lean 17–22 的 Config 量化任意四个外腿，要求硬模落入正的有界带、矢量守恒及小对角线。Config 本身不要求位于同对的两条腿在非零 s 时等模。GeneralDyson.lean 16–31、59–87、162–177 分别把 mag (K 0 + K 1) = s 明写在有限窗口物理读数与调节后的等式中，选中的完整模式通道与同一外腿配置的 Dyson 积分相等。无需限制 13|24、14|23 的对角线。
- GeneralMain.lean 28–30、60–62 的 projected 和 protocol 都使用 anyCollapsed 在同一个 X 上的结论。GeneralRecovery.lean 71–75 依据 path.physical 的第二个等式，将 s 确定为真实对角线的模长。GeneralRegression.lean 10–35、41–54 实际应用于两条非对称路径，其中一条还令另一通道的对角线同时趋零。57–64 将 α<0、λ=μ 的实例代入一般 A 的实际四模结论。
- GeneralUniform.lean 17–22、31–101、103–114 的 Uniform 甚至允许两对硬模平均值在任一给定的正实数紧区间内变化。对每个 ε>0，充分小的所有 s 和符合条件的每组外腿都得到 Fixed、Recovery 及实际波形误差小于 ε。证法用紧性取子列，将反例补全为一条可应用 Path 的守恒路径。该结论针对已按处方积分的投影读数。

### 8.2 从原始积分读取

- GeneralRealEnds.lean 21–30、70–79 先对每个正阻尼处理完整模式减近似模式。GeneralDiffEnds.lean 13–21、38–52 的 ready 随后给同一 X s 的过去端、末时端、撤去阻尼和软余项极限。这里确实直接用了 Sample.error，未对三个不同软尺度采样。GeneralReading.lean 107–128 用同一条路径的实际对角线等式同时调用 GeneralDyson.read 与 ready。
- 对近似模式的矩形部分，GeneralMix.lean 65–80 的 decompose 是实际有限窗口的两个硬端置换恒等式，包含实际外腿与各自反向等模参考的差。82–106、113–144 先做内层混合，给两种取向的转换。GeneralMixLimits.lean 17–24、63–99 的 compare_both 证明两种取向的差在撤去调节后趋零。与 GeneralDirect.lean 31–69、72–108 的直接项一起进入 GeneralEnd.lean 14–29、51–58、86–126。response 用两个参考端的平均值、实际直接项的修正和两种混合摆法的修正来定义。branch 在实际模长趋近同一正数、对角线趋零时得到共同极限，未把实际混合直接设为反向等模混合。
- GeneralSew.lean 25–36、38–97、98–136 的 moving 从硬端各分支的极限得到整个矩形信号的极限，明确保留两支同幂项的有界软相位，以及两支异幂项对硬尺度排序的依赖。两对硬尺度相等时允许每次采用不同的排序。GeneralSewPath.lean 75–99 在 TeX 右端同样保留实际四个硬模，未把软相位视作收敛的量。
- GeneralComponents.lean 25–49 的 Components 对各取向及复幂分别给出 nonlocalTerms、localTerms 的比较。64–102 的 result 由同一个实际硬端、完整模式差和共同参考硬端得出 finite、varying、sampled、unsampled。前两式分别使用极限硬模和真实硬模。后两式把同一读数接回旧参考上的两种写法。一般路径的证明不依赖采样才能成立。

### 8.3 参考量怎样减去、怎样加回

1. GeneralProjection.lean 16–40 的 placed 是用两组反向等模参考加上实际直接和混合修正得到的硬端值。decomposition 证明在同一有限窗口它恰为 rawAt 加 fix。42–50 的 balanced 是对每个频率分支的等式。两端相乘时，修正项仍会落到一个乘积中。52–66、69–102 实际推导出 cut 等于矩形重组加上 extra。106–113 再得到完整重场模式的读数恰为完整模式与近似模式之差、cut、ordered 三者之和。等能量时的 tie 已放入 ordered。
2. GeneralOrderRelative.lean 14–46、48–85 将 ordered 中的核化成仅在相同 SK 支路和严格时间次序 t<x 才取值的推迟对易子。其两幂乘积精确等于 (−t)³ 乘 (x/t) 的 Δ(v) 次幂，v 取 ±μ。GeneralOrderEdge.lean 13–28、30–68、70–105、107–121 把 extra 化成含末时 w.b 的边界贡献，得到 ordered 等于有序域积分 wedge 减去 boundary。对两个实际硬端逐对排序，包含等能量情形。
3. GeneralRecovery.lean 17–39、43–67、71–75 的 original 是实际外腿下对选定图的 Dyson 求和。reference 是同一四模上仅替换软线的近似模式积分。对于每个有限窗口和每个调节量 e，full 给 original 等于误差积分与 reference 之和。split 再给未加阻尼的 reference 等于 cut 加上 wedge 减 boundary。故重新组合的 adjusted 精确等于受调节误差积分与 atEnds 之和。这里被减的参考与被加回的硬端来自同一四条外腿，原有零阻尼与非零阻尼参考的差亦在 adjusted 的定义中明写。
4. GeneralReading.lean 18–29、55–82、106–128 给 atEnds 及原始误差的边界值。依据 GeneralEnd.lean 14–29、51–84、117–126，反向等模参考使用共同早时的 Abel 读数，直接修正用 GeneralDirect.lean 12–33、72–104 的末时减法，混合修正用 GeneralMix.lean 65–96 与 GeneralMixLimits.lean 17–26、72–99 先完成内线再取外层边界值。在每个充分小的固定正 s 上，Recovery.ends 明确先处理过去端，再处理末时端，然后取 e→0⁺。GeneralDiffEnds 的余项估计作用在这之后。原来只在正阻尼下估计误差的阶段已结束。
5. **同一份硬端核。** GeneralPrescription.lean 16–30 将每项区分为反向等模参考、附带末时减项的直接核和含内层混合积分的核。32–43 的 hard 只列一次核和组合系数。两项反向参考取平均，实际直接项扣去这两项的直接部分平均，再分别加上两种混合摆法各自与参考的差。two 将两个硬端送入同一个 combine，保留实际四模、重场取向、SK 分支与两支复幂。这里变换的是每项的积分规则，保持硬端组合不变。
6. **两种读数怎样对应。** GeneralPrescription.lean 20–30、45–53 的 windowed 给所有项同一窗口。arm_live 用 GeneralDirect.lean 16–21 和 GeneralMix.lean 46–58 的被积函数恒等式还原 placed。switched 对参考取 SK.observation，对直接核作带阻尼积分并加入同一末时减项，对混合核先取内积分的两端极限。reduced 由定义得到两硬端的这种读数恰为 atEnds。混合核的 limUnder 有真实极限且外层积分在正阻尼时可积，见 GeneralMixLimits.lean 17–24、27–46、72–99 及 GeneralReading.lean 25–29、89–101 的 armOK。四种混合摆法均在其中，实际与参考两种内线都已覆盖。
7. **从原积分到波形。** GeneralPrescription.lean 55–82 的 Same.initial 证明有限窗口中未加阻尼的 original 等于完整模式误差、同一核的 windowed 读数和 rest 之和。Same.applied 对每个窗口、e、r 证明 original 减去同一调节下的 reference、再加回该核的 switched 读数，恰为 adjusted。Same.result 据此给出固定正 s 时的过去端、末时端及撤阻尼极限，最终值为 read。84–89 和 GeneralMain.lean 28–30、58–62 从同一个 anyCollapsed 导出 protocol。GeneralComponents.lean 40–49 的 finite、varying 和 GeneralBridge.lean 23–27、40–45 的 A 都接收这一个 read。故有限窗口等式和实际处方下的求值可在核的层次逐项核对。整条推导只需要上述分块处方，无需假设两种读数在有限调节下数值相等。

### 8.4 有序项如何对照参考积分

lean-section.tex 第 10 行把分离有序对易子写进信号的定义。对于该投影，第 8.3 节给出完整重组和固定非零软模下的读数。针对 main.tex 2239、2267 关于有序项的硬动量比展开，需分别核实如下两个结果。

- GeneralOrderResult.lean 17–31、35–54、57–94 在每个固定时间窗中证明真实四腿的有序项趋向参考的 orderedBulk 加上可分解的边界项。GeneralOrderSorting.lean 给出排序后的极限，允许两对能量趋于相等且顺序来回变化。对参考 orderedBulk 所用的有序核，Reference.powers、regulator、value 给出整数幂分离和积分值，覆盖等能量端点。
- GeneralOrderMoving.lean 15–38、79–108、110–133 对每个充分小的实际正 s 使用两对能量和之比与四个实际硬模的归一化来评价有序参考核。先完成参考核的边界值，再让 s→0，证明归一化的结果趋向同一 Central.tailValue。GeneralOrderAngular.lean 18–50、52–88 对角积分给出一致上界和连续性。比值一无需从开区间逐项延拓幂级数。

后一个命题的 observed 使用 Central.truncated 的参考核。前一个命题对 General.ordered 给出真实的有限时间窗结论。若要进一步证明未作信号投影前的完整有序时间积分也具有该读数，还需证明对这一项撤掉调节之后，真实不等模与该参考核的差随 s 趋零。现有两条定理不能互换主语。按已明确的信号投影，三组领头波形的证明不依赖该更强的等式。

## 9. 核查结果

### 9.1 额外前提与范围

**已证。** 同一套论文微扰输入下，投影后的 A、B、C 都已读到有限参数波形并与大参数主定理共用解析表达式。假设中没有发现额外的硬比层级、耦合正号、λ 与 μ 不相等或边界项为零等要求。晚时发散的有限部以及所用早时调节规则是明确的处方。

**输入和证明的边界。** 单软四点在极限硬尺度给定的单位下计算，各时间边界按分块处方处理。式 (2.9)、该式脚注和目标信号的切割规则是论文输入。循环代表、量纲恢复、实际软线和硬腿的选取及其领头极限都有独立核对。没有发现须另行由用户选择的模型参数、物理分支或边界条件。关于有序项参考核与原始有序积分的区分见第 8.4 节。

### 9.2 实际检查

- 采用 Lean 4.36.0 与本工程现有依赖缓存，将编译警告视为错误。分别复核 GeneralPrescription.lean、GeneralMain.lean，将 GeneralRegression.lean 与以下声明检查一并经标准输入送入 Lean。读取 Verified、Inputs、Recovery、EndsAt、Signal、MovingReference、Protocol.Same 七个结构的字段。general-audit-lean.log 第 50 行为 protocol 的实际量词，第 281–310 行列出 Same 的三个字段及构造式。
- 核查总定理、关键路径证明、重排、归一化、读数和回归实例在内的 37 个声明。所有声明的公理依赖都只有 Lean 的 propext、Classical.choice、Quot.sound。具体声明清单和结果见 general-audit-lean.log 第 7–43 行，其中第 40–43 行为 Protocol.arm_live、reduced、same、path。
- 运行 sync.py 核对随包 TeX 中的 (2.8)、(A.21)、(B.7)、(B.11)、(B.13)、(B.16)、(3.32)、(3.46)、(C.8) 与有关相移，以及 (3.17)、(3.27)、(3.28)、(3.42)、(3.44)、(3.45)、(A.23)–(A.24)、(B.18)–(B.19)、(C.6)–(C.7) 的对应因子。文本同步检查只负责辨认目标公式，其数值等式由前述定理提供。
- 循环代表重排、一般方向的第四腿判定、硬线正则性、逐项边界值、单位因子和挤压三点的实际两硬模比较均已进入主定理。当前结论不依赖单独的临时检验程序。

本次核查的入口文件 SHA-256 见 general-audit-lean.log 第 2–4 行，已于核查后重新比对。

- GeneralMain.lean　`26b266e227a368523cbfbe8980a219065adcf47fd69fd243ac2cbd60a4cdb172`
- GeneralPrescription.lean　`eb901116b0792d5daf3531d0d52d6f492fdce5e4a90b8b16b149d7ccb86d62b8`
- GeneralRegression.lean　`bc74601c538d6852ff2b90550893681b5e45ed2337cd0fb6f3e4309014b3e4d1`


### 9.3 最终版本的复核结果

- [本次完整验证](general-verification.log)从随包论文的公式同步开始。Lean 4.36.0 构建 GeneralRegression 成功。核查脚本检查了 4,837 个声明，总定理在本项目三个命名空间内的依赖共 9,656 个。主定理和回归定理只使用 propext、Classical.choice、Quot.sound。
- [输入与定义](general-inputs.log)列出主定理显式参数、各输入记录的字段、所选积分与处方。按说明可[生成逐声明依赖表](README.md)，含 6,511 条定理声明、2,781 条定义、165 个归纳类型、186 个构造子和 13 个递归原理。该计数只指项目命名空间内编译后的声明，包含编译器生成的辅助声明。主定理的完整公理依赖另由 Lean 直接核对。
- 分别从 General.read 和 General.Protocol.fromTree 回查，两者均不引用 Probe.Geometry.quad、Sample.read 或 Clock.TeX 的目标公式。旧路径只在对照或证明中使用。B 的有量纲读数和 C 的实际三腿读数同样不依赖 Clock.TeX。主定理的结论引用论文目标，这是要证明的等式本身。
- [正向实例](../Lean/MWZ/GeneralRegression.lean)包括每对不等模且横向方向不正交、另一对角线同时变软、极限硬比为一，以及 α 为负且 λ=μ。共运行 [70 项错误变体](../Lean/check_central.py)，原有 50 项和本次 20 项均被 Lean 拒绝。新增检查包括撤调节后的余项、时间开关的符号、混合线共轭、实际硬模、积分参考项加回、同一硬端核的末时减项、归一化与循环代表的重数。
