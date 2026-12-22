# B、C 分层读数的 Bunch–Davies 轮廓核查

本文说明分步算法及其证明依赖。将各顶点早时下限统一到同一尺度的补证见[共同早时证明](../SYNCED.md)，适用范围和运行方式见[总入口](../README.md)。

入口为 MWZ.BDOrderBCPhysical 中的 MWZ.BDOrderBC.physical。26 个 BDOrderBC 模块均使用 lean -DwarningAsError=true 编译。本版的公理检查与反向测试见[整包验证日志](synced-verification.log)。外部依赖含本版 OrdersB、OrdersC、BDOrderAGreen 等。

* 在对数时间 z=log(−η) 平面，η=−exp z。两支起点为 z=log(−T)∓iθ，θ 为足够小的固定正数，末点位于共同实时间 b。Bridge 的 contour 为倾斜射线加回到 b 的圆弧。Bond 的 contour_curve 证明它等于具有相同端点的光滑复轮廓积分，包含 dη=η dz。倾斜积分不乘实时间阻尼。实轴使用 damping，Switch 与 Bridge 比较实轴去阻尼值和倾斜积分的过去极限。
* Bond 的 ordered_exact 对应真实重场传播子与两支 SK 时序收缩。Contact 中 node_jump 由 Wronskian 给出同支接触项，order_seam 证明有限实末时的场和导数匹配，order_driven 和 green_driven 给出有限窗及撤界后的非齐次方程。Soft 中的 soft_solved 利用全软线源与过去弧估计，保留晚时两支之差的有限值。Sloped 中 Response.ray 对外点随轮廓移动后的真实内层积分取极限。Parts、Derivative、Layer 另证复时间分部积分恒等式及相应早时边界衰减，上边界显式保留。
* 对任意足够小的固定正 q，PhysicalResult.currents 核对 B 的三个循环位置和图 c 的两种接法，包含 b、c 的有序内层与硬端，e 的混合线，d 的直接项。PhysicalResult.mixed 核对 C 的直接两项和混合图两种硬腿分配。三点及四点非导数项在 SK 求和后用与实轴完全相同的共同对数有限部。单支未另取有限部。
* FourthResult.retract 与 ThirdResult.retract 给出固定 q 下的复轮廓值等于相应实轴退调节值。tones 给出两支振荡的软极限。full 给出恢复归一化后与 ExchangeSingle.target 及 TeX.squeezedFinite 的差按原读数趋零。
* 这组入口沿用分层算法。固定外层时间先退各内层自己的两个端点，再做外层积分。每层内部的 ± 两支使用同一个晚时截断。所有层一起退同一个观测面的结论单独处理。
