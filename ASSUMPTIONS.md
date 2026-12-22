# Physical inputs and scope

[Project overview](README.md) · [中文核查说明](ASSUMPTIONS.zh.md) · [Proof guide](VERIFICATION.md)

Section 6 selects the leading clock signal from a specified soft heavy-field line in each of three tree-level limits. [`MWZ.SyncedPast.complete`](Lean/MWZ/SyncedPastBridge.lean) proves the comparisons for that selection. The statements concern the projected contribution. Other parts of a full correlation function lie outside this claim.

## 1. What enters the calculation

The physical setup specifies the scalar action, a rolling inflaton on the leading slow-roll de Sitter background, the field decomposition and the perturbative split of the paper. The background prescription discards the decaying homogeneous mode. The calculation uses the Bunch–Davies positive-frequency condition, the canonical commutators and the Schwinger–Keldysh (SK) rules. See [Action](Lean/MWZ/Action.lean), [BackgroundSolution](Lean/MWZ/BackgroundSolution.lean), [Quantization](Lean/MWZ/Quantization.lean) and [WindowPhysical](Lean/MWZ/WindowPhysical.lean).

The target contributions are of order $\alpha^2/\Lambda^4$ for the two four-point functions and $\alpha^2/\Lambda^3$ for the three-point function. The channel, the soft line, the observation prescription and the definition of the clock component specify the observable. The proof checks the selected contractions, their assignments and the resulting weights. The selection tests are [A](Lean/MWZ/GeneralPairSelection.lean), [B](Lean/MWZ/GeneralFourth.lean) and [C](Lean/MWZ/GeneralThird.lean). The selection alone makes no claim that each amplitude is nonzero.

### Inputs to the main theorem

| Lean input | Mathematical content |
|---|---|
| [`Window.Model`](Lean/MWZ/WindowVertex.lean) | Real $\alpha,\Lambda,c,\lambda,M^2$ with $\Lambda>0$ and $M^2+(1-c)\lambda^2>9/4$. The fields `p.l` and `p.m` denote $\lambda$ and $\mu$. |
| [`Central.Data`](Lean/MWZ/CentralSignals.lean) | Positive reference magnitudes `k, t, s, x, y, z, r`. Each of $x,y,z$ is strictly less than half their sum, so they form a nondegenerate triangle. |
| `g`, `pot` and the three explicit hypotheses | The theorem takes the metric data and a potential, with `g 0 = -1`, $\alpha\ne0$ and $\lambda>0$. The data structures above carry further conditions. |

The mass parameter is defined by

$$
\mu=\sqrt{M^2+(1-c)\lambda^2-\tfrac94}.
$$

Thus $\mu>0$. The finite-parameter comparisons apply on both sides of $\lambda=\mu$ and at equality. At equality the difference frequency vanishes. A formula can still hold when a term ceases to oscillate.

## 2. Which soft limits are allowed?

The theorem quantifies over paths satisfying the following conditions. The soft variable approaches zero through positive values.

| Signal | Momentum path |
|---|---|
| A · collapsed four-point | [`General.Path`](Lean/MWZ/GeneralPath.lean) requires the four spatial momenta to sum to zero, the prescribed diagonal magnitude $q$, and hard pair sums approaching $2k$ and $2t$. Momentum conservation implies equal limiting magnitudes within each pair. |
| B · external single-soft four-point | [`GeneralB.Dimensional`](Lean/MWZ/GeneralPhysical.lean) imposes momentum conservation and the fourth momentum magnitude. The three hard magnitudes approach the sides of a nondegenerate triangle. [`GeneralB.Path`](Lean/MWZ/GeneralBPath.lean) uses units of $S=x+y+z$ and the cyclic order $(y,z,x)/S$. The physical fourth magnitude is $k_4=Sq$. |
| C · squeezed three-point | [`ExchangeSqueezed.Moving`](Lean/MWZ/ExchangeSqueezedPathGeometry.lean) gives the soft magnitude for every positive argument, requires closure for sufficiently small arguments, and fixes the positive limiting magnitude of one hard leg. Closure gives the other limit. |

Directions may vary along these paths. At finite soft momentum the two hard magnitudes in A or C may differ. In B the three hard vectors need only close in the limit.

## 3. Which limits are proved to agree?

For each sufficiently small **nonzero** soft momentum, both tilted BD branches use a common initial time $T<0$ and a common observation time $b<0$. Their tilts have opposite signs and common magnitude $\theta>0$. The definition [`SyncedPast.read`](Lean/MWZ/SyncedPastMain.lean) prescribes the following order, read from the innermost limit outward.

$$
\lim_{b\to 0^-}\lim_{\theta\to 0^+}\lim_{T\to-\infty}F(\theta,T,b).
$$

Here $F$ incorporates the prescribed SK sums and subtractions. The late-time limit takes the finite part where required. The proof supplies the inner limits on the required neighborhoods. The allowed tilt can depend on momentum and observation time. The soft limit follows these operations.

The [route definitions](Lean/MWZ/CommonOrderReadings.lean) also specify which regulator is removed first. For the real-axis routes, $\epsilon$ controls the damping. Read each row from left to right.

| Lean route | First | Second | Last |
|---|---|---|---|
| `lateFirst` | $b\to0^-$ | $T\to-\infty$ | $\epsilon\to0^+$ |
| `pastFirst` | $T\to-\infty$ | $b\to0^-$ | $\epsilon\to0^+$ |
| `switchBeforeLate` | $T\to-\infty$ | $\epsilon\to0^+$ | $b\to0^-$ |
| `linked` | [$(T,b)=(-1/r,-r)$](Lean/MWZ/OrdersCore.lean) as $r\to0^+$ | — | $\epsilon\to0^+$ |
| `bd` | Staged past limits | $\theta\to0^+$ | $b\to0^-$ |

The new common-cutoff result compares a single shared $T$ on the tilted branches with the staged `bd` calculation. The order of the outer limits is the same.

- [`Pass`](Lean/MWZ/SyncedPastMain.lean) and [`Matches`](Lean/MWZ/SyncedPastBridge.lean) compare the specified readings after the required operations. For each admissible path, equality holds for all sufficiently small positive soft momenta. The [four real-axis orders and staged BD contour](Lean/MWZ/CommonOrderReadings.lean) have separate definitions.
- Moving the **late** endpoint of a soft vertex in the intermediate calculation is a different operation. For B and C, finite corrections to the direct terms can survive at nonzero momentum. The proof controls their effect on the leading signal. See the [boundary analysis](evidence/boundary-analysis.md).
- The theorem leaves arbitrary exchanges of limits, arbitrary cutoff weights and separate finite values for individual SK branches open. A single Abel average over a shared real initial time is outside the comparison.

## 4. What does the large-parameter limit mean?

First extract the signal at finite parameters. Then hold the reference momenta and $\alpha,\Lambda,c$ fixed. For a **fixed ratio** $0<\mu/\lambda<1$, [`Central.scale`](Lean/MWZ/CentralLarge.lean) multiplies both frequencies by a positive real number $n$ and adjusts the bare mass parameter to maintain the defining relation above.

$$
\lambda_n=n\lambda,\qquad \mu_n=n\mu,\qquad
M_n^2=(n\mu)^2+\tfrac94-(1-c)(n\lambda)^2 .
$$

For example, doubling $n$ doubles both frequencies and leaves their ratio unchanged. Increasing $\lambda$ while holding the bare mass fixed would follow a different path.

As $n\to+\infty$, [`Central.Leading`](Lean/MWZ/CentralLarge.lean) bounds the absolute errors of the real projected waveforms by $o(n^{-1})$ for A and B and $o(n^{-2})$ for C. The comparison remains meaningful at zeros. It gives no uniform relative accuracy near a zero or across $\lambda=\mu$.

## 5. How the checks constrain the inputs

[CentralAudit](Lean/CentralAudit.lean) traverses specified input and selection definitions and rejects dependencies on `Clock.TeX` there. The printed formulas enter the comparison statements. [SyncedPastAudit](Lean/SyncedPastAudit.lean) separately follows proof bodies and checks the final theorem's axioms. [SyncedPastInputs](Lean/SyncedPastInputs.lean) also records types and constructors. These checks help expose a conclusion introduced as an input. Interpreting the formal definitions against the paper remains a scientific review task.
