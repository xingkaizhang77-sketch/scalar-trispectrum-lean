# Physical Setup and Scope of the Proof

[Project overview](README.md) · [Proof guide](VERIFICATION.md)

Section 6 presents the Lean verification of the clock signals in the collapsed and external single-soft limits of the trispectrum and the squeezed limit of the bispectrum.

This document summarizes the physical assumptions underlying the calculation and specifies the scope of the main theorem, [`MWZ.ScalarExchange.clock_signals`](Lean/MWZ/SyncedPastBridge.lean#L77-L83).

## 1. Physical inputs and approximations

The formalization adopts the following physical inputs and approximations from Section 2 of the paper.

- **Model.** The original action in Eq. (2.1), the field redefinition in Eq. (2.3) and the background–fluctuation decomposition in Eq. (2.5).
- **Background.** We work at leading order in slow roll, with a de Sitter spacetime and a constant inflaton velocity. The decaying homogeneous solutions of the heavy-field background equation are assumed to be negligible over the time intervals that dominate the vertex integrals.
- **Free theory.** We adopt the free Lagrangian in Eq. (2.9), neglect gravitational mixing and treat the quadratic mixing and the background-induced corrections to the inflaton kinetic and mass terms perturbatively.
- **Quantization.** We impose the canonical commutation relations and the Bunch–Davies positive-frequency condition.
- **Perturbative expansion.** We use the Schwinger–Keldysh formalism and retain connected tree-level contributions at order $\alpha^2/\Lambda^4$ for the trispectrum and $\alpha^2/\Lambda^3$ for the bispectrum.

### Inputs to the main theorem

The main theorem, [`MWZ.ScalarExchange.clock_signals`](Lean/MWZ/SyncedPastBridge.lean#L77-L83), takes the following inputs.

| Lean input | Physical meaning | Conditions |
|---|---|---|
| [`p : Window.Model`](Lean/MWZ/WindowVertex.lean#L38-L47) | Model parameters $\alpha,\Lambda,c,\lambda,M^2$ | $\alpha,\Lambda,c,\lambda,M^2\in\mathbb{R}$, $\alpha\ne0$, $\Lambda>0$, $\lambda>0$, $M^2+(1-c)\lambda^2>9/4$ |
| [`D : Central.Data`](Lean/MWZ/CentralSignals.lean#L16-L33) | Reference momentum magnitudes for the three soft limits | All magnitudes are positive. The three hard magnitudes in the external single-soft limit satisfy the strict triangle inequalities. |
| [`g : Action.Grad`](Lean/MWZ/Action.lean#L20-L25) | Diagonal components of the inverse metric | `g 0 = -1` |
| [`pot : Wave`](Lean/Clock/Base.lean#L12) | Inflaton potential evaluated along the [prescribed background trajectory](Lean/MWZ/BackgroundSolution.lean#L26-L37) | No additional restriction in the main theorem. |

The [mass parameter](Lean/MWZ/BackgroundSolution.lean#L15-L18)

$$
\mu=\sqrt{M^2+(1-c)\lambda^2-\frac94}
$$

is determined by the model parameters and is positive under the conditions above.

The finite-parameter results hold for $\lambda>\mu$, $\lambda=\mu$ and $\lambda<\mu$. The additional condition $\lambda>\mu$ is imposed only when taking the large-parameter limit.

## 2. Momentum configurations and soft limits

We consider the following three soft limits. In each case, the external momenta satisfy momentum conservation at finite nonzero soft momentum.

### [A. Collapsed trispectrum](Lean/MWZ/GeneralPath.lean#L15-L18)

We take

$$
k_s=|\mathbf{k}_1+\mathbf{k}_2|\to0,
$$

with all four external momenta remaining hard. The hard-scale ratio $R=k_{34}/k_{12}$ may approach any finite positive value, including unity.

[Momentum conservation implies](Lean/MWZ/GeneralPath.lean#L22-L54) that $k_1-k_2\to0$ and $k_3-k_4\to0$. The two momenta within each pair need not have equal magnitudes at finite $k_s$.

### [B. External single-soft trispectrum](Lean/MWZ/GeneralPhysical.lean#L14-L19)

We take $k_4\to0$, with the three hard momentum magnitudes approaching the side lengths of a nondegenerate triangle.

At finite $k_4$, the hard momenta satisfy

$$
\mathbf{k}_1+\mathbf{k}_2+\mathbf{k}_3=-\mathbf{k}_4.
$$

The hard triangle closes in the soft limit.

### [C. Squeezed bispectrum](Lean/MWZ/ExchangeSqueezedPathGeometry.lean#L15-L18)

We take $k_3\to0$, with the two hard momentum magnitudes approaching a common positive value. Their equality in the limit follows from momentum conservation.

The hard momenta need not have equal magnitudes at finite $k_3$.

## 3. Boundary prescriptions and order of limits

We adopt the Bunch–Davies $i\epsilon$ prescription in the infinite past and, where necessary, take the late-time finite parts of the vertex integrals as in Appendix A.1.

For all three configurations, the boundary prescriptions are applied at fixed nonzero momenta.

The limits are taken in the following order.

1. Send the initial time to the infinite past while keeping the contour tilt finite.
2. Remove the contour tilt.
3. Take the common late-time limit, retaining the finite part where necessary.
4. Extract the leading clock signals in the corresponding soft momentum limit.

Lean also verifies the [equivalence of the alternative implementations](VERIFICATION.md#boundary-prescriptions-and-order-of-limits) used in the calculation for the contributions under consideration.

## 4. Large-parameter limit

After obtaining the leading clock signals at finite $\lambda$ and $\mu$, we take the large-parameter limit

$$
\lambda,\mu\to\infty,
\qquad 0<\frac{\mu}{\lambda}<1
\quad\text{fixed},
$$

while keeping the external momenta and the model parameters $\alpha,\Lambda,c$ fixed.

In Lean, this limit is implemented through the [common rescaling](Lean/MWZ/CentralLarge.lean#L12-L23)

$$
\lambda_n=n\lambda,\qquad \mu_n=n\mu,
$$

with $n\to\infty$.
