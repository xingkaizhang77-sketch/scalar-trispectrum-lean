# Verification guide

[Project overview](README.md) · [Physical setup and scope of the proof](PHYSICAL_SETUP.md)

## 1. Verified results

The main theorem, [`MWZ.ScalarExchange.clock_signals`](Lean/MWZ/SyncedPastBridge.lean#L77-L83), verifies the leading clock signals from soft heavy-scalar exchange in the three limits discussed in Section 6 of the paper.

### 1.1 Finite parameters

At fixed $\lambda$ and $\mu$, [`MWZ.SyncedPast.predictions`](Lean/MWZ/SyncedPastMain.lean#L73-L110) proves agreement with the formulas in Appendices A–C to leading order in the soft momentum.

| Physical result | Paper equations | Lean reference |
|---|---|---|
| Collapsed trispectrum | [(A.23)](main.tex#L177-L189) + [(A.24)](main.tex#L191-L198) | [`MWZ.SyncedPast.Predictions.a`](Lean/MWZ/SyncedPastMain.lean#L56-L60) |
| External single-soft trispectrum | [(B.18)](main.tex#L255-L260) with coefficients from [(B.19)](main.tex#L262-L272) | [`MWZ.SyncedPast.Predictions.b`](Lean/MWZ/SyncedPastMain.lean#L61-L65) |
| Squeezed bispectrum | [(C.7)](main.tex#L285-L291) with coefficients from [(C.6)](main.tex#L276-L283) | [`MWZ.SyncedPast.Predictions.c`](Lean/MWZ/SyncedPastMain.lean#L66-L71) |

Let $E$ denote the difference between the calculated signal and the corresponding expression in the table.

- **Collapsed trispectrum.** The comparison includes the sum of the local and nonlocal signals. Lean proves that $E\to0$ as the exchanged momentum goes to zero.
- **External single-soft trispectrum.** The leading oscillations scale as $k_4^{-3/2}$. Lean proves that $k_4^{3/2}E\to0$ as $k_4\to0$.
- **Squeezed bispectrum.** The leading oscillations scale as $k_3^{-3/2}$. Lean proves that $k_3^{3/2}E\to0$ as $k_3\to0$.

### 1.2 Large-parameter limit

Lean then verifies the leading terms of these finite-parameter expressions as $\lambda,\mu\to\infty$. The reference momenta and the ratio $0<\mu/\lambda<1$ remain fixed.

| Physical result | Paper equation | Lean reference |
|---|---|---|
| Leading local signal in the collapsed trispectrum | [(3.32)](main.tex#L42-L61) | [`Clock.AppendixA.leading`](Lean/Clock/AppendixA.lean#L326-L360) |
| External single-soft trispectrum | [(3.46)](main.tex#L108-L124) | [`Clock.Paper.AppendixB.leading`](Lean/Clock/ExternalLimit.lean#L88-L96) |
| Squeezed bispectrum | [(C.8)](main.tex#L293-L304) | [`Clock.Paper.AppendixC.leading`](Lean/Clock/AppendixC.lean#L329-L342) |

[`MWZ.Central.asymptotic`](Lean/MWZ/CentralLarge.lean#L37-L60) establishes the [absolute error bounds](Lean/MWZ/CentralLarge.lean#L32-L35) for all three expressions.

See [Physical Setup and Scope of the Proof](PHYSICAL_SETUP.md) for the physical inputs, boundary prescriptions and order of limits.

## 2. Reproducing the verification

After installing the [required software](README.md#requirements), run the following command from the repository root.

```sh
sh verify-central.command
```

The script builds the Lean proofs, checks their dependencies, compares the formalized expressions with the LaTeX equations and runs 138 negative tests.

Each negative test deliberately modifies a copy of the Lean code and checks that Lean rejects the modification. The corresponding `REJECTED` messages are therefore expected.

A successful run exits with status zero and prints the following final message.

```text
All scalar-exchange clock signal checks passed.
```

[View the full verification log](evidence/synced-verification.log).

## 3. Verification details

### Comparison with the paper’s equations

A [Python script](Lean/sync.py) reads selected equations from the manuscript excerpt in [`main.tex`](main.tex) and translates them into Lean definitions. It checks that the generated definitions match those used in the proofs, including the amplitudes and phases of all three signals.

Python checks the transcription of the equations, while Lean verifies the mathematical proofs.

### Proof dependencies and axioms

Two checks help guard against circular reasoning.

- **Physical inputs and diagram selection.** The first check ensures that the formulas we aim to prove are not used to define the [physical inputs](Lean/CentralAudit.lean#L161-L182) or to [select the contributing Feynman diagrams](Lean/CentralAudit.lean#L137-L152).
- **Proof of the main theorem.** The [second check](Lean/SyncedPastAudit.lean) traces the proof of the main theorem to confirm that it uses the specified intermediate results, including those for the time integrals and the soft limits.

Lean reports that the main theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

### Boundary prescriptions and order of limits

Lean compares the boundary prescriptions in [Section 3 of *Physical Setup and Scope of the Proof*](PHYSICAL_SETUP.md#3-boundary-prescriptions-and-order-of-limits) with [alternative treatments](Lean/MWZ/CommonOrderReadings.lean#L16-L31) of the early- and late-time boundaries. It proves that all of these treatments yield [the same leading clock signal](Lean/MWZ/SyncedPastBridge.lean#L39-L54) in each of the [three soft limits](PHYSICAL_SETUP.md#2-momentum-configurations-and-soft-limits).

### Negative tests

The negative tests check whether Lean detects deliberate changes to the calculation. For example, [one test](check-orders.py#L48-L49) reverses the sign of the collapsed signal in the statement to be proved. The original proof no longer establishes the modified statement, so Lean rejects it.

| Scope of the tests | Number of tests |
|---|---:|
| [Order of limits and time cutoffs](check-orders.py) | 20 |
| [Boundary terms and contour prescriptions](Lean/check_boundaries.py) | 28 |
| [Diagram selection, signs, normalization and momenta](Lean/check_central.py) | 70 |
| [Shared time cutoffs, contour angles and signs](Lean/check_synced.py) | 20 |
| **Total** | **138** |
