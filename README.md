# Cosmological Collider Signals from Scalar Exchange

Lean 4 proofs for Section 6 of **Chemical or Mechanical: Cosmological Collider Trispectrum from a Hidden Resonance** by Yanjiao Ma, Yi Wang and Xingkai Zhang.

[Equations and proofs](VERIFICATION.md) · [Physical setup and scope of the proof](PHYSICAL_SETUP.md) · [Worked examples](Lean/ConsumeSynced.lean)

Starting from the action in Section 2, this project formalizes the derivation of the leading clock signals from soft heavy-scalar exchange in the collapsed and external single-soft limits of the trispectrum and the squeezed limit of the bispectrum. The [main theorem](Lean/MWZ/SyncedPastBridge.lean#L77-L83), `MWZ.ScalarExchange.clock_signals`, establishes agreement with the finite-parameter expressions in Appendices A–C and their leading large-parameter limits.

## Main results

The formalization covers the following three configurations at tree level.

| Configuration | Momentum ratios | Finite parameters | Large parameters |
|---|---|---|---|
| Collapsed trispectrum, local and nonlocal | $R=k_{34}/k_{12}$, $X=k_s^2/(k_{12}k_{34})$ | [(A.23)](main.tex#L177-L189)–[(A.24)](main.tex#L191-L198) | [(3.32)](main.tex#L42-L61) |
| External single-soft trispectrum | $P=k_{123}/k_4$ | [(B.18)](main.tex#L255-L260)–[(B.19)](main.tex#L262-L272) | [(3.46)](main.tex#L108-L124) |
| Squeezed bispectrum | $p=k_{12}/k_3$ | [(C.6)](main.tex#L276-L283)–[(C.7)](main.tex#L285-L291) | [(C.8)](main.tex#L293-L304) |

Here $`k_i=|\mathbf{k}_i|`$, $`k_{ij}=k_i+k_j`$, $`k_{123}=k_1+k_2+k_3`$ and $`k_s=|\mathbf{k}_1+\mathbf{k}_2|`$. Equation numbers refer to the paper.

## Structure of the proof

The formalization follows the two stages illustrated in Figures 9 and 10 of the paper.

### From the action to the time integrals

Lean verifies the field redefinition, the background solution, the free mode functions and propagators, and the interaction vertices. It then constructs the connected tree-level Schwinger–Keldysh integrals by performing Wick contractions in the Dyson expansion, retaining terms of order $\alpha^2/\Lambda^4$ for the trispectrum and $\alpha^2/\Lambda^3$ for the bispectrum.

### From the time integrals to the clock signals

For each soft limit, Lean identifies the contributions in which an internal heavy-field propagator carries the specified soft momentum. It verifies the reduction and evaluation of the relevant time integrals, extracts the leading oscillatory contributions and sums the diagrams at the specified coupling order.

The resulting signals are compared with the finite-parameter expressions in Appendices A–C. Lean then derives their leading large-parameter behavior.

[Physical Setup and Scope of the Proof](PHYSICAL_SETUP.md) describes the assumptions, momentum configurations, boundary prescriptions and limits used in the proof.

## Exploring the proofs

The main theorem can be inspected in Lean with

```lean
import MWZ

#check MWZ.ScalarExchange.clock_signals
#print axioms MWZ.ScalarExchange.clock_signals
```

The theorem depends only on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

For a guide to the correspondence between the equations in the paper and the Lean declarations, see [VERIFICATION.md](VERIFICATION.md).

## Reproducing the verification

### Requirements

- Lean 4.36.0 with Lake
- Python 3.9 or later
- Git

The Lean toolchain and package dependencies are pinned in the repository. The Python scripts use only the standard library. The first build requires an internet connection to retrieve missing dependencies and Mathlib cache files.

### Running the verification

From the repository root, run

```sh
sh verify-central.command
```

Alternatively, with `lake` on your path, run

```sh
python3 -B verify.py --central --negative
```

The verification procedure builds the Lean proofs, checks their dependencies and axioms, compares the formalized expressions with the selected LaTeX equations, and runs 138 negative tests.

A successful run exits with status zero. The expected `REJECTED` messages indicate that deliberately introduced errors have been detected.

Further instructions and verification records are available in [VERIFICATION.md](VERIFICATION.md) and [evidence/](evidence/).

## Repository structure

| Path | Contents |
|---|---|
| `Lean/MWZ/` | Physical model, perturbative expansion, tree-level integrals and derivation of the clock signals |
| `Lean/Clock/` | Analytical integral evaluations, asymptotic expansions and comparisons with the paper |
| `Lean/PhyslibAlpha/` | Third-party mathematical and physical foundations |
| `Lean/ConsumeSynced.lean` | Examples of how to use the main theorem |
| `main.tex` | Selected equations and conventions from the paper |
| [`PHYSICAL_SETUP.md`](PHYSICAL_SETUP.md) | Physical setup and scope of the proof |
| [`VERIFICATION.md`](VERIFICATION.md) | Correspondence between paper equations and Lean proofs |
| `verify.py` | Verification driver |
| `evidence/` | Verification logs and dependency reports |
| `sources.tsv` | Source file inventory |
| `SHA256SUMS.txt` | File integrity checksums |

## License

The original Lean code and verification scripts in this repository are licensed under the [Apache License, Version 2.0](LICENSE). This license does not cover the paper or the excerpts in [`main.tex`](main.tex).

### Third-party license

The 25 PhyslibAlpha modules retain their original copyright notices and [Apache 2.0 license](third_party/PhyslibAlpha/LICENSE). Their source is available at the corresponding [Physlib revision](https://github.com/tririver/physlib/tree/11e40bac6b0256d9e72415e5aa101381f258175f).
