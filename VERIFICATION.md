# From a paper equation to its Lean proof

[Project overview](README.md) · [Physical inputs and scope](ASSUMPTIONS.md) · [中文导读](README.zh.md)

## Start with one signal

For the collapsed trispectrum, follow the local and nonlocal terms through these four steps.

1. In [main.tex](main.tex), find `eq:b-collapsed-local` and `eq:b-collapsed-nonlocal`. The [finite-parameter targets](Lean/Clock/ManuscriptFinite.lean) encode their sum as `Clock.TeX.collapsedFinite`.
2. [`Clock.Paper.FiniteMatch.collapsed_eq`](Lean/Clock/FiniteMatch.lean) is an algebraic identification. The theorem `collapsed` in the same file also evaluates the regulated integral. The ordered versions retain the subtraction index.
3. [`SyncedPast.Predictions.a`](Lean/MWZ/SyncedPastMain.lean) treats the actual momentum path. It proves that the difference between the physical reading and the printed prediction tends to zero. [`Combined.a`](Lean/MWZ/SyncedPastBridge.lean) compares the same reading with `Central.A` for every allowed subtraction index.
4. [`Central.asymptotic`](Lean/MWZ/CentralLarge.lean) takes the subsequent large-parameter limit. [`Clock.Paper.match_collapsed`](Lean/Clock/WaveMatch.lean) identifies the resulting leading expression with (3.32). This step requires $\lambda>\mu$.

## Map of the three results

The column headed “finite theorem” uses the namespace [`Clock.Paper.FiniteMatch`](Lean/Clock/FiniteMatch.lean). The final column names the corresponding field of [`MWZ.SyncedPast.Combined`](Lean/MWZ/SyncedPastBridge.lean).

| Signal | Paper | Finite theorem | Leading theorem | Common initial cutoff |
|---|---|---|---|---|
| A · collapsed four-point | (A.23)–(A.24), (3.32) | `collapsed` | [`Clock.AppendixA.leading`](Lean/Clock/AppendixA.lean) | `a` |
| B · external single-soft four-point | (B.18)–(B.19), (3.46) | `single` | [`Clock.Paper.AppendixB.leading`](Lean/Clock/ExternalLimit.lean) | `b` |
| C · squeezed three-point | (C.6)–(C.7), (C.8) | `squeezed` | [`Clock.Paper.AppendixC.leading`](Lean/Clock/AppendixC.lean) | `c` |

In all three comparisons the difference tends to zero as $q\to0^+$. Pay attention to the factors used to remove the leading soft power. With $S=x+y+z$ from `Central.Data`, the expressions subtracted in `Combined.a/b/c` are

| Field | Quantity subtracted from the corresponding reading |
|---|---|
| `a` | `Central.A (General.setS D q) p j` |
| `b` | $q^{3/2}$ times the real part of `Central.B (General.setR D (S*q)) p K` |
| `c` | $q^{3/2}$ times `Central.C D p q` |

The B path uses $q=k_4/S$. The C comparison in `Predictions.c` keeps the actual hard magnitudes in the paper formula, whereas `Combined.c` uses their common limit. The proof controls the resulting difference. The three comparisons do not require the oscillating terms themselves to have limits. The [large-parameter error statement](Lean/MWZ/CentralLarge.lean) refers to the subsequent limit at fixed momenta.

## What the combined theorem supplies

[`MWZ.SyncedPast.complete`](Lean/MWZ/SyncedPastBridge.lean) proves three conclusions. The first gives `Combined` at the input parameters. The second supplies it for every positive rescaling. The third gives `Central.Leading` when $\mu<\lambda$, for each admissible hard triangle and every subtraction index. See the [definition of the scaling and error](ASSUMPTIONS.md).

- [`Combined.finiteWindows`](Lean/MWZ/SyncedPastCurve.lean) identifies the ordered integrals on a finite contour, including the change of variables.
- [`Combined.synced`](Lean/MWZ/SyncedPastMain.lean) includes the existence and comparison results for a common initial cutoff. Its `old` field retains the [common observation time calculation](Lean/MWZ/CommonReadouts.lean).
- [`Combined.routes`](Lean/MWZ/SyncedPastBridge.lean) supplies `Signals` and `Matches` for each of the five [routes](Lean/MWZ/CommonOrderReadings.lean). Here `=ᶠ[pos0]` means equality for all sufficiently small positive $q$ on the given path. This statement compares the prescribed readings. The three waveform comparisons above are asymptotic.

[ConsumeSynced.lean](Lean/ConsumeSynced.lean) uses only `import MWZ`. Start with `IntegrationTest.syncedA` for a route comparison and `IntegrationTest.sameScale` for the common rescaling. [GeneralRegression.lean](Lean/MWZ/GeneralRegression.lean) also exercises a path with a second soft diagonal and a threshold example.

## Reproduce and inspect

Run `sh verify-central.command` at the repository root. This invokes [verify.py](verify.py) with the full set of checks. The driver stages the sources in a temporary project. For a separate, direct build in your checkout, use the following commands from the root. A separate checkout build may fetch dependencies again.

```sh
cd Lean
lake exe cache get
lake build MWZ.GeneralRegression MWZ.CommonOrderReadings MWZ.SyncedPastBridge MWZ
printf '%s\n' 'import MWZ' '#check MWZ.SyncedPast.complete' '#print axioms MWZ.SyncedPast.complete' | lake env lean --stdin
```

Three additional audit files can be run manually after this build, still inside `Lean/`. They are outside the default driver.

```sh
lake env lean -DwarningAsError=true ../AssumptionAudit.lean
lake env lean -DwarningAsError=true RotatedAudit.lean
lake env lean -DwarningAsError=true ../ProofDependencies.lean
```

### Formula comparison

`python3 -B Lean/sync.py` reads the bundled [LaTeX excerpt](main.tex). [sync.py](Lean/sync.py) and [finite_tex.py](Lean/finite_tex.py) compare the expressions they recognize with [Manuscript](Lean/Clock/Manuscript.lean), [ManuscriptFinite](Lean/Clock/ManuscriptFinite.lean) and [ManuscriptWave](Lean/Clock/ManuscriptWave.lean). The check includes the phases of the leading expressions and selected individual factors. It covers the supported displays and conventions in the excerpt. The parser and the correspondence between the excerpt and the published paper require human review outside the Lean kernel.

### Dependency audits

[CentralAudit](Lean/CentralAudit.lean) checks the selection and input dependencies, including exclusions of `Clock.TeX`. [BoundaryAudit](Lean/BoundaryAudit.lean) and [SyncedPastAudit](Lean/SyncedPastAudit.lean) follow proof bodies from the boundary and common-cutoff theorems. The latter requires 102 named dependencies. It checks the final theorem against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`.

Set `SCP_AUDIT_DIR` to a fresh directory to save the three input reports and dependency tables. See [instructions and file names](evidence/README.md). These tables also follow types and constructors, so their counts can exceed the proof-body counts.

### Negative tests

| Script | Deliberate changes | What is tested |
|---|---:|---|
| [check-orders.py](check-orders.py) | 20 | Limit orders and endpoint prescriptions, with positive controls |
| [check_boundaries.py](Lean/check_boundaries.py) | 28 | Boundary operations and contour comparisons |
| [check_central.py](Lean/check_central.py) | 70 | Graph selection, signs, normalization, momenta and physical signal formulas |
| [check_synced.py](Lean/check_synced.py) | 20 | The common past cutoff and its comparison with the other readings |

A successful full run rejects all 138 changes and exits with status zero. A failed build or a missing dependency is a verification error. The [supplied log](evidence/synced-verification.log) records the collaborator's run. Each test probes a specific change to a statement or proof.
