# Scalar exchange with a chemical potential

Lean 4 proofs for Section 6 of **Chemical or Mechanical: Cosmological Collider Trispectrum from a Hidden Resonance** by Yanjiao Ma, Yi Wang and Xingkai Zhang.

[中文导读](README.zh.md) · [Equations and proofs](VERIFICATION.md) · [Physical inputs and scope](ASSUMPTIONS.md) · [Worked examples](Lean/ConsumeSynced.lean)

This release checks the leading clock signals carried by a specified soft heavy scalar line in three tree-level limits. The [main theorem](Lean/MWZ/SyncedPastBridge.lean), `MWZ.SyncedPast.complete`, connects the time integrals on the Bunch–Davies contour to the formulas in the paper.

| Signal | Momentum ratios | Finite parameters | Large parameters |
|---|---|---|---|
| Collapsed trispectrum, local and nonlocal | $R=k_{34}/k_{12}$, $X=k_s^2/(k_{12}k_{34})$ | (A.23)–(A.24) | (3.32) |
| External single-soft trispectrum | $P=k_{123}/k_4$ | (B.18)–(B.19) | (3.46) |
| Squeezed bispectrum | $p=k_{12}/k_3$ | (C.6)–(C.7) | (C.8) |

Here $k_i$ is an external momentum magnitude, $k_{ij}=k_i+k_j$, $k_{123}=k_1+k_2+k_3$ and $k_s$ is the magnitude of the exchanged momentum. Equation numbers follow the [supplied excerpt](main.tex) and the accompanying proof notes for v1.0.0.

The proof starts at nonzero soft momentum. Both tilted time branches share one initial cutoff, and all vertices share one observation time. The proof takes the past limit, removes the tilt, and takes the prescribed late-time finite part before extracting the soft signal. It also compares four real-axis prescriptions and a staged contour calculation. The finite-parameter result allows $\lambda=\mu$. The large-parameter result scales $\lambda$ and $\mu$ together at fixed ratio with $\lambda>\mu>0$.

## Reproduce the checks

Use Python 3, Git and [Lean with Lake](https://lean-lang.org/install/). The [toolchain](Lean/lean-toolchain) specifies Lean 4.36.0. The [manifest](Lean/lake-manifest.json) pins the dependencies. Python uses only its standard library. The first build needs network access to fetch missing dependencies and Mathlib cache files.

From this directory, run

```sh
sh verify-central.command
```

With `lake` on your path, `python3 -B verify.py --central --negative` runs the same checks. The driver compares the formulas, builds Lean modules, runs proof and input audits, then tries 138 deliberate changes. A `REJECTED` line records an expected failure. A successful run exits with status zero and ends with

```text
Central common-past, common-surface and contour verification passed.
```

| Task | Command from this directory |
|---|---|
| Compare the LaTeX excerpt with the three Lean targets | `python3 -B Lean/sync.py` |
| Run the positive checks only | `python3 -B verify.py` |
| Run all checks and save the three dependency tables | `SCP_AUDIT_DIR="$PWD/audit" sh verify-central.command` |

The verifier builds in a temporary directory. Use `SCP_LEAN_CACHE_DIR` for a writable cache location, `SCP_LEAN_BIN` for the launcher's toolchain directory, and `SCP_MUTATION_JOBS` for the parallel test groups. See [verification details](VERIFICATION.md) for direct Lake commands, supplemental audits and how to read the test results.

## Navigate the repository

- [Lean/MWZ](Lean/MWZ) develops the model, momentum paths, time integrals and common-cutoff comparison. [Lean/Clock](Lean/Clock) contains the integral evaluations and matches to the printed formulas.
- [main.tex](main.tex) contains the conventions and selected equations used for comparison. It is a manuscript excerpt. [Evidence](evidence/README.md) explains the supplied logs and how to regenerate the dependency tables.
- [Source inventory](sources.tsv) records the provenance and digest of each file under `Lean/`. [Checksums](SHA256SUMS.txt) cover the distribution except the checksum file itself.

## Licensing

The authors license their original Lean code and verification scripts under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). This software license excludes the paper and the [LaTeX excerpt](main.tex).

The 25 [PhyslibAlpha modules](Lean/PhyslibAlpha) retain their original copyright notices and [Apache 2.0 license](LICENSE-Physlib.txt). The distribution identifies [this Physlib revision](https://github.com/tririver/physlib/tree/11e40bac6b0256d9e72415e5aa101381f258175f) as their source.
