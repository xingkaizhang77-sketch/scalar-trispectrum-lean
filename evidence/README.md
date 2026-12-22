# Reproducing the dependency tables

From the top-level directory, use an empty output directory and run

```sh
SCP_AUDIT_DIR="$PWD/audit" sh verify-central.command
```

The verifier writes the input reports and dependency tables into that directory. The archive includes the three reports. It omits the generated TSV files to keep the download small.

| Stage | Lean entry point | Report | Generated table | Project declarations |
| --- | --- | --- | --- | ---: |
| General momenta | [GeneralInputs](../Lean/GeneralInputs.lean) | [Inputs](general-inputs.log) | `general-deps.tsv` | 9,656 |
| Boundary prescriptions | [BoundaryInputs](../Lean/BoundaryInputs.lean) | [Inputs](boundary-inputs.log) | `boundary-deps.tsv` | 11,713 |
| Common past cutoff | [SyncedPastInputs](../Lean/SyncedPastInputs.lean) | [Inputs](synced-inputs.log) | `synced-deps.tsv` | 11,882 |

The [full verification log](synced-verification.log) records the build, proof audits and all four sets of negative tests for this release. The general-momentum reports describe an earlier stage of the same proof. The dependency tables include types and constructors, so their counts can differ from those in the proof-body audits.
