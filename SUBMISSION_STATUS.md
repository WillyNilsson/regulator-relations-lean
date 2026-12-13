# Submission status: Regulator relations v1.2

**13 December 2026; private preparation.** The new p-adic-only proof is
integrated into the default build and replay entry point. The revised
twelve-page PDF and its editable source explain that reduction. All original
mathematical Lean files are unchanged, and the original v1.1 manuscript,
PDF, configuration and integrity manifest are preserved in
`Evidence/original-v1.1/`.

## Completed local gates

| Gate | Result and exact scope | Evidence |
| --- | --- | --- |
| Source integrity and pinned dependencies | Passed: local hashes, five source negative controls, 859 upstream files, 583 direct Mathlib roots, all pinned dependency Git revisions, and the reduced import boundary | `current-full-replay.log`, `current-finite-replay.txt` |
| Default complete source build | Passed with `lake build`, target `RegulatorAuditTarget`; final resumed build phase 1,907 seconds | `current-full-replay.log` |
| Declaration dependencies | Passed: 209 local and four upstream reports; only `propext`, `Classical.choice`, `Quot.sound`; injected-extra-axiom control rejected | `current-targets.txt` |
| All local kernels | Passed: fourteen explicit, serialized `leanchecker -v MODULE` calls against compiled imports | `current-full-replay.json` |
| New p-adic theorem and imports | Passed: `leanchecker --fresh -v PadicOnlyTarget`; 1,741.377 seconds, peak child RSS 2,824,136 KiB | `current-padic-kernel.json` |
| Source screen | Passed: no `sorry` or explicit axiom declarations in 873 comment/string-aware source scans | `current-source-scan.json` |
| Offline finite replay | Passed in 1.993 seconds with Python 3.12.16: 3,572 finite action pairs and exact polynomial/matrix checks | `current-finite-replay.txt`, `.json` |
| Manuscript | Revised PDF rebuilt with Tectonic, twelve pages, modified pages visually checked, no compilation warnings | `Manuscript/source.tex`, `source.pdf` |
| Final integration | Every shipped proof/build input byte-matched the actual replayed inputs | `current-integration.json` |

The full default replay took 3,021.972 seconds. The reduced fresh
check is an additional separate run. This audit **did not rerun a fresh
kernel traversal of the whole complex-plus-p-adic import graph**. The
ordinary local-module checks and the reduced fresh check have different,
explicit scopes. `--fresh-all` remains available as an optional stronger
whole-import check. Historical v1.1 replay output is retained separately.

An earlier overlapping source build was intentionally interrupted after
measured I/O contention; no proof error caused that interruption. The resumed
source build and the reduced fresh replay succeeded without changing proof
inputs. `current-build-scheduling.json` records that scheduling event.

## Entry points

`certxiv.json` selects the offline, standard-library `verify.py` and the
`Proof` Lean project. From the project root:

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B verify.py
cd Proof
bash replay.sh
```

With matching downloaded dependencies and compiled cache, use
`bash replay.sh --cached`. See `README.md` for optional fresh modes and
the reason for explicit serialized checker commands. The final source hash
inventory covers the delivered source, PDF, checks, configuration and logs;
execution receipts preserve their original local run paths.

## What remains a publication choice

No public submission, external review request or message to a researcher
was made. A final public repository/commit and manuscript licence remain to
be selected. certXiv must run its own validation; these local results do not
assert a certXiv status or a venue award of TCB-0. Its automatic multi-module
invocation can have different resource requirements.

The written relation-ideal, transcendence-degree, tensor and Artin deductions
retain the scope stated in `CLAIM_LEDGER.md`. The local theorem concerns the
specified signed, conjugation-symmetrized `LocalLogs.localReg` determinant.
The bounded literature search did not establish priority, and kernel
checking does not do so.
