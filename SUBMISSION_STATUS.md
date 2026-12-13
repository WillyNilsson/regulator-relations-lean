# Submission status: Regulator relations manuscript 1.4

**13 December 2026; prepared prose revision of public certXiv version 1.**
The full polynomial relation ideal is now an actual named Lean kernel/ideal
span equality. The default build and replay include the new theorem. The
correct simultaneous calibration, normalized pure generators and arbitrary
nonzero algebraic scales are explicit. Publication/venue status is determined
by the repository and certXiv records, not by these local receipts.

Manuscript 1.4 corrects the abstract's residue-degree and local-transport
scope, distinguishes row data from calibration coefficients, computes the
biquadratic coefficient `4/Q`, and proves the stated weighted-minor choice
invariance. All proof, checker and build inputs remain byte-identical to
`59bdb283bcbcb9346f19ec6201192d59ff9749de`. No Lean build, kernel replay or
finite proof suite was rerun for this prose revision. The exact 3×3 sign
determinants supporting its new written explanation were computed directly.
`Evidence/manuscript-v1.4.json` identifies the revised source/PDF and comparison.

## Retained executed gates from manuscripts 1.2 and 1.3

| Gate | Result and exact scope | Evidence |
| --- | --- | --- |
| New default source target | Passed `lake build`, target `RegulatorIdealTarget`; changed closure compiled, unchanged dependencies reused; 898.05 seconds including report audit | `current-ideal-build.json`, `.log` |
| Declaration dependencies | Passed all 226 reports: 222 local + four upstream; only `propext`, `Classical.choice`, `Quot.sound`; injected-extra-axiom control rejected | `current-ideal-targets.txt` |
| New local kernels | Passed five serialized ordinary checks: generic ideal, weighted specialization, normalized specialization, closed theorem and new aggregate | `current-ideal-kernels.json`, `.log` |
| Original local proofs | Fourteen source-identical v1.2 modules: complete original source build and ordinary kernel checks passed | `current-full-replay.json`, `.log`; `current-integration.json` |
| P-adic theorem and all imports | Retained v1.2 fresh replay, 1,741.377 seconds, peak child RSS 2,824,136 KiB; reduced closure unchanged | `current-padic-kernel.json` |
| Integrity | Nineteen local files, 859 upstream sources, 583 direct Mathlib roots, pinned package revisions and unchanged 300-module p-adic boundary passed | `current-ideal-build.log`, `current-integration.json` |
| Source screen | Comment/string-aware scan of all 878 Lean sources; no proof placeholders or explicit axiom declarations | `current-source-scan.json` |
| Finite evidence | Standard-library replay: 3,572 finite action pairs plus exact polynomial/matrix examples | `current-finite-replay.txt`, `.json` |
| Previous manuscript | Manuscript 1.3 TeX/PDF was built with Tectonic; its source and PDF hashes remain in the original integration receipt | `current-integration.json`; the current manuscript-1.4 build is recorded separately |

The v1.3 ordinary kernel stage took 398.413 seconds. It checks
local modules against compiled imports; it does not freshly rebuild the
whole complex-plus-p-adic import graph. The separate p-adic fresh check has
that stronger scope for its smaller graph. The optional `--fresh-all` mode
remains available to replay the larger graph from the kernel.

No original mathematical Lean source was edited for v1.3. All 13 new named
theorems use proved premises, with the imported complex theorem supplied in
the closed result. Neither an ideal equality nor a coefficient-grouping
criterion was introduced as an axiom.

## Reproduction

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B verify.py
cd Proof
bash replay.sh
```

Use `--cached` when matching dependencies are present. `certxiv.json` selects
the offline wrapper and the `Proof` project. The default replay now audits
226 reports and explicitly kernel-checks all nineteen local modules in
sequence. Current receipts retain their original local execution paths.

## Scope and publication

The repository is <https://github.com/WillyNilsson/regulator-relations-lean>.
The preserved v1.2 base is commit `1dcdf12aedbd9d99fb8e3f98d43c1d1ba11b7a2a`.
The observed public version-1 record at commit
`59bdb283bcbcb9346f19ec6201192d59ff9749de` declared/requested TCB-0 and displayed
TCB-2 from sandboxed Python job `job-2a55f61aa980`. Its separate TCB-0 Lean job,
`job-2e84a5a3e501`, was queued in that record. The declaration, displayed earned
tier and pending formal job are different facts. The requested formal tier
is scoped to the closed relation ideal and the other actual formal targets;
it does not assert that every written application is formalized. These local
gates alone do not award a new venue tier or establish a combined fresh replay.

The formal ideal theorem is for ordinary multivariate polynomials with
nonnegative exponents. Laurent scalar clearing, transcendence degree, the
character-to-zeta equivalence, tensor/CM interpretations, Artin applications
and worked examples retain the scope in `CLAIM_LEDGER.md`. The p-adic result
concerns the specified signed, conjugation-symmetrized determinant. The
bounded literature search did not establish priority.

## Citation resolver limitation

The certXiv submission preview reported all nine references verified and
`ready=true`. Manual inspection rejected three false matches. For `OAI` and
`OAIP`, its title lookup inferred DOI `10.1017/9781009170314.014`, a different
book chapter titled *Schanuel’s Conjecture and Ax–Schanuel*. For `OAIL`, it
inferred DOI `10.4310/mrl.2015.v22.n5.a11`, the different 2015 paper *On the
conjectures of Gross and Leopoldt*. None is the cited OpenAI 2026 manuscript.

The supplied bibliography correctly contains no DOI for these three entries
and gives the exact pinned GitHub source URLs. Those titles and URLs are
preserved; the inferred identifiers are explicitly rejected. The other six
references matched the intended works. See
`Evidence/current-citation-preview-limitations.json`. A positive automated
preview does not establish correct source identity or a completed venue
replay.
