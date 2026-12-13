# All polynomial relations among number field regulators

**Research manuscript 1.4, 13 December 2026.** Willy Nilsson directed the
project. ChatGPT/Codex did the technical research, formalization, checks and
writing. The manuscript and notice credit OpenAI and Mathlib. Claude provided
an earlier source critique. This is an AI-assisted research artifact; local
verification does not constitute independent human mathematical review.

Public source repository: <https://github.com/WillyNilsson/regulator-relations-lean>.
The preceding manuscript 1.3 was published as certXiv version 1 at commit
`59bdb283bcbcb9346f19ec6201192d59ff9749de`.
The repository and certXiv publication records determine which revision is live.

## Manuscript 1.4 clarification

This prose revision responds to the public review of
[certXiv:2612.00071v1](https://certxiv.org/abs/certxiv:2612.00071v1).
The abstract now repeats the degree-at-least-two restriction for residue
pairs. Local transport omits pi and excludes the local prime from the added
prime logarithms. Direct equal-row identities need neither logarithm theorem;
local nonvanishing uses the p-adic theorem alone; equality of the full complex
and local vanishing ideals uses both. The manuscript also derives the
biquadratic coefficient `4/Q` from the unit index and proves invariance under
fundamental-unit and deleted-place choices with the specified weights and
real orientation. Dependence on the embedding j in complex signature remains.

Every proof, checker and build input is unchanged. No Lean build or kernel
replay was run for manuscript 1.4. The retained replay evidence below has its
original cumulative scope. See [the public review response](REVIEW_RESPONSE.md)
and `Evidence/manuscript-v1.4.json` for this revision's source comparison and
PDF build.

## Result and formal theorem

Start with [the paper](Manuscript/source.pdf), its
[editable source](Manuscript/source.tex), the [claim ledger](CLAIM_LEDGER.md),
and the [independent audit](INDEPENDENT_AUDIT.md).
[Submission status](SUBMISSION_STATUS.md) lists the exact executed gates.

For each number field, count embeddings fixed by each symmetry in a common
normal closure, average with the count after complex conjugation, and subtract
one. These rows determine the normalized algebraic relations among the field regulators.
Equal rows give rational quotients without the imported logarithm theorem.
The converse uses OpenAI's complex logarithm result. The paper also treats
zeta residues, prime logarithms and a specified signed determinant over each
p-adic field. Coefficients in the original coordinates additionally use the
rational calibration constructed from unit data and any prescribed algebraic
scales; the row table alone does not compute those arithmetic constants.

Version 1.3 closed the former formal gap between coefficient grouping and
the entire polynomial relation ideal. Its closed theorem
`RegulatorRelations.Result.prime_relation_ideals` identifies an actual
`RingHom.ker` with an `Ideal.span`. It chooses **one positive rational
calibration before every finite prime set, finite monomial family and family
of nonzero algebraic scales**. In the normalized coordinates the generators
are precisely all equal-row binomials `X^d - X^e`; in the scaled coordinates
they have the corresponding explicit inverse coefficient weights. The
statement includes constant terms, zero rows and empty finite families.

`WeightedRelationIdeal.lean` proves the general algebraic step by passing to
the quotient by all these binomials and summing each finite coefficient group.
`RegulatorRelationIdeal.lean` applies the existing proved grouping criterion;
`NormalizedRelationIdeal.lean` proves the calibration weights become one;
`ClosedRelationIdeal.lean` supplies the imported logarithm theorem and the
correct simultaneous calibration. No ideal equality is assumed as a premise.

The full binomial set matters: a basis of the integer relation lattice alone
need not generate the polynomial ideal without an additional saturation
argument. The transcendence-degree reformulation, Laurent scalar clearing,
tensor formula, Artin applications and the other written consequences retain
the explicit scope in the ledger. The classical biquadratic product identity
is an illustration, not a claimed new identity.

The v1.2 improvement is preserved unchanged:
`Result.nonzero_at_every_prime_padic` proves nonvanishing of the specified
signed, conjugation-symmetrized `LocalLogs.localReg` determinant using only the
p-adic logarithm theorem as its transcendence input. Its smaller target has
300 local/upstream source modules and excludes the complex entry module.

## Replay

The offline finite entry point runs from any working directory:

```sh
python3 -B /absolute/path/to/this/project/verify.py
```

It uses only Python's standard library and writes no output files. It checks
the source inventory, 3,572 finite action pairs, exact polynomial/matrix
examples, coefficient grouping and the local-minor distinction. Those finite
examples supplement the universal Lean proof. `certxiv.json` explicitly
selects this script and the `Proof` Lean project.

For the formal replay use Linux, Bash, Python 3.12, Git, sha256sum and
Lean/Lake through elan. The pinned toolchain is Lean 4.34.1. The first run
downloads pinned public dependencies and Mathlib cache; all 859 upstream
OpenAI sources are already vendored. Allow several GB of disk and time for
a large source build and kernel replay.

```sh
sha256sum --quiet -c SHA256SUMS
cd Proof
bash replay.sh
```

`bash replay.sh --cached` skips downloading when matching dependency objects
already exist. Otherwise the script creates a private temporary Mathlib cache
unless `MATHLIB_CACHE_DIR` is set. Its default is two Lean threads.

The default `lake build` now targets `RegulatorIdealTarget`. The replay checks
226 exact dependency lists (222 local theorems and four upstream declarations)
and nineteen explicit, serialized ordinary module checks of this form:

```sh
lake env leanchecker -v WeightedRelationIdeal
```

Each ordinary check validates that local module against its compiled imports.
Explicit module arguments avoid package-name inference; serial execution
bounds the number of loaded environments. The [performance note](PERFORMANCE_NOTE.md)
explains the installed checker's private-import behavior.

An optional additional fresh replay of the p-adic theorem and its entire
import graph is available with `bash replay.sh --cached --fresh-padic`:

```sh
lake env leanchecker --fresh -v PadicOnlyTarget
```

`--fresh-all` instead freshly checks `RegulatorIdealTarget` and all imports.
This stronger combined traversal was **not run for manuscript 1.3 or 1.4**.
The actual evidence is cumulative and bound to unchanged source hashes:

- v1.2 rebuilt the whole original target, checked all fourteen original local
  modules individually and freshly replayed the reduced p-adic import graph.
- v1.3 rebuilt the changed closure and new default target, audited all 226
  dependency reports, and individually kernel-checked the five added modules.
- Every original Lean source is byte-identical to the checked v1.2 release.

`Evidence/current-ideal-*` records the new gates;
`Evidence/current-full-*` and `current-padic-*` retain the v1.2 receipts.
`Evidence/current-integration.json` binds the final shipped inputs to both.
The older unprefixed replay records concern v1.1.
That integration record retains manuscript 1.3's PDF/source hashes; the
manuscript-1.4 comparison is recorded separately without replacing its receipts.

## Manuscript and provenance

The revised manuscript identifies the actual ideal equality and the generic
quotient proof. Its PDF was rebuilt from the TeX source. The nine-entry
[BibTeX bibliography](Manuscript/references.bib) accompanies the references.
With Tectonic:

```sh
tectonic --untrusted --keep-logs --outdir Manuscript Manuscript/source.tex
```

Original manuscripts, configuration and audit records are retained in
`Evidence/original-v1.1/` and `Evidence/original-v1.2/`. `Audit.md`, `Response.md`,
`Decision.md` and `Review.md` are historical v1.1 documents.

The two invoked logarithm entry modules and five defining/API files were
independently fetched at the pinned OpenAI commit and matched byte for byte.
The remaining 852 upstream sources match the supplied hash inventory.
Kernel checking establishes the formal statements under their recorded
foundational dependencies. It does not establish priority, every prose
corollary or the prose-to-type correspondence. The bounded literature review
is documented in the historical audit and provenance receipts.

The observed public version-1 record declared/requested TCB-0 and displayed
TCB-2 from the sandboxed Python replay (`job-2a55f61aa980`); its separate Lean
job (`job-2e84a5a3e501`) was queued in that record. Requested and earned tiers
are distinct. The requested formal tier concerns the actual closed relation
ideal and scoped formal targets, while the written applications stay labeled.
A local ordinary check does not establish a fresh combined venue replay.
The upstream Apache notice is retained.
