# All polynomial relations among number field regulators

**Research manuscript 1.3, 13 December 2026.** Willy Nilsson directed the
project. ChatGPT/Codex did the technical research, formalization, checks and
writing. The manuscript and notice credit OpenAI and Mathlib. Claude provided
an earlier source critique. This is an AI-assisted research artifact; local
verification does not constitute independent human mathematical review.

Public source repository: <https://github.com/WillyNilsson/regulator-relations-lean>.
The preceding v1.2 release is commit `1dcdf12aedbd9d99fb8e3f98d43c1d1ba11b7a2a`.
The repository and certXiv publication records determine which revision is live.

## Result and new formal theorem

Start with [the paper](Manuscript/source.pdf), its
[editable source](Manuscript/source.tex), the [claim ledger](CLAIM_LEDGER.md),
and the [independent audit](INDEPENDENT_AUDIT.md).
[Submission status](SUBMISSION_STATUS.md) lists the exact executed gates.

For each number field, count embeddings fixed by each symmetry in a common
normal closure, average with the count after complex conjugation, and subtract
one. These rows determine the algebraic relations among the field regulators.
Equal rows give rational quotients without the imported logarithm theorem.
The converse uses OpenAI's complex logarithm result. The paper also treats
zeta residues, prime logarithms and a specified signed determinant over each
p-adic field.

This revision closes the former formal gap between coefficient grouping and
the entire polynomial relation ideal. The new closed theorem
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
This stronger combined traversal was **not rerun in the present audit**.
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

A local check does not assert a certXiv status or TCB tier. The venue must run
its own validation; automatic multi-module invocation can have different
resource requirements. The upstream Apache notice is retained.
