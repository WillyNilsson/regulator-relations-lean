# Regulator relations: independent submission audit

**13 December 2026. Prepared by ChatGPT under Willy Nilsson's direction.**

## Decision

The central relation criterion survives this source-level audit. I reconstructed
the determinant argument and found no mathematical counterexample or missing
step in the main monomial theorem or its coefficient-grouping corollary. The
manuscript is unusually explicit about its imported transcendence input and
the boundary of its formalization. Its proposed contribution is the general
family criterion and relation ideal, rather than a new proof of logarithm
independence or the classical biquadratic product identity.

The package now has a certXiv manifest, an offline Python entry point, an
additional exact polynomial verifier, independently fetched upstream
provenance and a claim ledger. The new p-adic proof has passed a fresh kernel
replay with all its imports. The complete default source build, the 213-report
axiom audit and serialized ordinary kernel checks of all fourteen local
modules also passed. Those ordinary checks use compiled imports; this audit
did not rerun a fresh traversal of the whole complex-plus-p-adic import graph.
Recorded evidence from v1.1 is kept distinct from this audit's own replay.
The machine-readable bibliography in `Manuscript/references.bib` now supplies
the nine cited records and available persistent identifiers; the PDF/source
bibliography entries remain unchanged; the typography was adjusted to keep
the revised manuscript within twelve pages.

One precise formal-scope improvement was completed. The written argument for
local nonvanishing needs the p-adic logarithm theorem alone. The existing Lean
proof calls a two-way comparison theorem and consequently also supplies the
complex logarithm theorem. The new one-way proof removes that unnecessary
input. Its four declarations compiled with only the three standard axioms,
and the reduced import graph passed a separate fresh kernel replay.

## Exact input version

- Input v1.1 manuscript, now preserved as
  `Evidence/original-v1.1/source.tex`: 485 lines, SHA-256
  `b2a1f41abfc68df50b6207dd72c8d0ba52e49738a7ecc621d18d0d03ace9acaf`.
- The current `paper-review` copy at commit
  `aec8694f601890141c55b430f49daa37ede489eb`, path
  `papers/Regulator/paper.tex`, has Git blob
  `039a80beb22f2ca2ebf59be028ba5c0c1e2ed5a5`. I fetched it independently and
  verified that its bytes equal the replay manuscript. It is not a newer
  mathematical revision.
- Lean 4.34.1; Mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- OpenAI sources pinned to
  `0a7d702ba75db81ba09de7600adeefcd637588c1`.
- The original v1.1 manuscript, PDF and configuration are preserved in
  `Evidence/original-v1.1/`. Current v1.2 revises the verification-scope
  paragraph/table and integrates the p-adic supplement. All original
  mathematical Lean files remain unchanged.

## Checks actually performed in this audit

1. The supplied archive integrity manifest passed.
2. The source verifier passed all local hashes, its five negative controls,
   the complete 859-file upstream inventory and import closure, and the set of
   583 direct Mathlib imports.
3. I counted 205 original local theorem/lemma declarations. The new proof adds
   four. Its four current compiler-produced reports contain only `propext`,
   `Classical.choice` and `Quot.sound`. The combined target's 213 current
   reports passed: all 209 local declarations and four upstream declarations
   use only those three standard axioms. The injected-extra-axiom control
   was rejected. The older 209-report record is retained as historical evidence.
4. The original finite checker independently reran 3,572 ordered pairs across
   C4, V4, C6, S3, D8, A4, S4 and selected GL(3,2) actions. It checks fixed
   counts, projected traces, the CM projection, tensor Gram ranks and examples.
5. A new exact polynomial checker reconstructs full compressed matrices and
   their multiplication, rather than only their traces. It verifies the V4
   product identity and the S3 square identity coefficient by coefficient.
   It checks all 70 monomials of total degree at most four in the V4 family:
   their 65 distinct rows give 65 linearly independent polynomial images.
   It checks all 84 monomials through degree six in the S3 family: there are
   13 distinct rows and 13 independent images. A zero-rank factor checks the
   empty determinant convention. Exact rational arithmetic is used throughout.
6. The new checker obtains the paired local determinant `-3*y^2` and the
   unpaired determinant `-y^2-y*y'-y'^2`. Their coefficient supports demonstrate
   that they cannot be scalar multiples as polynomials. A negative control
   omitting conjugation breaks the S3 square identity.
7. The final integrated offline replay exited successfully in 1.993
   seconds with Python 3.12.16.
   `Evidence/current-finite-replay.txt` and its JSON receipt record the run.
8. I fetched both directly invoked logarithm entry modules from the official
   pinned OpenAI repository. Their complete bytes and Git blob hashes match
   the supplied files. The provenance receipt is
   `Evidence/upstream_entry_provenance.json`. This independent fetch covers
   two entry files. Five further defining/API modules were independently
   fetched and matched as well: the normalized p-adic logarithm definition,
   its basic API and zero-kernel theorem, the exact independence proposition,
   and its coefficient-field specialization. See
   `Evidence/upstream_padic_semantics_provenance.json`. The remaining 852
   source files were checked against the supplied upstream hash manifest,
   not independently downloaded again.

No numerical regulator approximation, interval calculation or experiment is
being offered as a proof of transcendence. The new finite checks test the
algebraic mechanisms and representative degeneracies.

The reduced target `PadicOnlyTarget` compiled from source in 739.839 seconds.
Its 300 local/upstream source modules exclude `Closed`, `Transport` and
`OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods`. The command
`lake env leanchecker --fresh -v PadicOnlyTarget` exited successfully after
1,741.377 seconds, with peak child RSS 2,824,136 KiB. That elapsed time includes
an initial overlap with a source build; heavy measured I/O contention led to
serializing the work. The scheduling issue was separate from mathematical
status, and no proof input was changed to obtain the successful replay.

A comment/string-aware compatibility scan of all 873 Lean source files found
no `sorry` or explicit axiom declarations. Typed dependency reports and kernel
checking provide the stronger evidence about the actual proofs.

## Reconstruction of the central argument

For each field, use the rationalized units of a common normal closure and
restrict the logarithm functional to the subspace fixed by complex
conjugation. Injectivity there follows because a unit with absolute value one
has product one with its conjugate, and conjugation fixes its rationalized
class. The field norm separates rational prime logarithms from this unit
space. The imaginary coordinate separates `i*pi`. The complex logarithm
input therefore applies to the actual underlying coordinates, not to a
presumed independent set of regulators.

The signed regulator is a determinant polynomial in these coordinates. Its
sign is fixed at the actual archimedean logarithm point. The proof does not
take absolute values after an arbitrary substitution, which would destroy
polynomiality. A rational point close to the actual point gives simultaneous
positive rational scales. These scales are chosen before the prime list and
before the test polynomial.

The common matrix tuples are essential. Using unrelated matrix substitutions
for different fields would destroy information about their intersections.
With `S_g S_h = S_(h g)`, compression gives

    T(g) T(h) = (T(h g) + T(h c g)) / 2.

I checked that order by direct coordinate calculation and in the new exact
matrix tests. The span is consequently a unital algebra. Its trace is the
averaged fixed-point count minus the constant representation. Equal rows
give equal traces on the whole algebra, hence on every power of any element.
The trace at the identity also gives equal matrix sizes. Newton identities
then give equal determinant functions, including the zero-dimensional case.

Distinct determinant functions are distinct multiplicative characters of a
monoid. The usual shortest-relation argument gives their linear
independence. Logarithm independence converts an alleged numerical relation
into a polynomial identity, to which these substitutions apply. This is the
non-elementary direction; the equal-row identities and positive rational
normalization do not need that input.

For the relation ideal, write normalized values `z_j = Y_j/t_j`. Equal
weighted exponent sums give equal monomial values. For a finite polynomial,
partition its support by that row. Choose one representative monomial in
each part. Subtract its multiples from the other terms. The remainder is the
sum of one representative per part, with the grouped coefficient as its
coefficient. Distinct rows are linearly independent, so the remainder
vanishes exactly when all these coefficients vanish. This proves generation
by all equal-row binomials. It also handles zero rows and constant terms.

This is a full written deduction from the formally expressed grouping
criterion. It is not a separately compiled `Ideal.span` theorem in the
current project. A basis of the integer relation lattice by itself should
not be advertised as a set of polynomial ideal generators without a
saturation or elimination argument; the manuscript correctly says all
equal-row binomials.

## Claim-to-proof correspondence

See `CLAIM_LEDGER.md` for precise declarations. The central quantifier
order is faithful: `Result.prime_polynomial` supplies one positive rational
normalizer per field, universally over prime sets, finite monomial families,
algebraic scales and polynomials. Its support grouping has the same weighted
coefficients as the manuscript. The Lean fixed-point rows use all embeddings
of the containing field, together with a separate pi slot. In a normal
closure they become the manuscript's Galois-group rows.

The algebraic-independence criterion and the coefficient grouping theorem
have substantive Lean types; they are not tautologies whose premises already
assert the desired independence. `Closed.logarithms` supplies the exact
complex theorem. `LocalLogs.padic_basis` supplies the p-adic theorem on
nonzero algebraic arguments and checks rational independence through its
kernel and norm argument.

Written-only claims remain the abstract ideal-generation wording,
transcendence-degree terminology, the maximal-CM-subfield interpretation,
the tensor-product counting formula, the zeta-function equivalence, the
Artin-value applications and the worked examples. The finite code supports
some examples and representation calculations. It does not silently promote
those claims to universal formal theorems.

## Dependency repair

`LocalLogs.local_nonzero` takes `law : LogarithmTheorem`, obtains the graph
from `linked`, and uses its equivalence between zero at the two projections.
`Result.nonzero_at_every_prime` passes `Result.logarithms`. Thus the preserved original
formal path uses both logarithm results even though the direct written proof
needs only the local one.

The new `PadicNonvanishing.lean` constructs the same graph with only
injectivity of the p-adic evaluation. If its local coordinate is zero,
p-adic algebraic independence forces its representing polynomial to be zero;
its real coordinate is then zero. Applying this implication to the signed
regulator contradicts ordinary Dirichlet nonvanishing. No independence of
the real coordinates is used. The public target is
`RegulatorRelations.Result.nonzero_at_every_prime_padic`.

The helper theorem types take the explicit upstream p-adic `Independence`
statement as their sole transcendence input. The final closed theorem supplies
the corresponding p-adic solution; no complex logarithm proposition is a
premise of the helpers.

I also checked the meaning of this input against the pinned source. Its
logarithm is characterized by additivity on nonzero products, the usual
power series near one, and zero at p. The chosen function satisfies that
specification by the existence/uniqueness API; the zero-kernel statement is
proved for that function. The coefficient-field transfer restricts scalars
along an injective map into the algebraic-number subfield. This identifies
the helper's normalized logarithm and algebraic coefficient field explicitly.

The new file compiled unchanged from the prepared proof. All four new axiom
reports passed, and the standalone reduced target passed a fresh kernel
replay. The original proof remains available; this supplement makes the
smaller dependency explicit in the formal development as well as the written
argument. The full combined target has its own source-build and local-kernel
record; those checks must be distinguished from the reduced fresh-import run.

## Literature and novelty

The closest sources were checked on 13 December 2026.

- [Cruz, arXiv:2512.03432v2](https://arxiv.org/html/2512.03432v2), Theorem 5.3:
  the two separate lists of regulators and residues are linearly independent
  for arithmetically distinct totally real fields other than Q, assuming
  logarithm independence. The manuscript attributes this accurately. The
  current result treats algebraic relations in arbitrary finite families
  and mixed signatures, including product relations invisible to pairwise
  linear independence.
- [Iizuka and Konomi, arXiv:2611.41051v1](https://arxiv.org/pdf/2611.41051v1),
  Theorems 1.1 and 1.2, printed page 3: Galois pair criterion and algebraic
  independence for positive-rank Galois families with rank-zero pairwise
  intersections. I downloaded and read the official PDF. The paper's
  description of their scope is accurate. The common-closure row criterion
  has neither their Galois restriction on each field nor their intersection
  restriction.
- [Gun, Murty and Rath](https://doi.org/10.4153/CJM-2010-078-9), Theorem 5.3:
  single-value transcendence for a nontrivial rational irreducible Artin
  character under weak Schanuel is prior work. The manuscript correctly
  limits its proposed advance to the joint orbit-product criterion.
- [de Smit](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/98),
  *Brauer--Kuroda relations for S-class numbers*, Acta Arithmetica 98 (2001),
  133--146, DOI `10.4064/aa98-2-3`: the classical product-identity side must
  remain credited. The V4 identity is an illustration, not a novelty claim.
- The official OpenAI release and the pinned entry modules establish the
  source and exact statement of the imported results. This audit did not
  independently reconstruct all 859 upstream proofs. The logarithm input
  remains explicitly attributed to OpenAI.

The de Smit, Gun--Murty--Rath and Perlis identifiers and bibliographic metadata
also matched independent Crossref lookups. The Stark lookup was rate-limited;
its DOI, title and pages are corroborated by reference 14 on the Gun--Murty--Rath
publisher page. The receipt records the distinction instead of calling every
registry lookup successful.

Focused searches did not locate an identical general relation-ideal theorem.
That is a bounded literature search, not proof of priority. The most defensible
novelty wording remains the exact family criterion, common rational scaling,
mixed-signature pair/tensor descriptions, and specified local relation ideal.

## Submission packaging

The original archive has no `verify*.py` entry point at its root or in `anc`.
certXiv could discover the Lean project, but would not automatically replay
`Checks/check.py`. The added `certxiv.json` explicitly selects `Proof` and
the root `verify.py`; the latter runs the source checks and both finite
checkers using only Python's standard library. It does not download,
write files or invoke subprocesses. Bytecode generation is disabled before
importing the check modules.

The new runtime is comfortably below the configured 120-second limit and
requires no declared external packages. The upstream attribution and Apache
license are retained. The revised manuscript source and PDF explain the
new dependency boundary and combined target. The original v1.1 files remain
archived as provenance.

The full default replay passed in 3,021.972 seconds, including the
resumed complete source build, the 213-report audit and fourteen serialized
ordinary local-module kernel checks. Every shipped proof/build input was
byte-compared with that executed project. The additional p-adic fresh-import
replay passed separately. There is no current claim of a full fresh replay
of the larger complex-plus-p-adic graph; the README exposes that optional
stronger command. All final files are covered by the regenerated integrity
manifest.

This prepares a concrete revision for submission review; it does not assert
a new certXiv replay or tier award. A final public repository/commit and
manuscript licence have not been chosen by this audit. No public submission,
external review request or message to a researcher was made in this pass.
