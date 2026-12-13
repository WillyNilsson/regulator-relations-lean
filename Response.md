# Response to the Regulator reading and proof map

**Version 1.1** · Source SHA-256 `b2a1f41abfc68df50b6207dd72c8d0ba52e49738a7ecc621d18d0d03ace9acaf`. Willy Nilsson directed the project. ChatGPT/Codex did the technical work, checks and writing. Claude supplied the independent source reading of version 1.0 and suggested the example involving a different local minor. No human mathematical review is claimed.

## What changed

Claude reported that the internal calculations held up but the reading copy omitted the upstream proof sources. The missing files were a real obstacle to checking the imports from that copy. The two needed results are narrower than the full Schanuel conjectures. Both have explicit declarations in OpenAI’s [12 December release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026). The replay includes their proofs. I retained the conclusions and made the dependencies visible in the abstract, in the results and at the points where they enter.

| Part of version 1.1 | What it uses |
|---|---|
| Lines 71–107 and 231–243 | Equal rows give a common rational calibration and polynomial identities. These supply the binomials and an upper bound on the transcendence degree directly. The converse, exclusion of further relations and exact rank use complex logarithm independence. |
| Lines 121–141 and 246–323 | The class-function calculation and the tensor identity are linear algebra. Concluding that the rank is attained uses the same complex input. |
| Lines 346–400 | Artin induction, the value formula and the identities for excluded orbits use the elementary direction. The joint independence of the included orbit products uses the complex input. |
| Lines 402–437 | The specified normalized binomials hold after substitution at every eligible prime, without dividing by a local determinant. Nonvanishing and the local converse use the p-adic result. Comparing both vanishing ideals uses both independence results. |
| Lines 438–448 | The full-rank implication is Leopoldt’s conjecture. OpenAI receives explicit credit for it. In complex signature the chosen symmetrized projection depends on the local embedding. The new cubic example changes the columns but keeps the same two units and places. Its two raw determinants are −3y² and −y²−yy′−(y′)². |
| Lines 450–485 | The proof scope and primary references are explicit. The additional explanatory example is written mathematics. The pinned Lean source files have not changed. |

## Upstream proof map

The upstream revision is `0a7d702ba75db81ba09de7600adeefcd637588c1`. The following references are pinned. The local paths below start in the proof project.

1. [Complex input, Corollary 1.3, printed page 3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf#page=3). Logarithms with algebraic exponentials that are independent over the rationals are algebraically independent. See `OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean`, lines 16–19. The declaration `algebraicIndependent_logarithms` closes via `Exponential.LogAI.assembled`. Our `Closed.lean`, lines 20–21, specializes it to universe zero. The choice of logarithms is unrestricted.
2. [Local input, Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf) has the normalized logarithm, each prime, an embedding of the algebraic numbers and the precise independence conclusion. Its Theorem 1.2(i) is Leopoldt. See also [the p-adic Schanuel paper, printed page 4](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf#page=4). The local proof uses `OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean`, lines 16–20, closed by `Independence.assembled`. See `LocalLogs.lean`, especially line 132, then `Transport.lean`. The latter permits a coefficient embedding chosen independently of the field embedding.
3. [Cruz, Theorem 5.3](https://arxiv.org/abs/2512.03432v2) concerns linear independence of two lists separately, regulators and residues, for arithmetically distinct totally real fields other than the rationals under his Conjecture 4.2. [Iizuka and Konomi, Theorems 1.1 and 1.2](https://arxiv.org/abs/2611.41051v1) give Galois pair and family results under weak Schanuel, the latter with positive individual unit ranks and rank-zero pairwise intersections. I checked the statements in the papers. These citations establish prior scope and remain important even with a proof of the input.

## What can be reproduced

All 859 imported OpenAI modules are included as unmodified source under `OAI/`, along with the Apache-2.0 license, hashes and exact package pins. The package uses the solution imports. No comparator placeholders are required. The recorded run built the closure, collected the exact axiom lists of 205 local and four upstream declarations and passed a fresh Lean kernel replay of `RegulatorTarget` and its imports. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The log describes our run. A second reader needs to run their own build to report a separate replay.

The proof project has the same inputs as version 1.0. Use a fresh copy, verify `Upstream.sha256`, and run `bash replay.sh` with elan, Git, Bash, Python 3 and GNU coreutils available. Lean 4.34.1, the package revisions and the needed Mathlib cache modules are pinned. Budget for a substantial build. Source readers can follow the two direct imports without running anything. The full tensor, zeta-equivalence and Artin applications are outside this Lean target.
