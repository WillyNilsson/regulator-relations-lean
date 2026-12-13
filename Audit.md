# Evidence and remaining risks

## What the central claim says

A finite list of number fields, including repeats and all signatures, gives a finite list of regulators. Include powers of π and the logarithms of any finite set of rational primes. A row is the π exponent, the weighted sum of the averaged fixed-point functions of the fields, and the prime exponents. The criterion works over algebraic coefficients. Equal rows for unscaled monomials mean rational quotients. Distinct rows mean linear independence. Rational independence of rows means algebraic independence. Positive rational normalizers can be chosen once for the fields and used for every prime list and every polynomial. For a residue at one there is an algebraic multiplier and a π exponent equal to the number of complex places.

## Where the proof could have failed

| Source in the 485-line manuscript | Test applied |
|---|---|
| Lines 143–178 | Absolute logarithms have a kernel on the full unit space. Restrict to the +1 eigenspace of complex conjugation. If a cleared unit there has absolute value one, multiplying it by its conjugate doubles its class and gives one. A rational basis gives independent logarithms. Unit norms remove all rational prime powers. Only iπ is imaginary. |
| Lines 179–219 | All the matrices must come from the same functional on one field containing all embeddings. The common dual is spanned by the logarithms on that field by Dirichlet. Projection gives exactly the invariant dual. With the convention in the paper the order of composition reverses. The middle projection accounts for both terms of the product. |
| Lines 220–245 | Equal trace at a single test matrix would be insufficient. The span is an algebra, hence equality holds on every power. The manuscript uses Newton identities. Lean differentiates along lines and clears denominators. A multiplicative character argument separates distinct joint rows even when individual factors are dependent. |
| Lines 246–274 | The rank-one obstruction for a proportional pair disappears only after a real-embedding or signature argument. A transitive augmented permutation character in degree at least two has minimum −1. A totally imaginary field has second signature functional −1. These two normalizations handle different cases. |
| Lines 275–323 | A complex conjugation need not be central. Treat the kernel on class functions using *all* conjugates and the two normal subgroups. The tensor formula uses the orthogonal projection with that kernel. It does not assert that the original averaged functions are characters. |
| Lines 324–401 | A cubic with one real place and its S₃ closure give proportional but unequal rows. An imaginary quadratic pair can have algebraically proportional residues without equality of zeta functions. The Artin argument uses induction after an integral multiple, proves finiteness at one, and clears a common multiple before choosing roots. Individual nonrational characters are not separated. |
| Lines 402–449 | Fix determinant orientation at the real place before substitution. The local prime must be excluded from the additional prime logarithms. Its local logarithm is zero. In complex signature the chosen sum of conjugate logarithms is essential. The theorem covers that determinant, and supplies nonvanishing at every prime for it. |

The most serious false simplification would use the ordinary permutation characters for every signature. Complex conjugation removes the sign representation in the S₃ example. The exact test in [Checks/check.py](Checks/check.py) covers that loss and the distinct nonconjugate point and line stabilizers in GL(3,2). Finite tests alone would not prove the identities.

## Formal scope

The real and local statements use the final declarations of `RegulatorRelations.Result`, with the actual logarithm inputs discharged. See the table in Section 8, the definitions and [actual type output](Evidence/targets.txt). The common ambient field is explicit. The residue statement uses Mathlib’s residue and the real one-sided limit at one. The final analytic input is supplied through OpenAI’s *solution* modules. All coefficient tests use nonnegative natural exponents. Clearing Laurent denominators and passing from coefficient grouping to binomial generation are short additional deductions in the manuscript.

Neither the classification of CM subfields, the equivalence to equality of Dedekind zeta functions, the Artin induction argument, nor the paper’s worked examples are claimed as Lean theorems. A kernel replay checks the formal terms in the pinned foundations. It cannot certify the translation into mathematical prose or the novelty of a consequence. The independent reading request in the private repository targets exactly those gaps.

## Priority

The logarithm inputs, arithmetic equivalence theorem, classical regulator product identities and single rational Artin-value transcendence are credited prior work. Cruz treats linear independence of totally real values under logarithm independence. Iizuka and Konomi treat Galois pairs and families with intersection restrictions. These are close precedents, especially their determinant methods. The proposed advance is the general converse for finite families, the full scaled relation ideal, the pair and tensor criteria in mixed signatures, the joint orbit products and the common local relation test. No identical earlier general theorem was identified in the sources checked. Priority is provisional. The date of the OpenAI release makes simultaneous derivations especially plausible.
