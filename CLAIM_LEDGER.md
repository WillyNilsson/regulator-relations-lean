# Claim ledger

This ledger distinguishes formal types, written deductions and finite checks.
Manuscript 1.4 is a prose clarification with every proof/build/check input
unchanged from manuscript 1.3 at public commit
`59bdb283bcbcb9346f19ec6201192d59ff9749de`. No new Lean execution is asserted.
The current default target is `Proof/RegulatorIdealTarget.lean`. The v1.3
changed closure and default target compiled; all 226 exact dependency reports
passed, as did serialized ordinary kernel checks of the five added modules.
All fourteen original local Lean files remain byte-identical to the v1.2
release, whose complete source build and ordinary local kernel checks passed.
The p-adic-only theorem's entire reduced import graph additionally passed a
fresh kernel replay in v1.2. No fresh traversal of the larger combined graph
was repeated. New receipts have the `current-ideal-` prefix; retained
`current-full-` and `current-padic-` receipts concern the unchanged v1.2 inputs.
No formal check of priority or of every written corollary is claimed.

| Manuscript claim | Formal source / evidence | Exact scope |
| --- | --- | --- |
| Equal rows give a common positive rational calibration | `RegulatorRelations.common_normalization`, `quotient_rational` | No `LogarithmTheorem` premise. All field scales chosen together. |
| Equal normalized monomials evaluate equally | `PrimeLog.normalized_total_eq` | Direct calibrated identity, without the complex logarithm input. The rows determine the exponent equalities; original coefficients also require calibration and the chosen algebraic scales. |
| Algebraic regulator/pi monomial quotient iff row equality | `Result.ratios`, `Result.algebraic_iff_rational` | Actual regulator values and pi; complex logarithm input supplied by `Closed.logarithms`. |
| Joint algebraic independence with prime logarithms | `Result.with_primes` | Finite monomial family, nonzero algebraic scales; weighted rows independent over Q. |
| Joint linear independence with prime logarithms | `Result.prime_linear` | Nonzero algebraic scales; row injectivity. |
| One normalization works for every finite prime set and polynomial | `Result.prime_polynomial` | Existential positive rational scales precede universal prime set, family, scales and polynomial. |
| All relations form the equal-row binomial ideal | `Result.prime_relation_ideals`, `prime_normalized_relation_ideal` | Actual evaluation-kernel / `Ideal.span` equality over algebraic numbers; all equal-row pure binomials in normalized coordinates. One positive rational calibration precedes every prime set and finite monomial family. |
| Algebraically scaled polynomial relation ideal | `Result.prime_relation_ideal` | Same calibration, arbitrary nonzero algebraic scales, explicit inverse-weighted generators. Nonnegative exponents, constants and zero rows included. |
| Generic coefficient grouping implies ideal generation | `RelationIdeal.mem_span_of_grouped`, `ker_eq_span` | Quotient-ring and finite-fiber proof. No multiplicativity/injectivity of the label function assumed; no ideal conclusion assumed as a premise. |
| Transcendence degree equals row rank | Written deduction from `Result.with_primes` | Formal theorem states algebraic independence iff linear independence; transcendence-degree reformulation uses a maximal independent subfamily. |
| Regulator and residue independence | `Result.regulators`, `Result.residues` | Uses actual Mathlib regulator and zeta residue definitions. |
| Residue understood as a one-sided limit at one | `Result.residue_from_limit` | Connects any supplied limiting values to Mathlib's residue. |
| Families with a real embedding | `Result.real_family` | Normal containing field; each field has a real embedding. |
| Real-embedding pair test | `Result.real_pair` | Degrees exceed one; formal conclusion compares permutation characters. Zeta equivalence is a written use of Gassmann--Perlis. |
| Residue pair dependence iff linear dependence | `Result.residue_pair`, `Result.pair_linear` | Arbitrary signatures, degrees exceed one. |
| Local polynomial transport | `Result.transport`, `local_test`, `local_linear_test` | Universal polynomial-vanishing iff for the specified signed conjugation-symmetrized determinant; no pi coordinate, local prime excluded from added logarithms. Both logarithm inputs are supplied. This is not a separately named local `Ideal.span` theorem. |
| Nonvanishing of every specified local determinant | `Result.nonzero_at_every_prime_padic` in `PadicNonvanishing.lean` | The v1.2 closed theorem supplies only the p-adic transcendence input. Its helpers expose that input explicitly. The reduced graph passed fresh kernel replay. The original `Result.nonzero_at_every_prime` remains available with both inputs. |
| Real-place local formula | `Result.real_entry` | Identifies the chosen entry with the usual p-adic logarithm at a real place. |
| Tensor Gram formula, CM interpretation | Written proof; `Checks/check.py` | 3,572 finite pair checks are examples, not a universal proof. |
| Joint Artin orbit products | Written proof | Uses Artin/Brauer induction, common denominator/root argument and orbit orthogonality; no complete Lean theorem here. |
| V4/S3 polynomial examples and local-minor distinction | `Checks/check_polynomial_identities.py` | Exact finite symbolic checks; no approximation of transcendental values. |
| Biquadratic coefficient `R_L = (4/Q) R_K1 R_K2 R_K3` | Written three-unit determinant and lattice-index argument; `Evidence/clarification-calculations.json` | `Q=[E_L:E_K1 E_K2 E_K3]`. The displayed 3×3 sign matrix has absolute determinant four. No logarithm theorem or numerical computation of Q is used. |
| Independence of fundamental-unit and deleted-place choices | Written argument in the local section | Weighted full columns sum to zero. Cofactor signs and integral basis determinants cancel with the real orientation. Rational basis changes require calibration rescaling. The embedding j remains fixed. |

## Upstream entry points

Complex input:
`OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms`.
Its explicit hypotheses are algebraic exponentials and rational linear
independence. Its conclusion is algebraic independence over algebraic numbers.

Local input:
`OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`.
Its inputs are nonzero algebraic p-adic arguments with rationally independent
normalized logarithms. Its conclusion is algebraic independence over the
algebraic-number subfield of the p-adic completion. `LocalLogs.padic_basis`
transfers this to the coefficient-field embedding used in the manuscript.

Both entry files and five p-adic defining/API files were independently
fetched at the pinned upstream commit and matched byte for byte. See
`Evidence/upstream_entry_provenance.json` and
`Evidence/upstream_padic_semantics_provenance.json`. The remaining 852 vendored
files match the supplied upstream hash inventory. The new helpers use the
same normalized p-adic logarithm; no complex logarithm entry module occurs
in their 300-module local/upstream closure.
