# Response to the public version-one review

Research manuscript 1.4 responds to public review `rev-22ed42370328` of
[certXiv:2612.00071v1](https://certxiv.org/abs/certxiv:2612.00071v1), which read
manuscript 1.3 at commit `59bdb283bcbcb9346f19ec6201192d59ff9749de`.
The corrections concern the scope of the abstract and several written
explanations. Every formal source, checker and build input is unchanged.

| Public review point | Manuscript 1.4 response |
| --- | --- |
| Residue-pair degree restriction | The abstract explicitly requires both field degrees at least two. The body retains that hypothesis and now displays the boundary example: the residues 1 and pi/4 of Q and Q(i) satisfy a polynomial relation but are linearly independent over the algebraic numbers. |
| Local transport scope and inputs | The abstract and local discussion omit the pi coordinate and require p outside the adjoined prime set. Direct equal-row identities specialize without either logarithm theorem; local nonvanishing uses Log_p alone; equality of the full complex and local vanishing ideals uses both Log and Log_p. The latter is represented formally by the universal polynomial-vanishing iff `Result.transport`, combined with the formal complex ideal theorem. |
| Rows versus coefficients | The opening and relation-ideal discussion explain that rows determine the normalized exponent equalities. Coefficients in the original coordinates also need the rational calibration from unit data and any prescribed algebraic scales. The biquadratic example now computes the coefficient as 4/Q, with Q the index of the product of the three quadratic unit groups. |
| Biquadratic calculation | The 3×3 sign matrix has determinant -4 in the displayed ordering. The three quadratic units therefore have subgroup regulator 4 times the product of their regulators. The subgroup has index Q, so its regulator is Q times the full regulator. This proves `R_L=(4/Q)R_K1 R_K2 R_K3` without either logarithm theorem. The exact four deleted-place sign minors are recorded in `Evidence/clarification-calculations.json`. |
| Unit-basis and deleted-place choices | With the specified multiplicity weights, the full place columns sum to zero. Deleted minors differ only by a cofactor sign, canceled by the real orientation. A fundamental-unit change has integral determinant ±1 and cancels in the same way. Rational unit bases require the corresponding positive rational rescaling. The possible effect of changing j in complex signature is explicitly retained. |
| Replay and tier distinctions | README, the ledger and status document distinguish the retained 226-report build and ordinary module checks from the earlier fresh traversal of the reduced p-adic graph. There is no new proof replay for manuscript 1.4. The observed public metadata requested/declared TCB-0, displayed earned TCB-2 for sandboxed Python and listed a separate Lean job as queued; the requested tier is not an earned result. |
| Citation-preview failures and pinpoint limits | The bibliography is unchanged. The three false inferred DOI matches remain explicitly rejected in `SUBMISSION_STATUS.md`; the exact pinned OpenAI URLs are retained. This prose revision does not claim additional PDF-level confirmation of the unresolved numbered-paper attributions or an exhaustive literature review. |

The general closed complex relation-ideal theorem remains an actual Lean
evaluation-kernel/ideal-span equality. The explicit unit-index coefficient
and coordinate-choice invariance are written arguments, as are the tensor,
Artin and remaining applications identified in the claim ledger. No
independent human mathematical audit is claimed.

The revised PDF was rebuilt and the affected pages inspected. The source
comparison and current manuscript hashes are in `Evidence/manuscript-v1.4.json`;
all earlier proof receipts remain intact with their original scope.
