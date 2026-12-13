import RegulatorAuditTarget
import ClosedRelationIdeal

/-!
Verification targets. The named Result theorems use the upstream solution directly.
Key definitions and local theorem dependencies are printed below.
-/
open RegulatorRelations

#print LogarithmTheorem
#print Contains
#print mon
#print distinctRatios
#print fixedCount
#print counts
#print combine
#print normalizer
#print residueRow
#print Permutations.character
#print Permutations.augmentation
#check OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms
#check NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT
#check RegulatorRelations.commonField
#check RegulatorRelations.common_normalization
#check RegulatorRelations.quotient_rational
#check RegulatorRelations.residue_scale
#check RegulatorRelations.trace_count

#print PrimeLog.logp
#print PrimeLog.product
#print PrimeLog.total
#print PrimeLog.combineP
#print PrimeLog.joint
#print LocalLogs.localEntry
#print LocalLogs.localReg
#print LocalLogs.localMon
#check OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms
#check PadicComplex.log_eq_zero
#check RegulatorRelations.Result.logarithms
#check RegulatorRelations.Result.ratios
#check RegulatorRelations.Result.algebraic_iff_rational
#check RegulatorRelations.Result.independent
#check RegulatorRelations.Result.linear
#check RegulatorRelations.Result.rank
#check RegulatorRelations.Result.algebraic
#check RegulatorRelations.Result.regulators
#check RegulatorRelations.Result.residues
#check RegulatorRelations.Result.residue_from_limit
#check RegulatorRelations.Result.polynomial
#check RegulatorRelations.Result.real_family
#check RegulatorRelations.Result.real_pair
#check RegulatorRelations.Result.with_primes
#check RegulatorRelations.Result.prime_linear
#check RegulatorRelations.Result.prime_polynomial
#check RegulatorRelations.Result.distinguished_prime
#check RegulatorRelations.Result.residue_pair
#check RegulatorRelations.Result.pair_linear
#check RegulatorRelations.Result.transport
#check RegulatorRelations.Result.local_regulators
#check RegulatorRelations.Result.local_test
#check RegulatorRelations.Result.local_linear_test
#check RegulatorRelations.Result.nonzero_at_every_prime
#check RegulatorRelations.Result.rational_local_test
#check RegulatorRelations.Result.real_entry
#check RegulatorRelations.Result.exists_embedding

#print axioms OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms
#print axioms NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT
#print axioms OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms
#print axioms PadicComplex.log_eq_zero
#print axioms RegulatorRelations.specialize
#print axioms RegulatorRelations.specialize_pi
#print axioms RegulatorRelations.positive_ne
#print axioms RegulatorRelations.lift_exists
#print axioms RegulatorRelations.lift_apply
#print axioms RegulatorRelations.commonField
#print axioms RegulatorRelations.reg
#print axioms RegulatorRelations.det_ne
#print axioms RegulatorRelations.sqUnit_eq
#print axioms RegulatorRelations.exp_log_sq
#print axioms RegulatorRelations.exp_entry
#print axioms RegulatorRelations.lift_twice
#print axioms RegulatorRelations.col_apply
#print axioms RegulatorRelations.scaled
#print axioms RegulatorRelations.raw_apply
#print axioms RegulatorRelations.act
#print axioms RegulatorRelations.turn_matrix
#print axioms RegulatorRelations.linked_sum
#print axioms RegulatorRelations.linked_prod
#print axioms RegulatorRelations.linked_det
#print axioms RegulatorRelations.linked_reg
#print axioms RegulatorRelations.interpolate_space
#print axioms RegulatorRelations.interpolate
#print axioms RegulatorRelations.match_entry
#print axioms RegulatorRelations.simultaneous
#print axioms RegulatorRelations.signedReg_mul
#print axioms RegulatorRelations.mon_pos
#print axioms RegulatorRelations.sub_id
#print axioms RegulatorRelations.sub_mul
#print axioms RegulatorRelations.realize
#print axioms RegulatorRelations.linked_mon
#print axioms RegulatorRelations.transfer_relation
#print axioms RegulatorRelations.separated
#print axioms RegulatorRelations.rationalize
#print axioms RegulatorRelations.rational_point
#print axioms RegulatorRelations.equal_signature
#print axioms RegulatorRelations.independence_implies_ratios
#print axioms RegulatorRelations.ratios_imply_injective
#print axioms RegulatorRelations.matrix_test
#print axioms RegulatorRelations.monomial_independence
#print axioms RegulatorRelations.powers_test
#print axioms RegulatorRelations.power_mon
#print axioms RegulatorRelations.algebraic_test
#print axioms RegulatorRelations.algebraic_ratios
#print axioms RegulatorRelations.root_discr_mem
#print axioms RegulatorRelations.residue_scale
#print axioms RegulatorRelations.scale_test
#print axioms RegulatorRelations.residue_mon
#print axioms RegulatorRelations.residue_test
#print axioms RegulatorRelations.character_filter
#print axioms RegulatorRelations.same_character
#print axioms RegulatorRelations.split_terms
#print axioms RegulatorRelations.rational_rule
#print axioms RegulatorRelations.polynomial_relations
#print axioms RegulatorRelations.equal_at_zero
#print axioms RegulatorRelations.test_eval
#print axioms RegulatorRelations.value_mul
#print axioms RegulatorRelations.probe_eval
#print axioms RegulatorRelations.probe_zero
#print axioms RegulatorRelations.probe_trace
#print axioms RegulatorRelations.left_inj
#print axioms RegulatorRelations.inside
#print axioms RegulatorRelations.derivative_at
#print axioms RegulatorRelations.weight_test
#print axioms RegulatorRelations.cancel_matrix
#print axioms RegulatorRelations.has_one
#print axioms RegulatorRelations.has_mul
#print axioms RegulatorRelations.weight_row
#print axioms RegulatorRelations.finite_test
#print axioms RegulatorRelations.equal_label
#print axioms RegulatorRelations.finite_injective
#print axioms RegulatorRelations.finite_linear
#print axioms RegulatorRelations.finite_algebraic
#print axioms RegulatorRelations.finite_polynomial
#print axioms RegulatorRelations.rationalRaw_cast
#print axioms RegulatorRelations.traceQ_cast
#print axioms RegulatorRelations.vector_cast
#print axioms RegulatorRelations.vector_eq
#print axioms RegulatorRelations.vector_combine
#print axioms RegulatorRelations.nat_criterion
#print axioms RegulatorRelations.linear_rank
#print axioms RegulatorRelations.rational_ratio
#print axioms RegulatorRelations.algebraic_rank
#print axioms RegulatorRelations.residue_rank
#print axioms RegulatorRelations.regulator_rank
#print axioms RegulatorRelations.polynomial_rank
#print axioms RegulatorRelations.common_normalization
#print axioms RegulatorRelations.calibrated
#print axioms RegulatorRelations.calibrated_polynomial
#print axioms RegulatorRelations.twice_bar
#print axioms RegulatorRelations.summed_over_places
#print axioms RegulatorRelations.move_bijective
#print axioms RegulatorRelations.hit_place
#print axioms RegulatorRelations.atPlace_pair
#print axioms RegulatorRelations.raw_simplified
#print axioms RegulatorRelations.trace_count
#print axioms RegulatorRelations.vector_counts
#print axioms RegulatorRelations.quotient_test
#print axioms RegulatorRelations.quotient_rational
#print axioms RegulatorRelations.counts_calibrated
#print axioms RegulatorRelations.scaled_linear
#print axioms RegulatorRelations.scaled_rank
#print axioms RegulatorRelations.scaled_polynomial
#print axioms RegulatorRelations.residue_limits
#print axioms RegulatorRelations.Permutations.promote_transit
#print axioms RegulatorRelations.Permutations.promote_cc
#print axioms RegulatorRelations.Permutations.turn_mul
#print axioms RegulatorRelations.Permutations.turn_one
#print axioms RegulatorRelations.Permutations.turn_cc
#print axioms RegulatorRelations.Permutations.turn_transitive
#print axioms RegulatorRelations.Permutations.character_sum
#print axioms RegulatorRelations.Permutations.character_swap
#print axioms RegulatorRelations.Permutations.annihilation
#print axioms RegulatorRelations.Permutations.character_mean
#print axioms RegulatorRelations.Permutations.derangement
#print axioms RegulatorRelations.Permutations.counts_promote
#print axioms RegulatorRelations.Permutations.faithful
#print axioms RegulatorRelations.Permutations.character_rank
#print axioms RegulatorRelations.Permutations.character_one
#print axioms RegulatorRelations.Permutations.character_nonneg
#print axioms RegulatorRelations.Permutations.rigidity
#print axioms RegulatorRelations.Permutations.pair_test
#print axioms RegulatorRelations.Result.logarithms
#print axioms RegulatorRelations.Result.ratios
#print axioms RegulatorRelations.Result.algebraic_iff_rational
#print axioms RegulatorRelations.Result.independent
#print axioms RegulatorRelations.Result.linear
#print axioms RegulatorRelations.Result.rank
#print axioms RegulatorRelations.Result.algebraic
#print axioms RegulatorRelations.Result.regulators
#print axioms RegulatorRelations.Result.residues
#print axioms RegulatorRelations.Result.residue_from_limit
#print axioms RegulatorRelations.Result.polynomial
#print axioms RegulatorRelations.Result.real_family
#print axioms RegulatorRelations.Result.real_pair
#print axioms RegulatorRelations.Permutations.character_cc
#print axioms RegulatorRelations.Permutations.residue_counts
#print axioms RegulatorRelations.Permutations.residue_counts_one
#print axioms RegulatorRelations.Permutations.equal_residue_of_character
#print axioms RegulatorRelations.Permutations.witness_coordinates
#print axioms RegulatorRelations.Permutations.residue_pair_test
#print axioms RegulatorRelations.Permutations.residue_linear
#print axioms RegulatorRelations.PrimeLog.exists_price
#print axioms RegulatorRelations.PrimeLog.cost_entry
#print axioms RegulatorRelations.PrimeLog.logp_pos
#print axioms RegulatorRelations.PrimeLog.logp_exp
#print axioms RegulatorRelations.PrimeLog.cost_prime
#print axioms RegulatorRelations.PrimeLog.twist_entry
#print axioms RegulatorRelations.PrimeLog.twist_prime
#print axioms RegulatorRelations.PrimeLog.twist_reg
#print axioms RegulatorRelations.PrimeLog.product_pos
#print axioms RegulatorRelations.PrimeLog.mult_injective
#print axioms RegulatorRelations.PrimeLog.twist_mon
#print axioms RegulatorRelations.PrimeLog.linked_total
#print axioms RegulatorRelations.PrimeLog.separated_primes
#print axioms RegulatorRelations.PrimeLog.joint_eq
#print axioms RegulatorRelations.PrimeLog.joint_linear
#print axioms RegulatorRelations.PrimeLog.power_total
#print axioms RegulatorRelations.PrimeLog.joint_combine
#print axioms RegulatorRelations.PrimeLog.joint_rank
#print axioms RegulatorRelations.PrimeLog.joint_calibration
#print axioms RegulatorRelations.PrimeLog.joint_polynomial
#print axioms RegulatorRelations.PrimeLog.multiplied_rank
#print axioms RegulatorRelations.PrimeLog.multiplied_linear
#print axioms RegulatorRelations.PrimeLog.one_prime
#print axioms RegulatorRelations.Result.with_primes
#print axioms RegulatorRelations.Result.prime_linear
#print axioms RegulatorRelations.Result.prime_polynomial
#print axioms RegulatorRelations.Result.distinguished_prime
#print axioms RegulatorRelations.Result.residue_pair
#print axioms RegulatorRelations.Result.pair_linear
#print axioms RegulatorRelations.LocalLogs.exists_log
#print axioms RegulatorRelations.LocalLogs.toLocal_spec
#print axioms RegulatorRelations.LocalLogs.trivial_kernel
#print axioms RegulatorRelations.LocalLogs.clear_multiplier
#print axioms RegulatorRelations.LocalLogs.span_kernel
#print axioms RegulatorRelations.LocalLogs.map_basis
#print axioms RegulatorRelations.LocalLogs.padic_basis
#print axioms RegulatorRelations.LocalLogs.complex_basis
#print axioms RegulatorRelations.LocalLogs.linked
#print axioms RegulatorRelations.LocalLogs.entry_formula
#print axioms RegulatorRelations.LocalLogs.entry_mem
#print axioms RegulatorRelations.LocalLogs.sum_mem
#print axioms RegulatorRelations.LocalLogs.prod_mem
#print axioms RegulatorRelations.LocalLogs.det_mem
#print axioms RegulatorRelations.LocalLogs.neg_pair
#print axioms RegulatorRelations.LocalLogs.reg_mem
#print axioms RegulatorRelations.LocalLogs.prime_mem
#print axioms RegulatorRelations.LocalLogs.poly_mem
#print axioms RegulatorRelations.LocalLogs.regulator_transport
#print axioms RegulatorRelations.LocalLogs.mon_mem
#print axioms RegulatorRelations.LocalLogs.poly_transport
#print axioms RegulatorRelations.LocalLogs.local_rank
#print axioms RegulatorRelations.LocalLogs.local_regulator_rank
#print axioms RegulatorRelations.LocalLogs.all_transport
#print axioms RegulatorRelations.LocalLogs.local_nonzero
#print axioms RegulatorRelations.LocalLogs.local_linear
#print axioms RegulatorRelations.Result.transport
#print axioms RegulatorRelations.Result.local_regulators
#print axioms RegulatorRelations.Result.local_test
#print axioms RegulatorRelations.Result.local_linear_test
#print axioms RegulatorRelations.Result.nonzero_at_every_prime
#print axioms RegulatorRelations.Result.rational_local_test
#print axioms RegulatorRelations.Result.real_entry
#print axioms RegulatorRelations.Result.exists_embedding


#check RegulatorRelations.LocalLogs.padic_basis_of_independence
#check RegulatorRelations.LocalLogs.linked_from_padic
#check RegulatorRelations.LocalLogs.local_nonzero_padic
#check RegulatorRelations.Result.nonzero_at_every_prime_padic

#print axioms RegulatorRelations.LocalLogs.padic_basis_of_independence
#print axioms RegulatorRelations.LocalLogs.linked_from_padic
#print axioms RegulatorRelations.LocalLogs.local_nonzero_padic
#print axioms RegulatorRelations.Result.nonzero_at_every_prime_padic

/-! Complete polynomial relation ideals, in normalized and weighted coordinates. -/
#check RegulatorRelations.RelationIdeal.mem_span_of_grouped
#check RegulatorRelations.RelationIdeal.ker_eq_span
#check RegulatorRelations.PrimeLog.relationWeight_ne_zero
#check RegulatorRelations.PrimeLog.aeval_weightedMonomial
#check RegulatorRelations.PrimeLog.normalized_total_eq
#check RegulatorRelations.PrimeLog.relation_ideal
#check RegulatorRelations.PrimeLog.normalizer_combine
#check RegulatorRelations.PrimeLog.inverseCalibration_ne_zero
#check RegulatorRelations.PrimeLog.relationWeight_inverseCalibration
#check RegulatorRelations.PrimeLog.normalized_relation_ideal
#check RegulatorRelations.Result.prime_relation_ideals
#check RegulatorRelations.Result.prime_normalized_relation_ideal
#check RegulatorRelations.Result.prime_relation_ideal

#print axioms RegulatorRelations.RelationIdeal.mem_span_of_grouped
#print axioms RegulatorRelations.RelationIdeal.ker_eq_span
#print axioms RegulatorRelations.PrimeLog.relationWeight_ne_zero
#print axioms RegulatorRelations.PrimeLog.aeval_weightedMonomial
#print axioms RegulatorRelations.PrimeLog.normalized_total_eq
#print axioms RegulatorRelations.PrimeLog.relation_ideal
#print axioms RegulatorRelations.PrimeLog.normalizer_combine
#print axioms RegulatorRelations.PrimeLog.inverseCalibration_ne_zero
#print axioms RegulatorRelations.PrimeLog.relationWeight_inverseCalibration
#print axioms RegulatorRelations.PrimeLog.normalized_relation_ideal
#print axioms RegulatorRelations.Result.prime_relation_ideals
#print axioms RegulatorRelations.Result.prime_normalized_relation_ideal
#print axioms RegulatorRelations.Result.prime_relation_ideal
