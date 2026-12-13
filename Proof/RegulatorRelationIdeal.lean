import Prices
import WeightedRelationIdeal

/-!
The full polynomial relation ideal for regulator monomials and prime logarithms.
The positive rational calibration is fixed before the prime set and monomial family.
-/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open MvPolynomial

namespace RegulatorRelations.PrimeLog

local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable {ι J : Type} [Fintype ι] [Fintype J]

def relationWeight (r : ι → ℚ) (m : J → Exponents ι) (u : J → ℚ̄)
    (d : J →₀ ℕ) : ℚ̄ :=
  (∏ j, u j ^ d j) * (normalizer r (combine m d) : ℚ̄)

theorem relationWeight_ne_zero (r : ι → ℚ) (hr : ∀ i, 0 < r i)
    (m : J → Exponents ι) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) (d : J →₀ ℕ) :
    relationWeight r m u d ≠ 0 := by
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hu j)
  · apply Rat.cast_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hr i).ne'

variable (L : IntermediateField ℚ ℂ) [NumberField L] (S : Finset Nat.Primes)
variable (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (e : ∀ i, Contains L (F i))

def relationRow (m : J → Exponents ι) (a : J → S → ℕ) (d : J →₀ ℕ) :=
  joint L S F e (combine m d) (combineP S a d)

theorem aeval_weightedMonomial (r : ι → ℚ)
    (m : J → Exponents ι) (a : J → S → ℕ) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0)
    (d : J →₀ ℕ) :
    aeval (fun j => (u j : ℂ) * total S F (m j) (a j))
      (RelationIdeal.weightedMonomial (relationWeight r m u) d) =
      total S F (combine m d) (combineP S a d) /
        (normalizer r (combine m d) : ℂ) := by
  have hp : (∏ j, (u j : ℂ) ^ d j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Subtype.coe_ne_coe.mpr (hu j))
  rw [RelationIdeal.weightedMonomial, aeval_monomial, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib, power_total]
  change ((relationWeight r m u d : ℚ̄) : ℂ)⁻¹ *
    ((∏ j, (u j : ℂ) ^ d j) * total S F (combine m d) (combineP S a d)) = _
  simp only [relationWeight, IntermediateField.coe_mul, IntermediateField.coe_prod,
    IntermediateField.coe_pow, SubfieldClass.coe_ratCast]
  field_simp [hp]

omit [NumberField L] in
theorem normalized_total_eq {r : ι → ℚ} (hr : compatible L F e r)
    {m n : Exponents ι} {a b : S → ℕ}
    (h : joint L S F e m a = joint L S F e n b) :
    total S F m a / (normalizer r m : ℂ) =
      total S F n b / (normalizer r n : ℂ) := by
  obtain ⟨hm, ha⟩ := (joint_eq L S F e m n a b).mp h
  have hnorm (d : Exponents ι) : (normalizer r d : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hr.1 i).ne')
  have hc := congrArg Complex.ofReal (hr.2 m n (by simpa only [vector_counts] using hm))
  simp only [Complex.ofReal_mul, Complex.ofReal_ratCast] at hc
  apply (div_eq_div_iff (hnorm m) (hnorm n)).mpr
  simp only [total, ha]
  linear_combination (product S b : ℂ) * hc

/-- Full ideal equality, conditional only on the explicit logarithm theorem and
the previously constructed common positive rational calibration. -/
theorem relation_ideal (law : LogarithmTheorem) {r : ι → ℚ}
    (hr : compatible L F e r) (m : J → Exponents ι) (a : J → S → ℕ)
    (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    RingHom.ker (aeval (fun j => (u j : ℂ) * total S F (m j) (a j))).toRingHom =
      Ideal.span (RelationIdeal.binomials (relationRow L S F e m a)
        (relationWeight r m u)) := by
  refine RelationIdeal.ker_eq_span
    (aeval (fun j => (u j : ℂ) * total S F (m j) (a j))).toRingHom
    (relationRow L S F e m a) (relationWeight r m u)
    (relationWeight_ne_zero r hr.1 m u hu) ?_ ?_
  · intro p hp b hb
    have H := (joint_polynomial L S F e law hr m a u p).mp hp b hb
    apply (algebraMap ℚ̄ ℂ).injective
    simp only [map_zero, map_sum, relationWeight, map_mul, map_prod, map_pow]
    convert H using 1
    simp [relationRow, mul_assoc]
    congr 1
  · intro d b hdb
    change aeval _ (RelationIdeal.weightedMonomial _ d) =
      aeval _ (RelationIdeal.weightedMonomial _ b)
    rw [aeval_weightedMonomial S F r m a u hu d,
      aeval_weightedMonomial S F r m a u hu b]
    exact normalized_total_eq L S F e hr hdb

end RegulatorRelations.PrimeLog
