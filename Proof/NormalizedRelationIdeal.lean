import RegulatorRelationIdeal

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open MvPolynomial

namespace RegulatorRelations.PrimeLog

local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem normalizer_combine (r : ι → ℚ) (m : J → Exponents ι) (d : J →₀ ℕ) :
    normalizer r (combine m d) = ∏ j, normalizer r (m j) ^ d j := by
  simp only [normalizer, combine, ← Finset.prod_pow, ← pow_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]

def inverseCalibration (r : ι → ℚ) (m : J → Exponents ι) (j : J) : ℚ̄ :=
  (normalizer r (m j) : ℚ̄)⁻¹

omit [Fintype J] in
theorem inverseCalibration_ne_zero (r : ι → ℚ) (hr : ∀ i, 0 < r i)
    (m : J → Exponents ι) (j : J) : inverseCalibration r m j ≠ 0 := by
  apply inv_ne_zero
  apply Rat.cast_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hr i).ne'

theorem relationWeight_inverseCalibration (r : ι → ℚ) (hr : ∀ i, 0 < r i)
    (m : J → Exponents ι) : relationWeight r m (inverseCalibration r m) = fun _ => 1 := by
  funext d
  have hn : (normalizer r (combine m d) : ℚ̄) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hr i).ne')
  have he := congrArg (fun x : ℚ => (x : ℚ̄)) (normalizer_combine r m d)
  simp only [Rat.cast_prod, Rat.cast_pow] at he
  simp only [relationWeight, inverseCalibration, inv_pow, Finset.prod_inv_distrib]
  rw [← he, inv_mul_cancel₀ hn]

variable (L : IntermediateField ℚ ℂ) [NumberField L] (S : Finset Nat.Primes)
variable (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (e : ∀ i, Contains L (F i))

/-- In the calibrated coordinates the generators are precisely the pure
equal-row binomials `X^d - X^b`, including constant and zero-row relations. -/
theorem normalized_relation_ideal (law : LogarithmTheorem) {r : ι → ℚ}
    (hr : compatible L F e r) (m : J → Exponents ι) (a : J → S → ℕ) :
    RingHom.ker (aeval (fun j => total S F (m j) (a j) /
      (normalizer r (m j) : ℂ))).toRingHom =
      Ideal.span {p : MvPolynomial J ℚ̄ | ∃ d b : J →₀ ℕ,
        relationRow L S F e m a d = relationRow L S F e m a b ∧
        p = monomial d 1 - monomial b 1} := by
  have H := relation_ideal L S F e law hr m a (inverseCalibration r m)
    (inverseCalibration_ne_zero r hr.1 m)
  rw [relationWeight_inverseCalibration r hr.1 m] at H
  simpa [inverseCalibration, RelationIdeal.binomials, RelationIdeal.weightedMonomial,
    div_eq_mul_inv, mul_comm] using H

end RegulatorRelations.PrimeLog
