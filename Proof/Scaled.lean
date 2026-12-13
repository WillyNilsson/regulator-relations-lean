import FixedCounts

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem


open Filter Topology
variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

theorem scaled_linear (law : LogarithmTheorem) (m : J → Exponents ι)
    (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    LinearIndependent ℚ̄ (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) ↔
      Function.Injective (fun j => counts L F e (m j)) := by
  let w (j : J) : (ℚ̄)ˣ := Units.mk0 _ (hu j)
  have he : (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) =
      w • (fun j => (mon F (m j) : ℂ)) := by
    funext j
    change _ = u j • (mon F (m j) : ℂ)
    rw [Algebra.smul_def]
    rfl
  rw [he, LinearIndependent.units_smul_iff, linear_rank L F e law m]
  simp only [vector_counts]

theorem scaled_rank [Fintype J] (law : LogarithmTheorem) (m : J → Exponents ι)
    (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) ↔
      LinearIndependent ℚ (fun j => counts L F e (m j)) := by
  rw [scale_test _ u hu, algebraic_rank L F e law m]
  simp only [vector_counts]

/-- Every mixed polynomial relation is a sum of terms with common rational row.
The same positive rational normalization works for all finite families and coefficients. -/
theorem scaled_polynomial (law : LogarithmTheorem) :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧ ∀ {J : Type} [Fintype J]
      (m : J → Exponents ι) (u : J → ℚ̄) (p : MvPolynomial J ℚ̄),
    MvPolynomial.aeval (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        counts L F e (combine m d) = counts L F e (combine m a),
        ((p.coeff d : ℂ) * ∏ j, (u j : ℂ) ^ d j) * (normalizer r (combine m d) : ℂ) = 0 := by
  obtain ⟨r,hr⟩ := common_normalization L F e
  refine ⟨r,hr.1,?_⟩
  intro J _ m u p
  let q : (J →₀ ℕ) → ℚ̄ := fun d => p.coeff d * ∏ j, u j ^ d j
  have H := calibrated L F e law hr (combine m) q p.support
  simp only [q, IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow,
    vector_counts] at H
  rw [← H]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply iff_of_eq
  apply congrArg (fun z : ℂ => z = 0)
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib, power_mon, mul_assoc]
  rfl

/-- This uses the right-hand limit of the Dirichlet series, independently
of how an analytic continuation is constructed. -/
theorem residue_limits (law : LogarithmTheorem) (v : ι → ℂ)
    (hv : ∀ i, Tendsto (fun s : ℝ => (s-1)*dedekindZeta (F i) s)
      (𝓝[>] 1) (𝓝 (v i))) :
    AlgebraicIndependent ℚ̄ v ↔ LinearIndependent ℚ
      (fun i => counts L F e (residueRow F i)) := by
  have he : v = fun i => (dedekindZeta_residue (F i) : ℂ) :=
    funext fun i => tendsto_nhds_unique (hv i) (tendsto_sub_one_mul_dedekindZeta_nhdsGT _)
  rw [he,residue_rank L F e law]
  simp only [vector_counts]

end RegulatorRelations
end
