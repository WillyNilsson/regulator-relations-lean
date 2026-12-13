import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Rational relations among regulators

Willy Nilsson directed the project. ChatGPT/Codex did the technical work.
The theorem on complex logarithms is an explicit hypothesis. The proof of
the rational direction and the common calibration do not depend on it.
-/

/-! ## Specialize -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- The level-zero specialization of the public complex-logarithm statement. -/
def LogarithmTheorem : Prop :=
  ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
    LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ

/-- Replacements need only be rational-linear. They need not preserve exponentials. -/
theorem specialize (law : LogarithmTheorem) (f : ℂ →ₗ[ℚ] ℂ) :
    ∃ S : Subalgebra ℚ̄ (ℂ × ℂ),
      (∀ x : ℂ, Complex.exp x ∈ ℚ̄ → (x, f x) ∈ S) ∧
      (∀ y : ℂ, ((0 : ℂ), y) ∈ S → y = 0) := by
  let L : Set ℂ := {x | Complex.exp x ∈ ℚ̄}
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℚ L
  let X : B → ℂ := Subtype.val
  let Y : B → ℂ := fun b => f b.val
  have ha := law B X (fun b => hB b.property) hli
  let p := (MvPolynomial.aeval (R := ℚ̄) X).prod (MvPolynomial.aeval (R := ℚ̄) Y)
  refine ⟨p.range, ?_, ?_⟩
  · intro x hx
    have hm : x ∈ Submodule.span ℚ B := by rw [hspan]; exact Submodule.subset_span (show x ∈ L from hx)
    clear hx
    induction hm using Submodule.span_induction with
    | mem r hr =>
      refine ⟨MvPolynomial.X ⟨r, hr⟩, ?_⟩
      simp [p, X, Y]
    | zero => simp only [map_zero]; exact p.range.zero_mem
    | add a b _ _ ha hb =>
      rw [map_add]
      exact p.range.add_mem ha hb
    | smul a b _ hb =>
      rw [map_smul]
      exact (p.range.restrictScalars ℚ).toSubmodule.smul_mem a
        (show (b, f b) ∈ (p.range.restrictScalars ℚ).toSubmodule from hb)
  · rintro y ⟨q,hq⟩
    have hh : MvPolynomial.aeval X q = 0 := congrArg Prod.fst hq
    have hz : q = 0 := algebraicIndependent_iff.mp ha q hh
    subst q
    simpa using (congrArg Prod.snd hq).symm

/-- Pi can be rescaled independently of every real log in the family. -/
theorem specialize_pi (law : LogarithmTheorem) (f : ℝ →ₗ[ℚ] ℝ) (s : ℝ) :
    ∃ S : Subalgebra ℚ̄ (ℂ × ℂ),
      (∀ x : ℝ, Complex.exp x ∈ ℚ̄ → ((x : ℂ), (f x : ℂ)) ∈ S) ∧
      ((Real.pi : ℂ), ((Real.pi * s : ℝ) : ℂ)) ∈ S ∧
      (∀ y : ℂ, ((0 : ℂ), y) ∈ S → y = 0) := by
  let g : ℂ →+ ℂ :=
    { toFun := fun z => ↑(f z.re) + ↑(z.im*s) * Complex.I
      map_zero' := by simp
      map_add' := by intro x y; simp only [Complex.add_re, Complex.add_im,
        map_add, Complex.ofReal_add, add_mul]; ring }
  let r : ℂ →ₗ[ℚ] ℂ := {g with map_smul' := map_rat_smul g}
  obtain ⟨S,hs,hz⟩ := specialize law r
  refine ⟨S,?_,?_,hz⟩
  · intro x hx
    have hy : r (x : ℂ) = ↑(f x) := by
      change g (x : ℂ) = _
      simp [g]
    exact hy ▸ hs x hx
  · have H := hs (Real.pi * Complex.I) (by rw [Complex.exp_pi_mul_I]; simp)
    have hi : Complex.I ∈ ℚ̄ := by
      apply mem_algebraicClosure_iff.mpr
      refine IsAlgebraic.of_pow (n := 2) (by decide) ?_
      rw [Complex.I_sq]
      exact mem_algebraicClosure_iff.mp (by simp)
    have ha : (-Complex.I,-Complex.I) ∈ S :=
      S.algebraMap_mem (⟨-Complex.I, (ℚ̄).neg_mem hi⟩ : ℚ̄)
    have hr : r (Real.pi * Complex.I) = ↑(Real.pi * s) * Complex.I := by
      change g _ = _
      simp [g]
    rw [hr] at H
    simpa only [Prod.mk_mul_mk, mul_neg, mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
      using S.mul_mem H ha

end RegulatorRelations
end

/-! ## Conjugation -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ

/- A logarithm of a positive element of L can be replaced additively by
   the logarithm of the modulus of any of its conjugates. -/
variable (L : IntermediateField ℚ ℂ)

def domain : AddSubgroup ℝ where
  carrier := {x | (Real.exp x : ℂ) ∈ L}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (Real.exp (x + y) : ℂ) ∈ L
    rw [Real.exp_add, Complex.ofReal_mul]
    exact L.mul_mem hx hy
  neg_mem' {x} hx := by
    change (Real.exp (-x) : ℂ) ∈ L
    rw [Real.exp_neg, Complex.ofReal_inv]
    exact L.inv_mem hx

def positive (x : domain L) : L := ⟨Real.exp x.val, x.property⟩

theorem positive_ne (x : domain L) : positive L x ≠ 0 := by
  intro h
  have hh : (Real.exp x.val : ℂ) = 0 := congrArg Subtype.val h
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne' hh

variable (σ : L →+* ℂ)

def transfer : domain L →+ ℝ where
  toFun x := Real.log ‖σ (positive L x)‖
  map_zero' := by
    have hz : positive L 0 = 1 := by ext; simp [positive]
    simp [hz]
  map_add' x y := by
    have ha : positive L (x+y) = positive L x * positive L y := by
      apply Subtype.ext
      change (Real.exp (x.val + y.val) : ℂ) = (Real.exp x.val : ℂ) * (Real.exp y.val : ℂ)
      rw [Real.exp_add, Complex.ofReal_mul]
    rw [ha, map_mul, norm_mul, Real.log_mul]
    · exact norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (positive_ne L x))
    · exact norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (positive_ne L y))

theorem lift_exists :
    ∃ t : ℝ →ₗ[ℚ] ℝ, ∀ (x : ℝ) (u : L), (Real.exp x : ℂ) = (u : ℂ) →
       t x = Real.log ‖σ u‖ := by
  let D := AddSubgroup.toIntSubmodule (domain L)
  let m : D →ₗ[ℤ] ℝ := (transfer L σ).toIntLinearMap
  have hinj : Module.Injective ℤ ℝ := (Module.Baer.of_divisible ℝ).injective
  obtain ⟨t, ht⟩ := hinj.out D.subtype D.injective_subtype m
  refine ⟨{t.toAddMonoidHom with map_smul' := map_rat_smul t}, ?_⟩
  intro x u hu
  let z : domain L := ⟨x, show (Real.exp x : ℂ) ∈ L from by rw [hu]; exact u.property⟩
  have hz : positive L z = u := Subtype.ext hu
  have hx : t x = Real.log ‖σ (positive L z)‖ := ht z
  exact hx.trans (by rw [hz])

def lift := Classical.choose (lift_exists L σ)

theorem lift_apply (x : ℝ) (u : L) (h : (Real.exp x : ℂ) = (u : ℂ)) :
    lift L σ x = Real.log ‖σ u‖ :=
  Classical.choose_spec (lift_exists L σ) x u h

end RegulatorRelations
end

/-! ## Unit Matrices -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) (K : Type) [Field K] [NumberField K]

def Contains : Prop := ∀ φ : K →+* ℂ, ∀ x : K, φ x ∈ L

theorem commonField {ι : Type} [Finite ι] (F : ι → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] :
    ∃ E : IntermediateField ℚ ℂ, Nonempty (NumberField E) ∧ ∀ i, Contains E (F i) := by
  let L' := ⨆ i : ι, ⨆ φ : F i →ₐ[ℚ] ℂ, φ.fieldRange
  have : ∀ i : ι, ∀ φ : F i →ₐ[ℚ] ℂ, FiniteDimensional ℚ φ.fieldRange :=
    fun i φ => Module.Finite.equiv φ.equivFieldRange.toLinearEquiv
  have : FiniteDimensional ℚ L' := by unfold L'; infer_instance
  refine ⟨L', ⟨NumberField.of_module_finite ℚ L'⟩, ?_⟩
  intro i φ x
  have hi : φ.toRatAlgHom.fieldRange ≤ L' :=
    le_iSup_of_le i (le_iSup_of_le φ.toRatAlgHom le_rfl)
  exact hi ⟨x, rfl⟩

abbrev Place := {w : InfinitePlace K // w ≠ w₀}

def unitAt (i : Place K) := fundSystem K ((equivFinRank K).symm i)

def entry (u : (𝓞 K)ˣ) (w : InfinitePlace K) : ℝ :=
  (w.mult : ℝ) * Real.log (w (u : K))

def matrix (f : ℝ →ₗ[ℚ] ℝ) : Matrix (Place K) (Place K) ℝ :=
  Matrix.of fun i w => f (entry K (unitAt K i) w.val)

theorem reg : regulator K = |(matrix K LinearMap.id).det| :=
  regulator_eq_det' K

theorem det_ne : (matrix K LinearMap.id).det ≠ 0 := by
  have h := regulator_ne_zero K
  rw [reg] at h
  exact abs_ne_zero.mp h

variable (h : Contains L K)
def into (h : Contains L K) (φ : K →+* ℂ) : K →+* L :=
  φ.codRestrict L (h φ)

def bar (φ : K →+* ℂ) : K →+* ℂ := (starRingEnd ℂ).comp φ

def sqUnit (h : Contains L K) (w : InfinitePlace K) (u : (𝓞 K)ˣ) : (𝓞 L)ˣ :=
  Units.map (RingOfIntegers.mapRingHom (into L K h w.embedding)).toMonoidHom u *
  Units.map (RingOfIntegers.mapRingHom (into L K h (bar K w.embedding))).toMonoidHom u

omit [NumberField K] in
theorem sqUnit_eq (w : InfinitePlace K) (u : (𝓞 K)ˣ) :
    (sqUnit L K h w u : L) =
      into L K h w.embedding (u : K) * into L K h (bar K w.embedding) (u : K) := by
  simp only [sqUnit, Units.val_mul, map_mul]
  rfl

omit [NumberField K] in
theorem exp_log_sq (w : InfinitePlace K) (u : (𝓞 K)ˣ) :
    (Real.exp (2 * Real.log (w (u : K))) : ℂ) = ((sqUnit L K h w u : L) : ℂ) := by
  rw [sqUnit_eq]
  change _ = w.embedding (u : K) * (starRingEnd ℂ) (w.embedding (u : K))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_embedding_eq,
    two_mul, Real.exp_add, Real.exp_log (pos_at_place u w), pow_two]

omit [NumberField K] in
theorem exp_entry [NumberField L] (h : Contains L K) (w : InfinitePlace K) (u : (𝓞 K)ˣ) :
    Complex.exp (entry K u w : ℂ) ∈ ℚ̄ := by
  change Complex.exp (↑((w.mult : ℝ) * Real.log (w (u : K)))) ∈ ℚ̄
  rw [← Complex.ofReal_exp, Real.exp_nat_mul, Complex.ofReal_pow]
  apply pow_mem
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [exp_log_sq L K h w u]
  exact IntermediateField.isAlgebraic_iff.mp (IsAlgebraic.of_finite ℚ _)

end RegulatorRelations
end

/-! ## Places -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) (K : Type) [Field K] [NumberField K]
variable (h : Contains L K) (σ : L →+* ℂ)

abbrev LogMap := ℝ →ₗ[ℚ] ℝ

def pullPlace (h : Contains L K) (σ : L →+* ℂ) (φ : K →+* ℂ) :=
  InfinitePlace.mk (σ.comp (into L K h φ))

omit [NumberField K] in
theorem lift_twice (w : InfinitePlace K) (u : (𝓞 K)ˣ) :
    2 * lift L σ (Real.log (w (u : K))) =
    Real.log (pullPlace L K h σ w.embedding (u : K)) +
    Real.log (pullPlace L K h σ (bar K w.embedding) (u : K)) := by
  have he := lift_apply L σ _ _ (exp_log_sq L K h w u)
  rw [two_mul, map_add, ← two_mul, sqUnit_eq, map_mul, norm_mul, Real.log_mul] at he
  · exact he
  · exact (pos_at_place u (pullPlace L K h σ w.embedding)).ne'
  · exact (pos_at_place u (pullPlace L K h σ (bar K w.embedding))).ne'

def col (w : InfinitePlace K) (i : Place K) : ℝ :=
  if hw : w = w₀ then -1 else if i = ⟨w, hw⟩ then 1 else 0

theorem col_apply (u : (𝓞 K)ˣ) (w : InfinitePlace K) (f : LogMap) :
    ∑ i : Place K, f (entry K u i.val) * col K w i = f (entry K u w) := by
  by_cases hw : w = w₀
  · subst w
    have hz : ∑ v, entry K u v = 0 := sum_mult_mul_log u
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_comm, add_eq_zero_iff_eq_neg] at hz
    simp only [col, dite_eq_left True.intro, mul_neg, mul_one, Finset.sum_neg_distrib]
    rw [← map_sum, hz, map_neg, neg_neg]
  · simp [col, hw]

def raw (w : InfinitePlace K) (i : Place K) : ℝ := col K w i / w.mult

theorem scaled {a : ℝ} (m : ℕ) (f : LogMap) :
    f (m * a) = m * f a := by
  simpa only [nsmul_eq_mul] using map_nsmul f m a

theorem raw_apply (u : (𝓞 K)ˣ) (w : InfinitePlace K) (f : LogMap) :
    ∑ i : Place K, f (entry K u i.val) * raw K w i = f (Real.log (w (u : K))) := by
  simp only [raw, ← mul_div_assoc, ← Finset.sum_div, col_apply]
  rw [entry, scaled, mul_div_cancel_left₀ _ (mult_coe_ne_zero (w := w))]

/-- Depends on place permutations and multiplicities alone. -/
def action (h : Contains L K) (σ : L →+* ℂ) : Matrix (Place K) (Place K) ℝ :=
  Matrix.of fun i w => (w.val.mult : ℝ) *
    ((raw K (pullPlace L K h σ w.val.embedding) i +
      raw K (pullPlace L K h σ (bar K w.val.embedding)) i) / 2)

theorem act (f : LogMap) :
    matrix K (f.comp (lift L σ)) = matrix K f * action L K h σ := by
  ext i w
  simp only [matrix, action, Matrix.mul_apply, Matrix.of_apply, LinearMap.comp_apply]
  have H := congrArg f (lift_twice L K h σ w.val (unitAt K i))
  rw [two_mul, map_add, ← two_mul, map_add] at H
  simp_rw [mul_left_comm (f (entry K (unitAt K i) _)) (w.val.mult : ℝ),
    ← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div, mul_add,
    Finset.sum_add_distrib, raw_apply]
  rw [← H, entry, scaled, scaled]
  ring

variable [NumberField L]

def turn (b : (L →+* ℂ) → ℝ) (f : LogMap) : LogMap :=
  ∑ γ, b γ • f.comp (lift L γ)

def table (h : Contains L K) (b : (L →+* ℂ) → ℝ) :=
  ∑ γ, b γ • action L K h γ

theorem turn_matrix (b : (L →+* ℂ) → ℝ) (f : LogMap) :
    matrix K (turn L b f) = matrix K f * table L K h b := by
  simp only [table, Finset.mul_sum, Matrix.mul_smul, ← act L K h]
  ext i w
  simp [matrix, turn, Matrix.sum_apply, LinearMap.sum_apply]

end RegulatorRelations
end

/-! ## Det Transfer -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

theorem linked_sum {ι : Type} (S : Subalgebra ℚ̄ (ℂ × ℂ))
    (p q : ι → ℂ) (s : Finset ι) (h : ∀ i ∈ s, (p i, q i) ∈ S) :
    (∑ i ∈ s, p i, ∑ i ∈ s, q i) ∈ S := by
  rw [prod_mk_sum]
  exact S.sum_mem (t := s) (f := fun i => (p i, q i)) h

theorem linked_prod {ι : Type} (S : Subalgebra ℚ̄ (ℂ × ℂ))
    (p q : ι → ℂ) (s : Finset ι) (h : ∀ i ∈ s, (p i, q i) ∈ S) :
    (∏ i ∈ s, p i, ∏ i ∈ s, q i) ∈ S := by
  rw [prod_mk_prod]
  exact S.prod_mem (t := s) (f := fun i => (p i, q i)) h

theorem linked_det {ι : Type} [Fintype ι] [DecidableEq ι] (S : Subalgebra ℚ̄ (ℂ × ℂ))
    (A B : Matrix ι ι ℝ) (h : ∀ i j, ((A i j : ℂ), (B i j : ℂ)) ∈ S) :
    ((A.det : ℂ), (B.det : ℂ)) ∈ S := by
  simp only [Matrix.det_apply', Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_prod]
  apply linked_sum
  intro σ _
  rw [← Prod.mk_mul_mk]
  apply S.mul_mem
  · exact S.intCast_mem _
  · apply linked_prod
    intro i _
    exact h _ _

variable (K : Type) [Field K] [NumberField K]

/-- Orient the determinant once at the given field's actual logarithms. -/
def signedReg (f : ℝ →ₗ[ℚ] ℝ) :=
  if 0 ≤ (matrix K LinearMap.id).det then (matrix K f).det else -(matrix K f).det

@[simp] theorem signedReg_id : signedReg K LinearMap.id = regulator K := by
  rw [reg, signedReg]
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (lt_of_not_ge (by assumption))).symm

theorem linked_reg (L : IntermediateField ℚ ℂ) [NumberField L] (h : Contains L K)
    (S : Subalgebra ℚ̄ (ℂ × ℂ)) (f : ℝ →ₗ[ℚ] ℝ)
    (he : ∀ x : ℝ, Complex.exp x ∈ ℚ̄ → ((x : ℂ), (f x : ℂ)) ∈ S) :
    ((regulator K : ℂ), (signedReg K f : ℂ)) ∈ S := by
  have hd : (((matrix K LinearMap.id).det : ℂ), ((matrix K f).det : ℂ)) ∈ S := by
    refine linked_det S _ _ (fun i j => he _ (exp_entry L K h j.val (unitAt K i)))
  rw [← signedReg_id, signedReg, signedReg]
  split
  · exact hd
  · simp only [Complex.ofReal_neg]
    have hn := S.neg_mem hd
    exact hn

end RegulatorRelations
end

/-! ## Interpolate -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) [NumberField L]

def observed : Additive (𝓞 L)ˣ →+ ℝ where
  toFun x := Real.log (InfinitePlace.mk L.val.toRingHom (x.toMul : L))
  map_zero' := by simp
  map_add' x y := by
    change Real.log (InfinitePlace.mk L.val.toRingHom ((x.toMul * y.toMul : (𝓞 L)ˣ) : L)) = _
    rw [Units.val_mul, map_mul, map_mul, Real.log_mul]
    · exact (pos_at_place _ _).ne'
    · exact (pos_at_place _ _).ne'

/-- Interpolate arbitrary rational-linear replacements on all units at once. -/
theorem interpolate_space (f : LogMap) :
    ∃ B : logSpace L →ₗ[ℝ] ℝ, ∀ u : (𝓞 L)ˣ,
      f (observed L (.ofMul u)) = B (logEmbedding L (.ofMul u)) := by
  let e := basisOfIsMaxRank (isMaxRank_fundSystem L)
  let a := fun i => f (observed L (.ofMul (fundSystem L i)))
  let B := e.constr ℝ a
  have H (i) : f (observed L (.ofMul (fundSystem L i))) =
      B (logEmbedding L (.ofMul (fundSystem L i))) := by
    rw [← basisOfIsMaxRank_apply (isMaxRank_fundSystem L)]
    exact (e.constr_basis ℝ a i).symm
  refine ⟨B, ?_⟩
  intro u
  obtain ⟨⟨z,k⟩,eq,_⟩ := exist_unique_eq_mul_prod L u
  have hz : observed L (.ofMul z.val) = 0 := by
    change Real.log (InfinitePlace.mk L.val.toRingHom (z.val : L)) = 0
    rw [(mem_torsion L).mp z.property, Real.log_one]
  rw [eq]
  simp only [ofMul_mul, ofMul_prod, ofMul_zpow, map_add, map_sum, map_zsmul,
    hz, (logEmbedding_eq_zero_iff.mpr z.property), zero_add, H]

theorem interpolate (f : LogMap) :
    ∃ b : (L →+* ℂ) → ℝ, ∀ u : (𝓞 L)ˣ,
      f (observed L (.ofMul u)) =
        ∑ σ, b σ * Real.log ‖σ (u : L)‖ := by
  obtain ⟨B,hB⟩ := interpolate_space L f
  let P := Pi.basisFun ℝ (Place L)
  let c : Place L → ℝ := fun w => B (P w) * (w.val.mult : ℝ)
  let b : (L →+* ℂ) → ℝ := ∑ w : Place L, Pi.single w.val.embedding (c w)
  refine ⟨b, ?_⟩
  intro u
  rw [hB, ← P.sum_repr (logEmbedding L (.ofMul u)), map_sum]
  simp only [b, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [P, Pi.basisFun_repr, logEmbedding_component, map_smul, smul_eq_mul,
    Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    norm_embedding_eq, c]
  ring

theorem match_entry (f : LogMap) (b : (L →+* ℂ) → ℝ)
    (hb : ∀ u : (𝓞 L)ˣ, f (observed L (.ofMul u)) =
        ∑ σ, b σ * Real.log ‖σ (u : L)‖)
    (K : Type) [Field K] (h : Contains L K)
    (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    f (entry K u w) = turn L b LinearMap.id (entry K u w) := by
  let v : (𝓞 L)ˣ := sqUnit L K h w u
  let x := 2 * Real.log (w (u : K))
  have he : (Real.exp x : ℂ) = ((v : L) : ℂ) := exp_log_sq L K h w u
  have ho : observed L (.ofMul v) = x := by
    change Real.log ‖((v : L) : ℂ)‖ = x
    rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have hx : f x = turn L b LinearMap.id x := by
    have H := hb v
    rw [ho] at H
    simpa only [turn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, smul_eq_mul, lift_apply L _ x _ he] using H
  dsimp only [x] at hx
  rw [two_mul, map_add, map_add] at hx
  rw [entry, scaled, scaled]
  congr 1
  linarith

theorem simultaneous (f : LogMap) :
    ∃ b : (L →+* ℂ) → ℝ, ∀ (K : Type) [Field K] [NumberField K]
      (h : Contains L K), matrix K f = matrix K LinearMap.id * table L K h b := by
  obtain ⟨b,hb⟩ := interpolate L f
  refine ⟨b, ?_⟩
  intro K _ _ h
  rw [← turn_matrix]
  ext i w
  exact match_entry L f b hb K h (unitAt K i) w.val

end RegulatorRelations
end

/-! ## Characters -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable (K : Type) [Field K] [NumberField K]

theorem signedReg_mul {f g : LogMap} {M : Matrix (Place K) (Place K) ℝ}
    (h : matrix K f = matrix K g * M) :
    signedReg K f = signedReg K g * M.det := by
  unfold signedReg
  rw [h, Matrix.det_mul]
  split <;> simp only [neg_mul]

variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

/-- Powers of pi and regulators, with exponents recorded separately. -/
abbrev Exponents (ι : Type) := ℕ × (ι → ℕ)

def mon (m : Exponents ι) : ℝ :=
  Real.pi ^ m.1 * ∏ i, regulator (F i) ^ m.2 i

def sub (m : Exponents ι) (s : ℝ) (f : LogMap) : ℝ :=
  (Real.pi * s) ^ m.1 * ∏ i, signedReg (F i) f ^ m.2 i

abbrev Step (L : IntermediateField ℚ ℂ) := ℝ × ((L →+* ℂ) → ℝ)

def signature (h : ∀ i, Contains L (F i)) (m : Exponents ι) (t : Step L) : ℝ :=
  t.1 ^ m.1 * ∏ i, (table L (F i) (h i) t.2).det ^ m.2 i

theorem mon_pos (m : Exponents ι) : 0 < mon F m :=
  mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun _i _ => pow_pos (regulator_pos _) _)

theorem sub_id (m : Exponents ι) : sub F m 1 LinearMap.id = mon F m := by
  simp only [sub, mon, mul_one, signedReg_id]

theorem sub_mul (m : Exponents ι) (t : Step L) (s : ℝ) (f : LogMap) :
    sub F m (s*t.1) (turn L t.2 f) = sub F m s f * signature L F h m t := by
  have H (i : ι) := signedReg_mul (F i) (turn_matrix L (F i) (h i) t.2 f)
  simp only [sub, signature, H, ← mul_assoc Real.pi, mul_pow, Finset.prod_mul_distrib]
  ring

def character (h : ∀ i, Contains L (F i)) (m : Exponents ι) : FreeMonoid (Step L) →* ℂ :=
  FreeMonoid.lift fun t => (signature L F h m t : ℂ)

theorem realize (w : FreeMonoid (Step L)) :
    ∃ (s : ℝ) (f : LogMap), ∀ m : Exponents ι,
      (sub F m s f : ℂ) = (mon F m : ℂ) * character L F h m w := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact ⟨1, LinearMap.id, fun m => by rw [sub_id, map_one, mul_one]⟩
  | of_mul t w ih =>
    obtain ⟨s,f,hs⟩ := ih
    refine ⟨s*t.1, turn L t.2 f, fun m => ?_⟩
    rw [sub_mul L F h, Complex.ofReal_mul, hs, map_mul]
    change _ = _ * ((signature L F h m t : ℂ) * _)
    ring

end RegulatorRelations
end

/-! ## Separation -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

theorem linked_mon (S : Subalgebra ℚ̄ (ℂ × ℂ)) (f : LogMap) (s : ℝ)
    (he : ∀ x : ℝ, Complex.exp x ∈ ℚ̄ → ((x : ℂ), (f x : ℂ)) ∈ S)
    (hp : ((Real.pi : ℂ), ((Real.pi * s : ℝ) : ℂ)) ∈ S)
    (m : Exponents ι) (h : ∀ i, Contains L (F i)) :
    ((mon F m : ℂ), (sub F m s f : ℂ)) ∈ S := by
  simp only [mon, sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
  rw [← Prod.mk_mul_mk]
  apply S.mul_mem
  · rw [← Complex.ofReal_mul]
    exact S.pow_mem hp m.1
  · apply linked_prod
    intro i _
    exact S.pow_mem (linked_reg (F i) L (h i) S f he) (m.2 i)

include h in
theorem transfer_relation (law : LogarithmTheorem) (m : J → Exponents ι)
    (q : J → ℚ̄) (d : Finset J)
    (rel : ∑ j ∈ d, (q j : ℂ) * (mon F (m j) : ℂ) = 0)
    (s : ℝ) (f : LogMap) :
    ∑ j ∈ d, (q j : ℂ) * (sub F (m j) s f : ℂ) = 0 := by
  obtain ⟨S, he, hp, hz⟩ := specialize_pi law f s
  apply hz
  rw [← rel]
  apply linked_sum
  intro j _
  rw [← Prod.mk_mul_mk]
  exact S.mul_mem (S.algebraMap_mem (q j)) (linked_mon L F S f s he hp (m j) h)

/-- Pairwise distinguishable determinant functions force linear independence.
No simultaneous choice of a generic input is required. -/
theorem separated (law : LogarithmTheorem) (m : J → Exponents ι)
    (hi : Function.Injective (fun j => signature L F h (m j))) :
    LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) := by
  let c := fun j => character L F h (m j)
  have hc : Function.Injective c := by
    intro j k heq
    apply hi
    funext t
    apply Complex.ofReal_injective
    exact DFunLike.congr_fun heq (FreeMonoid.of t)
  have hl := (linearIndependent_monoidHom (FreeMonoid (Step L)) ℂ).comp c hc
  rw [linearIndependent_iff']
  intro d q hq j hj
  have hr : ∑ a ∈ d, (q a : ℂ) * (mon F (m a) : ℂ) = 0 := hq
  let v : J → ℂ := fun a => (q a : ℂ) * (mon F (m a) : ℂ)
  have hh : ∑ a ∈ d, v a • (c a : FreeMonoid (Step L) → ℂ) = 0 := by
    ext w
    obtain ⟨s,f,hs⟩ := realize L F h w
    have H := transfer_relation L F h law m q d hr s f
    simp only [hs] at H
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, c, mul_assoc,
      Pi.zero_apply] using H
  have hzero : (q j : ℂ) * (mon F (m j) : ℂ) = 0 :=
    (linearIndependent_iff'.mp hl d v hh j hj)
  have hn := Complex.ofReal_ne_zero.mpr (mon_pos F (m j)).ne'
  exact Subtype.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero hn hzero)

end RegulatorRelations
end

/-! ## Rational Point -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)]

/-- An everywhere rational specialization can preserve all the nonzero determinants. -/
theorem rationalize :
    ∃ (f : LogMap) (q : ι → ℚ), ∀ i, signedReg (F i) f = (q i : ℝ) ∧ (q i : ℝ) ≠ 0 := by
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let B : Module.Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let G : (I → ℝ) → LogMap := fun z => B.constr ℚ z
  have hc (x : ℝ) : Continuous (fun z => G z x) := by
    simp only [G, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hs : IsOpen {z | ∀ i, (matrix (F i) (G z)).det ≠ 0} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite (fun i => isOpen_ne_fun ?_ continuous_const)
    apply Continuous.matrix_det
    exact continuous_matrix (fun a b => hc _)
  have he : G (fun i => B i) = LinearMap.id := B.constr_self ℚ (LinearMap.id : LogMap)
  have hd : DenseRange (fun z : I → ℚ => fun i => (z i : ℝ)) :=
    DenseRange.piMap (f := fun _ : I => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨z,hz⟩ := hd.exists_mem_open hs ⟨fun i => B i,
    show ∀ i, (matrix (F i) (G (fun i => B i))).det ≠ 0 from fun i => by rw [he]; exact det_ne _⟩
  let f := G (fun i => (z i : ℝ))
  have hf (x : ℝ) : ∃ q : ℚ, f x = q := by
    refine ⟨(B.repr x).sum (fun i r => r * z i), ?_⟩
    simp [f,G,Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
  choose r hr using hf
  let M (i : ι) : Matrix (Place (F i)) (Place (F i)) ℚ :=
    Matrix.of fun a b => r (entry (F i) (unitAt (F i) a) b.val)
  have hM (i : ι) : (matrix (F i) f).det = ((M i).det : ℝ) := by
    change _ = (Rat.castHom ℝ) (M i).det
    rw [RingHom.map_det]
    congr 1
    ext a b
    exact hr _
  let q (i : ι) := if 0 ≤ (matrix (F i) LinearMap.id).det then (M i).det else -(M i).det
  refine ⟨f, q, fun i => ?_⟩
  have hn : (matrix (F i) f).det ≠ 0 := hz i
  rw [hM] at hn
  simp only [signedReg, q, hM]
  split <;> simp [hn]

variable (L : IntermediateField ℚ ℂ) [NumberField L]

/-- At one common table input all rescaled monomials become rational and nonzero. -/
theorem rational_point (h : ∀ i, Contains L (F i)) :
    ∃ t : Step L, ∀ m : Exponents ι, ∃ q : ℚ, q ≠ 0 ∧
        mon F m * signature L F h m t = (q : ℝ) := by
  obtain ⟨f,q,hq⟩ := rationalize F
  obtain ⟨b,hb⟩ := simultaneous L f
  refine ⟨(Real.pi⁻¹,b), fun m => ⟨∏ i, (q i) ^ m.2 i, ?_, ?_⟩⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _
      (Rat.cast_ne_zero.mp (hq i).2))
  · have H (i : ι) : regulator (F i) * (table L (F i) (h i) b).det = (q i : ℝ) := by
      rw [← signedReg_id, ← signedReg_mul (F i) (hb _ (h i))]
      exact (hq i).1
    simp only [mon, signature, Rat.cast_prod, Rat.cast_pow, ← H, mul_pow, Finset.prod_mul_distrib]
    have hn := Real.pi_ne_zero
    rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]

end RegulatorRelations
end

/-! ## Classification -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

/-- The converse direction uses no logarithm conjecture. -/
theorem equal_signature {m n : Exponents ι}
    (hs : signature L F h m = signature L F h n) :
    ∃ r : ℚ, mon F m = (r : ℝ) * mon F n := by
  obtain ⟨t,ht⟩ := rational_point F L h
  obtain ⟨a,_,ha⟩ := ht m
  obtain ⟨b,hb,hb'⟩ := ht n
  rw [hs] at ha
  have hn : signature L F h n t ≠ 0 := by
    intro he
    rw [he,mul_zero] at hb'
    exact (Rat.cast_ne_zero.mpr hb) hb'.symm
  refine ⟨a/b, ?_⟩
  apply mul_right_cancel₀ hn
  rw [ha, mul_assoc, hb', Rat.cast_div, div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hb)]

def distinctRatios (m : J → Exponents ι) : Prop :=
  ∀ j k, ∀ q : ℚ, mon F (m j) = (q : ℝ) * mon F (m k) → j = k

theorem independence_implies_ratios (m : J → Exponents ι)
    (hi : LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ))) :
    distinctRatios F m := by
  intro j k q hq
  apply hi.eq_of_smul_apply_eq_smul_apply 1 (q : ℚ̄) j k one_ne_zero
  rw [one_smul, hq, Complex.ofReal_mul]
  rw [Algebra.smul_def, map_ratCast, Complex.ofReal_ratCast]

theorem ratios_imply_injective (m : J → Exponents ι)
    (hr : distinctRatios F m) :
    Function.Injective (fun j => signature L F h (m j)) := by
  intro j k he
  obtain ⟨r,hq⟩ := equal_signature L F h (m := m j) (n := m k) he
  exact hr j k r hq

/-- Linear independence of all the indicated products of actual Dirichlet
regulators and pi is equivalent to injectivity of the finite matrix test. -/
theorem matrix_test (law : LogarithmTheorem) (m : J → Exponents ι) :
    LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
    Function.Injective (fun j => signature L F h (m j)) :=
  ⟨fun hi => ratios_imply_injective L F h m (independence_implies_ratios F m hi),
    separated L F h law m⟩

/-- The intrinsic version needs no ambient field as input. -/
theorem monomial_independence (law : LogarithmTheorem) (m : J → Exponents ι) :
    LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔ distinctRatios F m := by
  obtain ⟨E, ⟨_⟩, hE⟩ := commonField F
  exact ⟨independence_implies_ratios F m, fun hr =>
    (matrix_test E F hE law m).mpr (ratios_imply_injective E F hE m hr)⟩

end RegulatorRelations
end

/-! ## Algebraic Test -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable {ι J : Type} [Fintype ι] [Fintype J] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)]

theorem powers_test (x : J → ℂ) :
    AlgebraicIndependent ℚ̄ x ↔
    LinearIndependent ℚ̄ (fun d : J →₀ ℕ => ∏ j, x j ^ d j) := by
  let B := MvPolynomial.basisMonomials J ℚ̄
  let p := (MvPolynomial.aeval (R := ℚ̄) x).toLinearMap
  have he : (fun d : J →₀ ℕ => ∏ j, x j ^ d j) = p ∘ B := by
    funext d
    simp [B, p, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
  rw [he, algebraicIndependent_iff_injective_aeval]
  change Function.Injective p ↔ _
  constructor
  · intro hi
    exact B.linearIndependent.map' p (LinearMap.ker_eq_bot.mpr hi)
  · intro hi
    have H := B.injective_constr_of_linearIndependent (R₂ := (ℚ̄)) hi
    change Function.Injective ((B.constr ℚ̄) (fun i => p (B i))) at H
    rw [Module.Basis.constr_self] at H
    exact H

def combine (m : J → Exponents ι) (d : J →₀ ℕ) : Exponents ι :=
  (∑ j, (m j).1 * d j, fun i => ∑ j, (m j).2 i * d j)

theorem power_mon (m : J → Exponents ι) (d : J →₀ ℕ) :
    ∏ j, (mon F (m j) : ℂ) ^ d j = (mon F (combine m d) : ℂ) := by
  simp only [mon, combine, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
    mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul, ← Finset.prod_pow_eq_pow_sum]

  rw [Finset.prod_comm]

variable (L : IntermediateField ℚ ℂ) [NumberField L] (h : ∀ i, Contains L (F i))

/-- A joint algebraic independence test for any finite list of monomials. -/
theorem algebraic_test (law : LogarithmTheorem) (m : J → Exponents ι) :
    AlgebraicIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
      Function.Injective (fun d => signature L F h (combine m d)) := by
  rw [powers_test]
  simp only [power_mon]
  exact matrix_test L F h law (combine m)

theorem algebraic_ratios (law : LogarithmTheorem) (m : J → Exponents ι) :
    AlgebraicIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
      distinctRatios F (combine m) := by
  rw [powers_test]
  simp only [power_mon]
  exact monomial_independence F law (combine m)

end RegulatorRelations
end

/-! ## Residues -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (K : Type) [Field K] [NumberField K]

theorem root_discr_mem :
    ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ∈ ℚ̄ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _), ← Int.cast_abs, Complex.ofReal_intCast]
  exact mem_algebraicClosure_iff.mp ((ℚ̄).intCast_mem _)

theorem residue_scale :
    ∃ a : ℚ̄, a ≠ 0 ∧
      (dedekindZeta_residue K : ℂ) =
        (a : ℂ) * ((Real.pi : ℂ) ^ nrComplexPlaces K * (regulator K : ℂ)) := by
  let c : ℂ := 2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K * classNumber K /
      ((torsionOrder K : ℂ) * ↑(Real.sqrt |(discr K : ℝ)|))
  have hm : c ∈ ℚ̄ := by
    have h2 : (2 : ℂ) ∈ ℚ̄ := by simp
    exact (ℚ̄).div_mem (mul_mem (mul_mem (pow_mem h2 _) (pow_mem h2 _)) ((ℚ̄).natCast_mem _))
      (mul_mem ((ℚ̄).natCast_mem _) (root_discr_mem K))
  have he : (dedekindZeta_residue K : ℂ) =
      c * ((Real.pi : ℂ) ^ nrComplexPlaces K * (regulator K : ℂ)) := by
    simp only [dedekindZeta_residue_def, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, mul_pow, c]
    ring
  refine ⟨⟨c,hm⟩, ?_, he⟩
  intro h
  have hc : c = 0 := congrArg Subtype.val h
  rw [hc, zero_mul] at he
  exact (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)) he

variable {ι J : Type} [Fintype ι] [Fintype J] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)]

theorem scale_test (x : J → ℂ) (u : J → ℚ̄) (hu : ∀ i, u i ≠ 0) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * x j) ↔ AlgebraicIndependent ℚ̄ x := by
  rw [powers_test, powers_test]
  let w (d : J →₀ ℕ) : (ℚ̄)ˣ := Units.mk0 (∏ j, u j ^ d j)
    (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hu j)))
  have he : (fun d : J →₀ ℕ => ∏ j, ((u j : ℂ) * x j) ^ d j) =
      w • (fun d : J →₀ ℕ => ∏ j, x j ^ d j) := by
    funext d
    change _ = (∏ j, u j ^ d j) • (∏ j, x j ^ d j)
    rw [Algebra.smul_def, map_prod]
    simp only [mul_pow, Finset.prod_mul_distrib, map_pow]
    rfl
  rw [he, LinearIndependent.units_smul_iff]

def residueRow (i : ι) : Exponents ι := (nrComplexPlaces (F i), Pi.single i 1)

theorem residue_mon (i : ι) :
    (mon F (residueRow F i) : ℂ) =
    (Real.pi : ℂ) ^ nrComplexPlaces (F i) * (regulator (F i) : ℂ) := by
  simp [mon,residueRow,Pi.single_apply,apply_ite]

theorem residue_test (L : IntermediateField ℚ ℂ) [NumberField L] (h : ∀ i, Contains L (F i))
    (law : LogarithmTheorem) :
    AlgebraicIndependent ℚ̄ (fun i => (dedekindZeta_residue (F i) : ℂ)) ↔
      Function.Injective (fun d => signature L F h (combine (residueRow F) d)) := by
  choose a ha he using fun i => residue_scale (F i)
  have heq : (fun i => (dedekindZeta_residue (F i) : ℂ)) =
      (fun i => (a i : ℂ) * (mon F (residueRow F i) : ℂ)) := by
    funext i
    rw [residue_mon, he]
  rw [heq, scale_test _ a ha]
  exact algebraic_test F L h law (residueRow F)

end RegulatorRelations
end

/-! ## Grouping -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

theorem character_filter {J G : Type} [Monoid G] (d : Finset J)
    (c : J → G →* ℂ) (v : J → ℂ) (h : ∀ w : G, ∑ j ∈ d, v j * c j w = 0) :
    ∀ a ∈ d, ∑ j ∈ d with c j = c a, v j = 0 := by
  let W := fun z : G →* ℂ => ∑ j ∈ d with c j = z, v j
  have hh : ∑ z ∈ d.image c, W z • (z : G → ℂ) = 0 := by
    ext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h w]
    refine Finset.sum_image' _ (fun j hj => ?_)
    dsimp only [W]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  exact fun a ha => (linearIndependent_iff'.mp (linearIndependent_monoidHom G ℂ))
    (d.image c) W hh (c a) (Finset.mem_image_of_mem c ha)

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

theorem same_character (x y : Exponents ι) :
    character L F h x = character L F h y ↔ signature L F h x = signature L F h y := by
  constructor
  · intro hx
    funext t
    exact Complex.ofReal_injective (DFunLike.congr_fun hx (FreeMonoid.of t))
  · intro hy
    simp only [character, hy]

/-- Every linear relation between monomials splits by determinant signature. -/
theorem split_terms (law : LogarithmTheorem) (m : J → Exponents ι)
    (q : J → ℚ̄) (d : Finset J) :
    (∑ j ∈ d, (q j : ℂ) * (mon F (m j) : ℂ) = 0) ↔
      ∀ a ∈ d, ∑ j ∈ d with signature L F h (m j) = signature L F h (m a),
         (q j : ℂ) * (mon F (m j) : ℂ) = 0 := by
  let v (j : J) := (q j : ℂ) * (mon F (m j) : ℂ)
  constructor
  · intro H
    have hc (w : FreeMonoid (Step L)) :
        ∑ j ∈ d, v j * character L F h (m j) w = 0 := by
      obtain ⟨s,f,hs⟩ := realize L F h w
      simpa only [v,hs,mul_assoc] using transfer_relation L F h law m q d H s f
    simpa only [v, same_character] using
      character_filter d (fun j => character L F h (m j)) v hc
  · intro H
    let T (j : J) := signature L F h (m j)
    have hm : ∀ j ∈ d, T j ∈ d.image T := fun _ hj => Finset.mem_image_of_mem T hj
    change ∑ j ∈ d, v j = 0
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    apply Finset.sum_eq_zero
    rintro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact H j hj

end RegulatorRelations
end

/-! ## Polynomial Rule -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

/-- The arithmetic factors can be taken rational and common to all tests. -/
theorem rational_rule (law : LogarithmTheorem) :
    ∃ r : Exponents ι → ℚ, (∀ m, r m ≠ 0) ∧
    ∀ (m : J → Exponents ι) (q : J → ℚ̄) (d : Finset J),
      (∑ j ∈ d, (q j : ℂ) * (mon F (m j) : ℂ) = 0) ↔
      ∀ a ∈ d, ∑ j ∈ d with signature L F h (m j) = signature L F h (m a),
         (q j : ℂ) * (r (m j) : ℂ) = 0 := by
  obtain ⟨t,ht⟩ := rational_point F L h
  choose r hr he using ht
  refine ⟨r, hr, fun m q d => ?_⟩
  rw [split_terms L F h law]
  refine forall_congr' (fun a => forall_congr' (fun _ => ?_))
  have hn : (signature L F h (m a) t : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro hz
    have hh := he (m a)
    rw [hz,mul_zero] at hh
    exact (Rat.cast_ne_zero.mpr (hr (m a))) hh.symm
  rw [← mul_eq_zero_iff_right hn, Finset.sum_mul]
  have hw (j : J) (hj : signature L F h (m j) = signature L F h (m a)) :
      ((q j : ℂ) * (mon F (m j) : ℂ)) * (signature L F h (m a) t : ℂ) =
        (q j : ℂ) * (r (m j) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, ← hj, he, Complex.ofReal_ratCast]
  exact iff_of_eq (congrArg (fun z : ℂ => z = 0) (Finset.sum_congr rfl
    (fun j hj => hw j (Finset.mem_filter.mp hj).2)))

open MvPolynomial
variable [Fintype J]

/-- Every polynomial identity at a finite list of regulator monomials is
equivalent to rationally weighted cancellation in each signature class. -/
theorem polynomial_relations (law : LogarithmTheorem) (m : J → Exponents ι) :
    ∃ r : Exponents ι → ℚ, (∀ n, r n ≠ 0) ∧
    ∀ p : MvPolynomial J ℚ̄, aeval (fun j => (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        signature L F h (combine m d) = signature L F h (combine m a),
        ((p.coeff d : ℚ̄) : ℂ) * (r (combine m d) : ℂ) = 0 := by
  obtain ⟨r,hr,he⟩ := rational_rule (J := J →₀ ℕ) L F h law
  refine ⟨r,hr,fun p => ?_⟩
  rw [← he (combine m) (fun d => p.coeff d) p.support]
  have hh : aeval (fun j => (mon F (m j) : ℂ)) p =
      ∑ d ∈ p.support, ((p.coeff d : ℚ̄) : ℂ) * (mon F (combine m d) : ℂ) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [aeval_monomial, Finsupp.prod_pow, power_mon]
    rfl
  rw [hh]

end RegulatorRelations
end

/-! ## Probe -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

/-- A rational function with zero derivative, normalized at zero. -/
theorem equal_at_zero {p q : ℝ[X]} (hp : p.eval 0 = 1) (hq : q.eval 0 = 1)
    (hw : wronskian p q = 0) : p = q := by
  have hn : q ≠ 0 := by intro h; simp [h] at hq
  let g := GCDMonoid.gcd p q
  let u := p/g
  let v := q/g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hn
  have hu : g*u = p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hv : g*v = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hc : IsCoprime u v := isCoprime_div_gcd_div_gcd hn
  have h : wronskian u v = 0 := by
    apply (mul_eq_zero.mp (show g^2 * wronskian u v = 0 from by
      rw [← hw, ← hu, ← hv]
      simp only [wronskian, derivative_mul]
      ring)).resolve_left (pow_ne_zero _ hg)
  obtain ⟨du,dv⟩ := hc.wronskian_eq_zero_iff.mp h
  have he : u.eval 0 = v.eval 0 := by
    rw [← hu, eval_mul] at hp
    rw [← hv, eval_mul] at hq
    have hg0 : g.eval 0 ≠ 0 := by intro h0; simp [h0] at hp
    exact mul_left_cancel₀ hg0 (hp.trans hq.symm)
  rw [← hu, ← hv, eq_C_of_derivative_eq_zero du, eq_C_of_derivative_eq_zero dv,
    coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, he]

def testPoly {n : Type} [DecidableEq n] [Fintype n] (M : Matrix n n ℝ) : ℝ[X] :=
  (1 + (X : ℝ[X]) • M.map (Polynomial.C : ℝ →+* ℝ[X])).det

theorem test_eval {n : Type} [DecidableEq n] [Fintype n] (M : Matrix n n ℝ) (r : ℝ) :
    (testPoly M).eval r = (1 + r • M).det := by
  unfold testPoly
  change (evalRingHom r) _ = _
  rw [RingHom.map_det, map_add, map_one]
  congr 2
  ext i j
  change eval r (X * C (M i j)) = r * M i j
  rw [eval_mul, eval_X, eval_C]

variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)]

abbrev System := ℝ × (∀ i, Matrix (Place (F i)) (Place (F i)) ℝ)

def value (m : Exponents ι) (A : System F) : ℝ :=
  A.1 ^ m.1 * ∏ i, (A.2 i).det ^ m.2 i

def weight (m : Exponents ι) (A : System F) : ℝ :=
  (m.1 : ℝ) * A.1 + ∑ i, (m.2 i : ℝ) * (A.2 i).trace

def probe (m : Exponents ι) (A : System F) : ℝ[X] :=
  (1 + X * C A.1) ^ m.1 * ∏ i, testPoly (A.2 i) ^ m.2 i

theorem value_mul (m : Exponents ι) (A B : System F) :
    value F m (A * B) = value F m A * value F m B := by
  simp only [value, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, det_mul, mul_pow,
    Finset.prod_mul_distrib]
  ring

theorem probe_eval (m : Exponents ι) (A : System F) (x : ℝ) :
    (probe F m A).eval x = value F m (1 + x • A) := by
  simp [probe, value, eval_prod, test_eval, mul_comm x]

theorem probe_zero (m : Exponents ι) (A : System F) :
    (probe F m A).eval 0 = 1 := by
  simp [probe_eval, value]

set_option maxHeartbeats 850000 in
theorem probe_trace (m : Exponents ι) (A : System F) :
    (derivative (probe F m A)).eval 0 = weight F m A := by
  have hd (i : ι) : (derivative (testPoly (A.2 i))).eval 0 = (A.2 i).trace :=
    derivative_det_one_add_X_smul _
  unfold probe
  rw [derivative_mul, derivative_pow, derivative_prod_finset]
  simp only [derivative_pow, eval_add, eval_mul, eval_prod, eval_finsetSum, eval_pow,
    eval_C, eval_one, eval_X, test_eval, hd, weight, derivative_add, derivative_one,
    derivative_mul, derivative_C, derivative_X, zero_add, one_mul, mul_one, zero_mul,
    mul_zero, add_zero, one_pow, Finset.prod_const_one, zero_smul, det_one]

end RegulatorRelations
end

/-! ## Trace Criterion -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)]

def guards (ι : Type) : Exponents ι := (1, fun _ => 1)

theorem left_inj {B : System F} (hb : value F (guards ι) B ≠ 0) :
    Function.Injective (fun y : System F => B * y) := by
  simp only [value, guards, pow_one, ne_eq, mul_eq_zero, not_or] at hb
  intro X Y h
  refine Prod.ext (mul_left_cancel₀ hb.1 (congrArg Prod.fst h)) ?_
  funext i
  have hh : (B.2 i).det ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hb.2) i (Finset.mem_univ _)
  have hu := (isUnit_iff_isUnit_det (B.2 i)).mpr (isUnit_iff_ne_zero.mpr hh)
  exact hu.mul_left_cancel (congrArg (fun Z : System F => Z.2 i) h)

/-- The finite-dimensional argument does not require the inverse in the
ambient matrix algebra to have been written down. -/
theorem inside (S : Submodule ℝ (System F))
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {A B : System F}
    (ha : A ∈ S) (hb : B ∈ S) (hu : value F (guards ι) B ≠ 0) :
    ∃ C ∈ S, B * C = A := by
  let f : S →ₗ[ℝ] S :=
    ((LinearMap.mul ℝ _ B).comp S.subtype).codRestrict S (fun x => hm B hb x x.property)
  have hi : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (left_inj F hu (congrArg Subtype.val heq))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨A,ha⟩
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

theorem derivative_at (m : Exponents ι) (A D : System F) (a : ℝ)
    (hd : (1 + a • A) * D = A) :
    (derivative (probe F m A)).eval a = (probe F m A).eval a * weight F m D := by
  have e : (probe F m A).comp (X + C a) =
      C ((probe F m A).eval a) * probe F m D := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_C, probe_eval,
      probe_eval, probe_eval, ← value_mul, mul_add, mul_one, mul_smul_comm, hd,
      add_smul, add_comm (x • A), add_assoc]
  have H := congrArg (fun p : ℝ[X] => (derivative p).eval 0) e
  simpa only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
    one_mul, derivative_mul, zero_mul, zero_add, eval_comp, eval_add, eval_X, eval_C,
    eval_mul, probe_trace] using H

theorem weight_test (S : Submodule ℝ (System F)) (ho : 1 ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (m n : Exponents ι) :
    (∀ A ∈ S, value F m A = value F n A) ↔
    (∀ A ∈ S, weight F m A = weight F n A) := by
  constructor
  · intro h A hA
    have e : probe F m A = probe F n A := by
      apply Polynomial.funext
      intro r
      rw [probe_eval, probe_eval]
      exact h _ (S.add_mem ho (S.smul_mem r hA))
    rw [← probe_trace, e, probe_trace]
  intro h X0 hX
  let A := X0 - 1
  have ha : A ∈ S := S.sub_mem hX ho
  have he : probe F m A = probe F n A := by
    refine equal_at_zero (probe_zero _ _ _) (probe_zero _ _ _) ?_
    have hn : probe F (guards ι) A ≠ 0 := by
      intro hz
      have hh := probe_zero F (guards ι) A
      rw [hz, eval_zero] at hh
      exact zero_ne_one hh
    apply (mul_eq_zero_iff_left hn).mp
    apply Polynomial.funext
    intro a
    rw [eval_mul, eval_zero]
    by_cases hz : (probe F (guards ι) A).eval a = 0
    · rw [hz, zero_mul]
    rw [probe_eval] at hz
    obtain ⟨D,hD,hd⟩ := inside F S hm ha (S.add_mem ho (S.smul_mem a ha)) hz
    rw [wronskian, eval_sub, eval_mul, eval_mul, derivative_at F m A D a hd,
      derivative_at F n A D a hd, h D hD]
    ring
  have hh := congrArg (eval 1) he
  simpa only [probe_eval, A, one_smul, add_sub_cancel] using hh

end RegulatorRelations
end

/-! ## Systems -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

def assemble (h : ∀ i, Contains L (F i)) : Step L →ₗ[ℝ] System F where
  toFun t := (t.1, fun i => table L (F i) (h i) t.2)
  map_add' s t := by
    refine Prod.ext rfl (funext fun i => ?_)
    change table _ _ _ (s.2 + t.2) = table _ _ _ s.2 + table _ _ _ t.2
    simp only [table, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a s := by
    refine Prod.ext rfl (funext fun i => ?_)
    change table _ _ _ (a • s.2) = a • table _ _ _ s.2
    simp only [table, Pi.smul_apply, Finset.smul_sum, smul_eq_mul, mul_smul]

theorem cancel_matrix (K : Type) [Field K] [NumberField K] :
    IsUnit (matrix K LinearMap.id) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_ne K))

omit [Fintype ι] in
theorem has_one : 1 ∈ LinearMap.range (assemble L F h) := by
  obtain ⟨b,hb⟩ := simultaneous L LinearMap.id
  refine ⟨(1,b), Prod.ext rfl (funext fun i => ?_)⟩
  apply (cancel_matrix (F i)).mul_left_cancel
  change _ * table L (F i) (h i) b = _ * 1
  rw [← hb, mul_one]

omit [Fintype ι] in
theorem has_mul : ∀ a ∈ LinearMap.range (assemble L F h),
    ∀ b ∈ LinearMap.range (assemble L F h), a * b ∈ LinearMap.range (assemble L F h) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  obtain ⟨z,hz⟩ := simultaneous L (turn L b.2 (turn L a.2 LinearMap.id))
  refine ⟨(a.1 * b.1,z), Prod.ext rfl (funext fun i => ?_)⟩
  apply (cancel_matrix (F i)).mul_left_cancel
  change _ * table L (F i) (h i) z =
    _ * (table L (F i) (h i) a.2 * table L (F i) (h i) b.2)
  rw [← hz, turn_matrix L (F i) (h i), turn_matrix L (F i) (h i), mul_assoc]

/-- Every entry of this table is computed from places and embeddings alone. -/
def row (h : ∀ i, Contains L (F i)) (m : Exponents ι) (σ : L →+* ℂ) : ℝ :=
  ∑ i, (m.2 i : ℝ) * (action L (F i) (h i) σ).trace

def label (h : ∀ i, Contains L (F i)) (m : Exponents ι) :=
  (m.1, row L F h m)

theorem weight_row (t : Step L) (m : Exponents ι) :
    weight F m (assemble L F h t) = (m.1 : ℝ) * t.1 + ∑ σ, t.2 σ * row L F h m σ := by
  simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, weight, table, row, trace_sum,
    trace_smul, smul_eq_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

end RegulatorRelations
end

/-! ## Finite Test -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

/-- The determinant test reduces exactly to one scalar and a trace row. -/
theorem finite_test (m n : Exponents ι) :
    signature L F h m = signature L F h n ↔ label L F h m = label L F h n := by
  let S := LinearMap.range (assemble L F h)
  have he : signature L F h m = signature L F h n ↔
      ∀ A ∈ S, value F m A = value F n A := by
    constructor
    · rintro e _ ⟨t,rfl⟩
      exact congrFun e t
    · intro e
      funext t
      exact e _ ⟨t,rfl⟩
  rw [he, weight_test F S (has_one L F h) (has_mul L F h)]
  constructor
  · intro e
    have hh (t : Step L) := e _ (show assemble L F h t ∈ S from ⟨t,rfl⟩)
    simp only [weight_row] at hh
    refine Prod.ext ?_ (funext fun σ => ?_)
    · have hp := hh (1,0)
      simpa [label] using hp
    · have hp := hh (0, Pi.single σ 1)
      simpa [label, Pi.single_apply] using hp
  · rintro e _ ⟨t,rfl⟩
    have ha : m.1 = n.1 := (Prod.mk.inj e).1
    have hb : row L F h m = row L F h n := (Prod.mk.inj e).2
    rw [weight_row, weight_row, ha, hb]

theorem equal_label {m n : Exponents ι} (he : label L F h m = label L F h n) :
    ∃ r : ℚ, mon F m = (r : ℝ) * mon F n :=
  equal_signature L F h ((finite_test L F h _ _).mpr he)

variable {J : Type}

theorem finite_injective (m : J → Exponents ι) :
    Function.Injective (fun j => signature L F h (m j)) ↔
    Function.Injective (fun j => label L F h (m j)) := by
  unfold Function.Injective
  simp only [finite_test]

theorem finite_linear (law : LogarithmTheorem) (m : J → Exponents ι) :
    LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
    Function.Injective (fun j => label L F h (m j)) :=
  (matrix_test L F h law m).trans (finite_injective L F h m)

variable [Fintype J]

theorem finite_algebraic (law : LogarithmTheorem) (m : J → Exponents ι) :
    AlgebraicIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
      Function.Injective (fun d => label L F h (combine m d)) :=
  (algebraic_test F L h law m).trans (finite_injective L F h (combine m))

open MvPolynomial in
theorem finite_polynomial (law : LogarithmTheorem) (m : J → Exponents ι) :
    ∃ r : Exponents ι → ℚ, (∀ n, r n ≠ 0) ∧
    ∀ p : MvPolynomial J ℚ̄, aeval (fun j => (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        label L F h (combine m d) = label L F h (combine m a),
        ((p.coeff d : ℚ̄) : ℂ) * (r (combine m d) : ℂ) = 0 := by
  simpa only [finite_test] using polynomial_relations L F h law m

end RegulatorRelations
end

/-! ## Vector -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

def rationalRaw (K : Type) [Field K] [NumberField K]
    (w : InfinitePlace K) (i : Place K) : ℚ :=
  (if hw : w = w₀ then -1 else if i = ⟨w, hw⟩ then 1 else 0) / (w.mult : ℚ)

theorem rationalRaw_cast (K : Type) [Field K] [NumberField K]
    (w : InfinitePlace K) (i : Place K) : (rationalRaw K w i : ℝ) = raw K w i := by
  by_cases hw : w = w₀ <;> simp [rationalRaw, raw, col, hw, apply_ite]

def traceQ (K : Type) [Field K] [NumberField K] (h : Contains L K) (σ : L →+* ℂ) : ℚ :=
  ∑ w : Place K, (w.val.mult : ℚ) *
    ((rationalRaw K (pullPlace L K h σ w.val.embedding) w +
      rationalRaw K (pullPlace L K h σ (bar K w.val.embedding)) w) / 2)

omit [NumberField L] in
theorem traceQ_cast (K : Type) [Field K] [NumberField K] (h : Contains L K)
    (σ : L →+* ℂ) : (traceQ L K h σ : ℝ) = (action L K h σ).trace := by
  simp [traceQ, trace, diag, action, rationalRaw_cast]

/-- Column none records the power of pi. -/
def vector (h : ∀ i, Contains L (F i)) (m : Exponents ι) : Option (L →+* ℂ) → ℚ
  | none => m.1
  | some σ => ∑ i, (m.2 i : ℚ) * traceQ L (F i) (h i) σ

omit [NumberField L] in
theorem vector_cast (m : Exponents ι) (σ : L →+* ℂ) :
    (vector L F h m (some σ) : ℝ) = row L F h m σ := by
  simp [vector, row, traceQ_cast]

omit [NumberField L] in
theorem vector_eq (m n : Exponents ι) :
    label L F h m = label L F h n ↔ vector L F h m = vector L F h n := by
  constructor
  · intro e
    have e₁ : m.1 = n.1 := (Prod.mk.inj e).1
    have e₂ : row L F h m = row L F h n := (Prod.mk.inj e).2
    funext σ
    cases σ with
    | none => simp [vector,e₁]
    | some σ =>
      apply Rat.cast_injective (α := ℝ)
      rw [vector_cast, vector_cast, e₂]
  · intro e
    refine Prod.ext ?_ (funext fun σ => ?_)
    · simpa [label,vector] using congrFun e none
    · change row L F h m σ = row L F h n σ
      rw [← vector_cast, ← vector_cast, e]

variable {J : Type} [Fintype J]

omit [NumberField L] in
theorem vector_combine (m : J → Exponents ι) (d : J →₀ ℕ) :
    vector L F h (combine m d) = ∑ j, d j • vector L F h (m j) := by
  funext σ
  rw [Finset.sum_apply]
  cases σ with
  | none =>
    simp [vector, combine, nsmul_eq_mul, mul_comm]
  | some σ =>
    simp only [vector, combine, Pi.smul_apply, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring

end RegulatorRelations
end

/-! ## Rank -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors

variable {J M : Type} [Fintype J] [AddCommGroup M] [Module ℚ M]

theorem nat_criterion (v : J → M) :
    (Function.Injective fun d : J →₀ ℕ => ∑ j, d j • v j) ↔ LinearIndependent ℚ v := by
  constructor
  · intro hn
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ a
    choose z hz using hb
    let x := Finsupp.equivFunOnFinite.symm (fun i => (z i).toNat)
    let y := Finsupp.equivFunOnFinite.symm (fun i => (-z i).toNat)
    have hxy (i : J) : (x i : ℤ) - y i = z i := Int.toNat_sub_toNat_neg (z i)
    have he (i : J) : x i • v i - y i • v i = (b : ℤ) • (a i • v i) := by
      rw [← smul_assoc, ← hz, eq_intCast, Int.cast_smul_eq_zsmul]
      rw [← hxy, sub_smul, natCast_zsmul, natCast_zsmul]
    have hx : x = y := by
      apply hn
      dsimp only
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp_rw [he]
      rw [← Finset.smul_sum, ha, smul_zero]
    have hz0 := hxy j
    rw [hx, sub_self] at hz0
    have hbj := hz j
    rw [← hz0, map_zero, zsmul_eq_mul] at hbj
    exact (mul_eq_zero.mp hbj.symm).resolve_left (Int.cast_ne_zero.mpr
      (nonZeroDivisors.ne_zero b.property))
  · intro hi
    have hN : LinearIndependent ℕ v := hi.restrict_scalars (by
      intro a b he
      simpa only [nsmul_eq_mul, mul_one, Nat.cast_inj] using he)
    intro x y he
    exact Finsupp.ext (Fintype.linearIndependent_iffₛ.mp hN x y he)

end RegulatorRelations
end

/-! ## Rational Rank -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

variable {J : Type}

/-- Finite rational row test for linear independence of arbitrary products. -/
theorem linear_rank (law : LogarithmTheorem) (m : J → Exponents ι) :
    LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
      Function.Injective (fun j => vector L F h (m j)) := by
  rw [finite_linear L F h law]
  unfold Function.Injective
  simp only [vector_eq]

theorem rational_ratio {m n : Exponents ι} (he : vector L F h m = vector L F h n) :
    ∃ r : ℚ, mon F m = (r : ℝ) * mon F n :=
  equal_label L F h ((vector_eq L F h _ _).mpr he)

variable [Fintype J]

/-- Joint algebraic independence is ordinary rational row independence. -/
theorem algebraic_rank (law : LogarithmTheorem) (m : J → Exponents ι) :
    AlgebraicIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔
      LinearIndependent ℚ (fun j => vector L F h (m j)) := by
  rw [finite_algebraic L F h law, ← nat_criterion]
  unfold Function.Injective
  simp only [vector_eq, vector_combine]

/-- Joint algebraic independence for the actual residues from the class number formula. -/
theorem residue_rank (law : LogarithmTheorem) :
    AlgebraicIndependent ℚ̄ (fun i => (dedekindZeta_residue (F i) : ℂ)) ↔
      LinearIndependent ℚ (fun i => vector L F h (residueRow F i)) := by
  rw [residue_test F L h law, ← nat_criterion]
  unfold Function.Injective
  simp only [finite_test, vector_eq, vector_combine]

def plain (i : ι) : Exponents ι := (0, Pi.single i 1)

/-- Rank test for the actual fields, with rank zero allowed. -/
theorem regulator_rank (law : LogarithmTheorem) :
    AlgebraicIndependent ℚ̄ (fun i => (regulator (F i) : ℂ)) ↔
      LinearIndependent ℚ (fun i => vector L F h (plain i)) := by
  have he (i : ι) : mon F (plain i) = regulator (F i) := by
    simp [plain, mon, Pi.single_apply, apply_ite]
  simp only [← algebraic_rank L F h law, he]

open MvPolynomial in
theorem polynomial_rank (law : LogarithmTheorem) (m : J → Exponents ι) :
    ∃ r : Exponents ι → ℚ, (∀ n, r n ≠ 0) ∧
    ∀ p : MvPolynomial J ℚ̄, aeval (fun j => (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        vector L F h (combine m d) = vector L F h (combine m a),
        ((p.coeff d : ℚ̄) : ℂ) * (r (combine m d) : ℂ) = 0 := by
  simpa only [vector_eq] using finite_polynomial L F h law m

end RegulatorRelations
end

/-! ## Calibration -/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open Matrix
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

open Polynomial

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (h : ∀ i, Contains L (F i))

def normalizer (r : ι → ℚ) (m : Exponents ι) := ∏ i, r i ^ m.2 i

def compatible (h : ∀ i, Contains L (F i)) (r : ι → ℚ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ m n, vector L F h m = vector L F h n →
    mon F m * (normalizer r n : ℝ) = mon F n * (normalizer r m : ℝ)

/-- Rational specializations yield a single list of positive factors.
This assertion is independent of the logarithm theorem. -/
theorem common_normalization : ∃ r : ι → ℚ, compatible L F h r := by
  obtain ⟨f,q,hq⟩ := rationalize F
  obtain ⟨b,hb⟩ := simultaneous L f
  let t : Step L := (Real.pi⁻¹,b)
  have he (m : Exponents ι) : mon F m * signature L F h m t =
      (normalizer q m : ℝ) := by
    have H (i : ι) : regulator (F i) * (table L (F i) (h i) b).det = (q i : ℝ) := by
      rw [← signedReg_id, ← signedReg_mul (F i) (hb _ (h i))]
      exact (hq i).1
    simp only [normalizer, mon, signature, t, Rat.cast_prod, Rat.cast_pow, ← H,
      mul_pow, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow, one_mul]
  have hw (m : Exponents ι) : normalizer (fun i => |q i|) m = |normalizer q m| := by
    simp only [normalizer, Finset.abs_prod, abs_pow]
  refine ⟨fun i => |q i|, (fun i => abs_pos.mpr (Rat.cast_ne_zero.mp (hq i).2)), ?_⟩
  intro m n e
  have hc := (finite_test L F h _ _).mpr ((vector_eq L F h _ _).mpr e)
  rw [hw, hw, Rat.cast_abs, Rat.cast_abs, ← he, ← he, hc, abs_mul, abs_mul,
    abs_of_pos (mon_pos F m), abs_of_pos (mon_pos F n)]
  ring

variable {J : Type}

theorem calibrated (law : LogarithmTheorem) {r : ι → ℚ} (hr : compatible L F h r)
    (m : J → Exponents ι) (q : J → ℚ̄) (d : Finset J) :
    (∑ j ∈ d, (q j : ℂ) * (mon F (m j) : ℂ) = 0) ↔
      ∀ a ∈ d, ∑ j ∈ d with vector L F h (m j) = vector L F h (m a),
         (q j : ℂ) * (normalizer r (m j) : ℂ) = 0 := by
  rw [split_terms L F h law]
  simp only [finite_test,vector_eq]
  refine forall_congr' (fun a => forall_congr' (fun _ => ?_))
  have hz : (normalizer r (m a) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hr.1 i).ne')
  have hm := Complex.ofReal_ne_zero.mpr (mon_pos F (m a)).ne'
  conv_lhs => rw [← mul_eq_zero_iff_left hz, Finset.mul_sum]
  conv_rhs => rw [← mul_eq_zero_iff_left hm, Finset.mul_sum]
  apply iff_of_eq
  apply congrArg (fun z : ℂ => z = 0)
  apply Finset.sum_congr rfl
  intro j hj
  have he := congrArg Complex.ofReal (hr.2 _ _ (Finset.mem_filter.mp hj).2)
  simp only [Complex.ofReal_mul, Complex.ofReal_ratCast] at he
  linear_combination (q j : ℂ) * he

open MvPolynomial in
theorem calibrated_polynomial [Fintype J] (law : LogarithmTheorem) {r : ι → ℚ}
    (hr : compatible L F h r) (m : J → Exponents ι) (p : MvPolynomial J ℚ̄) :
    aeval (fun j => (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        vector L F h (combine m d) = vector L F h (combine m a),
        ((p.coeff d : ℚ̄) : ℂ) * (normalizer r (combine m d) : ℂ) = 0 := by
  rw [← calibrated L F h law hr (combine m) (fun d => p.coeff d) p.support]
  have hh : aeval (fun j => (mon F (m j) : ℂ)) p =
      ∑ d ∈ p.support, ((p.coeff d : ℚ̄) : ℂ) * (mon F (combine m d) : ℂ) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow, power_mon]
    rfl
  rw [hh]

end RegulatorRelations
end
