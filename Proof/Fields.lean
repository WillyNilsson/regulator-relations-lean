import FixedCounts
import Mathlib.FieldTheory.Normal.Closure

noncomputable section
open NumberField
open scoped Classical
namespace RegulatorRelations.Permutations

variable (L : IntermediateField ℚ ℂ) [NumberField L] [Normal ℚ L]
variable (K : Type) [Field K] [NumberField K]
variable (h : Contains L K)

def promote (g : L ≃ₐ[ℚ] L) : L →+* ℂ := L.val.toRingHom.comp g.toAlgHom.toRingHom

def transit (σ : L →+* ℂ) : L ≃ₐ[ℚ] L := σ.toRatAlgHom.restrictNormal' L

omit [NumberField L] in
theorem promote_transit (σ : L →+* ℂ) :
    promote L (transit L σ) = σ := by
  ext x
  exact σ.toRatAlgHom.restrictNormal_commutes L x

def cc : L ≃ₐ[ℚ] L := transit L (bar L L.val.toRingHom)

omit [NumberField L] in
theorem promote_cc (g : L ≃ₐ[ℚ] L) :
    promote L (cc L * g) = bar L (promote L g) := by
  ext x
  exact DFunLike.congr_fun (promote_transit L (bar L L.val.toRingHom)) (g x)

def turn (h : Contains L K) (g : L ≃ₐ[ℚ] L) (φ : K →+* ℂ) :=
  moveEmb L K h (promote L g) φ

omit [NumberField L] [Normal ℚ L] [NumberField K] in
theorem turn_mul (g k : L ≃ₐ[ℚ] L) (φ : K →+* ℂ) :
    turn L K h (g*k) φ = turn L K h g (turn L K h k φ) := rfl

omit [NumberField L] [Normal ℚ L] [NumberField K] in
theorem turn_one (φ : K →+* ℂ) : turn L K h 1 φ = φ := rfl

omit [NumberField L] [NumberField K] in
theorem turn_cc (φ : K →+* ℂ) : turn L K h (cc L) φ = bar K φ := by
  ext x
  exact DFunLike.congr_fun (promote_transit L (bar L L.val.toRingHom)) (into L K h φ x)

omit [NumberField L] in
theorem turn_transitive (φ ψ : K →+* ℂ) :
    ∃ g : L ≃ₐ[ℚ] L, turn L K h g φ = ψ := by
  let f := (into L K h φ).toRatAlgHom
  let t := (into L K h ψ).toRatAlgHom
  let a := f.equivFieldRange.symm.trans t.equivFieldRange
  let g := a.liftNormal L
  refine ⟨g, ?_⟩
  ext x
  have he : g (f x) = t x := by
    have H := a.liftNormal_commutes L (f.equivFieldRange x)
    change g (f x) = ((a (f.equivFieldRange x) : t.fieldRange) : L) at H
    simpa [a] using H
  exact congrArg (fun y : L => (y : ℂ)) he

def character (h : Contains L K) (g : L ≃ₐ[ℚ] L) : ℚ := fixedCount L K h (promote L g)

omit [NumberField L] [Normal ℚ L] in
theorem character_sum (g : L ≃ₐ[ℚ] L) :
    character L K h g = ∑ φ, (if turn L K h g φ = φ then 1 else 0 : ℚ) := by
  simp only [Finset.sum_boole]
  rfl

omit [NumberField L] [Normal ℚ L] in
theorem character_swap (g k : L ≃ₐ[ℚ] L) :
    character L K h (g*k) = character L K h (k*g) := by
  rw [character_sum, character_sum]
  let e := Equiv.ofBijective _ (move_bijective L K h (promote L k))
  apply Fintype.sum_equiv e
  intro φ
  suffices hh : turn L K h (g*k) φ = φ ↔ turn L K h (k*g) (e φ) = e φ by
    simp only [hh]
  rw [turn_mul, turn_mul]
  exact e.injective.eq_iff.symm

/-- A real embedding lets the ordinary permutation character see only
the part detected by the two-term fixed-point test. -/
theorem annihilation
    (hr : ∃ φ : K →+* ℂ, ComplexEmbedding.IsReal φ)
    (D : (L ≃ₐ[ℚ] L) → ℚ)
    (hd : ∀ g k, D (g*k) = D (k*g)) (hc : ∀ g, D (cc L*g) = - D g) :
    ∑ g, D g * character L K h g = 0 := by
  obtain ⟨ψ,hψ⟩ := hr
  have hp : turn L K h (cc L) ψ = ψ :=
    (turn_cc L K h ψ).trans (ComplexEmbedding.isReal_iff.mp hψ)
  simp_rw [character_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro φ _
  obtain ⟨a,ha⟩ := turn_transitive L K h ψ φ
  let b := a * cc L * a⁻¹
  have hb : turn L K h b φ = φ := by
    rw [← ha, ← turn_mul]
    simp only [b, mul_assoc, inv_mul_cancel, mul_one]
    rw [turn_mul, hp]
  have hk (g : L ≃ₐ[ℚ] L) : D (g * b) = - D g := by
    calc D (g * b) = D ((g*a)*(cc L*a⁻¹)) := by simp [b,mul_assoc]
         _ = D (cc L * (a⁻¹*(g*a))) := by rw [hd]; simp only [mul_assoc]
         _ = - D g := by rw [hc, hd]; simp
  let f := fun g => D g * (if turn L K h g φ = φ then 1 else 0 : ℚ)
  have he (g) : f (g * b) = - f g := by simp only [f,hk,turn_mul,hb,neg_mul]
  have hn : ∑ g, f g = - ∑ g, f g := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulRight b).symm
    intro g
    have H := he ((Equiv.mulRight b).symm g)
    rw [show (Equiv.mulRight b).symm g * b = g from (Equiv.mulRight b).apply_symm_apply g] at H
    exact H
  exact eq_zero_of_neg_eq hn.symm

theorem character_mean : ∑ g, character L K h g = Fintype.card (L ≃ₐ[ℚ] L) := by
  let ψ := Classical.arbitrary (K →+* ℂ)
  have he (φ : K →+* ℂ) :
      ∑ g, (if turn L K h g φ = φ then 1 else 0 : ℚ) =
      ∑ g, (if turn L K h g ψ = φ then 1 else 0 : ℚ) := by
    obtain ⟨a,ha⟩ := turn_transitive L K h ψ φ
    apply Fintype.sum_equiv (Equiv.mulRight a)
    intro g
    simp only [Equiv.coe_mulRight,turn_mul,ha]
  simp_rw [character_sum]
  rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

theorem derangement (hK : 1 < Module.finrank ℚ K) :
    ∃ g, character L K h g = 0 := by
  by_contra! hne
  have hn : ∀ g, 1 ≤ character L K h g := by
    intro g
    have hc := hne g
    unfold character at *
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hc)
  have hi : 1 < character L K h 1 := by
    rw [character_sum]
    simp only [turn_one, ite_true, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Embeddings.card]
    exact_mod_cast hK
  have hj : ∑ _g : (L ≃ₐ[ℚ] L), (1 : ℚ) < ∑ g, character L K h g :=
    Finset.sum_lt_sum (fun g _ => hn g) ⟨1,Finset.mem_univ _,hi⟩
  simp [character_mean] at hj

variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

def augmentation (e : ∀ i, Contains L (F i)) (i : ι) (g : L ≃ₐ[ℚ] L) : ℚ :=
  character L (F i) (e i) g - 1

omit [NumberField L] in
theorem counts_promote (i : ι) (g : L ≃ₐ[ℚ] L) :
    counts L F e (plain i) (some (promote L g)) =
      (augmentation L F e i g + augmentation L F e i (cc L*g)) / 2 := by
  simp [counts, plain, Pi.single_apply, apply_ite, augmentation, character, promote_cc]
  ring

theorem faithful (hr : ∀ i, ∃ φ : F i →+* ℂ, ComplexEmbedding.IsReal φ)
    (a : ι → ℚ) :
    (∑ i, a i • counts L F e (plain i)) = 0 ↔
      (∑ i, a i • augmentation L F e i) = 0 := by
  let D := ∑ i, a i • augmentation L F e i
  have he (g : L ≃ₐ[ℚ] L) :
      (∑ i, a i • counts L F e (plain i)) (some (promote L g)) =
      (D g + D (cc L*g)) / 2 := by
    simp only [D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, counts_promote,
      ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · intro hm
    have hc (g : L ≃ₐ[ℚ] L) : D (cc L*g) = - D g := by
      have hh := he g
      rw [hm, Pi.zero_apply] at hh
      linarith
    have hd (g k : L ≃ₐ[ℚ] L) : D (g*k) = D (k*g) := by
      simp only [D, Finset.sum_apply, Pi.smul_apply, augmentation]
      apply Finset.sum_congr rfl
      intro i _
      rw [character_swap]
    have hn : ∑ g, D g = 0 := by
      have hh : ∑ g, D g = - ∑ g, D g := by
        calc _ = ∑ g, D (cc L*g) := (Equiv.sum_comp (Equiv.mulLeft (cc L)) D).symm
             _ = _ := by simp only [hc, Finset.sum_neg_distrib]
      exact eq_zero_of_neg_eq hh.symm
    have hw (i : ι) : ∑ g, D g * augmentation L F e i g = 0 := by
      simp only [augmentation, mul_sub, mul_one, Finset.sum_sub_distrib,
        annihilation L (F i) (e i) (hr i) D hd hc, hn, sub_self]
    have hsq : ∑ g, D g * D g = 0 := by
      conv_lhs =>
        arg 2
        ext g
        rhs
        unfold D
        rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      simp_rw [mul_left_comm _ (a i), ← Finset.mul_sum, hw, mul_zero]
    funext g
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_self_nonneg (D x))).mp hsq g (Finset.mem_univ _)
    exact mul_self_eq_zero.mp hz
  · intro hm
    change D = 0 at hm
    funext x
    cases x with
    | none => simp [counts,plain,Finset.sum_apply]
    | some σ =>
      have hh := he (transit L σ)
      rw [promote_transit,hm] at hh
      simpa using hh

theorem character_rank (hr : ∀ i, ∃ φ : F i →+* ℂ, ComplexEmbedding.IsReal φ)
    (law : LogarithmTheorem) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (NumberField.Units.regulator (F i) : ℂ)) ↔
      LinearIndependent ℚ (augmentation L F e) := by
  rw [regulator_rank L F e law, Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  simp only [vector_counts, faithful L F e hr]

omit [Normal ℚ L] [NumberField L] in
theorem character_one : character L K h 1 = Module.finrank ℚ K := by
  rw [character_sum]
  simp [turn_one, Embeddings.card]

omit [Normal ℚ L] [NumberField L] in
theorem character_nonneg (g : L ≃ₐ[ℚ] L) : 0 ≤ character L K h g := Nat.cast_nonneg _

/-- Proportional functions are equal if both attain the same negative minimum
and are positive at the same point. -/
theorem rigidity {G : Type} (f k : G → ℚ) (u : G) (hf : 0 < f u) (hk : 0 < k u)
    (ff : ∀ g, -1 ≤ f g) (kk : ∀ g, -1 ≤ k g)
    (fe : ∃ g, f g = -1) (ke : ∃ g, k g = -1)
    (ne : f ≠ k) {s t : ℚ} (hs : ∀ g, s*f g + t*k g = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · have hh := hs u
    rw [ht, zero_mul, add_zero] at hh
    exact ⟨(mul_eq_zero.mp hh).resolve_right hf.ne',ht⟩
  have he (g) : f u * k g = k u * f g := by
    apply mul_left_cancel₀ ht
    linear_combination f u * hs g - f g * hs u
  obtain ⟨x,hx⟩ := fe
  obtain ⟨y,hy⟩ := ke
  have e : f u = k u := by
    have ax := he x
    have ay := he y
    rw [hx] at ax
    rw [hy] at ay
    linarith [mul_le_mul_of_nonneg_left (kk x) hf.le, mul_le_mul_of_nonneg_left (ff y) hk.le]
  exact (ne (funext fun g => mul_left_cancel₀ hf.ne' (by rw [he g, ← e]))).elim

variable (B : Bool → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  (d : ∀ i, Contains L (B i))

theorem pair_test (hr : ∀ i, ∃ φ : B i →+* ℂ, ComplexEmbedding.IsReal φ)
    (hn : ∀ i, 1 < Module.finrank ℚ (B i)) (law : LogarithmTheorem) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (NumberField.Units.regulator (B i) : ℂ)) ↔
      character L (B false) (d false) ≠ character L (B true) (d true) := by
  rw [character_rank L B d hr law]
  constructor
  · intro hi he
    have bad : false = true := hi.injective (show augmentation L B d false =
      augmentation L B d true by funext g; simp only [augmentation,he])
    contradiction
  intro he
  let v := augmentation L B d
  have hp (i) : 0 < v i 1 := by
    change 0 < character L (B i) (d i) 1 - 1
    rw [character_one, sub_pos]
    exact_mod_cast hn i
  have fe (i) : ∃ g, v i g = -1 := by
    obtain ⟨g,hg⟩ := derangement L (B i) (d i) (hn i)
    exact ⟨g,by simp [v,augmentation,hg]⟩
  have lb (i) (g) : -1 ≤ v i g := by
    change -1 ≤ character L (B i) (d i) g - 1
    linarith [character_nonneg L (B i) (d i) g]
  have ne : v false ≠ v true := by
    intro hq
    apply he
    funext g
    exact sub_left_inj.mp (show character L (B false) (d false) g - 1 =
      character L (B true) (d true) g - 1 from congrFun hq g)
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hlin (g) : a false*v false g + a true*v true g = 0 := by
    have hh := congrFun ha g
    simpa [v, Fintype.sum_bool, add_comm, Finset.sum_apply] using hh
  have hh := rigidity _ _ 1 (hp false) (hp true) (lb false) (lb true)
    (fe false) (fe true) ne hlin
  cases i
  · exact hh.1
  · exact hh.2

end RegulatorRelations.Permutations
end
