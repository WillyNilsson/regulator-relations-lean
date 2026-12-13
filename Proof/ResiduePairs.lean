import Fields
import Scaled

/-!
For pairs of fields of degree at least two, proportional residue rows coincide.
Technical work by ChatGPT/Codex under Willy Nilsson's direction.
-/
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
namespace RegulatorRelations.Permutations
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L] [Normal ℚ L]
variable (K : Type) [Field K] [NumberField K] (h : Contains L K)

omit [NumberField L] in
theorem character_cc : character L K h (cc L) = nrRealPlaces K := by
  rw [character_sum]
  have he (φ : K →+* ℂ) : turn L K h (cc L) φ = φ ↔ ComplexEmbedding.IsReal φ :=
    (iff_of_eq (congrArg (· = φ) (turn_cc L K h φ))).trans ComplexEmbedding.isReal_iff.symm
  simp only [he, Finset.sum_boole, ← Fintype.card_subtype, card_real_embeddings]

variable (B : Bool → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  (d : ∀ i, Contains L (B i))

omit [Normal ℚ L] [NumberField L] in
theorem residue_counts (i : Bool) (σ : L →+* ℂ) :
    counts L B d (residueRow B i) (some σ) = counts L B d (plain i) (some σ) := rfl

omit [NumberField L] in
theorem residue_counts_one (i : Bool) :
    counts L B d (residueRow B i) (some (promote L 1)) =
      (nrRealPlaces (B i) : ℚ) + (nrComplexPlaces (B i) : ℚ) - 1 := by
  simp only [residue_counts, counts_promote, augmentation, character_one, mul_one, character_cc,
    ← card_add_two_mul_card_eq_rank, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

omit [NumberField L] in
theorem equal_residue_of_character
    (he : character L (B false) (d false) = character L (B true) (d true)) :
    counts L B d (residueRow B false) = counts L B d (residueRow B true) := by
  funext x
  cases x with
  | none =>
    have hn := congrFun he 1
    have hr := congrFun he (cc L)
    simp only [character_one,Nat.cast_inj] at hn
    simp only [character_cc,Nat.cast_inj] at hr
    have hl := card_add_two_mul_card_eq_rank (B false)
    have ht := card_add_two_mul_card_eq_rank (B true)
    have hc : nrComplexPlaces (B false) = nrComplexPlaces (B true) := by omega
    simp [counts,residueRow,hc]
  | some σ =>
    rw [← promote_transit L σ]
    simp only [residue_counts, counts_promote, augmentation, he]

/-- At a totally imaginary field the second linear functional equals minus one. -/
theorem witness_coordinates (u v : ℚ) (m n : ℕ) (s t : ℚ)
    (hu : 0 < u) (hv : 0 < v) (hc : m = 0 ∨ n = 0)
    (h₁ : s*u + t*v = 0) (h₂ : s*(m-1 : ℚ) + t*(n-1 : ℚ) = 0) :
    s + t = 0 := by
  suffices hh : s = 0 ∨ t = 0 ∨ (m = 0 ∧ n = 0) by
    rcases hh with h|h|⟨h,k⟩
    · rw [h,zero_mul,zero_add] at h₁
      rw [h,zero_add]; exact (mul_eq_zero.mp h₁).resolve_right hv.ne'
    · rw [h,zero_mul,add_zero] at h₁
      rw [h,add_zero]; exact (mul_eq_zero.mp h₁).resolve_right hu.ne'
    · simp [h,k] at h₂
      linarith
  by_cases hs : s = 0
  · exact Or.inl hs
  have he : u*(n-1 : ℚ) = v*(m-1 : ℚ) := by
    apply mul_left_cancel₀ hs
    linear_combination ((n:ℚ)-1)*h₁ - v*h₂
  right; right
  rcases hc with h|h
  · refine ⟨h,?_⟩
    by_contra hn
    have hb : (1:ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [h,Nat.cast_zero] at he
    linarith [mul_nonneg hu.le (sub_nonneg.mpr hb)]
  · refine ⟨?_,h⟩
    by_contra hn
    have hb : (1:ℚ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [h,Nat.cast_zero] at he
    linarith [mul_nonneg hv.le (sub_nonneg.mpr hb)]

/-- No independence claim is possible with the rational field in a pair. -/
theorem residue_pair_test (hn : ∀ i, 1 < Module.finrank ℚ (B i)) (law : LogarithmTheorem) :
    AlgebraicIndependent ℚ̄ (fun i => (dedekindZeta_residue (B i) : ℂ)) ↔
      counts L B d (residueRow B false) ≠ counts L B d (residueRow B true) := by
  rw [residue_rank L B d law]
  simp only [vector_counts]
  let v := fun i => counts L B d (residueRow B i)
  change LinearIndependent ℚ v ↔ v false ≠ v true
  constructor
  · intro hi he
    have H : false = true := hi.injective he
    contradiction
  intro he
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_cases hr : ∀ j, 0 < nrRealPlaces (B j)
  · have hr' (j) : ∃ φ : B j →+* ℂ, ComplexEmbedding.IsReal φ := by
      have hh := hr j
      rw [← card_real_embeddings, Fintype.card_pos_iff] at hh
      obtain ⟨φ⟩ := hh
      exact ⟨φ.val, φ.property⟩
    have hne := mt (equal_residue_of_character L B d) he
    have hi := (regulator_rank L B d law).mp ((pair_test L B d hr' hn law).mpr hne)
    rw [Fintype.linearIndependent_iff] at hi
    apply hi a _ i
    funext x
    cases x with
    | none => simp [vector_counts,counts,plain,Finset.sum_apply]
    | some σ =>
      have hh := congrFun ha (some σ)
      simpa only [v,vector_counts,residue_counts,Finset.sum_apply,Pi.smul_apply] using hh
  push Not at hr
  have hc : nrRealPlaces (B false) = 0 ∨ nrRealPlaces (B true) = 0 := by
    obtain ⟨j,hj⟩ := hr
    cases j
    · exact Or.inl (Nat.eq_zero_of_le_zero hj)
    · exact Or.inr (Nat.eq_zero_of_le_zero hj)
  let n (j : Bool) : ℚ := (nrRealPlaces (B j) : ℚ) + 2 * (nrComplexPlaces (B j) : ℚ) - 1
  have hp (j : Bool) : 0 < n j := by
    unfold n
    rw [sub_pos]
    exact_mod_cast (show 1 < nrRealPlaces (B j) + 2 * nrComplexPlaces (B j) by
      rw [card_add_two_mul_card_eq_rank]
      exact hn j)
  have h₁ := congrFun ha (some (promote L 1))
  have h₂ := congrFun ha none
  simp only [Fintype.sum_bool,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v,
    residue_counts_one] at h₁ h₂
  change a true * (nrComplexPlaces (B true) : ℚ) + a false * (nrComplexPlaces (B false) : ℚ) = 0 at h₂
  have hs : a false + a true = 0 := by
    apply witness_coordinates _ _ _ _ _ _ (hp false) (hp true) hc
    · unfold n
      linear_combination h₁ + h₂
    · linear_combination h₁ - h₂
  have hh : a false = -a true := by linarith
  rw [Fintype.sum_bool,hh,neg_smul,← sub_eq_add_neg, ← smul_sub] at ha
  have h0 := (smul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr (Ne.symm he))
  cases i <;> linarith

omit [Normal ℚ L] in
theorem residue_linear (law : LogarithmTheorem) :
    LinearIndependent ℚ̄ (fun i => (dedekindZeta_residue (B i) : ℂ)) ↔
      counts L B d (residueRow B false) ≠ counts L B d (residueRow B true) := by
  choose u hu hv using (fun i => residue_scale (B i))
  have he : (fun i => (dedekindZeta_residue (B i) : ℂ)) =
      (fun i => (u i : ℂ) * (mon B (residueRow B i) : ℂ)) := by
    funext i
    rw [hv, residue_mon]
  rw [he, scaled_linear L B d law (residueRow B) u hu]
  constructor
  · intro hi h
    have hh : false = true := hi h
    contradiction
  intro hn i j
  cases i <;> cases j <;> simp [hn,Ne.symm hn]

end RegulatorRelations.Permutations
end
