import Regulators

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
namespace RegulatorRelations
local notation "ℚ̄" => algebraicClosure ℚ ℂ
open NumberField.Units.dirichletUnitTheorem

variable (L : IntermediateField ℚ ℂ) (K : Type) [Field K] [NumberField K]
variable (h : Contains L K) (σ : L →+* ℂ)

omit [NumberField K] in
theorem twice_bar (φ : K →+* ℂ) : bar K (bar K φ) = φ := by
  ext x
  change star (star (φ x)) = φ x
  exact star_star _

theorem summed_over_places (f : (K →+* ℂ) → ℚ) :
    ∑ φ, f φ = ∑ w : InfinitePlace K,
      (w.mult : ℚ) * ((f w.embedding + f (bar K w.embedding)) / 2) := by
  let c : Equiv.Perm (K →+* ℂ) := ⟨bar K, bar K, twice_bar K, twice_bar K⟩
  let a := fun φ => (f φ + f (bar K φ)) / 2
  have hc : ∑ φ, f (bar K φ) = ∑ φ, f φ := Equiv.sum_comp c f
  have ha : ∑ φ, f φ = ∑ φ, a φ := by
    simp only [a, ← Finset.sum_div, Finset.sum_add_distrib, hc]
    ring
  rw [ha, ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk a]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ _φ ∈ Finset.univ.filter (fun φ => InfinitePlace.mk φ = w), a w.embedding := by
      apply Finset.sum_congr rfl
      intro φ hφ
      have hw : InfinitePlace.mk φ = w := (Finset.mem_filter.mp hφ).2
      subst w
      rcases embedding_mk_eq φ with e|e
      · rw [e]
      · change (InfinitePlace.mk φ).embedding = bar K φ at e
        rw [e]
        simp only [a, twice_bar, add_comm]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_filter_mk_eq]

def moveEmb (h : Contains L K) (σ : L →+* ℂ) (φ : K →+* ℂ) : K →+* ℂ :=
  σ.comp (into L K h φ)

theorem move_bijective : Function.Bijective (moveEmb L K h σ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro φ ψ e
  ext x
  exact congrArg (fun z : L => (z : ℂ)) (σ.injective (show
    σ (into L K h φ x) = σ (into L K h ψ x) from DFunLike.congr_fun e x))

def atPlace (w v : InfinitePlace K) : ℚ :=
  (if w = v then 1 else 0) / (v.mult : ℚ)

theorem hit_place (v : InfinitePlace K) :
    ∑ φ, atPlace K (pullPlace L K h σ φ) v = 1 := by
  let e := Equiv.ofBijective _ (move_bijective L K h σ)
  change ∑ φ, atPlace K (InfinitePlace.mk (e φ)) v = 1
  rw [e.sum_comp (fun φ => atPlace K (InfinitePlace.mk φ) v)]
  simp only [atPlace, ← Finset.sum_div, Finset.sum_boole, card_filter_mk_eq]
  exact div_self (by exact_mod_cast mult_ne_zero (w := v))

omit [NumberField K] in
theorem atPlace_pair (ψ φ : K →+* ℂ) :
    atPlace K (InfinitePlace.mk ψ) (InfinitePlace.mk φ) =
    ((if ψ = φ then 1 else 0) + (if bar K ψ = φ then 1 else 0) : ℚ) / 2 := by
  have hi : (InfinitePlace.mk φ).IsReal ↔ bar K φ = φ :=
    isReal_mk_iff.trans ComplexEmbedding.isReal_iff
  have hp : InfinitePlace.mk ψ = InfinitePlace.mk φ ↔ ψ = φ ∨ bar K ψ = φ := mk_eq_iff
  unfold atPlace
  rw [hp]
  by_cases e : ψ = φ
  · subst ψ
    by_cases q : bar K φ = φ
    · simp [q, (hi.mpr q).mult_eq_one]
    · simp [q, (not_isReal_iff_isComplex.mp (mt hi.mp q)).mult_eq_two]
  by_cases e' : bar K ψ = φ
  · have ne : bar K φ ≠ φ := by rw [← e', twice_bar]; exact fun q => e (q.trans e')
    simp [e,e',(not_isReal_iff_isComplex.mp (mt hi.mp ne)).mult_eq_two]
  simp [e,e']

theorem raw_simplified (v : InfinitePlace K) (w : Place K) :
    rationalRaw K v w = atPlace K v w.val - atPlace K v w₀ := by
  rcases w with ⟨w, hw⟩
  by_cases hv : v = w₀
  · subst v
    simp [rationalRaw, atPlace, Ne.symm hw, neg_div]
  by_cases he : v = w
  · subst v
    simp [rationalRaw, atPlace, hw]
  simp [rationalRaw, atPlace, hv, Ne.symm he, he, Subtype.ext_iff]

def fixedCount (h : Contains L K) (σ : L →+* ℂ) : ℕ :=
  (Finset.univ.filter (fun φ => moveEmb L K h σ φ = φ)).card

/-- Twice the rational trace plus two is an ordinary sum of two fixed-point counts. -/
theorem trace_count :
    traceQ L K h σ =
      ((fixedCount L K h σ : ℚ) + (fixedCount L K h (bar L σ) : ℚ)) / 2 - 1 := by
  let f := fun φ => atPlace K (pullPlace L K h σ φ) (InfinitePlace.mk φ) -
                     atPlace K (pullPlace L K h σ φ) w₀
  have ha : traceQ L K h σ = ∑ φ, f φ := by
    rw [summed_over_places, Fintype.sum_eq_add_sum_subtype_ne _ w₀]
    have hb (w : InfinitePlace K) : InfinitePlace.mk (bar K w.embedding) = w :=
      (mk_conjugate_eq _).trans w.mk_embedding
    simp only [f, hb, mk_embedding, sub_self, zero_add, zero_div, mul_zero]
    unfold traceQ
    simp only [raw_simplified]
  rw [ha]
  simp only [f, Finset.sum_sub_distrib, hit_place]
  have hx (φ : K →+* ℂ) :
      atPlace K (pullPlace L K h σ φ) (InfinitePlace.mk φ) =
       ((if moveEmb L K h σ φ = φ then 1 else 0) +
        (if moveEmb L K h (bar L σ) φ = φ then 1 else 0) : ℚ) / 2 := by
    exact atPlace_pair K (moveEmb L K h σ φ) φ
  simp only [hx, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_boole, fixedCount]

variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

/-- The extra slot is the power of pi. Every other slot uses two fixed-point counts. -/
def counts (e : ∀ i, Contains L (F i)) (m : Exponents ι) : Option (L →+* ℂ) → ℚ
  | none => m.1
  | some τ =>
    ∑ i, (m.2 i : ℚ) * (((fixedCount L (F i) (e i) τ : ℚ) +
      (fixedCount L (F i) (e i) (bar L τ) : ℚ)) / 2 - 1)

theorem vector_counts (m : Exponents ι) : vector L F e m = counts L F e m := by
  funext t
  cases t with
  | none => rfl
  | some τ => simp only [counts, vector, trace_count]

variable [NumberField L]

/-- Every monomial ratio is rational or transcendental. The fixed-point row
determines which, including monomials with pi and regulators of rank zero. -/
theorem quotient_test (law : LogarithmTheorem) (m n : Exponents ι) :
    (∃ z : ℚ̄, (mon F m : ℂ) = (z : ℂ) * (mon F n : ℂ)) ↔ counts L F e m = counts L F e n := by
  rw [← vector_counts, ← vector_counts]
  constructor
  · rintro ⟨z,hz⟩
    by_contra hmn
    let a : Bool → Exponents ι := fun i => if i then m else n
    have H : Function.Injective (fun i => vector L F e (a i)) := by
      intro i j
      cases i <;> cases j <;> simp [a,hmn,Ne.symm hmn]
    have hi := (linear_rank L F e law a).mpr H
    have bad : true = false := by
      apply hi.eq_of_smul_apply_eq_smul_apply (1 : ℚ̄) z true false one_ne_zero
      rw [one_smul, Algebra.smul_def]
      exact hz
    contradiction
  · intro hm
    obtain ⟨r, hr⟩ := rational_ratio L F e hm
    refine ⟨r, ?_⟩
    simp [hr]

theorem quotient_rational {m n : Exponents ι} (he : counts L F e m = counts L F e n) :
    ∃ r : ℚ, mon F m = (r : ℝ) * mon F n := by
  rw [← vector_counts, ← vector_counts] at he
  exact rational_ratio L F e he

theorem counts_calibrated (law : LogarithmTheorem) :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧ ∀ {J : Type} [Fintype J] (m : J → Exponents ι)
      (p : MvPolynomial J ℚ̄),
    MvPolynomial.aeval (fun j => (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        counts L F e (combine m d) = counts L F e (combine m a),
        ((p.coeff d : ℚ̄) : ℂ) * (normalizer r (combine m d) : ℂ) = 0 := by
  obtain ⟨r,hr⟩ := common_normalization L F e
  refine ⟨r, hr.1, ?_⟩
  intro J _ m p
  simpa only [vector_counts] using calibrated_polynomial L F e law hr m p

end RegulatorRelations
end
