import Scaled
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
Prime logarithms as independent coordinates alongside Dirichlet regulators.
Technical work by ChatGPT/Codex under Willy Nilsson's direction.
-/
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
namespace RegulatorRelations.PrimeLog
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L] (p : Nat.Primes)

def price : domain L →+ ℝ where
  toFun x := (padicValRat p.val (Algebra.norm ℚ (positive L x)) : ℝ)
  map_zero' := by
    have hz : positive L 0 = 1 := by ext; simp [positive]
    simp [hz]
  map_add' x y := by
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have ha : positive L (x+y) = positive L x * positive L y := by
      apply Subtype.ext
      change (Real.exp (x.val + y.val) : ℂ) = (Real.exp x.val : ℂ) * (Real.exp y.val : ℂ)
      rw [Real.exp_add, Complex.ofReal_mul]
    rw [ha, map_mul, padicValRat.mul (Algebra.norm_ne_zero_iff.mpr (positive_ne L x))
      (Algebra.norm_ne_zero_iff.mpr (positive_ne L y)), Int.cast_add]

theorem exists_price :
    ∃ t : ℝ →ₗ[ℚ] ℝ, ∀ (x : ℝ) (u : L), (Real.exp x : ℂ) = (u : ℂ) →
       t x = (padicValRat p.val (Algebra.norm ℚ u) : ℝ) := by
  let D := AddSubgroup.toIntSubmodule (domain L)
  let m : D →ₗ[ℤ] ℝ := (price L p).toIntLinearMap
  have hinj : Module.Injective ℤ ℝ := (Module.Baer.of_divisible ℝ).injective
  obtain ⟨t, ht⟩ := hinj.out D.subtype D.injective_subtype m
  refine ⟨{t.toAddMonoidHom with map_smul' := map_rat_smul t}, ?_⟩
  intro x u hu
  let z : domain L := ⟨x, show (Real.exp x : ℂ) ∈ L from by rw [hu]; exact u.property⟩
  have hz : positive L z = u := Subtype.ext hu
  have hx : t x = (padicValRat p.val (Algebra.norm ℚ (positive L z)) : ℝ) := ht z
  exact hx.trans (by rw [hz])

def cost := Classical.choose (exists_price L p)

variable (K : Type) [Field K] [NumberField K]
omit [NumberField K] in
theorem cost_entry (h : Contains L K) (w : InfinitePlace K) (u : (𝓞 K)ˣ) :
    cost L p (entry K u w) = 0 := by
  have hh : cost L p (2 * Real.log (w (u : K))) = 0 := by
    rw [cost, Classical.choose_spec (exists_price L p) _ _ (exp_log_sq L K h w u)]
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (Units.norm L (sqUnit L K h w u)) with e|e
    · simp [e]
    · rw [e,padicValRat.neg]; simp
  rw [two_mul, map_add] at hh
  rw [entry,scaled,show cost L p (Real.log (w (u : K))) = 0 by linarith,mul_zero]

def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

theorem logp_pos : 0 < logp p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem logp_exp : Complex.exp (logp p) ∈ ℚ̄ := by
  rw [← Complex.ofReal_exp,logp,Real.exp_log (by exact_mod_cast p.property.pos),
    Complex.ofReal_natCast]
  exact (ℚ̄).natCast_mem _

theorem cost_prime (q : Nat.Primes) :
    cost L p (logp q) = if p = q then (Module.finrank ℚ L : ℝ) else 0 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hn : (Real.exp (logp q) : ℂ) = ((q.val : L) : ℂ) := by
    rw [logp, Real.exp_log (by exact_mod_cast q.property.pos), Complex.ofReal_natCast]
    simp
  rw [cost,Classical.choose_spec (exists_price L p) _ _ hn, Algebra.norm_natCast, padicValRat.pow]
  by_cases hp : p = q
  · subst q; rw [padicValRat.self p.property.one_lt]; simp
  · have hh : ¬ p.val ∣ q.val := fun e => hp (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp e))
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hh]
    simp [hp]

variable (S : Finset Nat.Primes)

def twist (u : S → ℝ) : LogMap :=
  LinearMap.id + ∑ p : S, ((u p - 1) * logp p.val / Module.finrank ℚ L) • cost L p.val

omit [NumberField K] in
theorem twist_entry (h : Contains L K) (u : S → ℝ) (w : InfinitePlace K) (v : (𝓞 K)ˣ) :
    twist L S u (entry K v w) = entry K v w := by
  simp only [twist,LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, cost_entry L _ K h, mul_zero, Finset.sum_const_zero,add_zero]

theorem twist_prime (u : S → ℝ) (q : S) :
    twist L S u (logp q.val) = logp q.val * u q := by
  have hn : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  simp only [twist,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul, cost_prime, ← Subtype.ext_iff, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp
  ring

theorem twist_reg (h : Contains L K) (u : S → ℝ) :
    signedReg K (twist L S u) = regulator K := by
  have hh : matrix K (twist L S u) = matrix K LinearMap.id := by
    ext i j
    exact twist_entry L K S h u j.val (unitAt K i)
  rw [← signedReg_id,signedReg,signedReg,hh]

def product (a : S → ℕ) : ℝ := ∏ p, logp p.val ^ a p

theorem product_pos (a : S → ℕ) : 0 < product S a :=
  Finset.prod_pos fun p _ => pow_pos (logp_pos p.val) _

def mult (a : S → ℕ) : (S → ℝ) →* ℂ where
  toFun x := ∏ p, (x p : ℂ) ^ a p
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply,Complex.ofReal_mul,mul_pow,Finset.prod_mul_distrib]

theorem mult_injective : Function.Injective (mult S) := by
  intro a b e
  funext p
  let x : S → ℝ := fun q => if q = p then 2 else 1
  have ha (d : S → ℕ) : mult S d x = ((2 : ℝ) ^ d p : ℝ) := by
    change (∏ q, (x q : ℂ) ^ d q) = _
    rw [Finset.prod_eq_single p]
    · simp [x]
    · intro q _ hn
      simp [x,hn]
    simp
  have hh : (2 : ℝ) ^ a p = 2 ^ b p :=
    Complex.ofReal_injective ((ha a).symm.trans ((DFunLike.congr_fun e x).trans (ha b)))
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hh

variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

include e in
theorem twist_mon (m : Exponents ι) (u : S → ℝ) :
    sub F m 1 (twist L S u) = mon F m := by
  simp only [sub, mon, mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [twist_reg L (F i) S (e i)]

def total (m : Exponents ι) (a : S → ℕ) : ℂ :=
  (mon F m : ℂ) * (product S a : ℂ)

theorem linked_total (R : Subalgebra ℚ̄ (ℂ × ℂ)) (u : S → ℝ)
    (he : ∀ x : ℝ, Complex.exp x ∈ ℚ̄ → ((x : ℂ), (twist L S u x : ℂ)) ∈ R)
    (hp : ((Real.pi : ℂ), ((Real.pi * 1 : ℝ) : ℂ)) ∈ R)
    (m : Exponents ι) (a : S → ℕ) (e : ∀ i, Contains L (F i)) :
    (total S F m a, total S F m a * mult S a u) ∈ R := by
  have hm := linked_mon L F R (twist L S u) 1 he hp m e
  rw [twist_mon L S F e] at hm
  unfold total
  rw [mul_assoc, ← Prod.mk_mul_mk]
  apply R.mul_mem hm
  change ((product S a : ℂ), (product S a : ℂ) * ∏ p, (u p : ℂ) ^ a p) ∈ R
  simp only [product,Complex.ofReal_prod,Complex.ofReal_pow,← Finset.prod_mul_distrib]
  apply linked_prod
  intro p _
  have hx := he _ (logp_exp p.val)
  rw [twist_prime L S u p,Complex.ofReal_mul] at hx
  rw [← mul_pow]
  exact R.pow_mem hx (a p)

include e in
theorem separated_primes (law : LogarithmTheorem) (m : J → Exponents ι)
    (a : J → S → ℕ) (q : J → ℚ̄) (d : Finset J)
    (rel : ∑ j ∈ d, (q j : ℂ) * total S F (m j) (a j) = 0) :
    ∀ b ∈ d, ∑ j ∈ d with a j = a b, (q j : ℂ) * (mon F (m j) : ℂ) = 0 := by
  let v := fun j => (q j : ℂ) * total S F (m j) (a j)
  have hc (u : S → ℝ) : ∑ j ∈ d, v j * mult S (a j) u = 0 := by
    obtain ⟨R, he, hp, hz⟩ := specialize_pi law (twist L S u) 1
    apply hz
    rw [← rel]
    apply linked_sum
    intro j _
    dsimp only [v]
    rw [mul_assoc, ← Prod.mk_mul_mk]
    exact R.mul_mem (R.algebraMap_mem (q j)) (linked_total L S F R u he hp (m j) (a j) e)
  intro b hb
  have hh := character_filter d (fun j => mult S (a j)) v hc b hb
  simp only [(mult_injective S).eq_iff,v,total] at hh
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (product_pos S (a b)).ne')
  rw [zero_mul,Finset.sum_mul,← hh]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2, mul_assoc]

def joint (e : ∀ i, Contains L (F i)) (m : Exponents ι) (a : S → ℕ) :
    (Option (L →+* ℂ) → ℚ) × (S → ℚ) :=
  (counts L F e m, fun p => a p)

omit [NumberField L] in
theorem joint_eq (m n : Exponents ι) (a b : S → ℕ) :
    joint L S F e m a = joint L S F e n b ↔
      counts L F e m = counts L F e n ∧ a = b := by
  simp [joint, funext_iff]

theorem joint_linear (law : LogarithmTheorem) (m : J → Exponents ι) (a : J → S → ℕ) :
    LinearIndependent ℚ̄ (fun j => total S F (m j) (a j)) ↔
      Function.Injective (fun j => joint L S F e (m j) (a j)) := by
  constructor
  · intro hi j k he
    obtain ⟨hv,ha⟩ := (joint_eq L S F e _ _ _ _).mp he
    obtain ⟨r, hr⟩ := quotient_rational L F e hv
    apply hi.eq_of_smul_apply_eq_smul_apply 1 (r : ℚ̄) j k one_ne_zero
    simp [total,ha,hr,Algebra.smul_def,mul_assoc]
  intro hi
  rw [linearIndependent_iff']
  intro d q hq j hj
  let b := d.filter (fun k => a k = a j)
  have hz : ∑ k ∈ b, (q k : ℂ) * (mon F (m k) : ℂ) = 0 :=
    separated_primes L S F e law m a q d hq j hj
  have H := (split_terms L F e law m q b).mp hz j (Finset.mem_filter.mpr ⟨hj,rfl⟩)
  simp only [finite_test,vector_eq,vector_counts] at H
  have hs : b.filter (fun k => counts L F e (m k) = counts L F e (m j)) = {j} := by
    ext k
    simp only [b,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun p => hi ((joint_eq L S F e _ _ _ _).mpr ⟨p.2,p.1.2⟩),
      fun e => e.symm ▸ ⟨⟨hj,rfl⟩,rfl⟩⟩
  rw [hs,Finset.sum_singleton] at H
  exact Subtype.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero
    (Complex.ofReal_ne_zero.mpr (mon_pos F (m j)).ne') H)

variable [Fintype J]

def combineP (a : J → S → ℕ) (d : J →₀ ℕ) : S → ℕ := fun p => ∑ j, a j p * d j

theorem power_total (m : J → Exponents ι) (a : J → S → ℕ) (d : J →₀ ℕ) :
    ∏ j, total S F (m j) (a j) ^ d j = total S F (combine m d) (combineP S a d) := by
  simp only [total,mul_pow,Finset.prod_mul_distrib,power_mon]
  congr 1
  simp only [product, combineP, Complex.ofReal_prod, Complex.ofReal_pow,
    ← Finset.prod_pow, ← pow_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]

omit [NumberField L] in
theorem joint_combine (m : J → Exponents ι) (a : J → S → ℕ) (d : J →₀ ℕ) :
    joint L S F e (combine m d) (combineP S a d) =
      ∑ j, d j • joint L S F e (m j) (a j) := by
  apply Prod.ext
  · simp only [joint, Prod.fst_sum, Prod.smul_fst, ← vector_counts, vector_combine]
  · funext p
    simp [joint, combineP, Prod.snd_sum, Finset.sum_apply,nsmul_eq_mul,mul_comm]

theorem joint_rank (law : LogarithmTheorem) (m : J → Exponents ι) (a : J → S → ℕ) :
    AlgebraicIndependent ℚ̄ (fun j => total S F (m j) (a j)) ↔
      LinearIndependent ℚ (fun j => joint L S F e (m j) (a j)) := by
  rw [powers_test]
  simp only [power_total,joint_linear L S F e law, joint_combine]
  exact nat_criterion _

omit [Fintype J] in
theorem joint_calibration (law : LogarithmTheorem) {r : ι → ℚ} (hr : compatible L F e r)
    (m : J → Exponents ι) (a : J → S → ℕ) (q : J → ℚ̄) (d : Finset J) :
    (∑ j ∈ d, (q j : ℂ) * total S F (m j) (a j) = 0) ↔
      ∀ b ∈ d, ∑ j ∈ d with joint L S F e (m j) (a j) = joint L S F e (m b) (a b),
        (q j : ℂ) * (normalizer r (m j) : ℂ) = 0 := by
  have H (b : J) (hb : b ∈ d) :
      (∑ j ∈ d with a j = a b, (q j : ℂ) * (mon F (m j) : ℂ) = 0) ↔
      ∀ x ∈ d.filter (fun j => a j = a b),
        ∑ j ∈ d with joint L S F e (m j) (a j) = joint L S F e (m x) (a x),
          (q j : ℂ) * (normalizer r (m j) : ℂ) = 0 := by
    rw [calibrated L F e law hr m q]
    apply forall_congr' (fun x => forall_congr' (fun hx => ?_))
    have ha := (Finset.mem_filter.mp hx).2
    simp only [vector_counts, Finset.filter_filter, joint_eq, ha, and_comm]
  constructor
  · intro hm b hb
    exact (H b hb).mp (separated_primes L S F e law m a q d hm b hb) b
      (Finset.mem_filter.mpr ⟨hb,rfl⟩)
  intro hh
  have hm : ∀ j ∈ d, a j ∈ d.image a := fun _ hj => Finset.mem_image_of_mem a hj
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_eq_zero
  rintro z hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  have h0 := (H b hb).mpr (fun x hx => hh x (Finset.mem_filter.mp hx).1)
  rw [← zero_mul (product S (a b) : ℂ),← h0,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [total, (Finset.mem_filter.mp hj).2,mul_assoc]

theorem joint_polynomial (law : LogarithmTheorem) {r : ι → ℚ} (hr : compatible L F e r)
    (m : J → Exponents ι) (a : J → S → ℕ) (u : J → ℚ̄) (p : MvPolynomial J ℚ̄) :
    MvPolynomial.aeval (fun j => (u j : ℂ) * total S F (m j) (a j)) p = 0 ↔
      ∀ b ∈ p.support, ∑ d ∈ p.support with
        joint L S F e (combine m d) (combineP S a d) =
          joint L S F e (combine m b) (combineP S a b),
        (((p.coeff d : ℚ̄) : ℂ) * ∏ j, (u j : ℂ) ^ d j) * (normalizer r (combine m d) : ℂ) = 0 := by
  let q : (J →₀ ℕ) → ℚ̄ := fun d => p.coeff d * ∏ j, u j ^ d j
  have H := joint_calibration L S F e law hr (combine m) (combineP S a) q p.support
  simp only [q, IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow] at H
  rw [← H]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply iff_of_eq
  apply congrArg (fun z : ℂ => z = 0)
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib,power_total,mul_assoc]
  rfl

theorem multiplied_rank (law : LogarithmTheorem) (m : J → Exponents ι)
    (a : J → S → ℕ) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * total S F (m j) (a j)) ↔
      LinearIndependent ℚ (fun j => joint L S F e (m j) (a j)) :=
  (scale_test _ u hu).trans (joint_rank L S F e law m a)

omit [Fintype J] in
theorem multiplied_linear (law : LogarithmTheorem) (m : J → Exponents ι)
    (a : J → S → ℕ) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    LinearIndependent ℚ̄ (fun j => (u j : ℂ) * total S F (m j) (a j)) ↔
      Function.Injective (fun j => joint L S F e (m j) (a j)) := by
  let w (j : J) : (ℚ̄)ˣ := Units.mk0 _ (hu j)
  have he : (fun j => (u j : ℂ) * total S F (m j) (a j)) =
      w • (fun j => total S F (m j) (a j)) := by
    funext j
    change _ = u j • total S F (m j) (a j)
    rw [Algebra.smul_def]
    rfl
  rw [he, LinearIndependent.units_smul_iff, joint_linear L S F e law m a]

/-- A common prime-log exponent one makes pairwise algebraic dependence
equivalent to equality of the ordinary rows and all prime exponents. -/
theorem one_prime (law : LogarithmTheorem) (m : Bool → Exponents ι)
    (a : Bool → S → ℕ) (u : Bool → ℚ̄) (hu : ∀ j, u j ≠ 0)
    (p : S) (hp : ∀ j, a j p = 1) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * total S F (m j) (a j)) ↔
      ¬ (counts L F e (m false) = counts L F e (m true) ∧ a false = a true) := by
  rw [multiplied_rank L S F e law m a u hu, ← joint_eq]
  let v := fun j => joint L S F e (m j) (a j)
  change LinearIndependent ℚ v ↔ v false ≠ v true
  constructor
  · intro hi he
    have H : false = true := hi.injective he
    contradiction
  intro hn
  rw [Fintype.linearIndependent_iff]
  intro q hq i
  have H := congrFun (congrArg Prod.snd hq) p
  have hs : q true + q false = 0 := by
    simpa [Fintype.sum_bool, v, joint, hp] using H
  have hc : q true • (v true - v false) = 0 := by
    have hh : q false = -q true := by linarith
    rw [Fintype.sum_bool,hh,neg_smul,← sub_eq_add_neg, ← smul_sub] at hq
    exact hq
  have hh := (smul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr (Ne.symm hn))
  cases i <;> linarith

end RegulatorRelations.PrimeLog
end
