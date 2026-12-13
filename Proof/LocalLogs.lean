import Prices
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Specialization
import OAI.NumberTheory.Transcendence.PadicLogarithms.AlgebraicIndependence
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# Comparing archimedean and normalized p-adic logarithms

Technical work by ChatGPT/Codex under Willy Nilsson's direction.
The p-adic transcendence input is the solution theorem of OpenAI.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField Classical
attribute [local instance 2000] Valued.completable
namespace RegulatorRelations.LocalLogs
open PrimeLog
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) (p : Nat.Primes) [Fact p.val.Prime]
variable (j : L →+* ℂ_[p.val])
local instance (priority := 2000) : SMul ℚ ℂ_[p.val] := Algebra.toSMul

def onLogs : domain L →+ ℂ_[p.val] where
  toFun x := PadicComplex.log (j (positive L x))
  map_zero' := by
    have hz : positive L 0 = 1 := by ext; simp [positive]
    rw [hz, map_one, PadicComplex.log_one]
  map_add' x y := by
    have ha : positive L (x+y) = positive L x * positive L y := by
      apply Subtype.ext
      change (Real.exp (x.val + y.val) : ℂ) = (Real.exp x.val : ℂ) * (Real.exp y.val : ℂ)
      rw [Real.exp_add, Complex.ofReal_mul]
    rw [ha, map_mul, PadicComplex.log_mul ((map_ne_zero j).mpr (positive_ne L x))
      ((map_ne_zero j).mpr (positive_ne L y))]

theorem exists_log :
    ∃ t : ℝ →ₗ[ℚ] ℂ_[p.val], ∀ (x : ℝ) (u : L), (Real.exp x : ℂ) = (u : ℂ) →
       t x = PadicComplex.log (j u) := by
  let D := AddSubgroup.toIntSubmodule (domain L)
  let m : D →ₗ[ℤ] ℂ_[p.val] := (onLogs L p j).toIntLinearMap
  have hinj : Module.Injective ℤ ℂ_[p.val] := (Module.Baer.of_divisible ℂ_[p.val]).injective
  obtain ⟨t, ht⟩ := hinj.out D.subtype D.injective_subtype m
  refine ⟨{t.toAddMonoidHom with map_smul' := map_rat_smul t}, ?_⟩
  intro x u hu
  let z : domain L := ⟨x, show (Real.exp x : ℂ) ∈ L from by rw [hu]; exact u.property⟩
  have hz : positive L z = u := Subtype.ext hu
  have hx : t x = PadicComplex.log (j (positive L z)) := ht z
  exact hx.trans (by rw [hz])

def toLocal := Classical.choose (exists_log L p j)

theorem toLocal_spec (x : ℝ) (u : L) (hx : (Real.exp x : ℂ) = (u : ℂ)) :
    toLocal L p j x = PadicComplex.log (j u) :=
  Classical.choose_spec (exists_log L p j) x u hx

variable [NumberField L]

def clean : Set ℝ := {x | x ∈ domain L ∧ cost L p x = 0}

theorem trivial_kernel (x : ℝ) (hx : x ∈ clean L p) (hz : toLocal L p j x = 0) : x = 0 := by
  let u := positive L ⟨x, hx.1⟩
  have he : (Real.exp x : ℂ) = (u : ℂ) := rfl
  rw [toLocal_spec L p j x u he] at hz
  obtain ⟨n,hn,z,hz⟩ := (PadicComplex.log_eq_zero ((map_ne_zero j).mpr
    (positive_ne L ⟨x,hx.1⟩))).mp hz
  have hL : u^n = (p.val : L) ^ z := by
    apply j.injective
    rw [map_pow, map_zpow₀, map_natCast]
    exact hz
  have hR : (n:ℝ) * x = (z:ℝ) * logp p := by
    apply Real.exp_injective
    rw [Real.exp_nat_mul, logp, ← Real.log_zpow, Real.exp_log (zpow_pos (by exact_mod_cast p.property.pos) _)]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, he, Complex.ofReal_zpow, Complex.ofReal_natCast]
    have hh := congrArg L.val hL
    rw [map_pow, map_zpow₀, map_natCast] at hh
    exact hh
  have hc := congrArg (cost L p) hR
  rw [← nsmul_eq_mul, ← zsmul_eq_mul, map_nsmul, map_zsmul, hx.2, cost_prime, ite_eq_left rfl,
    smul_zero, zsmul_eq_mul] at hc
  have hfin : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hzero := (mul_eq_zero.mp hc.symm).resolve_right hfin
  rw [hzero,zero_mul] at hR
  exact (mul_eq_zero.mp hR).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

omit [Fact p.val.Prime] in
theorem clear_multiplier (x : ℝ) (hx : x ∈ Submodule.span ℚ (clean L p)) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ domain L := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1,by decide,by simpa using hy.1⟩
  | zero => exact ⟨1,by decide,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha,hy⟩ := hy
    obtain ⟨b,hb,hz⟩ := hz
    refine ⟨a*b, Nat.mul_pos ha hb, ?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm b a, mul_smul]
    exact (domain L).add_mem ((domain L).nsmul_mem hy b) ((domain L).nsmul_mem hz a)
  | smul a y _ hy =>
    obtain ⟨b,hb,hy⟩ := hy
    refine ⟨a.den*b, Nat.mul_pos a.den_pos hb, ?_⟩
    rw [mul_comm,mul_smul,← smul_assoc a.den a y, nsmul_eq_mul a.den a, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul,
      smul_comm b]
    exact (domain L).zsmul_mem hy a.num

theorem span_kernel (x : ℝ) (hx : x ∈ Submodule.span ℚ (clean L p))
    (hz : toLocal L p j x = 0) : x = 0 := by
  obtain ⟨n,hn,hm⟩ := clear_multiplier L p x hx
  have hh : cost L p x = 0 := Submodule.span_le.mpr
    (show clean L p ⊆ (LinearMap.ker (cost L p) : Set ℝ) from fun _ h => h.2) hx
  have ht := trivial_kernel L p j (n • x) ⟨hm,by rw [map_nsmul, hh, smul_zero]⟩
    (by rw [map_nsmul,hz,smul_zero])
  rw [nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem map_basis {B : Set ℝ} (hb : B ⊆ clean L p) (hli : LinearIndependent ℚ ((↑) : B → ℝ)) :
    LinearIndependent ℚ (fun x : B => toLocal L p j x) := by
  apply hli.map_injOn (toLocal L p j)
  intro x hx y hy he
  have h : Submodule.span ℚ (Set.range ((↑) : B → ℝ)) ≤ Submodule.span ℚ (clean L p) :=
    Submodule.span_mono (by simpa using hb)
  apply sub_eq_zero.mp
  apply span_kernel L p j (x-y) (Submodule.sub_mem _ (h hx) (h hy))
  rw [map_sub,he,sub_self]

variable [Algebra ℚ̄ ℂ_[p.val]]
theorem padic_basis {B : Set ℝ} (hb : B ⊆ clean L p) (hli : LinearIndependent ℚ ((↑) : B → ℝ)) :
    AlgebraicIndependent ℚ̄ (fun x : B => toLocal L p j x) := by
  apply Independence.base PadicLogarithms.algebraicIndependent_logarithms
  · intro x
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom
      (algebraMap ℚ̄ ℂ_[p.val]).toRatAlgHom
  · intro x
    let a := positive L ⟨x.val,(hb x.property).1⟩
    exact ⟨j a, (map_ne_zero j).mpr (positive_ne L _),
      (IsAlgebraic.of_finite ℚ a).algHom j.toRatAlgHom,
      (toLocal_spec L p j x.val a rfl).symm⟩
  · exact map_basis L p j hb hli

omit [Algebra ℚ̄ ℂ_[p.val]] in
omit [Fact p.val.Prime] in
theorem complex_basis (law : LogarithmTheorem) {B : Set ℝ} (hb : B ⊆ clean L p)
    (hli : LinearIndependent ℚ ((↑) : B → ℝ)) :
    AlgebraicIndependent ℚ̄ (fun x : B => (x.val : ℂ)) := by
  apply law
  · intro x
    rw [← Complex.ofReal_exp]
    have hm : (Real.exp x.val : ℂ) ∈ L := (hb x.property).1
    exact mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_iff.mp
      (IsAlgebraic.of_finite ℚ (⟨_,hm⟩ : L)))
  · exact hli.map_injOn Complex.ofRealHom.toRatAlgHom.toLinearMap
      (fun _ _ _ _ h => Complex.ofReal_injective h)

/-- A common graph for polynomial evaluation, with injective coordinate projections. -/
theorem linked (law : LogarithmTheorem) :
    ∃ S : Subalgebra ℚ̄ (ℂ × ℂ_[p.val]),
      (∀ x : ℝ, x ∈ clean L p → ((x : ℂ), toLocal L p j x) ∈ S) ∧
      (∀ x y, (x,y) ∈ S → (x = 0 ↔ y = 0)) := by
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℚ (clean L p)
  let X := fun b : B => (b.val : ℂ)
  let Y := fun b : B => toLocal L p j b.val
  have ha : AlgebraicIndependent ℚ̄ X := complex_basis L p law hB hli
  have hb : AlgebraicIndependent ℚ̄ Y := padic_basis L p j hB hli
  let a := (MvPolynomial.aeval (R := ℚ̄) X).prod (MvPolynomial.aeval (R := ℚ̄) Y)
  refine ⟨a.range, ?_, ?_⟩
  · intro x hx
    have hm : x ∈ Submodule.span ℚ B := by rw [hspan]; exact Submodule.subset_span hx
    clear hx
    induction hm using Submodule.span_induction with
    | mem r hr =>
      refine ⟨MvPolynomial.X ⟨r, hr⟩, ?_⟩
      simp [a, X, Y]
    | zero => simp only [map_zero, Complex.ofReal_zero]; exact a.range.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add, Complex.ofReal_add]
      exact a.range.add_mem hx hy
    | smul q y _ hy =>
      let : IsScalarTower ℚ ℚ̄ ℂ_[p.val] :=
        IsScalarTower.of_algebraMap_eq' (R:=ℚ) (S:=ℚ̄) (A:=ℂ_[p.val]) (Subsingleton.elim _ _)
      have hq : ((q • y : ℝ) : ℂ) = q • (y:ℂ) := map_rat_smul Complex.ofRealHom q y
      rw [map_smul, hq]
      exact (a.range.restrictScalars ℚ).toSubmodule.smul_mem q
        (show ((y : ℂ), toLocal L p j y) ∈ (a.range.restrictScalars ℚ).toSubmodule from hy)
  · rintro x y ⟨q,hq⟩
    have hx : MvPolynomial.aeval X q = x := congrArg Prod.fst hq
    have hy : MvPolynomial.aeval Y q = y := congrArg Prod.snd hq
    rw [← hx, ← hy]
    exact (map_eq_zero_iff _ (show Function.Injective _ from ha)).trans
      (map_eq_zero_iff _ (show Function.Injective _ from hb)).symm

variable (K : Type) [Field K] [NumberField K]
variable (h : Contains L K)

/-- At a real place this is the logarithm of the embedded unit.
At a complex place it is the sum for the two embeddings. -/
def localEntry (u : (𝓞 K)ˣ) (w : InfinitePlace K) : ℂ_[p.val] :=
  (w.mult : ℂ_[p.val]) * PadicComplex.log (j (sqUnit L K h w u : L)) / 2

def localMatrix : Matrix (Place K) (Place K) ℂ_[p.val] :=
  Matrix.of fun i w => localEntry L p j K h (unitAt K i) w.val

/-- Sign chosen to match the positive real regulator. -/
def localReg : ℂ_[p.val] :=
  if 0 ≤ (matrix K LinearMap.id).det then (localMatrix L p j K h).det
  else -(localMatrix L p j K h).det

omit [Algebra ℚ̄ ℂ_[p.val]] [NumberField L] [NumberField K] in
theorem entry_formula (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    toLocal L p j (entry K u w) = localEntry L p j K h u w := by
  have he := toLocal_spec L p j _ _ (exp_log_sq L K h w u)
  rw [two_mul,map_add, ← two_mul] at he
  rw [entry,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,localEntry,← he]
  ring

variable (S : Subalgebra ℚ̄ (ℂ × ℂ_[p.val]))
variable (he : ∀ x : ℝ, x ∈ clean L p → ((x : ℂ), toLocal L p j x) ∈ S)

include he in
omit [NumberField K] in
theorem entry_mem (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    ((entry K u w : ℂ), localEntry L p j K h u w) ∈ S := by
  have hx : 2 * entry K u w ∈ domain L := by
    change (Real.exp (2 * entry K u w) : ℂ) ∈ L
    rw [entry, mul_left_comm, Real.exp_nat_mul, Complex.ofReal_pow, exp_log_sq L K h w u]
    exact pow_mem (sqUnit L K h w u : L).property _
  have ht := he _ ⟨hx,by rw [two_mul,map_add,cost_entry L p K h,zero_add]⟩
  let : IsScalarTower ℚ ℚ̄ ℂ_[p.val] :=
    IsScalarTower.of_algebraMap_eq' (R:=ℚ) (S:=ℚ̄) (A:=ℂ_[p.val]) (Subsingleton.elim _ _)
  have hm := (S.restrictScalars ℚ).toSubmodule.smul_mem (1/2 : ℚ)
    (show (((2 * entry K u w : ℝ) : ℂ), toLocal L p j (2 * entry K u w)) ∈
      (S.restrictScalars ℚ).toSubmodule from ht)
  suffices hh : (1/2 : ℚ) • (((2 * entry K u w : ℝ) : ℂ), toLocal L p j (2 * entry K u w)) =
       ((entry K u w : ℂ), localEntry L p j K h u w) by rw [← hh]; exact hm
  rw [two_mul,map_add,entry_formula L p j K h]
  ext1 <;> simp [Rat.smul_def] <;> ring

omit [NumberField L] in
theorem sum_mem {ι : Type} (x : ι → ℂ) (y : ι → ℂ_[p.val]) (s : Finset ι)
    (hy : ∀ i ∈ s, (x i, y i) ∈ S) :
    (∑ i ∈ s, x i, ∑ i ∈ s, y i) ∈ S := by
  rw [prod_mk_sum]
  exact S.sum_mem (t := s) (f := fun i => (x i, y i)) hy

omit [NumberField L] in
theorem prod_mem {ι : Type} (x : ι → ℂ) (y : ι → ℂ_[p.val]) (s : Finset ι)
    (hy : ∀ i ∈ s, (x i, y i) ∈ S) :
    (∏ i ∈ s, x i, ∏ i ∈ s, y i) ∈ S := by
  rw [prod_mk_prod]
  exact S.prod_mem (t := s) (f := fun i => (x i, y i)) hy

omit [NumberField L] in
theorem det_mem {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B : Matrix ι ι ℂ_[p.val]) (hm : ∀ i k, ((A i k : ℂ), B i k) ∈ S) :
    ((A.det : ℂ), B.det) ∈ S := by
  simp only [Matrix.det_apply', Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_prod]
  apply sum_mem
  intro σ _
  rw [← Prod.mk_mul_mk]
  apply S.mul_mem
  · exact S.intCast_mem _
  · apply prod_mem
    intro i _
    exact hm _ _

omit [NumberField L] in
theorem neg_pair {a : ℂ} {b : ℂ_[p.val]} (hm : (a,b) ∈ S) : (-a,-b) ∈ S :=
  S.neg_mem hm

include he in
theorem reg_mem : ((regulator K : ℂ), localReg L p j K h) ∈ S := by
  have hd : (((matrix K LinearMap.id).det : ℂ), (localMatrix L p j K h).det) ∈ S := by
    refine det_mem p S _ _ (fun i w => entry_mem L p j K h S he (unitAt K i) w.val)
  rw [← signedReg_id, signedReg, localReg]
  split
  · exact hd
  · simp only [Complex.ofReal_neg]
    exact neg_pair p S hd

include he in
theorem prime_mem (q : Nat.Primes) (hq : p ≠ q) :
    ((logp q : ℂ), PadicComplex.log (q.val : ℂ_[p.val])) ∈ S := by
  have hx : (Real.exp (logp q) : ℂ) = ((q.val : L) : ℂ) := by
    rw [logp,Real.exp_log (by exact_mod_cast q.property.pos),Complex.ofReal_natCast]
    rfl
  have hm : logp q ∈ domain L := by
    change (Real.exp (logp q) : ℂ) ∈ L
    rw [hx]
    exact (q.val : L).property
  have ht := he _ ⟨hm,by rw [cost_prime, ite_eq_right hq]⟩
  rwa [toLocal_spec L p j _ _ hx,map_natCast] at ht

omit [NumberField L] in
theorem poly_mem {ι : Type} (x : ι → ℂ) (y : ι → ℂ_[p.val]) (hx : ∀ i, (x i, y i) ∈ S)
    (P : MvPolynomial ι ℚ̄) : (MvPolynomial.aeval x P, MvPolynomial.aeval y P) ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  | add a b ha hb =>
    rw [map_add, map_add]
    exact S.add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact S.mul_mem ha (hx i)

variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

omit [Fintype ι] in
theorem regulator_transport (law : LogarithmTheorem) (P : MvPolynomial ι ℚ̄) :
    MvPolynomial.aeval (fun i => (regulator (F i) : ℂ)) P = 0 ↔
      MvPolynomial.aeval (fun i => localReg L p j (F i) (e i)) P = 0 := by
  obtain ⟨R,hr,hz⟩ := linked L p j law
  exact hz _ _ (poly_mem p R _ _ (fun i => reg_mem L p j (F i) (e i) R hr) P)

variable (T : Finset Nat.Primes)

def localMon (m : ι → ℕ) (d : T → ℕ) : ℂ_[p.val] :=
  (∏ i, localReg L p j (F i) (e i) ^ m i) *
    ∏ q, PadicComplex.log (q.val.val : ℂ_[p.val]) ^ d q

include he in
theorem mon_mem (ht : p ∉ T) (m : ι → ℕ) (d : T → ℕ) :
    (total T F (0,m) d, localMon L p j F e T m d) ∈ S := by
  simp only [total, mon, pow_zero, one_mul, product, localMon, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [← Prod.mk_mul_mk]
  apply S.mul_mem
  · apply prod_mem
    intro i _
    exact S.pow_mem (reg_mem L p j (F i) (e i) S he) _
  · apply prod_mem
    intro q _
    have hq : p ≠ q.val := fun h => ht (h.symm ▸ q.property)
    exact S.pow_mem (prime_mem L p j S he q.val hq) _

theorem poly_transport (law : LogarithmTheorem) (ht : p ∉ T)
    (m : J → ι → ℕ) (a : J → T → ℕ) (P : MvPolynomial J ℚ̄) :
    MvPolynomial.aeval (fun k => total T F (0,m k) (a k)) P = 0 ↔
      MvPolynomial.aeval (fun k => localMon L p j F e T (m k) (a k)) P = 0 := by
  obtain ⟨R,hr,hz⟩ := linked L p j law
  exact hz _ _ (poly_mem p R _ _ (fun k => mon_mem L p j R hr F e T ht (m k) (a k)) P)

theorem local_rank (law : LogarithmTheorem) (ht : p ∉ T) [Fintype J]
    (m : J → ι → ℕ) (a : J → T → ℕ) :
    AlgebraicIndependent ℚ̄ (fun k => localMon L p j F e T (m k) (a k)) ↔
      LinearIndependent ℚ (fun k => joint L T F e (0,m k) (a k)) := by
  rw [← joint_rank L T F e law (fun k => (0,m k)) a]
  rw [algebraicIndependent_iff, algebraicIndependent_iff]
  simp only [poly_transport L p j F e T law ht m a]

theorem local_regulator_rank (law : LogarithmTheorem) :
    AlgebraicIndependent ℚ̄ (fun i => localReg L p j (F i) (e i)) ↔
      LinearIndependent ℚ (fun i => counts L F e (plain i)) := by
  simp only [← vector_counts]
  rw [← regulator_rank L F e law, algebraicIndependent_iff, algebraicIndependent_iff]
  simp only [regulator_transport L p j F e law]

omit [Fintype ι] in
theorem all_transport (law : LogarithmTheorem) (ht : p ∉ T)
    (P : MvPolynomial (ι ⊕ T) ℚ̄) :
    MvPolynomial.aeval (Sum.elim (fun i => (regulator (F i) : ℂ))
      (fun q : T => (logp q.val : ℂ))) P = 0 ↔
    MvPolynomial.aeval (Sum.elim (fun i => localReg L p j (F i) (e i))
      (fun q : T => PadicComplex.log (q.val.val : ℂ_[p.val]))) P = 0 := by
  obtain ⟨R,hr,hz⟩ := linked L p j law
  apply hz
  apply poly_mem
  intro i
  cases i with
  | inl i => exact reg_mem L p j (F i) (e i) R hr
  | inr q => exact prime_mem L p j R hr q.val (fun h => ht (h.symm ▸ q.property))

omit [Fintype ι] in
theorem local_nonzero (law : LogarithmTheorem) : localReg L p j K h ≠ 0 := by
  obtain ⟨R,hr,hz⟩ := linked L p j law
  exact mt (hz _ _ (reg_mem L p j K h R hr)).mpr
    (Complex.ofReal_ne_zero.mpr (regulator_ne_zero K))

theorem local_linear (law : LogarithmTheorem) (ht : p ∉ T)
    (m : J → ι → ℕ) (a : J → T → ℕ) :
    LinearIndependent ℚ̄ (fun k => localMon L p j F e T (m k) (a k)) ↔
      Function.Injective (fun k => joint L T F e (0,m k) (a k)) := by
  rw [← joint_linear L T F e law (fun k => (0,m k)) a]
  obtain ⟨R,hr,hz⟩ := linked L p j law
  rw [linearIndependent_iff',linearIndependent_iff']
  have hl (s : Finset J) (g : J → ℚ̄) :
      ∑ k ∈ s, g k • (localMon L p j F e T (m k) (a k)) = 0 ↔
      ∑ k ∈ s, g k • (total T F (0,m k) (a k)) = 0 := by
    symm
    apply hz
    apply sum_mem
    intro k _
    exact R.toSubmodule.smul_mem (g k) (mon_mem L p j R hr F e T ht (m k) (a k))
  simp only [hl]


end RegulatorRelations.LocalLogs
end
