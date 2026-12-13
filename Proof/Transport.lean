import Extended
import LocalLogs

/-!
# Transport of relations between real and p-adic regulator determinants

Willy Nilsson directed the project. ChatGPT/Codex did the technical work.
Both logarithm results are supplied by the imported solution proofs.
-/
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField Classical
attribute [local instance 2000] Valued.completable
namespace RegulatorRelations.Result
open PrimeLog LocalLogs
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L] (p : Nat.Primes) [Fact p.val.Prime]
variable (j : L →+* ℂ_[p.val]) [Algebra ℚ̄ ℂ_[p.val]]
local instance (priority := 2000) : SMul ℚ ℂ_[p.val] := Algebra.toSMul
variable {ι J : Type} (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i)) (T : Finset Nat.Primes)

theorem transport (ht : p ∉ T) (P : MvPolynomial (ι ⊕ T) ℚ̄) :
    MvPolynomial.aeval (Sum.elim (fun i => (regulator (F i) : ℂ))
      (fun q : T => (logp q.val : ℂ))) P = 0 ↔
    MvPolynomial.aeval (Sum.elim (fun i => localReg L p j (F i) (e i))
      (fun q : T => PadicComplex.log (q.val.val : ℂ_[p.val]))) P = 0 :=
  all_transport L p j F e T logarithms ht P

theorem local_regulators [Fintype ι] :
    AlgebraicIndependent ℚ̄ (fun i => localReg L p j (F i) (e i)) ↔
      LinearIndependent ℚ (fun i => counts L F e (plain i)) :=
  local_regulator_rank L p j F e logarithms

theorem local_test [Fintype ι] [Fintype J] (ht : p ∉ T) (m : J → ι → ℕ) (a : J → T → ℕ) :
    AlgebraicIndependent ℚ̄ (fun k => localMon L p j F e T (m k) (a k)) ↔
      LinearIndependent ℚ (fun k => joint L T F e (0,m k) (a k)) :=
  local_rank L p j F e T logarithms ht m a

theorem local_linear_test [Fintype ι] (ht : p ∉ T) (m : J → ι → ℕ) (a : J → T → ℕ) :
    LinearIndependent ℚ̄ (fun k => localMon L p j F e T (m k) (a k)) ↔
      Function.Injective (fun k => joint L T F e (0,m k) (a k)) :=
  local_linear L p j F e T logarithms ht m a

omit [Algebra ℚ̄ ℂ_[p.val]] in
theorem nonzero_at_every_prime (K : Type) [Field K] [NumberField K] (h : Contains L K) :
    localReg L p j K h ≠ 0 := by
  let : Algebra ℚ̄ ℂ_[p.val] :=
    (IsAlgClosed.lift (R:=ℚ) (S:=ℚ̄) (M:=ℂ_[p.val])).toRingHom.toAlgebra
  exact local_nonzero L p j K h logarithms

omit [Algebra ℚ̄ ℂ_[p.val]] in
theorem rational_local_test [Fintype ι] :
    AlgebraicIndependent ℚ (fun i => localReg L p j (F i) (e i)) ↔
      LinearIndependent ℚ (fun i => counts L F e (plain i)) := by
  let : Algebra ℚ̄ ℂ_[p.val] :=
    (IsAlgClosed.lift (R:=ℚ) (S:=ℚ̄) (M:=ℂ_[p.val])).toRingHom.toAlgebra
  let : IsScalarTower ℚ ℚ̄ ℂ_[p.val] :=
    IsScalarTower.of_algebraMap_eq' (R:=ℚ) (S:=ℚ̄) (A:=ℂ_[p.val]) (Subsingleton.elim _ _)
  rw [← local_regulators L p j F e]
  exact ⟨fun h => h.extendScalars _,fun h => h.restrictScalars (algebraMap ℚ ℚ̄).injective⟩

omit [Algebra ℚ̄ ℂ_[p.val]] [NumberField L] in
theorem real_entry (K : Type) [Field K] (h : Contains L K)
    (u : (𝓞 K)ˣ) (w : InfinitePlace K) (hr : w.IsReal) :
    localEntry L p j K h u w = PadicComplex.log (j (into L K h w.embedding (u : K))) := by
  have hc : bar K w.embedding = w.embedding :=
    ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr)
  have hn : j (into L K h w.embedding (u : K)) ≠ 0 :=
    (map_ne_zero j).mpr ((map_ne_zero _).mpr (NumberField.Units.coe_ne_zero u))
  rw [localEntry,hr.mult_eq_one,sqUnit_eq,hc,map_mul,PadicComplex.log_mul hn hn]
  push_cast
  ring

omit [Algebra ℚ̄ ℂ_[p.val]] in
theorem exists_embedding : Nonempty (L →+* ℂ_[p.val]) :=
  ⟨(IsAlgClosed.lift (R:=ℚ) (S:=L) (M:=ℂ_[p.val])).toRingHom⟩

end RegulatorRelations.Result
end
