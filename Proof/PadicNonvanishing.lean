import LocalLogs

/-!
# Local nonvanishing with only the p-adic logarithm input

This supplements the original regulator project.  It removes the unnecessary
complex-logarithm input from its local nonvanishing proof.  The polynomial
graph needs injectivity of only the local coordinate projection for this
direction.  ChatGPT wrote this proof under Willy Nilsson's direction.

Compilation and fresh replay status are recorded in the accompanying evidence.
The source file alone does not establish a successful verification run.
-/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField Classical
attribute [local instance 2000] Valued.completable

namespace RegulatorRelations.LocalLogs
open PrimeLog
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable (p : Nat.Primes) [Fact p.val.Prime] (j : L →+* ℂ_[p.val])
local instance (priority := 2000) : SMul ℚ ℂ_[p.val] := Algebra.toSMul
variable [Algebra ℚ̄ ℂ_[p.val]]

/-- Parameterize the exact local input so the dependency boundary is visible
in the theorem type, rather than only in a closed proof term. -/
theorem padic_basis_of_independence
    (hi : OAI.NumberTheory.Transcendence.PadicLogarithms.Independence)
    {B : Set ℝ} (hb : B ⊆ clean L p)
    (hli : LinearIndependent ℚ ((↑) : B → ℝ)) :
    AlgebraicIndependent ℚ̄ (fun x : B => toLocal L p j x) := by
  apply OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.base hi
  · intro x
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom
      (algebraMap ℚ̄ ℂ_[p.val]).toRatAlgHom
  · intro x
    let a := positive L ⟨x.val,(hb x.property).1⟩
    exact ⟨j a, (map_ne_zero j).mpr (positive_ne L _),
      (IsAlgebraic.of_finite ℚ a).algHom j.toRatAlgHom,
      (toLocal_spec L p j x.val a rfl).symm⟩
  · exact map_basis L p j hb hli

/-- Only the local projection is required to be injective. -/
theorem linked_from_padic
    (hi : OAI.NumberTheory.Transcendence.PadicLogarithms.Independence) :
    ∃ S : Subalgebra ℚ̄ (ℂ × ℂ_[p.val]),
      (∀ x : ℝ, x ∈ clean L p → ((x : ℂ), toLocal L p j x) ∈ S) ∧
      (∀ x y, (x,y) ∈ S → y = 0 → x = 0) := by
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℚ (clean L p)
  let X := fun b : B => (b.val : ℂ)
  let Y := fun b : B => toLocal L p j b.val
  have hb : AlgebraicIndependent ℚ̄ Y := padic_basis_of_independence L p j hi hB hli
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
  · rintro x y ⟨q,hq⟩ hy0
    have hx : MvPolynomial.aeval X q = x := congrArg Prod.fst hq
    have hy : MvPolynomial.aeval Y q = y := congrArg Prod.snd hq
    have hq0 : q = 0 :=
      (map_eq_zero_iff _ (show Function.Injective _ from hb)).mp (hy.trans hy0)
    rw [hq0, map_zero] at hx
    exact hx.symm

variable (K : Type) [Field K] [NumberField K] (h : Contains L K)

/-- Nonvanishing follows from local algebraic independence and Dirichlet's theorem. -/
theorem local_nonzero_padic
    (hi : OAI.NumberTheory.Transcendence.PadicLogarithms.Independence) :
    localReg L p j K h ≠ 0 := by
  obtain ⟨R,hr,hz⟩ := linked_from_padic L p j hi
  intro hn
  have hreal : (regulator K : ℂ) = 0 :=
    hz _ _ (reg_mem L p j K h R hr) hn
  exact (Complex.ofReal_ne_zero.mpr (regulator_ne_zero K)) hreal

end RegulatorRelations.LocalLogs

namespace RegulatorRelations.Result
open LocalLogs
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable (p : Nat.Primes) [Fact p.val.Prime] (j : L →+* ℂ_[p.val])
local instance (priority := 2000) : SMul ℚ ℂ_[p.val] := Algebra.toSMul

/-- This declaration has neither a complex-logarithm hypothesis nor an input
embedding of the algebraic coefficient field. -/
theorem nonzero_at_every_prime_padic (K : Type) [Field K] [NumberField K]
    (h : Contains L K) : localReg L p j K h ≠ 0 := by
  let : Algebra ℚ̄ ℂ_[p.val] :=
    (IsAlgClosed.lift (R:=ℚ) (S:=ℚ̄) (M:=ℂ_[p.val])).toRingHom.toAlgebra
  exact local_nonzero_padic L p j K h
    OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms

end RegulatorRelations.Result
end
