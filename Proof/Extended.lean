import Closed
import ResiduePairs
import Prices

/-!
# Closed tests with rational prime logarithms

Willy Nilsson directed the project. ChatGPT/Codex did the technical work.
The logarithm theorem used here is the imported solution, not a local hypothesis.
-/
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
namespace RegulatorRelations.Result
open PrimeLog
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L] (S : Finset Nat.Primes)
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

theorem with_primes [Fintype J] (m : J → Exponents ι)
    (a : J → S → ℕ) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * total S F (m j) (a j)) ↔
      LinearIndependent ℚ (fun j => joint L S F e (m j) (a j)) :=
  multiplied_rank L S F e logarithms m a u hu

theorem prime_linear (m : J → Exponents ι)
    (a : J → S → ℕ) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    LinearIndependent ℚ̄ (fun j => (u j : ℂ) * total S F (m j) (a j)) ↔
      Function.Injective (fun j => joint L S F e (m j) (a j)) :=
  multiplied_linear L S F e logarithms m a u hu

theorem prime_polynomial :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧ ∀ (T : Finset Nat.Primes) {J : Type} [Fintype J]
      (m : J → Exponents ι) (a : J → T → ℕ) (u : J → ℚ̄) (p : MvPolynomial J ℚ̄),
    MvPolynomial.aeval (fun j => (u j : ℂ) * total T F (m j) (a j)) p = 0 ↔
      ∀ b ∈ p.support, ∑ d ∈ p.support with
        joint L T F e (combine m d) (combineP T a d) =
          joint L T F e (combine m b) (combineP T a b),
        (((p.coeff d : ℚ̄) : ℂ) * ∏ j, (u j : ℂ) ^ d j) * (normalizer r (combine m d) : ℂ) = 0 := by
  obtain ⟨r, hr⟩ := common_normalization L F e
  refine ⟨r, hr.1, ?_⟩
  intro T J _ m a u p
  exact joint_polynomial L T F e logarithms hr m a u p

theorem distinguished_prime (m : Bool → Exponents ι)
    (a : Bool → S → ℕ) (u : Bool → ℚ̄) (hu : ∀ j, u j ≠ 0)
    (p : S) (hp : ∀ j, a j p = 1) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * total S F (m j) (a j)) ↔
      ¬ (counts L F e (m false) = counts L F e (m true) ∧ a false = a true) :=
  one_prime L S F e logarithms m a u hu p hp

open Permutations
variable (B : Bool → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  (d : ∀ i, Contains L (B i))

theorem residue_pair [Normal ℚ L] (hn : ∀ i, 1 < Module.finrank ℚ (B i)) :
    AlgebraicIndependent ℚ̄ (fun i => (dedekindZeta_residue (B i) : ℂ)) ↔
      counts L B d (residueRow B false) ≠ counts L B d (residueRow B true) :=
  residue_pair_test L B d hn logarithms

include d in
theorem pair_linear (hn : ∀ i, 1 < Module.finrank ℚ (B i)) [Normal ℚ L] :
    AlgebraicIndependent ℚ̄ (fun i => (dedekindZeta_residue (B i) : ℂ)) ↔
      LinearIndependent ℚ̄ (fun i => (dedekindZeta_residue (B i) : ℂ)) :=
  (residue_pair L B d hn).trans (residue_linear L B d logarithms).symm

end RegulatorRelations.Result
end
