import Closed
import NormalizedRelationIdeal

/-!
Closed ideal equalities with one calibration chosen before all prime sets,
monomial families, algebraic scales and polynomials.
-/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical NumberField
open MvPolynomial

namespace RegulatorRelations.Result
open PrimeLog
local notation "ℚ̄" => algebraicClosure ℚ ℂ

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

/-- One positive rational calibration simultaneously identifies both the pure
binomial ideal in normalized coordinates and every algebraically scaled kernel. -/
theorem prime_relation_ideals :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧
      ∀ (T : Finset Nat.Primes) {J : Type} [Fintype J]
        (m : J → Exponents ι) (a : J → T → ℕ),
      (RingHom.ker (aeval (fun j => total T F (m j) (a j) /
        (normalizer r (m j) : ℂ))).toRingHom =
        Ideal.span {p : MvPolynomial J ℚ̄ | ∃ d b : J →₀ ℕ,
          relationRow L T F e m a d = relationRow L T F e m a b ∧
          p = monomial d 1 - monomial b 1}) ∧
      (∀ (u : J → ℚ̄), (∀ j, u j ≠ 0) →
        RingHom.ker (aeval (fun j => (u j : ℂ) * total T F (m j) (a j))).toRingHom =
          Ideal.span (RelationIdeal.binomials (relationRow L T F e m a)
            (relationWeight r m u))) := by
  obtain ⟨r, hr⟩ := common_normalization L F e
  refine ⟨r, hr.1, ?_⟩
  intro T J _ m a
  exact ⟨normalized_relation_ideal L T F e logarithms hr m a,
    fun u hu => relation_ideal L T F e logarithms hr m a u hu⟩

theorem prime_normalized_relation_ideal :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧
      ∀ (T : Finset Nat.Primes) {J : Type} [Fintype J]
        (m : J → Exponents ι) (a : J → T → ℕ),
      RingHom.ker (aeval (fun j => total T F (m j) (a j) /
        (normalizer r (m j) : ℂ))).toRingHom =
        Ideal.span {p : MvPolynomial J ℚ̄ | ∃ d b : J →₀ ℕ,
          relationRow L T F e m a d = relationRow L T F e m a b ∧
          p = monomial d 1 - monomial b 1} := by
  obtain ⟨r, hr, h⟩ := prime_relation_ideals L F e
  refine ⟨r, hr, ?_⟩
  intro T J _ m a
  exact (h T m a).1

theorem prime_relation_ideal :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧
      ∀ (T : Finset Nat.Primes) {J : Type} [Fintype J]
        (m : J → Exponents ι) (a : J → T → ℕ)
        (u : J → ℚ̄), (∀ j, u j ≠ 0) →
      RingHom.ker (aeval (fun j => (u j : ℂ) * total T F (m j) (a j))).toRingHom =
        Ideal.span (RelationIdeal.binomials (relationRow L T F e m a)
          (relationWeight r m u)) := by
  obtain ⟨r, hr, h⟩ := prime_relation_ideals L F e
  refine ⟨r, hr, ?_⟩
  intro T J _ m a u hu
  exact (h T m a).2 u hu

end RegulatorRelations.Result
