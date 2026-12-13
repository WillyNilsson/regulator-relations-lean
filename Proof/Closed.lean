import Scaled
import Fields
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

/-!
# Fixed point tests for regulators and residues

Willy Nilsson directed this work. ChatGPT/Codex did the technical research
and formalization. The logarithm input below is the solution theorem of
OpenAI's December 2026 accompanying Lean development, at universe zero.
No comparator challenge or extra assumption is imported.
-/

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology
open scoped Classical NumberField
namespace RegulatorRelations.Result
local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem logarithms : LogarithmTheorem :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0}

variable (L : IntermediateField ℚ ℂ) [NumberField L]
variable {ι J : Type} [Fintype ι] (F : ι → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (e : ∀ i, Contains L (F i))

theorem ratios (m n : Exponents ι) :
    (∃ z : ℚ̄, (mon F m : ℂ) = (z : ℂ) * (mon F n : ℂ)) ↔ counts L F e m = counts L F e n :=
  quotient_test L F e logarithms m n

theorem algebraic_iff_rational (m n : Exponents ι) :
    (∃ z : ℚ̄, (mon F m : ℂ) = (z : ℂ) * (mon F n : ℂ)) ↔
    (∃ r : ℚ, mon F m = (r : ℝ) * mon F n) := by
  constructor
  · intro hm
    obtain ⟨E, ⟨_⟩, hE⟩ := commonField F
    exact quotient_rational E F hE ((ratios E F hE m n).mp hm)
  · rintro ⟨r, hr⟩
    exact ⟨r, by simp [hr]⟩

theorem independent (m : J → Exponents ι) :
    LinearIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔ distinctRatios F m :=
  monomial_independence F logarithms m

theorem linear (m : J → Exponents ι) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    LinearIndependent ℚ̄ (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) ↔
      Function.Injective (fun j => counts L F e (m j)) :=
  scaled_linear L F e logarithms m u hu

theorem rank [Fintype J] (m : J → Exponents ι) (u : J → ℚ̄) (hu : ∀ j, u j ≠ 0) :
    AlgebraicIndependent ℚ̄ (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) ↔
      LinearIndependent ℚ (fun j => counts L F e (m j)) :=
  scaled_rank L F e logarithms m u hu

theorem algebraic [Fintype J] (m : J → Exponents ι) :
    AlgebraicIndependent ℚ̄ (fun j => (mon F (m j) : ℂ)) ↔ distinctRatios F (combine m) :=
  algebraic_ratios F logarithms m

theorem regulators :
    AlgebraicIndependent ℚ̄ (fun i => (regulator (F i) : ℂ)) ↔
      LinearIndependent ℚ (fun i => counts L F e (plain i)) := by
  simpa only [vector_counts] using regulator_rank L F e logarithms

theorem residues :
    AlgebraicIndependent ℚ̄ (fun i => (dedekindZeta_residue (F i) : ℂ)) ↔
      LinearIndependent ℚ (fun i => counts L F e (residueRow F i)) := by
  simpa only [vector_counts] using residue_rank L F e logarithms

theorem residue_from_limit (v : ι → ℂ)
    (hv : ∀ i, Tendsto (fun s : ℝ => (s-1)*dedekindZeta (F i) s)
      (𝓝[>] 1) (𝓝 (v i))) :
    AlgebraicIndependent ℚ̄ v ↔ LinearIndependent ℚ
      (fun i => counts L F e (residueRow F i)) :=
  residue_limits L F e logarithms v hv

theorem polynomial :
    ∃ r : ι → ℚ, (∀ i, 0 < r i) ∧ ∀ {J : Type} [Fintype J]
      (m : J → Exponents ι) (u : J → ℚ̄) (p : MvPolynomial J ℚ̄),
    MvPolynomial.aeval (fun j => (u j : ℂ) * (mon F (m j) : ℂ)) p = 0 ↔
      ∀ a ∈ p.support, ∑ d ∈ p.support with
        counts L F e (combine m d) = counts L F e (combine m a),
        (((p.coeff d : ℚ̄) : ℂ) * ∏ j, (u j : ℂ) ^ d j) * (normalizer r (combine m d) : ℂ) = 0 :=
  scaled_polynomial L F e logarithms

open Permutations

variable [Normal ℚ L]

/-- In a family of fields each having a real embedding, ordinary permutation
characters minus the trivial character already give the answer. -/
theorem real_family (hr : ∀ i, ∃ φ : F i →+* ℂ, ComplexEmbedding.IsReal φ) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (NumberField.Units.regulator (F i) : ℂ)) ↔
      LinearIndependent ℚ (augmentation L F e) :=
  character_rank L F e hr logarithms

/-- Two fields of degree at least two with a real embedding each, indexed by Bool. -/
theorem real_pair (B : Bool → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)]
    (d : ∀ i, Contains L (B i))
    (hr : ∀ i, ∃ φ : B i →+* ℂ, ComplexEmbedding.IsReal φ)
    (hn : ∀ i, 1 < Module.finrank ℚ (B i)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (NumberField.Units.regulator (B i) : ℂ)) ↔
      Permutations.character L (B false) (d false) ≠ Permutations.character L (B true) (d true) :=
  pair_test L B d hr hn logarithms

end RegulatorRelations.Result
end
