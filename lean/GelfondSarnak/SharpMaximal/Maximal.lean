import GelfondSarnak.SharpMaximal.Statements
import GelfondSarnak.SpectralGap.WordMoments

/-!
# The maximal functions with all interval origins

Paper: e:maximal-second-sharp ("The maximum in the definition of `A_{H,l}` includes all orbit
points, interval origins, and one-bounded tables of width `l` before integration") and
eq:main-word-maximum. The maximal functions `maximalIntervalSumTwo`, `maximalIntervalSumOne` are
suprema of a set of reals bounded by `H` (so `sSup` is a genuine least upper bound), they are
continuous in the frequency, and they dominate the maximal functions with origin `0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SharpMaximal

open MeasureTheory
open GelfondSarnak.Spectral

variable {d b : ℕ}

/-- The coefficient sequences of the two-sided system with all interval origins. -/
def chIntervalFamilyTwo (σ : Substitution (Fin d)) (π : WordOutput d b) (l : ℕ) :
    Set (ℕ → ℂ) :=
  {c | ∃ x ∈ outputSpaceTwo σ π, ∃ a : ℤ, ∃ F : (Fin l → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) ∧
    c = woCoeffTwo x a l F}

/-- The coefficient sequences of the one-sided system with all interval origins. -/
def chIntervalFamilyOne (σ : Substitution (Fin d)) (π : WordOutput d b) (l : ℕ) :
    Set (ℕ → ℂ) :=
  {c | ∃ x ∈ outputSpaceOne σ π, ∃ a : ℕ, ∃ F : (Fin l → Fin b) → ℂ, (∀ w, ‖F w‖ ≤ 1) ∧
    c = woCoeffOne x a l F}

theorem chIntervalFamilyTwo_admissible {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ} :
    ∀ c ∈ chIntervalFamilyTwo σ π l, WoAdmissible (outputLanguage σ π) l c := by
  rintro c ⟨x, hx, a, F, hF, rfl⟩
  exact woCoeffTwo_admissible hx a hF

theorem chIntervalFamilyOne_admissible {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ} :
    ∀ c ∈ chIntervalFamilyOne σ π l, WoAdmissible (outputLanguage σ π) l c := by
  rintro c ⟨x, hx, a, F, hF, rfl⟩
  exact woCoeffOne_admissible hx a hF

theorem maximalIntervalSumTwo_eq (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ) :
    maximalIntervalSumTwo σ π H l = woMax (chIntervalFamilyTwo σ π l) H := by
  funext t
  unfold maximalIntervalSumTwo woMax
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, a, F, hF, rfl⟩
    exact ⟨_, ⟨x, hx, a, F, hF, rfl⟩, norm_cylinderSumTwo _ _ _ _ _ _⟩
  · rintro ⟨_, ⟨x, hx, a, F, hF, rfl⟩, rfl⟩
    exact ⟨x, hx, a, F, hF, (norm_cylinderSumTwo _ _ _ _ _ _).symm⟩

theorem maximalIntervalSumOne_eq (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ) :
    maximalIntervalSumOne σ π H l = woMax (chIntervalFamilyOne σ π l) H := by
  funext t
  unfold maximalIntervalSumOne woMax
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, a, F, hF, rfl⟩
    exact ⟨_, ⟨x, hx, a, F, hF, rfl⟩, norm_cylinderSumOne _ _ _ _ _ _⟩
  · rintro ⟨_, ⟨x, hx, a, F, hF, rfl⟩, rfl⟩
    exact ⟨x, hx, a, F, hF, (norm_cylinderSumOne _ _ _ _ _ _).symm⟩

/-- The supremum of a family of one-bounded coefficient sequences is at most the length. -/
theorem woMax_le_length {S : Set (ℕ → ℂ)} (hS : ∀ c ∈ S, ∀ j, ‖c j‖ ≤ 1) (H : ℕ)
    (t : FrequencyCircle) : woMax S H t ≤ H :=
  woMax_le (Nat.cast_nonneg H) fun c hc => wo_norm_sum_le (Circle.norm_coe _) c (hS c hc) H

/-- The set in the definition of `maximalIntervalSumTwo` is bounded by `H`. -/
theorem bddAbove_maximalIntervalSumTwo (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) :
    BddAbove {r | ∃ x ∈ outputSpaceTwo σ π, ∃ a : ℤ, ∃ F : (Fin l → Fin b) → ℂ,
      (∀ w, ‖F w‖ ≤ 1) ∧ r = ‖cylinderSumTwo x a H l F t‖} := by
  refine ⟨H, ?_⟩
  rintro r ⟨x, hx, a, F, hF, rfl⟩
  rw [norm_cylinderSumTwo]
  exact wo_norm_sum_le (Circle.norm_coe _) _ (fun j => hF _) H

/-- The set in the definition of `maximalIntervalSumOne` is bounded by `H`. -/
theorem bddAbove_maximalIntervalSumOne (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) :
    BddAbove {r | ∃ x ∈ outputSpaceOne σ π, ∃ a : ℕ, ∃ F : (Fin l → Fin b) → ℂ,
      (∀ w, ‖F w‖ ≤ 1) ∧ r = ‖cylinderSumOne x a H l F t‖} := by
  refine ⟨H, ?_⟩
  rintro r ⟨x, hx, a, F, hF, rfl⟩
  rw [norm_cylinderSumOne]
  exact wo_norm_sum_le (Circle.norm_coe _) _ (fun j => hF _) H

theorem chIntervalFamilyTwo_bound {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ} :
    ∀ c ∈ chIntervalFamilyTwo σ π l, ∀ j, ‖c j‖ ≤ 1 := fun c hc =>
  (chIntervalFamilyTwo_admissible c hc).1

theorem chIntervalFamilyOne_bound {σ : Substitution (Fin d)} {π : WordOutput d b} {l : ℕ} :
    ∀ c ∈ chIntervalFamilyOne σ π l, ∀ j, ‖c j‖ ≤ 1 := fun c hc =>
  (chIntervalFamilyOne_admissible c hc).1

theorem maximalIntervalSumTwo_le (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ)
    (t : FrequencyCircle) : maximalIntervalSumTwo σ π H l t ≤ H := by
  rw [maximalIntervalSumTwo_eq]
  exact woMax_le_length chIntervalFamilyTwo_bound H t

theorem maximalIntervalSumOne_le (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ)
    (t : FrequencyCircle) : maximalIntervalSumOne σ π H l t ≤ H := by
  rw [maximalIntervalSumOne_eq]
  exact woMax_le_length chIntervalFamilyOne_bound H t

theorem maximalIntervalSumTwo_nonneg (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ)
    (t : FrequencyCircle) : 0 ≤ maximalIntervalSumTwo σ π H l t := by
  rw [maximalIntervalSumTwo_eq]
  exact woMax_nonneg _ H t

theorem maximalIntervalSumOne_nonneg (σ : Substitution (Fin d)) (π : WordOutput d b) (H l : ℕ)
    (t : FrequencyCircle) : 0 ≤ maximalIntervalSumOne σ π H l t := by
  rw [maximalIntervalSumOne_eq]
  exact woMax_nonneg _ H t

/-- Every interval sum is at most the maximal function. -/
theorem norm_cylinderSumTwo_le_maximal {σ : Substitution (Fin d)} {π : WordOutput d b}
    {x : ℤ → Fin b} (hx : x ∈ outputSpaceTwo σ π) (a : ℤ) {H l : ℕ}
    {F : (Fin l → Fin b) → ℂ} (hF : ∀ w, ‖F w‖ ≤ 1) (t : FrequencyCircle) :
    ‖cylinderSumTwo x a H l F t‖ ≤ maximalIntervalSumTwo σ π H l t :=
  le_csSup (bddAbove_maximalIntervalSumTwo σ π H l t) ⟨x, hx, a, F, hF, rfl⟩

/-- Every interval sum is at most the maximal function. -/
theorem norm_cylinderSumOne_le_maximal {σ : Substitution (Fin d)} {π : WordOutput d b}
    {x : ℕ → Fin b} (hx : x ∈ outputSpaceOne σ π) (a : ℕ) {H l : ℕ}
    {F : (Fin l → Fin b) → ℂ} (hF : ∀ w, ‖F w‖ ≤ 1) (t : FrequencyCircle) :
    ‖cylinderSumOne x a H l F t‖ ≤ maximalIntervalSumOne σ π H l t :=
  le_csSup (bddAbove_maximalIntervalSumOne σ π H l t) ⟨x, hx, a, F, hF, rfl⟩

theorem continuous_maximalIntervalSumTwo (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) : Continuous (maximalIntervalSumTwo σ π H l) := by
  rw [maximalIntervalSumTwo_eq]
  exact continuous_woMax chIntervalFamilyTwo_bound H

theorem continuous_maximalIntervalSumOne (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) : Continuous (maximalIntervalSumOne σ π H l) := by
  rw [maximalIntervalSumOne_eq]
  exact continuous_woMax chIntervalFamilyOne_bound H

theorem continuous_maximalWordSumTwo' (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) : Continuous (maximalWordSumTwo σ π H l) := by
  rw [maximalWordSumTwo_eq]
  exact continuous_woMax (fun c hc => (woFamilyTwo_admissible c hc).1) H

theorem continuous_maximalWordSumOne' (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) : Continuous (maximalWordSumOne σ π H l) := by
  rw [maximalWordSumOne_eq]
  exact continuous_woMax (fun c hc => (woFamilyOne_admissible c hc).1) H

/-- The maximal function with origin `0` is at most the one with all origins. -/
theorem maximalWordSumTwo_le_interval (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) :
    maximalWordSumTwo σ π H l t ≤ maximalIntervalSumTwo σ π H l t := by
  rw [maximalWordSumTwo_eq]
  refine woMax_le (maximalIntervalSumTwo_nonneg σ π H l t) ?_
  rintro c ⟨x, hx, F, hF, rfl⟩
  rw [← norm_cylinderSumTwo]
  exact norm_cylinderSumTwo_le_maximal hx 0 hF t

/-- The maximal function with origin `0` is at most the one with all origins. -/
theorem maximalWordSumOne_le_interval (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) :
    maximalWordSumOne σ π H l t ≤ maximalIntervalSumOne σ π H l t := by
  rw [maximalWordSumOne_eq]
  refine woMax_le (maximalIntervalSumOne_nonneg σ π H l t) ?_
  rintro c ⟨x, hx, F, hF, rfl⟩
  rw [← norm_cylinderSumOne]
  exact norm_cylinderSumOne_le_maximal hx 0 hF t

end GelfondSarnak.SharpMaximal
