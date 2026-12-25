module

public import GelfondSarnak.Transfer.PolynomialMergedPhase
public import GelfondSarnak.Foundation.CombinedDefects

@[expose] public section

/-! # The original global defect survives actual class-position merging

Distinct original bases and injective positions imply that a given exponent
occurs at most once in one actual class-position fiber. Consequently its
merged frequency is the original frequency, rather than a potentially
cancelling sum. The quantitative divisor estimate can then be applied to
the actual fiber selected by the original maximum defect.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:mb-class. Equal class-position keys and equal
exponents identify the original label. Distinctness of the original bases
and injectivity within each original position set are both used. -/
theorem originalMergeLabel_eq_of_key_exponent_eq {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (hinjective : ∀ a, Function.Injective (positions a))
    (root : Class → ℕ) (exponent : Fin data.bases.count → ℕ)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (first second : OriginalMergeLabel data)
    (hkey : originalMergeKey data classOf positions first =
      originalMergeKey data classOf positions second)
    (hexponent : exponent first.1 = exponent second.1) : first = second := by
  rcases first with ⟨a, j⟩
  rcases second with ⟨b, k⟩
  have hclass : classOf a = classOf b := congrArg Prod.fst hkey
  have hposition : positions a j = positions b k := congrArg Prod.snd hkey
  have hab : a = b := data.bases.distinct (by rw [hbase a, hbase b, hclass, hexponent])
  cases hab
  have hjk : j = k := hinjective a hposition
  cases hjk
  rfl

/-- Paper: b:mb-class, b:mb-blockidentity. The frequency at an
original exponent in its actual fiber is exactly the original frequency.
Frequencies at different bases never cancel merely because the bases merge. -/
theorem mergedOriginalFrequency_at_original {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (hinjective : ∀ a, Function.Injective (positions a)) (frequency : GlobalFrequency data)
    (root : Class → ℕ) (exponent : Fin data.bases.count → ℕ)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (label : OriginalMergeLabel data) :
    mergedOriginalFrequency data classOf positions frequency exponent
      (originalMergeKey data classOf positions label) (exponent label.1) =
        frequency label.1 label.2 := by
  unfold mergedOriginalFrequency
  apply Finset.sum_eq_single label
  · intro other hother hne
    have hfiber := (Finset.mem_filter.mp hother).1
    have hexponent := (Finset.mem_filter.mp hother).2
    have hkey := (Finset.mem_filter.mp hfiber).2
    exact False.elim (hne (originalMergeLabel_eq_of_key_exponent_eq data classOf
      positions hinjective root exponent hbase other label hkey hexponent))
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩))

/-- Paper: b:mb-blockidentity. The quantitative divisor bound
applies to the actual fiber weight and the original frequency at that label. -/
theorem original_defect_le_mergedOriginalWeight {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (hinjective : ∀ a, Function.Injective (positions a)) (frequency : GlobalFrequency data)
    (root period : Class → ℕ) (exponent : Fin data.bases.count → ℕ)
    (hroot : ∀ c, 2 ≤ root c) (hperiod : ∀ c, 0 < period c)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (hdivisor : ∀ a, exponent a ∈ (period (classOf a)).divisors)
    (label : OriginalMergeLabel data) :
    circleNorm (((data.bases.base label.1 : ℝ) - 1) * frequency label.1 label.2) ≤
      mergingConstant (root (classOf label.1)) (period (classOf label.1)) *
        digitDefect (root (classOf label.1) ^ period (classOf label.1))
          (mergedOriginalWeight data classOf positions frequency
            (originalMergeKey data classOf positions label)) := by
  have hfrequency := mergedOriginalFrequency_at_original data classOf positions
    hinjective frequency root exponent hbase label
  have hdefect := original_defect_le_combined
    (hroot (classOf label.1)) (hperiod (classOf label.1))
    (mergedOriginalFrequency data classOf positions frequency exponent
      (originalMergeKey data classOf positions label)) (hdivisor label.1)
  have hweight : mergedOriginalWeight data classOf positions frequency
      (originalMergeKey data classOf positions label) =
      combinedWeight (root (classOf label.1)) (period (classOf label.1))
        (mergedOriginalFrequency data classOf positions frequency exponent
          (originalMergeKey data classOf positions label)) := by
    funext digit
    exact mergedOriginalWeight_eq_combinedWeight data classOf positions frequency
      root period exponent hbase hdivisor (originalMergeKey data classOf positions label) digit
  rw [hfrequency] at hdefect
  rw [hweight]
  simpa only [originalMergeKey, hbase label.1, Nat.cast_pow] using hdefect

/-- Paper: b:digital-estimate, b:mb-class. The maximum in the unchanged
global target is attained at an actual original base-position label. -/
theorem globalDefect_attained_original (data : GlobalData) (frequency : GlobalFrequency data) :
    ∃ label : OriginalMergeLabel data,
      globalDefect data frequency =
        circleNorm (((data.bases.base label.1 : ℝ) - 1) * frequency label.1 label.2) := by
  let a : Fin data.bases.count := ⟨0, by have := data.bases.count_pos; omega⟩
  let j : Fin (data.positionCount a) := ⟨0, by have := data.positionCount_pos a; omega⟩
  let value : OriginalMergeLabel data → ℝ := fun label =>
    circleNorm (((data.bases.base label.1 : ℝ) - 1) * frequency label.1 label.2)
  obtain ⟨label, _, hmax⟩ :=
    (Finset.univ : Finset (OriginalMergeLabel data)).exists_max_image value
      ⟨⟨a, j⟩, Finset.mem_univ _⟩
  refine ⟨label, ?_⟩
  change sSup (Set.range value) = value label
  apply le_antisymm
  · apply csSup_le (show (Set.range value).Nonempty from ⟨value label, ⟨label, rfl⟩⟩)
    rintro x ⟨other, rfl⟩
    exact hmax other (Finset.mem_univ _)
  · exact le_csSup (Set.finite_range value).bddAbove ⟨label, rfl⟩

/-- Paper: b:mb-blockidentity. This common comparison constant
depends only on the fixed root and period families, before frequencies or positions. -/
def globalMergingConstant {Class : Type*} [Fintype Class]
    (root period : Class → ℕ) : ℝ :=
  1 + ∑ c, mergingConstant (root c) (period c)

/-- Paper: b:mb-blockidentity. The common constant is positive. -/
theorem globalMergingConstant_pos {Class : Type*} [Fintype Class]
    (root period : Class → ℕ) : 0 < globalMergingConstant root period := by
  have hsum : 0 ≤ ∑ c, mergingConstant (root c) (period c) := by
    apply Finset.sum_nonneg
    intro c _
    unfold mergingConstant
    positivity
  unfold globalMergingConstant
  linarith

/-- Paper: b:mb-blockidentity. Every class uses the same fixed
comparison constant, including the class selected after seeing the frequencies. -/
theorem mergingConstant_le_global {Class : Type*} [Fintype Class]
    (root period : Class → ℕ) (c : Class) :
    mergingConstant (root c) (period c) ≤ globalMergingConstant root period := by
  have hsingle : mergingConstant (root c) (period c) ≤
      ∑ d, mergingConstant (root d) (period d) := by
    apply Finset.single_le_sum (fun d _ => ?_) (Finset.mem_univ c)
    unfold mergingConstant
    positivity
  unfold globalMergingConstant
  linarith

/-- Paper: b:mb-class, b:mb-blockidentity, global:uniform. An actual
merged class-position fiber retains a uniform quadratic fraction of the
original global defect. The constant precedes all positions and frequencies;
the selected fiber belongs to the actual image and is never a dummy label. -/
theorem exists_actual_merged_carryDefect_bound {Class : Type*} [Fintype Class]
    (data : GlobalData) (classOf : Fin data.bases.count → Class)
    (root period : Class → ℕ) (exponent : Fin data.bases.count → ℕ)
    (hroot : ∀ c, 2 ≤ root c) (hperiod : ∀ c, 0 < period c)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (hdivisor : ∀ a, exponent a ∈ (period (classOf a)).divisors)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    (frequency : GlobalFrequency data) :
    ∃ key ∈ originalMergeKeys data classOf positions,
      4 * (globalDefect data frequency) ^ 2 ≤
        (globalMergingConstant root period) ^ 2 *
          carryDefect (root key.1 ^ period key.1)
            (mergedOriginalWeight data classOf positions frequency key) := by
  obtain ⟨label, hmax⟩ := globalDefect_attained_original data frequency
  let key := originalMergeKey data classOf positions label
  let D := digitDefect (root key.1 ^ period key.1)
    (mergedOriginalWeight data classOf positions frequency key)
  let C := globalMergingConstant root period
  have hD : 0 ≤ D := digitDefect_nonneg _ _
  have hglobal : 0 ≤ globalDefect data frequency := by rw [hmax]; exact circleNorm_nonneg _
  have hbound : globalDefect data frequency ≤ C * D := by
    rw [hmax]
    exact (original_defect_le_mergedOriginalWeight data classOf positions hinjective frequency
      root period exponent hroot hperiod hbase hdivisor label).trans
      (mul_le_mul_of_nonneg_right (mergingConstant_le_global root period (classOf label.1)) hD)
  refine ⟨key, originalMergeKey_mem data classOf positions label, ?_⟩
  calc
    4 * (globalDefect data frequency) ^ 2 ≤ 4 * (C * D) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hglobal hbound 2) (by norm_num)
    _ = C ^ 2 * (4 * D ^ 2) := by ring
    _ ≤ C ^ 2 * carryDefect (root key.1 ^ period key.1)
        (mergedOriginalWeight data classOf positions frequency key) :=
      mul_le_mul_of_nonneg_left (four_mul_sq_digitDefect_le_carryDefect _ _) (sq_nonneg C)

end GelfondSarnak.Transfer
