module

public import GelfondSarnak.Transfer.PolynomialMergedDefect
public import GelfondSarnak.Transfer.PolynomialMergedProfiles

@[expose] public section

/-! # The actual selected merged reference controls the global frequency defect

The arithmetic defect bound is read at the exact dependent enumeration,
and the resulting power comparison has a constant fixed before positions
or frequencies.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:digital-estimate. The unchanged original maximum defect
lies in the usual unit-circle range. -/
theorem globalDefect_bounds (data : GlobalData) (frequency : GlobalFrequency data) :
    0 ≤ globalDefect data frequency ∧ globalDefect data frequency ≤ 1 / 2 := by
  obtain ⟨label, hlabel⟩ := globalDefect_attained_original data frequency
  rw [hlabel]
  exact ⟨circleNorm_nonneg _, circleNorm_le_half _⟩

/-- Paper: b:digital-estimate. The original quadratic defect has the
uniform bound used to absorb frequency-independent errors. -/
theorem globalDefect_sq_le_quarter (data : GlobalData) (frequency : GlobalFrequency data) :
    (globalDefect data frequency) ^ 2 ≤ 1 / 4 := by
  have h := globalDefect_bounds data frequency
  have hsquare := pow_le_pow_left₀ h.1 h.2 2
  norm_num at hsquare ⊢
  exact hsquare

/-- The fixed comparison loss in the global quadratic frequency exponent. -/
def mergedGlobalGain {Class : Type*} [Fintype Class]
    (root period : Class → ℕ) (gain : ℝ) : ℝ :=
  4 * gain / (globalMergingConstant root period) ^ 2

/-- Paper: b:mb-blockidentity, b:digital-estimate. A positive local
carry-defect gain gives a positive fixed global quadratic-defect gain. -/
theorem mergedGlobalGain_pos {Class : Type*} [Fintype Class]
    (root period : Class → ℕ) {gain : ℝ} (hgain : 0 < gain) :
    0 < mergedGlobalGain root period gain := by
  have hconstant := globalMergingConstant_pos root period
  unfold mergedGlobalGain
  positivity

/-- Paper: b:mb-class, b:mb-blockidentity, b:digital-estimate. The
arithmetically selected fiber is an actual label of the genuine merged
configuration. The selected profile is the actual one, without padding. -/
theorem exists_actual_merged_reference_carryDefect_bound
    (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf)
    (root period : Fin classBases.count → ℕ) (exponent : Fin data.bases.count → ℕ)
    (hroot : ∀ c, 2 ≤ root c) (hperiod : ∀ c, 0 < period c)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (hdivisor : ∀ a, exponent a ∈ (period (classOf a)).divisors)
    (hradix : ∀ c, classBases.base c = root c ^ period c)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    (frequency : GlobalFrequency data) :
    ∃ label : OriginalMergeLabel (mergedProfileGlobalData data classBases
        (actualMergedProfile data classOf hclass positions)),
      4 * (globalDefect data frequency) ^ 2 ≤
        (globalMergingConstant root period) ^ 2 *
          carryDefect (classBases.base label.1)
            (mergedGlobalDigitWeight data classBases classOf hclass positions frequency
              label.1 label.2) := by
  obtain ⟨key, hkey, hbound⟩ := exists_actual_merged_carryDefect_bound data classOf
    root period exponent hroot hperiod hbase hdivisor positions hinjective frequency
  let label := (mergedEnumerationEquiv data classOf positions).symm ⟨key, hkey⟩
  have hlabel : (label.1, mergedClassPosition data classOf positions label.1 label.2) = key :=
    congrArg Subtype.val ((mergedEnumerationEquiv data classOf positions).apply_symm_apply
      ⟨key, hkey⟩)
  refine ⟨label, ?_⟩
  change 4 * (globalDefect data frequency) ^ 2 ≤
    (globalMergingConstant root period) ^ 2 *
      carryDefect (classBases.base label.1)
        (mergedOriginalWeight data classOf positions frequency
          (label.1, mergedClassPosition data classOf positions label.1 label.2))
  rw [hradix label.1]
  rw [← hlabel] at hbound
  exact hbound

/-- Paper: b:mb-blockidentity, b:digital-estimate. A proved selected
carry-defect lower bound converts its power saving to the unchanged
quadratic global defect on every original scale at least one. -/
theorem carryDefect_power_le_globalDefect_power {Class : Type*} [Fintype Class]
    (data : GlobalData) (frequency : GlobalFrequency data)
    (root period : Class → ℕ) {X gain defect : ℝ}
    (hX : 1 ≤ X) (hgain : 0 ≤ gain)
    (hbound : 4 * (globalDefect data frequency) ^ 2 ≤
      (globalMergingConstant root period) ^ 2 * defect) :
    X ^ (-gain * defect) ≤
      X ^ (-mergedGlobalGain root period gain * (globalDefect data frequency) ^ 2) := by
  have hconstant := globalMergingConstant_pos root period
  have hsquare : 0 < (globalMergingConstant root period) ^ 2 := by positivity
  have hratio : 4 * (globalDefect data frequency) ^ 2 /
      (globalMergingConstant root period) ^ 2 ≤ defect := by
    apply (div_le_iff₀ hsquare).mpr
    simpa only [mul_comm] using hbound
  have hscaled := mul_le_mul_of_nonneg_left hratio hgain
  have hexponent : mergedGlobalGain root period gain * (globalDefect data frequency) ^ 2 ≤
      gain * defect := by
    calc
      _ = gain * (4 * (globalDefect data frequency) ^ 2 /
          (globalMergingConstant root period) ^ 2) := by
        unfold mergedGlobalGain
        ring
      _ ≤ gain * defect := hscaled
  apply Real.rpow_le_rpow_of_exponent_le hX
  linarith

/-- Paper: b:mb-class, b:mb-blockidentity, b:digital-estimate. One actual
reference chosen from the finite profile family controls every subsequent
nonnegative gain and every original scale. No frequency-specific constant
or threshold is introduced by this selection. -/
theorem exists_actual_merged_reference_power_control
    (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf)
    (root period : Fin classBases.count → ℕ) (exponent : Fin data.bases.count → ℕ)
    (hroot : ∀ c, 2 ≤ root c) (hperiod : ∀ c, 0 < period c)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (hdivisor : ∀ a, exponent a ∈ (period (classOf a)).divisors)
    (hradix : ∀ c, classBases.base c = root c ^ period c)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    (frequency : GlobalFrequency data) :
    ∃ label : OriginalMergeLabel (mergedProfileGlobalData data classBases
        (actualMergedProfile data classOf hclass positions)),
      ∀ gain : ℝ, 0 ≤ gain → ∀ X : ℝ, 1 ≤ X →
        X ^ (-gain * carryDefect (classBases.base label.1)
          (mergedGlobalDigitWeight data classBases classOf hclass positions frequency
            label.1 label.2)) ≤
        X ^ (-mergedGlobalGain root period gain * (globalDefect data frequency) ^ 2) := by
  obtain ⟨label, hbound⟩ := exists_actual_merged_reference_carryDefect_bound data classBases
    classOf hclass root period exponent hroot hperiod hbase hdivisor hradix
    positions hinjective frequency
  exact ⟨label, fun _ hgain _ hX =>
    carryDefect_power_le_globalDefect_power data frequency root period hX hgain hbound⟩

end GelfondSarnak.Transfer
