import GelfondSarnak.Transfer.WindowSubstitutionExpansion
import GelfondSarnak.Local.OriginalCellMeanSubstitution
import GelfondSarnak.Transfer.PolynomialGlobalScale
import GelfondSarnak.Local.BoundedWindowCellContraction
import GelfondSarnak.Transfer.OuterPowerSaving

/-! # Coefficient-weighted cell means on the original finite data measure

The data-only coefficient is bounded using its stated absolute mass. The
actual local contraction quantity is kept with its original positive
data masses, and no bound on an inner-variable-dependent amplitude is used.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Parameters Local Filter

/-- Paper: window:substitution, b:thm-window-transfer. A bounded
data-only coefficient costs its stated bound times the actual original
local cell contraction quantity, with amplitude identically one. -/
theorem window_data_coefficient_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count) (coefficient : Fin count → ℂ)
    {bound : ℝ} (hbound : 0 ≤ bound) (hcoefficient : ∀ i, ‖coefficient i‖ ≤ bound) :
    ‖∑ i, (data.mass i : ℂ) * coefficient i *
      originalCellInnerMean fixed epsilon N table (data.datum i)‖ ≤
      bound * originalCellContractionQuantity fixed epsilon N table data (fun _ => 1) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, bound * (data.mass i *
        ‖originalCellInnerMean fixed epsilon N table (data.datum i)‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (data.mass_nonneg i)]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcoefficient i) (data.mass_nonneg i))
        (norm_nonneg (originalCellInnerMean fixed epsilon N table (data.datum i)))
      convert h using 1 <;> ring
    _ = _ := by
      simp only [originalCellContractionQuantity, one_mul, Finset.mul_sum]

/-- Paper: window:substitution, b:thm-window-transfer. Bounds for
the actual uncoefficiented local cell quantities supply the exact finite
substitution mean, using only the fixed term and coefficient caps. -/
theorem windowSubstitutionMean_norm_le_of_cell_quantities
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount : ℕ} {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coefficientBound zeta retainedConstant bound : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant)
    (hcoefficient : 0 ≤ coefficientBound) (hbound : 0 ≤ bound)
    (hcell : ∀ term,
      originalCellContractionQuantity template.fixed (localEpsilon template.fixed)
        configuration.scale
        (fun j => family (localBaseRadix template.fixed (localEpsilon template.fixed)
          configuration.scale j.1.2.1) (substitution.assignment term j.1 j.2))
        configuration.data (fun _ => 1) ≤ bound) :
    ‖windowSubstitutionMean substitution‖ ≤ (termCap : ℝ) * coefficientBound * bound := by
  have h := windowSubstitutionMean_norm_le substitution
    (mul_nonneg hcoefficient hbound) ?_
  · convert h using 1 <;> ring
  · intro term
    apply (window_data_coefficient_bound template.fixed (localEpsilon template.fixed)
      configuration.scale
      (fun j => family (localBaseRadix template.fixed (localEpsilon template.fixed)
        configuration.scale j.1.2.1) (substitution.assignment term j.1 j.2))
      configuration.data (substitution.coefficient term) hcoefficient
      (windowSubstitution_coefficient_norm_le substitution term)).trans
    exact mul_le_mul_of_nonneg_left (hcell term) hcoefficient

/-- Paper: b:thm-window-transfer. The actual selected-radix
bound converts the bounded-cell local theorem to the ambient scale.
All tables and data are chosen after the positive constants and threshold. -/
theorem exists_window_cell_power_saving {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta)
    (hretainedConstant : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (table : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖table j v‖ ≤ 1) →
        WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
        originalCellContractionQuantity fixed (localEpsilon fixed) N table data
          (fun _ => 1) ≤ constant * N ^ (-gain) := by
  obtain ⟨gain, constant, hgain, hconstant, hlocal⟩ :=
    exists_original_cell_contraction_bounded fixed hs zeta retainedConstant
      hzeta hretainedConstant
  refine ⟨(localEpsilon fixed / 2) * gain, constant,
    mul_pos (div_pos (localEpsilon_pos fixed) (by norm_num)) hgain, hconstant, ?_⟩
  filter_upwards [hlocal, eventual_local_radix_bounds fixed,
    eventually_gt_atTop (0 : ℝ)] with N hlocal hradix hN
  intro grid table hbound htest count data hh
  have hQ : N ^ (localEpsilon fixed / 2) ≤
      (localRadix fixed (localEpsilon fixed) N : ℝ) :=
    (hradix.2 fixed.reference.2.1).1.trans (by
      exact_mod_cast localBaseRadix_le_selected fixed (localEpsilon fixed) N
        fixed.reference.2.1)
  have hpower : (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) ≤
      N ^ (-((localEpsilon fixed / 2) * gain)) := by
    simpa only [mul_one] using local_radix_powerSaving_le fixed hN hgain.le
      (show (0 : ℝ) ≤ 1 by norm_num) hQ
  exact (hlocal grid table hbound htest count data hh (fun _ => 1)
    (fun _ => by simp)).trans (mul_le_mul_of_nonneg_left hpower hconstant.le)

/-- Paper: window:substitution, b:thm-window-transfer. A fixed finite list of nonlinear original
templates gives one power bound for every actual translation source.
The constants and threshold precede all scales, boxes, twists, data and
translations. -/
theorem exists_window_translation_power_bound
    {q : ℕ} {input : AdmissibleInput} {positions : Finset ℕ}
    {twistDegree familyCount templateCount : ℕ}
    (templates : Fin templateCount → WindowTemplate q input positions twistDegree)
    (hdegree : ∀ i, 2 ≤ (templates i).shape.degree)
    (family : WindowCellFamily familyCount) (hfamily : family.Bounded)
    (parameters : WindowTransferParameters) :
    ∃ gain constant threshold : ℝ,
      0 < gain ∧ 0 < constant ∧ parameters.threshold ≤ threshold ∧
      ∀ X : ℝ, threshold ≤ X →
      ∀ (groups first second : ℕ) (twist : Polynomial ℝ) (source : ℂ),
        WindowTranslation templates family parameters X groups first second twist source →
          ‖source‖ ≤ constant * X ^ (-gain) := by
  have hchoice (i : Fin templateCount) := exists_window_cell_power_saving
    (templates i).fixed (hdegree i) parameters.retainedPower parameters.constant
    parameters.retainedPower_pos (zero_le_one.trans parameters.constant_ge_one)
  choose gainAt constantAt hgainAt hconstantAt hlocalAt using hchoice
  obtain ⟨localThreshold, hlocalThreshold⟩ :=
    eventually_atTop.mp (eventually_all.mpr hlocalAt)
  have hthreshold := (tendsto_rpow_atTop parameters.scalePower_pos).eventually
    (eventually_ge_atTop localThreshold)
  obtain ⟨outerThreshold, houterThreshold⟩ := eventually_atTop.mp hthreshold
  let gain := parameters.scalePower * finiteStageGain gainAt
  let localConstant := 1 + ∑ i, constantAt i
  let pieceConstant := (parameters.termCap : ℝ) * parameters.constant * localConstant
  let constant := (parameters.configurationCap : ℝ) * pieceConstant + parameters.constant
  let threshold := max parameters.threshold (max 1 outerThreshold)
  have hgain : 0 < gain :=
    mul_pos parameters.scalePower_pos (finiteStageGain_pos gainAt hgainAt)
  have hlocalConstant : 0 < localConstant := by
    have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hconstantAt i).le)
    dsimp only [localConstant]
    linarith
  have hpieceConstant : 0 ≤ pieceConstant :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans parameters.constant_ge_one)) hlocalConstant.le
  have hconstant : 0 < constant := by
    have hnonneg := mul_nonneg (Nat.cast_nonneg parameters.configurationCap) hpieceConstant
    dsimp only [constant]
    linarith [parameters.constant_ge_one]
  refine ⟨min gain parameters.errorPower, constant, threshold,
    lt_min hgain parameters.errorPower_pos, hconstant, le_max_left _ _, ?_⟩
  intro X hX groups first second twist source translation
  have hXone : 1 ≤ X := (le_max_left 1 outerThreshold).trans
    ((le_max_right parameters.threshold (max 1 outerThreshold)).trans hX)
  have hXpositive : 0 < X := zero_lt_one.trans_le hXone
  have hXouter : outerThreshold ≤ X := (le_max_right 1 outerThreshold).trans
    ((le_max_right parameters.threshold (max 1 outerThreshold)).trans hX)
  apply windowTranslation_norm_le translation hXone hpieceConstant
  intro piece
  let configuration := translation.configuration piece
  let substitution := translation.substitution piece
  let index := translation.templateIndex piece
  have hscale : localThreshold ≤ configuration.scale :=
    (houterThreshold X hXouter).trans configuration.scale_lower
  have hconstantIndex : constantAt index ≤ localConstant := by
    have hsingle := Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) => (hconstantAt i).le) (Finset.mem_univ index)
    dsimp only [localConstant]
    linarith
  have hgainIndex : gain ≤ parameters.scalePower * gainAt index :=
    mul_le_mul_of_nonneg_left (finiteStageGain_le gainAt index)
      parameters.scalePower_pos.le
  have hcell (term : Fin substitution.termCount) :
      originalCellContractionQuantity (templates index).fixed
        (localEpsilon (templates index).fixed) configuration.scale
        (fun j => family (localBaseRadix (templates index).fixed
          (localEpsilon (templates index).fixed) configuration.scale j.1.2.1)
          (substitution.assignment term j.1 j.2)) configuration.data (fun _ => 1) ≤
        localConstant * X ^ (-gain) := by
    have hlocal := hlocalThreshold configuration.scale hscale index configuration.grid
      (fun j => family (localBaseRadix (templates index).fixed
        (localEpsilon (templates index).fixed) configuration.scale j.1.2.1)
        (substitution.assignment term j.1 j.2))
      (fun j _ v hv => hfamily _ _ v hv) (substitution.retained term)
      configuration.count configuration.data configuration.tests
    have hinner : configuration.scale ^ (-gainAt index) ≤
        X ^ (-(parameters.scalePower * gainAt index)) := by
      simpa only [mul_one] using powerSaving_of_inner_lower hXpositive
        configuration.scale_lower (hgainAt index).le (show (0 : ℝ) ≤ 1 by norm_num)
    have hpower := hinner.trans (Real.rpow_le_rpow_of_exponent_le hXone
      (neg_le_neg hgainIndex))
    exact hlocal.trans (mul_le_mul hconstantIndex hpower
      (Real.rpow_nonneg (by linarith [configuration.scale_ge_two]) _) hlocalConstant.le)
  have hmean := windowSubstitutionMean_norm_le_of_cell_quantities substitution
    (zero_le_one.trans parameters.constant_ge_one)
    (mul_nonneg hlocalConstant.le (Real.rpow_nonneg hXpositive.le _)) hcell
  convert hmean using 1 <;> dsimp only [pieceConstant] <;> ring

end GelfondSarnak.Transfer
