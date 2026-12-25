import GelfondSarnak.Transfer.WindowLocalSourceBoundsAllDegrees

/-!
# Multi-base window translations with cell tables

Paper: `appendices/integer-automata.tex`, Lemma `b:z1-cells` and §`b:comparison-reduction`;
the window transfer `b:thm-window-transfer`.

The shared target `Targets.WindowTemplate` has `one_base : shape.baseCount = 1`. The local
machinery (`Targets.LocalShape`, `LocalFixed`, `LocalGrid`, `LocalData`, `LocalHypotheses`) and
the local cell theorem `Transfer.exists_window_cell_power_saving_all_degrees` are multi-base.
This file packages a verified local configuration of an arbitrary shape (`CmpConfiguration`),
an exact finite cell expansion on it with one cell table per term (`CmpSubstitution`), and a
bounded number of such pieces approximating a source scalar (`CmpTranslation`).

The theorem `cmp_translation_power_bound` is the local stage of `b:z1-cells` together with the
bookkeeping of `b:thm-window-transfer`: for a fixed finite list of templates, every source that
admits a translation has a power saving, uniformly in the scale, the data, the tables and the
coefficients. The analytic hypothesis on the cells is the retained random-offset test
`Targets.WindowRetainedTest` of every term (for centred automatic entries it is Lemma
`b:finite-window`, for active scalar characters Lemma `b:lem-randomoffsets`); it is a field of
`CmpSubstitution`, so it has to be proved when a substitution is constructed.

Compared with `Targets.WindowSubstitution` the cell tables are given directly per term instead of
through a radix-indexed finite family; boundedness is required on every window. No model
equation is part of the structure: that the pieces approximate the source is expressed by
`exact_expansion` and `translation_error`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Parameters Local Transfer

/-- A fixed local configuration type: a (multi-base) shape and its fixed parameters. -/
structure CmpTemplate where
  shape : LocalShape
  fixed : LocalFixed shape

/-- A verified local configuration at one scale of an arbitrary shape: scale, grid, positive
data and all four local tests. -/
structure CmpConfiguration (template : CmpTemplate) (X scalePower : ℝ) where
  scale : ℝ
  scale_ge_two : 2 ≤ scale
  scale_lower : X ^ scalePower ≤ scale
  grid : LocalGrid template.fixed (localEpsilon template.fixed) scale
  count : ℕ
  data : LocalData template.shape count
  tests : LocalHypotheses grid data

/-- An exact finite cell expansion on a verified configuration. Every term has one bounded
cell table on the original windows, which passes the retained random-offset test; the
coefficients depend on the original data only and have bounded total mass. -/
structure CmpSubstitution {template : CmpTemplate} {X scalePower : ℝ}
    (configuration : CmpConfiguration template X scalePower) (termCap : ℕ)
    (coefficientBound zeta retainedConstant : ℝ) where
  termCount : ℕ
  termCount_le : termCount ≤ termCap
  table : Fin termCount → OriginalWindowIndex template.shape → ℕ → ℂ
  table_bounded : ∀ term j v,
    v < localBaseRadix template.fixed (localEpsilon template.fixed) configuration.scale j.1.2.1 →
      ‖table term j v‖ ≤ 1
  coefficient : Fin termCount → Fin configuration.count → ℂ
  coefficient_mass : ∀ index, ∑ term, ‖coefficient term index‖ ≤ coefficientBound
  translated : Fin configuration.count → Fin (localOuterLength configuration.scale) →
    Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale) → ℂ
  exact_expansion : ∀ index x t,
    translated index x t =
      ∑ term, coefficient term index *
        (e ((configuration.data.datum index).twist.eval
          ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
        windowSubstitutedProduct template.fixed (localEpsilon template.fixed)
          configuration.scale (fun label height => table term ⟨label, height⟩)
          (configuration.data.datum index) x.val t.val)
  retained : ∀ term,
    WindowRetainedTest configuration.grid (fun label height => table term ⟨label, height⟩)
      zeta retainedConstant

/-- The complete original weighted mean of a substitution. -/
def cmpSubstitutionMean {template : CmpTemplate} {X scalePower : ℝ}
    {configuration : CmpConfiguration template X scalePower} {termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : CmpSubstitution configuration termCap coefficientBound zeta
      retainedConstant) : ℂ :=
  ∑ index, (configuration.data.mass index : ℂ) *
    ((∑ x : Fin (localOuterLength configuration.scale),
      ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed)
        configuration.scale), substitution.translated index x t) /
      ((localOuterLength configuration.scale : ℂ) *
        (localInnerLength template.fixed (localEpsilon template.fixed)
          configuration.scale : ℂ)))

/-- Fixed parameters of the translations: all exponents positive, all caps fixed. -/
structure CmpParameters where
  scalePower : ℝ
  scalePower_pos : 0 < scalePower
  errorPower : ℝ
  errorPower_pos : 0 < errorPower
  retainedPower : ℝ
  retainedPower_pos : 0 < retainedPower
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  configurationCap : ℕ
  termCap : ℕ

/-- A bounded number of exact cell expansions approximating a source scalar, up to the already
estimated translation error. -/
structure CmpTranslation {templateCount : ℕ} (templates : Fin templateCount → CmpTemplate)
    (parameters : CmpParameters) (X : ℝ) (source : ℂ) where
  pieceCount : ℕ
  pieceCount_le : pieceCount ≤ parameters.configurationCap
  templateIndex : Fin pieceCount → Fin templateCount
  configuration : ∀ piece,
    CmpConfiguration (templates (templateIndex piece)) X parameters.scalePower
  substitution : ∀ piece,
    CmpSubstitution (configuration piece) parameters.termCap parameters.constant
      parameters.retainedPower parameters.constant
  translation_error :
    ‖source - ∑ piece, cmpSubstitutionMean (substitution piece)‖ ≤
      parameters.constant * X ^ (-parameters.errorPower)

/-- The expansion commutes with the weighted double mean. -/
theorem cmpSubstitutionMean_eq_localMeans {template : CmpTemplate} {X scalePower : ℝ}
    {configuration : CmpConfiguration template X scalePower} {termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : CmpSubstitution configuration termCap coefficientBound zeta
      retainedConstant) :
    cmpSubstitutionMean substitution =
      ∑ term, ∑ index, (configuration.data.mass index : ℂ) *
        substitution.coefficient term index *
        originalCellInnerMean template.fixed (localEpsilon template.fixed)
          configuration.scale (substitution.table term) (configuration.data.datum index) := by
  unfold cmpSubstitutionMean originalCellInnerMean windowSubstitutedInnerMean
  have hexp (index) (x : Fin (localOuterLength configuration.scale))
      (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed)
        configuration.scale)) :
      substitution.translated index x t =
        ∑ term, substitution.coefficient term index *
          (e ((configuration.data.datum index).twist.eval
            ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
          windowSubstitutedProduct template.fixed (localEpsilon template.fixed)
            configuration.scale (fun label height => substitution.table term ⟨label, height⟩)
            (configuration.data.datum index) x.val t.val) :=
    substitution.exact_expansion index x t
  simp_rw [hexp]
  exact finite_weighted_double_mean_expansion
    (fun index => (configuration.data.mass index : ℂ)) substitution.coefficient _ _

/-- Bounds for the local cell quantities of all terms bound the substitution mean. -/
theorem cmpSubstitutionMean_norm_le {template : CmpTemplate} {X scalePower : ℝ}
    {configuration : CmpConfiguration template X scalePower} {termCap : ℕ}
    {coefficientBound zeta retainedConstant bound : ℝ}
    (substitution : CmpSubstitution configuration termCap coefficientBound zeta
      retainedConstant)
    (hcoefficient : 0 ≤ coefficientBound) (hbound : 0 ≤ bound)
    (hcell : ∀ term,
      originalCellContractionQuantity template.fixed (localEpsilon template.fixed)
        configuration.scale (substitution.table term) configuration.data (fun _ => 1) ≤ bound) :
    ‖cmpSubstitutionMean substitution‖ ≤ (termCap : ℝ) * coefficientBound * bound := by
  rw [cmpSubstitutionMean_eq_localMeans]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ term : Fin substitution.termCount,
      ‖∑ index, (configuration.data.mass index : ℂ) * substitution.coefficient term index *
        originalCellInnerMean template.fixed (localEpsilon template.fixed)
          configuration.scale (substitution.table term) (configuration.data.datum index)‖ ≤
        coefficientBound * bound := by
    intro term
    refine (window_data_coefficient_bound template.fixed (localEpsilon template.fixed)
      configuration.scale (substitution.table term) configuration.data
      (substitution.coefficient term) hcoefficient (fun index =>
        (Finset.single_le_sum (fun other _ => norm_nonneg (substitution.coefficient other index))
          (Finset.mem_univ term)).trans (substitution.coefficient_mass index))).trans ?_
    exact mul_le_mul_of_nonneg_left (hcell term) hcoefficient
  calc _ ≤ ∑ _term : Fin substitution.termCount, coefficientBound * bound :=
        Finset.sum_le_sum (fun term _ => hterm term)
    _ = (substitution.termCount : ℝ) * (coefficientBound * bound) := by simp
    _ ≤ (termCap : ℝ) * (coefficientBound * bound) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast substitution.termCount_le)
          (mul_nonneg hcoefficient hbound)
    _ = _ := by ring

/-- Paper: `b:z1-cells` (local stage) and `b:thm-window-transfer` (bookkeeping). For a fixed
finite list of multi-base templates, every source admitting a translation has a power saving.
The constants and the threshold precede the scale, the data, the tables and the
coefficients. -/
theorem cmp_translation_power_bound {templateCount : ℕ}
    (templates : Fin templateCount → CmpTemplate) (parameters : CmpParameters) :
    ∃ gain constant threshold : ℝ, 0 < gain ∧ 0 < constant ∧ 1 ≤ threshold ∧
      ∀ X : ℝ, threshold ≤ X → ∀ source : ℂ,
        CmpTranslation templates parameters X source → ‖source‖ ≤ constant * X ^ (-gain) := by
  have hchoice (i : Fin templateCount) := exists_window_cell_power_saving_all_degrees
    (templates i).fixed parameters.retainedPower parameters.constant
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
  let threshold := max 1 outerThreshold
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
  intro X hX source translation
  have hXone : 1 ≤ X := (le_max_left 1 outerThreshold).trans hX
  have hXpositive : 0 < X := zero_lt_one.trans_le hXone
  have hXouter : outerThreshold ≤ X := (le_max_right 1 outerThreshold).trans hX
  have hpieces : ∀ piece, ‖cmpSubstitutionMean (translation.substitution piece)‖ ≤
      pieceConstant * X ^ (-gain) := by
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
          (substitution.table term) configuration.data (fun _ => 1) ≤
          localConstant * X ^ (-gain) := by
      have hlocal := hlocalThreshold configuration.scale hscale index configuration.grid
        (substitution.table term)
        (fun j _ v hv => substitution.table_bounded term j v hv) (substitution.retained term)
        configuration.count configuration.data configuration.tests
      have hinner : configuration.scale ^ (-gainAt index) ≤
          X ^ (-(parameters.scalePower * gainAt index)) := by
        simpa only [mul_one] using powerSaving_of_inner_lower hXpositive
          configuration.scale_lower (hgainAt index).le (show (0 : ℝ) ≤ 1 by norm_num)
      have hpower := hinner.trans (Real.rpow_le_rpow_of_exponent_le hXone
        (neg_le_neg hgainIndex))
      exact hlocal.trans (mul_le_mul hconstantIndex hpower
        (Real.rpow_nonneg (by linarith [configuration.scale_ge_two]) _) hlocalConstant.le)
    have hmean := cmpSubstitutionMean_norm_le substitution
      (zero_le_one.trans parameters.constant_ge_one)
      (mul_nonneg hlocalConstant.le (Real.rpow_nonneg hXpositive.le _)) hcell
    convert hmean using 1
    dsimp only [pieceConstant]
    ring
  have hsum : ‖∑ piece, cmpSubstitutionMean (translation.substitution piece)‖ ≤
      (parameters.configurationCap : ℝ) * pieceConstant * X ^ (-gain) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _piece : Fin translation.pieceCount, pieceConstant * X ^ (-gain) :=
          Finset.sum_le_sum (fun piece _ => hpieces piece)
      _ = (translation.pieceCount : ℝ) * (pieceConstant * X ^ (-gain)) := by simp
      _ ≤ (parameters.configurationCap : ℝ) * (pieceConstant * X ^ (-gain)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast translation.pieceCount_le)
            (mul_nonneg hpieceConstant (Real.rpow_nonneg hXpositive.le _))
      _ = _ := by ring
  have hmin1 : X ^ (-gain) ≤ X ^ (-(min gain parameters.errorPower)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_left _ _))
  have hmin2 : X ^ (-parameters.errorPower) ≤ X ^ (-(min gain parameters.errorPower)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_right _ _))
  calc ‖source‖ ≤ ‖source - ∑ piece, cmpSubstitutionMean (translation.substitution piece)‖ +
        ‖∑ piece, cmpSubstitutionMean (translation.substitution piece)‖ := by
        have := norm_add_le (source - ∑ piece, cmpSubstitutionMean
          (translation.substitution piece))
          (∑ piece, cmpSubstitutionMean (translation.substitution piece))
        simpa only [sub_add_cancel] using this
    _ ≤ parameters.constant * X ^ (-parameters.errorPower) +
        (parameters.configurationCap : ℝ) * pieceConstant * X ^ (-gain) :=
        add_le_add translation.translation_error hsum
    _ ≤ parameters.constant * X ^ (-(min gain parameters.errorPower)) +
        (parameters.configurationCap : ℝ) * pieceConstant *
          X ^ (-(min gain parameters.errorPower)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hmin2
            (zero_le_one.trans parameters.constant_ge_one)
        · exact mul_le_mul_of_nonneg_left hmin1
            (mul_nonneg (Nat.cast_nonneg _) hpieceConstant)
    _ = constant * X ^ (-(min gain parameters.errorPower)) := by
        dsimp only [constant]; ring

end GelfondSarnak.AutomaticOrbits
