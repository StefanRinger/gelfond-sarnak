import GelfondSarnak.AutomaticOrbits.TwoReadoutUpperModel
import GelfondSarnak.Local.OriginalUpperCellJoint
import GelfondSarnak.Local.ModelLowerCellData

/-!
# The original upper model with two-readout values

Paper, `integer-fixed.tex`: the original nonlinear upper model of the model `U`
(`Local.originalUpperModel`, unchanged geometry: tree, laws, copies, kernel) carries the
two-readout window values. This file is the two-readout analogue of
`Local.OriginalUpperCellTheorem`, `Local.OriginalCellInitialMeasure` and
`Local.OriginalUpperCellJoint` (adapted copies; the weights argument of the model is unused by
all values).

* `originalTwoIntegerFunction`, `originalTwoInnerAt`: the twisted full two-readout product and its
  inner interval mean; `dilTwoInnerMean_eq_original`: the inner mean is their outer mean.
* `eventually_originalUpperModel_twoRegular`: `TwoStageRegular` for every stage of every actual
  history, eventually in `N` for fixed `c` (from `Local.eventually_originalUpperModel_regular`,
  `eventually_originalUpperModel_affine20` and the growth of the radix).
* `eventually_original_upper_two_moment`: the upper moment under the original extended measure.
* `eventually_original_two_target_initial_integral`: the quantity is bounded by the
  initial values (tree substitution, `Local.eventually_original_tree_substitution`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local

/-! ## Original two-readout functions -/

/-- The per-window constant `σ/Q_a^h` of a label constant `σ` added before the digit extraction. -/
def originalTwoShift {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (shift : LocalLabel shape → ℝ) (j : OriginalWindowIndex shape) : ℝ :=
  shift j.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2

/-- The twist times the complete two-readout product at an integer argument. -/
def originalTwoIntegerFunction {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) (z : ℤ) : ℂ :=
  e (datum.twist.eval (z : ℝ)) *
    ∏ j ∈ originalFullWindows fixed epsilon N,
      twoReadoutWindowFunction fixed epsilon N c d tableC tableD datum shiftC shiftD j z

/-- The inner interval mean at an integer origin. -/
def originalTwoInnerAt {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) (z : ℤ) : ℂ :=
  intervalMean 0 (localInnerLength fixed epsilon N) (fun t =>
    originalTwoIntegerFunction fixed epsilon N c d tableC tableD datum shiftC shiftD
      (z + (datum.step : ℤ) * t))

theorem norm_originalTwoIntegerFunction_le_one {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (z : ℤ) :
    ‖originalTwoIntegerFunction fixed epsilon N c d tableC tableD datum shiftC shiftD z‖ ≤ 1 := by
  rw [originalTwoIntegerFunction, norm_mul, norm_e, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j hj => norm_twoReadoutWindow_le_one _ c d tableC tableD _ _ _ j
      (localBaseRadix_pos_for_cells fixed epsilon N j.1.2.1) (hbound j hj) z)

theorem norm_originalTwoInnerAt_le_one {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (z : ℤ) :
    ‖originalTwoInnerAt fixed epsilon N c d tableC tableD datum shiftC shiftD z‖ ≤ 1 :=
  norm_intervalMean_le _ _ _ (fun _ =>
    norm_originalTwoIntegerFunction_le_one fixed epsilon N c d tableC tableD hbound datum
      shiftC shiftD _)

/-- The inner mean is the outer mean of the inner interval means (copy of
`Local.originalCellInnerMean_eq_original`). -/
theorem dilTwoInnerMean_eq_original {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) :
    dilTwoInnerMean fixed epsilon N c d tableC tableD datum shiftC shiftD =
      intervalMean 0 (localOuterLength N)
        (originalTwoInnerAt fixed epsilon N c d tableC tableD datum shiftC shiftD) := by
  unfold dilTwoInnerMean
  rw [intervalMean_zero_eq_fin_sum]
  simp_rw [originalTwoInnerAt, intervalMean_zero_eq_fin_sum, originalTwoIntegerFunction,
    ← dilTwoWindowProduct_eq_windows]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.sum_div, div_div]
  congr 1
  ring

/-! ## The original model -/

/-- The model two-readout factor is the original two-readout window function. -/
theorem originalUpperModel_twoWindow {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (j : OriginalWindowIndex shape) (z : ℤ) :
    twoModelWindow (originalUpperModel fixed hs grid weights datum x hQ) c d tableC tableD
        (originalTwoShift fixed (localEpsilon fixed) N shiftC)
        (originalTwoShift fixed (localEpsilon fixed) N shiftD) j z =
      twoReadoutWindowFunction fixed (localEpsilon fixed) N c d tableC tableD datum
        shiftC shiftD j z := rfl

/-- The initial two-readout value is the full twisted two-readout product under the pool. -/
theorem originalUpperModel_twoInitial {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) :
    twoModelValue (originalUpperModel fixed hs grid weights datum x hQ) c d tableC tableD
        (originalTwoShift fixed (localEpsilon fixed) N shiftC)
        (originalTwoShift fixed (localEpsilon fixed) N shiftD) 0 (PUnit.unit, PUnit.unit) =
      ‖(upperUniformLaw (originalUpperPoolLength fixed N)
        (originalUpperPoolLength_pos fixed N)).complex (fun z =>
          originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC tableD datum
            shiftC shiftD ((originalUpperState fixed hs grid datum x).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))‖ := by
  rw [twoModelValue_initial]
  rfl

/-- The terminal two-readout value is the inner interval of the surviving signed lower copies
(adapted copy of `Local.originalUpperModel_cellTerminal_interval`). -/
theorem originalUpperModel_twoTerminal_interval {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hK : 0 < leafCount fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (d' : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).DrawPool (leafCount fixed))
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool (leafCount fixed)) :
    let model := originalUpperModel fixed hs grid weights datum x hQ
    twoModelValue model c d tableC tableD
        (originalTwoShift fixed (localEpsilon fixed) N shiftC)
        (originalTwoShift fixed (localEpsilon fixed) N shiftD) (leafCount fixed) (d', u) =
      ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
        (fun t => upperCopyProduct (model.copies (leafCount fixed) d')
          (fun z => ∏ j ∈ originalLowerWindows grid,
            twoReadoutWindowFunction fixed (localEpsilon fixed) N c d tableC tableD datum
              shiftC shiftD j z)
          ((model.state (leafCount fixed) u).origin + (datum.step : ℤ) * t))‖ := by
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have hz (j : OriginalUpperPoolIndex fixed) (hj : j ≠ 0) :
      (model.state (leafCount fixed) u).coefficient j = 0 := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ e => exact originalUpperModel_terminal_leaf_coefficient fixed hs grid weights datum x hQ u e
  have ht := twoModelValue_terminal model c d tableC tableD
    (originalTwoShift fixed (localEpsilon fixed) N shiftC)
    (originalTwoShift fixed (localEpsilon fixed) N shiftD) hK (originalLowerWindows grid)
    (originalUpperModel_terminal_windows fixed hs grid weights datum x hQ hheight) (d', u)
  have hh := upperUniformLaw_single_variable (originalUpperPoolLength fixed N)
    (originalUpperPoolLength_pos fixed N) (model.state (leafCount fixed) u)
    (0 : OriginalUpperPoolIndex fixed) hz
    (fun z => upperCopyProduct (model.copies (leafCount fixed) d')
      (fun z => ∏ j ∈ originalLowerWindows grid, twoModelWindow model c d tableC tableD
        (originalTwoShift fixed (localEpsilon fixed) N shiftC)
        (originalTwoShift fixed (localEpsilon fixed) N shiftD) j z) z)
  rw [originalUpperModel_terminal_inner_coefficient fixed hs grid weights datum x hQ u] at hh
  exact ht.trans (congrArg (fun z : ℂ => ‖z‖) hh)

/-- The terminal two-readout value at the replaced original sample (adapted copy of
`Local.originalUpperModel_cellTerminal_original_sample`). -/
theorem originalUpperModel_twoTerminal_original_sample {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ)
    (v : OriginalTreeSample fixed N)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hK : 0 < leafCount fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (draw : History.{0,0}
      (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).DrawPool
      (leafCount fixed))
    (uniform : History.{0,0}
      (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).UniformPool
      (leafCount fixed)) :
    let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
    twoModelValue model c d tableC tableD
        (originalTwoShift fixed (localEpsilon fixed) N shiftC)
        (originalTwoShift fixed (localEpsilon fixed) N shiftD) (leafCount fixed) (draw, uniform) =
      ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
        (fun t => upperCopyProduct (model.copies (leafCount fixed) draw)
          (fun z => ∏ j ∈ originalLowerWindows grid,
            twoReadoutWindowFunction fixed (localEpsilon fixed) N c d tableC tableD datum
              shiftC shiftD j z)
          (actualTreeTranslation fixed hs grid datum
            (originalSampleInput fixed N (originalReplaceLeaves fixed N v
              (originalUpperTerminalSample fixed N uniform))) + (datum.step : ℤ) * t))‖ := by
  dsimp only
  with_unfolding_all rw [originalUpperModel_twoTerminal_interval fixed hs grid weights c d tableC
    tableD datum shiftC shiftD (originalSampleInput fixed N v) hQ hK hheight draw uniform]
  with_unfolding_all rw [originalUpperModel_terminal_origin fixed hs grid weights datum
    (originalSampleInput fixed N v) hQ uniform, originalReplaceLeaves_reader]

/-! ## Regularity and iteration -/

/-- The accumulated error is linear in the stage coefficients. -/
theorem upperIterationError_const_mul (directions : ℕ → ℕ) (k : ℝ) (error : ℕ → ℝ) (n : ℕ) :
    upperIterationError directions (fun m => k * error m) n =
      k * upperIterationError directions error n := by
  induction n with
  | zero => simp [upperIterationError]
  | succ n ih =>
    simp only [upperIterationError, ih]
    ring

/-- The two-readout regularity of the original model, eventually in `N` for a fixed multiplier
`c`, for every grid, datum passing the root tests, sample and history. -/
theorem eventually_originalUpperModel_twoRegular {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (c : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (n : ℕ), n < leafCount fixed →
      ∀ (d : History.{0,0} (originalUpperModel fixed hs grid weights datum
          (originalSampleInput fixed N v) hQ).DrawPool n)
        (u : History.{0,0} (originalUpperModel fixed hs grid weights datum
          (originalSampleInput fixed N v) hQ).UniformPool n),
      TwoStageRegular (originalUpperModel fixed hs grid weights datum
        (originalSampleInput fixed N v) hQ) c n d u := by
  let bound : ℕ := 2 * c * ((leafCount fixed + 1 + shape.degree) ^ shape.degree) +
    originalUpperBaseCap (shape := shape) + c
  filter_upwards [eventually_originalUpperModel_regular fixed hs,
    eventually_originalUpperModel_affine20 fixed hs, eventually_localRadix_ge fixed bound]
    with N hreg haff hbound
  intro grid weights datum hroot v hQ n hn d u
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  refine ⟨hreg grid weights datum hroot v hQ n hn d u, ?_, ?_, ?_⟩
  · intro pair hp
    have hmono := support_card_le_degree_power model.degree_pos
      (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
        (model.polynomial pair.2) (model.modulus pair.2))
      (upperPrefixSlope_degree (model.state n u) (model.current n) (model.copies n d pair.1)
        (model.polynomial pair.2) (model.polynomial_degree pair.2) (model.modulus pair.2))
    have hvars : model.vars + model.degree = leafCount fixed + 1 + shape.degree := rfl
    have hdeg : model.degree = shape.degree := rfl
    rw [hvars, hdeg] at hmono
    have hb : model.comparisonBase pair.2 ≤ originalUpperBaseCap (shape := shape) :=
      Finset.le_sup (s := (Finset.univ : Finset (Fin shape.baseCount))) (f := shape.base)
        (Finset.mem_univ pair.2.1.2.1)
    have hr : bound ≤ model.radix := hbound
    have h1 := Nat.mul_le_mul_left c hmono
    dsimp only [bound] at hr
    nlinarith
  · have hr : c ≤ model.radix := le_trans (by dsimp only [bound]; omega) hbound
    have hQ1 : (1 : ℝ) ≤ model.radix := by
      exact_mod_cast (show 1 ≤ model.radix from le_trans (by norm_num) hQ)
    calc (c : ℝ) ≤ model.radix := by exact_mod_cast hr
      _ = (model.radix : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (model.radix : ℝ) ^ 10 := pow_le_pow_right₀ hQ1 (by norm_num)
  · exact haff grid weights datum hroot v hQ n hn d u

/-- The total two-readout upper error coefficient: `2c` times the original one. -/
def originalTwoUpperTotalError {shape : LocalShape} (fixed : LocalFixed shape) (c : ℕ) : ℝ :=
  2 * c * originalUpperTotalError fixed

theorem originalTwoUpperTotalError_nonneg {shape : LocalShape} (fixed : LocalFixed shape)
    (c : ℕ) : 0 ≤ originalTwoUpperTotalError fixed c :=
  mul_nonneg (by positivity) (originalUpperTotalError_nonneg fixed)

/-- Paper, `integer-fixed.tex`: the original upper iteration for two readouts, at one
threshold for fixed multipliers, before all tables, data and constants. Only the upper factors
being removed are unit (adapted copy of `Local.eventually_original_upper_cell_iteration`). -/
theorem eventually_original_upper_two_iteration {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
      ∀ datum : LocalDatum shape, LocalRootTests grid datum →
      ∀ (shiftC shiftD : LocalLabel shape → ℝ)
        (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N),
      let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
      twoModelValue.{0,0,0} model c d tableC tableD
          (originalTwoShift fixed (localEpsilon fixed) N shiftC)
          (originalTwoShift fixed (localEpsilon fixed) N shiftD) 0 (PUnit.unit, PUnit.unit) ^
          (2 ^ upperDirectionTotal (originalUpperDirections fixed) (leafCount fixed)) ≤
        (causalJointLaw.{0,0,0,0} model.uniforms model.kernel (leafCount fixed)).real
          (twoModelValue model c d tableC tableD
            (originalTwoShift fixed (localEpsilon fixed) N shiftC)
            (originalTwoShift fixed (localEpsilon fixed) N shiftD) (leafCount fixed)) +
            originalTwoUpperTotalError fixed c / localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_originalUpperModel_twoRegular fixed hs c,
    eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed]
    with N hreg hcap hheight
  intro grid weights tableC tableD hbound hunit datum hroot shiftC shiftD v hQ
  dsimp only
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  have hstageCount : originalUpperStageCount fixed = leafCount fixed := by
    rw [originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)]
  have hunitStage (n : ℕ) (hn : n < model.stages)
      (j : OriginalWindowIndex shape) (hj : j ∈ assignedUpperWindows model.windows model.owner n) :
      ∀ v, v < model.windowRadix j → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1 := by
    have hn' : n < originalUpperStageCount fixed := by rw [hstageCount]; exact hn
    change j ∈ assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N)
      (originalScheduledOwner grid) n at hj
    rw [originalScheduledOwner_assigned grid (hheight grid) n hn'] at hj
    exact hunit j (Finset.mem_filter.1 hj).1
  have h := original_causal_upper_two_iteration model c d hd hdc tableC tableD
    (originalTwoShift fixed (localEpsilon fixed) N shiftC)
    (originalTwoShift fixed (localEpsilon fixed) N shiftD)
    (fun j _ => localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1)
    hbound hunitStage (fun n hn d u => hreg grid weights datum hroot v hQ n hn d u)
  have herror := upperIterationError_mono (originalUpperDirections fixed)
    (c := fun n => 2 * c * model.errorConstant n)
    (C := fun n => 2 * c * originalUpperErrorConstant fixed n)
    (fun n => mul_le_mul_of_nonneg_left
      (originalUpperModel_errorConstant_le fixed hs grid weights datum
        (originalSampleInput fixed N v) hQ (fun a => (hcap grid a).2) n) (by positivity))
    (leafCount fixed)
  rw [upperIterationError_const_mul (originalUpperDirections fixed) _
    (originalUpperErrorConstant fixed)] at herror
  have herror' : upperIterationError model.directions (fun n => 2 * c * model.errorConstant n)
      model.stages ≤ originalTwoUpperTotalError fixed c := herror
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right herror'
    (show (0 : ℝ) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) from Nat.cast_nonneg _)))

/-! ## The moment under the original extended measure -/

/-- The initial two-readout value at one data point and sample. -/
def originalTwoInitialValue {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count) (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) : ℝ :=
  twoModelValue (originalUpperModel fixed hs grid weights (data.datum i)
      (originalSampleInput fixed N v) hQ) c d tableC tableD
    (originalTwoShift fixed (localEpsilon fixed) N (shiftC i))
    (originalTwoShift fixed (localEpsilon fixed) N (shiftD i)) 0 (PUnit.unit.{1}, PUnit.unit.{1})

/-- The terminal two-readout value at one data point, sample and history. -/
def originalTwoTerminalValue {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count) (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) (history : OriginalUpperHistory fixed N) : ℝ :=
  twoModelValue (originalUpperModel fixed hs grid weights (data.datum i)
      (originalSampleInput fixed N v) hQ) c d tableC tableD
    (originalTwoShift fixed (localEpsilon fixed) N (shiftC i))
    (originalTwoShift fixed (localEpsilon fixed) N (shiftD i)) (leafCount fixed) history

theorem originalTwoInitialValue_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
      v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
        ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    {count : ℕ} (data : LocalData shape count) (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) :
    0 ≤ originalTwoInitialValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ i v ∧
      originalTwoInitialValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ i v ≤ 1 :=
  twoModelValue_bounds _ c d tableC tableD _ _
    (fun j _ => localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1) hbound _ _

theorem originalTwoTerminalValue_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
      v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
        ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    {count : ℕ} (data : LocalData shape count) (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) (history : OriginalUpperHistory fixed N) :
    0 ≤ originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
        i v history ∧
      originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
        i v history ≤ 1 :=
  twoModelValue_bounds _ c d tableC tableD _ _
    (fun j _ => localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1) hbound _ _

/-- The two-readout upper moment under the unchanged original extended measure (adapted copy of
`Local.eventually_original_upper_cell_moment`). -/
theorem eventually_original_upper_two_moment {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
      ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
      ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
        (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      (∫ p, originalTwoInitialValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
          p.1 p.2.1 ^ originalUpperMomentExponent fixed
        ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
      (∫ p, originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
          p.1 p.2.1 p.2.2
        ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) +
          fixed.massBound * originalTwoUpperTotalError fixed c /
            localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_original_upper_two_iteration fixed hs c d hd hdc] with N hiter
  intro grid weights tableC tableD hbound hunit count data hh shiftC shiftD hpos hQ _ _
  apply original_extended_moment_integration data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ)
    (originalTwoInitialValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ)
    (originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ)
    (originalUpperMomentExponent fixed)
    (by exact_mod_cast (show 0 < localRadix fixed (localEpsilon fixed) N by omega))
    (originalTwoUpperTotalError_nonneg fixed c) hh.2.1
  intro i hi v
  exact hiter grid weights tableC tableD hbound hunit (data.datum i) (hh.2.2.1 i hi).2
    (shiftC i) (shiftD i) v hQ

/-! ## The quantity and the initial values -/

/-- The tree-substituted two-readout mean. -/
def originalTwoSubstitutedMean {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) : ℂ :=
  (originalTreeLaw fixed N hpos).complex (fun v =>
    originalTwoInnerAt fixed (localEpsilon fixed) N c d tableC tableD datum shiftC shiftD
      (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v)))

/-- The inner interval is coordinate zero of the original pool (copy of
`Local.originalCellInnerAt_eq_pool`). -/
theorem originalTwoInnerAt_eq_pool {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) (origin : ℤ) :
    originalTwoInnerAt fixed (localEpsilon fixed) N c d tableC tableD datum shiftC shiftD origin =
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
        (fun z => originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC tableD datum
          shiftC shiftD
          (origin + (datum.step : ℤ) * upperPoolInput (originalUpperPoolLength fixed N) z 0)) := by
  let p : (j : OriginalUpperPoolIndex fixed) → FiniteLaw (Fin (originalUpperPoolLength fixed N j)) :=
    fun j =>
      letI : Nonempty (Fin (originalUpperPoolLength fixed N j)) :=
        ⟨⟨0, originalUpperPoolLength_pos fixed N j⟩⟩
      FiniteLaw.uniform _
  have hr := FiniteLaw.independentPi_reader_complex p (0 : OriginalUpperPoolIndex fixed)
    (fun t => originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC tableD datum
      shiftC shiftD (origin + (datum.step : ℤ) * (t.val : ℤ)))
  have hi := intervalMean_eq_uniform 0 (originalUpperPoolLength_pos fixed N 0)
    (fun t => originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC tableD datum
      shiftC shiftD (origin + (datum.step : ℤ) * t))
  have hi' : originalTwoInnerAt fixed (localEpsilon fixed) N c d tableC tableD datum shiftC shiftD
      origin =
      (p 0).complex (fun t => originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC
        tableD datum shiftC shiftD (origin + (datum.step : ℤ) * (t.val : ℤ))) := by
    simpa only [originalTwoInnerAt, originalUpperPoolLength, Fin.cases_zero, p, zero_add] using hi
  exact hi'.trans hr.symm

/-- The tree mean equals the initial pool mean (copy of
`Local.originalCellSubstitutedMean_eq_pool`). -/
theorem originalTwoSubstitutedMean_eq_pool {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) :
    originalTwoSubstitutedMean fixed hs grid c d tableC tableD datum shiftC shiftD hpos =
      (originalTreeLaw fixed N hpos).complex (fun v =>
        (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
          (fun z => originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC tableD datum
            shiftC shiftD
            ((originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))) := by
  unfold originalTwoSubstitutedMean
  simp_rw [originalTwoInnerAt_eq_pool]
  rw [← originalLeafExchange_complex]
  apply congrArg (FiniteLaw.complex _)
  funext v
  apply congrArg (FiniteLaw.complex _)
  funext z
  apply congrArg (originalTwoIntegerFunction fixed (localEpsilon fixed) N c d tableC tableD datum
    shiftC shiftD)
  rw [originalUpperState_eval, originalReplaceLeaves_reader]
  rfl

/-- Paper, `integer-fixed.tex` with `b:local-window`: the two-readout quantity with a data-only
amplitude is bounded by the initial two-readout values under any normalized extension of the
original measure, up to the substitution error (adapted copy of
`Local.eventually_original_cell_target_initial_integral`). -/
theorem eventually_original_two_target_initial_integral {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) (c d : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
      ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
        (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (δ : Type) [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
        (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ),
      dilTwoContractionQuantity fixed (localEpsilon fixed) N c d tableC tableD data shiftC shiftD
          amplitude ≤
        (∫ p, originalTwoInitialValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
            p.1 p.2.1 ∂originalExtendedMeasure data hpos kernel) +
          fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_original_tree_substitution fixed hs] with N hsubs
  intro grid weights tableC tableD hbound count data hh shiftC shiftD amplitude hamp hpos hQ
    δ _ _ _ kernel
  have heach (i : Fin count) :
      data.mass i * ‖amplitude i * dilTwoInnerMean fixed (localEpsilon fixed) N c d tableC tableD
          (data.datum i) (shiftC i) (shiftD i)‖ ≤
        data.mass i * (‖originalTwoSubstitutedMean fixed hs grid c d tableC tableD (data.datum i)
          (shiftC i) (shiftD i) hpos‖ + ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹) := by
    by_cases hz : data.mass i = 0
    · simp [hz]
    have hp : 0 < data.mass i := lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hz)
    have h := hsubs grid (data.datum i) (hh.2.2.1 i hp).2 (hh.2.2.1 i hp).1 hpos
      (originalTwoInnerAt fixed (localEpsilon fixed) N c d tableC tableD (data.datum i)
        (shiftC i) (shiftD i))
      (norm_originalTwoInnerAt_le_one fixed _ N c d tableC tableD hbound (data.datum i) _ _)
    rw [← dilTwoInnerMean_eq_original] at h
    apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans
    rw [one_mul]
    have ht := norm_le_norm_add_norm_sub
      (originalTwoSubstitutedMean fixed hs grid c d tableC tableD (data.datum i)
        (shiftC i) (shiftD i) hpos)
      (dilTwoInnerMean fixed (localEpsilon fixed) N c d tableC tableD (data.datum i)
        (shiftC i) (shiftD i))
    exact ht.trans (add_le_add le_rfl h)
  unfold dilTwoContractionQuantity
  apply (Finset.sum_le_sum (fun i _ => heach i)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hh.2.1 (by positivity))
  rw [originalExtendedMeasure_sample_integral]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  rw [originalTwoSubstitutedMean_eq_pool]
  apply (FiniteLaw.norm_complex_le _ _).trans_eq
  apply congrArg (FiniteLaw.real _)
  funext v
  exact (originalUpperModel_twoInitial fixed hs grid weights c d tableC tableD (data.datum i)
    (shiftC i) (shiftD i) (originalSampleInput fixed N v) hQ).symm

end GelfondSarnak.AutomaticOrbits
