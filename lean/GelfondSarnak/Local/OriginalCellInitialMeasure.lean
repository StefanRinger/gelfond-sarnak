import GelfondSarnak.Local.OriginalUpperCellTheorem
import GelfondSarnak.Local.OriginalInitialMeasure

/-! # Actual initial cell means under the unchanged original measure

The original finite leaf exchange and original normalized extension are
reused. All future intervals stay inside their original complex modulus.
The target mean is the literal windowSubstitutedInnerMean.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The actual original initial cell value at one original data/sample pair. -/
def originalUpperCellInitialValue {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) : ℝ :=
  (originalUpperModel fixed hs grid weights (data.datum i) (originalSampleInput fixed N v) hQ).cellValue
    table 0 (PUnit.unit.{1}, PUnit.unit.{1})

/-- Paper: b:sp-iteration and b:thm-window-transfer. Initial cell values are bounded on the
whole original sample space, including data points of zero mass. -/
theorem originalUpperCellInitialValue_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
    {count : ℕ} (data : LocalData shape count)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) :
    0 ≤ originalUpperCellInitialValue fixed hs grid weights table data hQ i v ∧
      originalUpperCellInitialValue fixed hs grid weights table data hQ i v ≤ 1 :=
  UpperIterationModel.cellValue_bounds _ table
    (fun j _ => localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1)
    hbound _ _

/-- Paper: b:sp-iteration and b:thm-window-transfer. The initial cell inner interval is exactly
coordinate zero of the original independent uniform pool. -/
theorem originalCellInnerAt_eq_pool {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) (origin : ℤ) :
    originalCellInnerAt fixed (localEpsilon fixed) N table datum origin =
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
        (fun z => originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
          (origin + (datum.step : ℤ) * upperPoolInput (originalUpperPoolLength fixed N) z 0)) := by
  let p : (j : OriginalUpperPoolIndex fixed) → FiniteLaw (Fin (originalUpperPoolLength fixed N j)) :=
    fun j =>
      letI : Nonempty (Fin (originalUpperPoolLength fixed N j)) := ⟨⟨0, originalUpperPoolLength_pos fixed N j⟩⟩
      FiniteLaw.uniform _
  have hr := FiniteLaw.independentPi_reader_complex p (0 : OriginalUpperPoolIndex fixed)
    (fun t => originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
      (origin + (datum.step : ℤ) * (t.val : ℤ)))
  have hi := intervalMean_eq_uniform 0 (originalUpperPoolLength_pos fixed N 0)
    (fun t => originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
      (origin + (datum.step : ℤ) * t))
  have hi' : originalCellInnerAt fixed (localEpsilon fixed) N table datum origin =
      (p 0).complex (fun t => originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
        (origin + (datum.step : ℤ) * (t.val : ℤ))) := by
    simpa only [originalCellInnerAt, originalUpperPoolLength, Fin.cases_zero, p, zero_add] using hi
  exact hi'.trans hr.symm

/-- Paper: b:sp-subs, b:sp-iteration and b:thm-window-transfer. The original cell tree mean
equals the actual initial pool mean under the unchanged finite leaf exchange. -/
theorem originalCellSubstitutedMean_eq_pool {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) :
    originalCellSubstitutedMean fixed hs grid table datum hpos =
      (originalTreeLaw fixed N hpos).complex (fun v =>
        (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
          (fun z => originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
            ((originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))) := by
  unfold originalCellSubstitutedMean
  simp_rw [originalCellInnerAt_eq_pool]
  rw [← originalLeafExchange_complex]
  apply congrArg (FiniteLaw.complex _)
  funext v
  apply congrArg (FiniteLaw.complex _)
  funext z
  apply congrArg (originalCellIntegerFunction fixed (localEpsilon fixed) N table datum)
  rw [originalUpperState_eval, originalReplaceLeaves_reader]
  rfl

/-- Paper: b:sp-iteration and b:thm-window-transfer. Only the original outer sample norm is
exposed; every actual future cell interval stays inside its complex mean. -/
theorem norm_originalCellSubstitutedMean_le_pool {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) :
    ‖originalCellSubstitutedMean fixed hs grid table datum hpos‖ ≤
      (originalTreeLaw fixed N hpos).real (fun v =>
        ‖(upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
          (fun z => originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
            ((originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))‖) := by
  rw [originalCellSubstitutedMean_eq_pool]
  exact FiniteLaw.norm_complex_le _ _

/-- Paper: b:sp-subs, b:sp-iteration and b:thm-window-transfer. The exact cell target and its
allowed data-only amplitude are controlled by initial model values under any unchanged normalized
extension of the original measure. The threshold precedes every table; no retained modulus-one
condition is used. -/
theorem eventually_original_cell_target_initial_integral {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (δ : Type) [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
        (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ),
      originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
        (∫ p, originalUpperCellInitialValue fixed hs grid weights table data hQ p.1 p.2.1
          ∂originalExtendedMeasure data hpos kernel) +
        fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_originalCellContractionQuantity_substitution fixed hs] with N hsubs
  intro grid weights table hbound count data hh amplitude hamp hpos hQ δ _ _ _ kernel
  apply (hsubs grid table hbound count data hh amplitude hamp hpos).trans
  refine add_le_add ?_ le_rfl
  rw [originalExtendedMeasure_sample_integral]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  have h := norm_originalCellSubstitutedMean_le_pool fixed hs grid table (data.datum i) hpos
  apply h.trans_eq
  apply congrArg (FiniteLaw.real _)
  funext v
  exact (originalUpperModel_cellInitial fixed hs grid weights table (data.datum i)
    (originalSampleInput fixed N v) hQ).symm

end GelfondSarnak.Local
