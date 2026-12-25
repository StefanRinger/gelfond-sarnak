module

public import GelfondSarnak.Local.OriginalUpperModel
public import GelfondSarnak.Local.OriginalPoolFubini
public import GelfondSarnak.Local.OriginalExtendedMeasure

@[expose] public section

/-! # The initial target and upper moments under the unchanged original measure -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The literal original upper initial value at an original data/sample pair. -/
def originalUpperInitialValue {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) {count : ℕ} (data : LocalData shape count)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) : ℝ :=
  (originalUpperModel fixed hs grid weights (data.datum i) (originalSampleInput fixed N v) hQ).value
    0 (PUnit.unit.{1}, PUnit.unit.{1})

/-- Paper: b:sp-iteration. The true original initial values are
nonnegative and bounded by one on the entire original sample space. -/
theorem originalUpperInitialValue_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) {count : ℕ} (data : LocalData shape count)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N) :
    0 ≤ originalUpperInitialValue fixed hs grid weights data hQ i v ∧
      originalUpperInitialValue fixed hs grid weights data hQ i v ≤ 1 :=
  UpperIterationModel.value_bounds _ _ _

/-- Paper: b:sp-subs, b:sp-iteration. The original target with its
allowed data-measurable amplitude is bounded by the initial upper-model
value under any unchanged normalized drawing extension of the original
measure. Every future interval remains inside its original complex norm. -/
theorem eventually_original_target_initial_integral {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count),
      LocalHypotheses grid data → ∀ (amplitude : Fin count → ℂ),
      (∀ i, ‖amplitude i‖ ≤ 1) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
      (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (δ : Type) [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
      (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ),
      localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
        (∫ p, originalUpperInitialValue fixed hs grid weights data hQ p.1 p.2.1
          ∂originalExtendedMeasure data hpos kernel) +
        fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_localContractionQuantity_substitution fixed hs] with N hsubs
  intro grid weights count data hh amplitude hamp hpos hQ δ _ _ _ kernel
  apply (hsubs grid weights count data hh amplitude hamp hpos).trans
  refine add_le_add ?_ le_rfl
  rw [originalExtendedMeasure_sample_integral]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  have h := norm_originalSubstitutedMean_le_pool fixed hs grid weights (data.datum i) hpos
  apply h.trans_eq
  apply congrArg (FiniteLaw.real _)
  funext v
  exact (originalUpperModel_initial fixed hs grid weights (data.datum i)
    (originalSampleInput fixed N v) hQ).symm

/-- Paper: b:sp-iteration. Pointwise original upper moment
estimates integrate under the full original extension without any
conditioning. The accumulated `1/Q` error is multiplied only by the
original total data mass. -/
theorem original_extended_moment_integration {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (f : Fin count → OriginalTreeSample fixed N → ℝ)
    (terminal : Fin count → OriginalTreeSample fixed N → δ → ℝ)
    (n : ℕ) {Q E M : ℝ} (hQ : 0 < Q) (hE : 0 ≤ E)
    (hmass : (∑ i, data.mass i) ≤ M)
    (hmoment : ∀ i, 0 < data.mass i → ∀ v,
      f i v ^ n ≤ (kernel i v).real (terminal i v) + E / Q) :
    (∫ p, f p.1 p.2.1 ^ n ∂originalExtendedMeasure data hpos kernel) ≤
      (∫ p, terminal p.1 p.2.1 p.2.2 ∂originalExtendedMeasure data hpos kernel) + M * E / Q := by
  rw [originalExtendedMeasure_sample_integral data hpos kernel (fun i v => f i v ^ n),
    originalExtendedMeasure_integral]
  have heach (i : Fin count) :
      data.mass i * (originalTreeLaw fixed N hpos).real (fun v => f i v ^ n) ≤
        data.mass i * ((originalTreeLaw fixed N hpos).real
          (fun v => (kernel i v).real (terminal i v)) + E / Q) := by
    by_cases hz : data.mass i = 0
    · simp [hz]
    have hp : 0 < data.mass i := lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hz)
    apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
    simpa only [FiniteLaw.real_add, FiniteLaw.real_const] using
      (originalTreeLaw fixed N hpos).real_mono (hmoment i hp)
  apply (Finset.sum_le_sum (fun i _ => heach i)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hmass (div_nonneg hE hQ.le)

end GelfondSarnak.Local
