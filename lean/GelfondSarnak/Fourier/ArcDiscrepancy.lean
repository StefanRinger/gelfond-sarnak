module

public import GelfondSarnak.Fourier.FejerTail
public import GelfondSarnak.Fourier.Smoothing
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! # Arc discrepancy from finitely many Fourier bounds

Endpoint choices are retained as actual sets. The probability measure may
have atoms, so no endpoint is discarded as a null set for that measure.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Metric
open scoped BigOperators

namespace GelfondSarnak.Fourier

/-- Paper: a:fejer. -/
theorem fejerTail_nonneg (L : ℕ) (δ : ℝ) (x : UnitAddCircle) :
    0 ≤ fejerTail L δ x := by
  unfold fejerTail
  split_ifs
  · exact fejer_kernel_nonneg _ _
  · exact le_rfl

/-- Paper: a:fejer. The enlarged closed arc captures the kernel mass
around each point of the original closed arc. -/
theorem one_le_smoothed_closedBall_add_tail {L : ℕ} (hL : 0 < L)
    (center x : UnitAddCircle) (r δ : ℝ) (hx : x ∈ closedBall center r) :
    1 ≤ fejerSmoothedSet L (closedBall center (r + δ)) x +
      ∫ y : UnitAddCircle, fejerTail L δ y := by
  let A := closedBall center (r + δ)
  have hK : Integrable (fun y : UnitAddCircle => fejerKernel L (x - y)) :=
    (integrable_fejer_kernel L).comp_sub_left x
  have htail : Integrable (fun y : UnitAddCircle => fejerTail L δ (x - y)) :=
    (integrable_fejer_tail L δ).comp_sub_left x
  have hpoint (y : UnitAddCircle) : fejerKernel L (x - y) ≤
      A.indicator (fun z => fejerKernel L (x - z)) y + fejerTail L δ (x - y) := by
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy]
      exact le_add_of_nonneg_right (fejerTail_nonneg _ _ _)
    · have hfar : δ < ‖x - y‖ := by
        have hy' : r + δ < dist y center := lt_of_not_ge hy
        have hx' : dist x center ≤ r := hx
        have htriangle := dist_triangle y x center
        rw [dist_comm y x] at htriangle
        have hdist : dist x y = ‖x - y‖ := dist_eq_norm _ _
        rw [hdist] at htriangle
        linarith
      simp only [Set.indicator_of_notMem hy, fejerTail, ite_eq_left hfar, zero_add, le_refl]
  calc
    1 = ∫ y : UnitAddCircle, fejerKernel L (x - y) := by
      rw [integral_sub_left_eq_self, integral_fejer_kernel hL]
    _ ≤ ∫ y : UnitAddCircle,
        (A.indicator (fun z => fejerKernel L (x - z)) y + fejerTail L δ (x - y)) :=
      integral_mono hK ((hK.indicator measurableSet_closedBall).add htail) hpoint
    _ = _ := by
      rw [integral_add (hK.indicator measurableSet_closedBall) htail,
        integral_indicator measurableSet_closedBall,
        integral_sub_left_eq_self (fejerTail L δ) volume x]
      rfl

/-- Paper: a:fejer. The smoothed majorant can be integrated against
an arbitrary original probability measure, including atomic measures. -/
theorem measure_closedBall_le_smoothed_mean_add_tail
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (center : UnitAddCircle) (r δ : ℝ) :
    μ.real (closedBall center r) ≤
      (∫ x, fejerSmoothedSet L (closedBall center (r + δ)) x ∂μ) +
      ∫ y : UnitAddCircle, fejerTail L δ y := by
  let T := ∫ y : UnitAddCircle, fejerTail L δ y
  have hT : 0 ≤ T := integral_nonneg (fejerTail_nonneg L δ)
  have hF : Integrable (fejerSmoothedSet L (closedBall center (r + δ))) μ :=
    (continuous_fejerSmoothedSet L _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (x : UnitAddCircle) :
      (closedBall center r).indicator (fun _ => (1 : ℝ)) x ≤
        fejerSmoothedSet L (closedBall center (r + δ)) x + T := by
    by_cases hx : x ∈ closedBall center r
    · simpa only [Set.indicator_of_mem hx] using one_le_smoothed_closedBall_add_tail hL center x r δ hx
    · simp only [Set.indicator_of_notMem hx]
      exact add_nonneg (fejerSmoothedSet_nonneg _ _ _) hT
  have h := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall)
    (hF.add (integrable_const T)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_indicator measurableSet_closedBall, setIntegral_const,
    integral_add hF (integrable_const T)] at h
  simpa only [smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul, one_mul] using h

/-- Haar length of an enlarged closed arc is bounded by twice its radius. -/
theorem volume_real_closedBall_le (center : UnitAddCircle) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall center r) ≤ 2 * r := by
  rw [measureReal_def, AddCircle.volume_closedBall,
    ENNReal.toReal_ofReal (le_min zero_le_one (by positivity))]
  exact min_le_right _ _

/-- Paper: a:fejer. Explicit one-sided arc error before optimizing
the smoothing radius. -/
theorem measure_closedBall_fourier_bound
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (center : UnitAddCircle) {r δ B : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) → ‖circleFourierMoment μ n‖ ≤ B) :
    μ.real (closedBall center r) ≤ 2 * r + 2 * δ + (L : ℝ) * B +
      1 / (2 * (L : ℝ) * δ) := by
  have hmajor := measure_closedBall_le_smoothed_mean_add_tail μ hL center r δ
  have herror := integral_fejerSmoothedSet_error_le μ hL (closedBall center (r + δ)) hB hmode
  have hupper := le_abs_self
    ((∫ x, fejerSmoothedSet L (closedBall center (r + δ)) x ∂μ) -
      volume.real (closedBall center (r + δ)))
  have hlength := volume_real_closedBall_le center (add_nonneg hr hδ.le)
  have htail := integral_fejer_tail_le hL hδ hδhalf
  linarith

end GelfondSarnak.Fourier
