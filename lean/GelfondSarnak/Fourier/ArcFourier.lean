module

public import GelfondSarnak.Fourier.ArcDiscrepancy
public import GelfondSarnak.Fourier.ArcGeometry

@[expose] public section

/-! # The arc form of the finite Fejér discrepancy theorem -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Metric

namespace GelfondSarnak.Fourier

/-- Paper: a:fejer. An explicit optimized upper bound for closed arcs. -/
theorem measure_closedBall_fourier_sqrt
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (center : UnitAddCircle) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) → ‖circleFourierMoment μ n‖ ≤ B) :
    μ.real (closedBall center r) ≤ 2 * r + 2 / Real.sqrt L + (L : ℝ) * B := by
  let δ : ℝ := 1 / (2 * Real.sqrt L)
  have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hsqrt : 1 ≤ Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLreal
  have hsqrtpos : 0 < Real.sqrt L := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have h := measure_closedBall_fourier_bound μ hL center hr hδ hδhalf hB hmode
  have hrad : 2 * δ + 1 / (2 * (L : ℝ) * δ) = 2 / Real.sqrt L := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg L)
    have hLnz : (L : ℝ) ≠ 0 := by linarith
    dsimp [δ]
    field_simp
    nlinarith
  linarith

/-- Paper: a:fejer. Fourier control gives a two-sided error for every
arc and every endpoint convention. The measure may have atoms. -/
theorem arc_discrepancy_le
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (I : ArcSet) {B : ℝ} (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) → ‖circleFourierMoment μ n‖ ≤ B) :
    |μ.real I.carrier - I.length| ≤ 2 / Real.sqrt L + (L : ℝ) * B := by
  have hu := measure_closedBall_fourier_sqrt μ hL
    ((I.start + I.length / 2 : ℝ) : UnitAddCircle) (r := I.length / 2)
    (div_nonneg I.length_nonneg (by norm_num)) hB hmode
  have hs := measureReal_mono (μ := μ)
    (I.subset_hull.trans (closedArcHull_subset_closedBall I.start I.length))
  have hc := measure_closedBall_fourier_sqrt μ hL
    ((I.start + I.length + (1 - I.length) / 2 : ℝ) : UnitAddCircle)
    (r := (1 - I.length) / 2)
    (div_nonneg (sub_nonneg.mpr I.length_le_one) (by norm_num)) hB hmode
  have hcs := measureReal_mono (μ := μ)
    (I.complement_subset_hull.trans
      (closedArcHull_subset_closedBall (I.start + I.length) (1 - I.length)))
  rw [probReal_compl_eq_one_sub I.measurable] at hcs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: a:fejer. The foundation's half-open arc interface satisfies
the same quantitative estimate, including wrapping and degenerate arcs. -/
theorem circleArc_discrepancy_le
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (I : CircleArc) {B : ℝ} (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) → ‖circleFourierMoment μ n‖ ≤ B) :
    |μ.real I.toSet - I.length| ≤ 2 / Real.sqrt L + (L : ℝ) * B :=
  arc_discrepancy_le μ hL I.asArcSet hB hmode

end GelfondSarnak.Fourier
