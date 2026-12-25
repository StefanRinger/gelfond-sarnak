module

public import GelfondSarnak.Fourier.PositiveKernel

@[expose] public section

/-! # Concentration of the finite positive recurrence test -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Metric

namespace GelfondSarnak.Fourier

/-- A half-open arc centered at zero with the prescribed length. -/
def centeredArc (r : ℝ) (hr : 0 ≤ r) (hrone : r ≤ 1) : CircleArc where
  start := -r / 2
  length := r
  length_nonneg := hr
  length_le_one := hrone

/-- Paper: a:weyl-inverse. -/
theorem centeredArc_norm_le (r : ℝ) (hr : 0 ≤ r) (hrone : r ≤ 1)
    (x : UnitAddCircle) (hx : x ∈ (centeredArc r hr hrone).toSet) : ‖x‖ ≤ r / 2 := by
  have h := (closedArcHull_subset_closedBall (-r / 2) r)
    ((centeredArc r hr hrone).asArcSet.subset_hull hx)
  have hz : ((-r / 2 + r / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [show -r / 2 + r / 2 = 0 by ring]
    rfl
  rw [hz] at h
  simpa only [Metric.mem_closedBall, dist_zero_right] using h

/-- Paper: a:weyl-inverse. The positive finite test is small outside twice
the underlying arc length, with a bound uniform in the point and the frequency. -/
theorem positiveArcKernel_far_bound {L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length)
    (centered : ∀ y ∈ I.toSet, ‖y‖ ≤ I.length / 2)
    (x : UnitAddCircle) (hx : 2 * I.length < ‖x‖) :
    positiveArcKernel L I x ≤ 1 / (4 * (L : ℝ) * I.length) := by
  let C : ℝ := 1 / (4 * (L : ℝ) * I.length ^ 2)
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hvolume : volume.real I.toSet = I.length := by
    rw [measureReal_def, I.volume_toSet, ENNReal.toReal_ofReal I.length_nonneg]
  have hkernel (y z : UnitAddCircle) (hy : y ∈ I.toSet) (hz : z ∈ I.toSet) :
      fejerKernel L (x + y - z) ≤ C := by
    have htriangle : ‖x‖ ≤ ‖x + y - z‖ + ‖y‖ + ‖z‖ := by
      calc
        _ = ‖((x + y - z) - y) + z‖ := by congr 1; abel
        _ ≤ ‖(x + y - z) - y‖ + ‖z‖ := norm_add_le _ _
        _ ≤ (‖x + y - z‖ + ‖y‖) + ‖z‖ :=
          add_le_add (norm_sub_le _ _) (le_refl _)
    have hfar : I.length < ‖x + y - z‖ := by
      linarith [centered y hy, centered z hz]
    have hpos : 0 < ‖x + y - z‖ := hI.trans hfar
    apply (fejer_kernel_le_inv_sq (by omega : 1 ≤ L) _ hpos).trans
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ I.length_nonneg hfar.le 2
  have hsmooth (y : UnitAddCircle) (hy : y ∈ I.toSet) :
      fejerSmoothedSet L I.toSet (x + y) ≤ I.length * C := by
    have hcont : Continuous fun z : UnitAddCircle => fejerKernel L (x + y - z) :=
      (continuous_fejer_kernel L).comp (continuous_const.sub continuous_id)
    have hint : IntegrableOn (fun z : UnitAddCircle => fejerKernel L (x + y - z)) I.toSet :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ _z in I.toSet, C :=
        setIntegral_mono_on hint (integrable_const C) I.measurableSet_toSet (fun z hz => hkernel y z hy hz)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, hvolume]
  have hcont : Continuous fun y : UnitAddCircle => fejerSmoothedSet L I.toSet (x + y) :=
    (continuous_fejerSmoothedSet L _).comp (continuous_const.add continuous_id)
  have hint : IntegrableOn (fun y : UnitAddCircle => fejerSmoothedSet L I.toSet (x + y)) I.toSet :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold positiveArcKernel
  calc
    _ ≤ (∫ _y in I.toSet, I.length * C) / I.length :=
      div_le_div_of_nonneg_right
        (setIntegral_mono_on hint (integrable_const _) I.measurableSet_toSet hsmooth) I.length_nonneg
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, hvolume]
      dsimp [C]
      field_simp

end GelfondSarnak.Fourier
