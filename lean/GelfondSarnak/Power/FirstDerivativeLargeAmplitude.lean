import GelfondSarnak.Power.LargeAmplitudeParameters
import GelfondSarnak.Power.FirstDerivativeCalculus

/-! # The first derivative large-amplitude estimate on original intervals

The derivative chain is required on exactly the original real interval.
The frequency amplitude and the phase are quantified after one common
threshold. The empty interval is handled by its actual empty sum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The actual
signed monotone first derivative bounds the unchanged original integer
sum, including the empty interval, without an extra endpoint hypothesis. -/
theorem first_derivative_intervalSum {F : ℕ → ℝ → ℝ} (A : ℤ) (L : ℕ)
    {gap : ℝ} (hgap : 0 < gap)
    (hF : DerivativeChainOn F 1 A ((A : ℝ) + L))
    (hb : SignedBoundsOn (F 1) (Ioo A ((A : ℝ) + L)) gap (1 / 2))
    (hm : MonotoneOn (F 1) (Ioo A ((A : ℝ) + L)) ∨
      AntitoneOn (F 1) (Ioo A ((A : ℝ) + L))) :
    ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤ 1 / gap := by
  by_cases hL : L = 0
  · subst L
    simpa only [intervalSum, Finset.range_zero, Finset.sum_empty, norm_zero] using
      (one_div_nonneg.mpr hgap.le)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  have heq : (A : ℝ) + (M + 1 : ℕ) = A + M + 1 := by push_cast; ring
  rw [heq] at hF hb hm
  have hd : DifferentiableOn ℝ (F 0) (Ioo (A : ℝ) (A + M + 1)) :=
    fun x hx => (hF.derivative 0 (by omega) x hx).differentiableAt.differentiableWithinAt
  have hv : ∀ x ∈ Ioo (A : ℝ) (A + M + 1), deriv (F 0) x = F 1 x :=
    fun x hx => (hF.derivative 0 (by omega) x hx).deriv
  have hmd : MonotoneOn (deriv (F 0)) (Ioo (A : ℝ) (A + M + 1)) ∨
      AntitoneOn (deriv (F 0)) (Ioo (A : ℝ) (A + M + 1)) := by
    rcases hm with hm | hm
    · left
      intro x hx y hy hxy
      rw [hv x hx, hv y hy]
      exact hm hx hy hxy
    · right
      intro x hx y hy hxy
      rw [hv x hx, hv y hy]
      exact hm hx hy hxy
  have hsum : ‖∑ n ∈ Finset.range (M + 1), e (F 0 ((A : ℝ) + n))‖ ≤ 1 / gap := by
    rcases hb with hb | hb
    · exact first_derivative_sum_of_deriv (F 0) A M hgap
        (hF.continuous 0 (by omega)) hd
        (fun x hx => by rw [hv x hx]; exact hb x hx) hmd
    · exact first_derivative_sum_of_negative_deriv (F 0) A M hgap
        (hF.continuous 0 (by omega)) hd
        (fun x hx => by rw [hv x hx]; exact hb x hx) hmd
  simpa only [intervalSum, Int.cast_add, Int.cast_natCast] using hsum

/-- Paper: b:sp-analytic. The original
frequency cutoff makes the actual first derivative upper bound at most
one half before the moving frequency and phase are supplied. -/
theorem eventual_firstDerivative_large_multiplier (r : ℕ) (hr : 2 ≤ r)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ amplitude : ℝ,
      0 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      amplitude * C * Y ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
  have hk : largeDerivativeKappa r ≤ 1 / 1000 :=
    (largeDerivative_exponent_margins (n := 1) (by omega) (by omega : 1 ≤ r) false).2.2.1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le (2 * C)
      (by norm_num : -(1 / 5 : ℝ) < 0)] with Y hY hconstant
  intro amplitude hamp0 hamp
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hproduct : amplitude * C * Y ^ (-(1 / 4 : ℝ)) ≤
      C * Y ^ (4 * largeDerivativeKappa r - 1 / 4) := by
    calc
      _ ≤ Y ^ (4 * largeDerivativeKappa r) * C * Y ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hamp hC)
          (Real.rpow_nonneg hYpos.le _)
      _ = C * (Y ^ (4 * largeDerivativeKappa r) * Y ^ (-(1 / 4 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hYpos]; congr 2
  have hsmall : C * Y ^ (4 * largeDerivativeKappa r - 1 / 4) ≤
      C * Y ^ (-(1 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hC
  rw [Real.rpow_zero] at hconstant
  nlinarith only [hproduct, hsmall, hconstant]

/-- Paper: b:sp-analytic. The genuine
first derivative data give the explicit original sum bound Y^(51/100),
uniformly before all amplitudes, phases, starts and lengths. -/
theorem eventual_firstDerivative_large_original_interval (r : ℕ) (hr : 2 ≤ r)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      DerivativeChainOn F 1 A ((A : ℝ) + L) →
      SignedBoundsOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-(51 / 100 : ℝ))) (amplitude * C * Y ^ (-(1 / 4 : ℝ))) →
      (MonotoneOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤ Y ^ (51 / 100 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_firstDerivative_large_multiplier r hr C hC] with Y hY hupper
  intro amplitude A L F hamp hampu hF hb hm
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hgap : 0 < Y ^ (-(51 / 100 : ℝ)) := Real.rpow_pos_of_pos hYpos _
  have hlower : Y ^ (-(51 / 100 : ℝ)) ≤ amplitude * Y ^ (-(51 / 100 : ℝ)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hamp hgap.le
  have hupper' := hupper amplitude (zero_le_one.trans hamp) hampu
  have hb' : SignedBoundsOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L))
      (Y ^ (-(51 / 100 : ℝ))) (1 / 2) := by
    rcases hb with hb | hb
    · left
      intro x hx
      exact ⟨hlower.trans (hb x hx).1, (hb x hx).2.trans hupper'⟩
    · right
      intro x hx
      exact ⟨(neg_le_neg hupper').trans (hb x hx).1,
        (hb x hx).2.trans (neg_le_neg hlower)⟩
  have hfinite := first_derivative_intervalSum A L hgap hF hb' hm
  simpa only [Real.rpow_neg hYpos.le, one_div, inv_inv] using hfinite

/-- Paper: b:sp-analytic. The actual
first derivative case has the same full ten-kappa original-scale saving
as the higher derivative cases, including every short original interval. -/
theorem eventual_firstDerivative_large_original_interval_tenKappa
    (r : ℕ) (hr : 2 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      DerivativeChainOn F 1 A ((A : ℝ) + L) →
      SignedBoundsOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-(51 / 100 : ℝ))) (amplitude * C * Y ^ (-(1 / 4 : ℝ))) →
      (MonotoneOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F 1) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        Y ^ (1 - 10 * largeDerivativeKappa r) := by
  have hk : largeDerivativeKappa r ≤ 1 / 1000 :=
    (largeDerivative_exponent_margins (n := 1) (by omega) (by omega : 1 ≤ r) false).2.2.1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_firstDerivative_large_original_interval r hr C hC] with Y hY hbound
  intro amplitude A L F hamp hampu hF hb hm
  exact (hbound amplitude A L F hamp hampu hF hb hm).trans
    (Real.rpow_le_rpow_of_exponent_le hY (by linarith))

end GelfondSarnak.PowerTransfer
