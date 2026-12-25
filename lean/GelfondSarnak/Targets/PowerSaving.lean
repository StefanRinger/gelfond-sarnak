import GelfondSarnak.Targets.Common
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorbing fixed logarithmic losses

The estimates are only specialized after the defect is bounded away from
zero. They never claim a uniform power saving for variable vanishing defects.
-/

set_option autoImplicit false

open Filter

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- Paper: master:B, global:uniform.
Fixed powers of logarithms, including the extra prime-normalization
logarithm, are eventually absorbed by any positive power. -/
theorem eventually_log_power_mul_log_le (power saving : ℝ) (saving_pos : 0 < saving) :
    ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 1 ≤ Real.log x ∧
      (Real.log (2 * x)) ^ power * Real.log x ≤
        (2 : ℝ) ^ (saving / 2) * x ^ saving := by
  have hhalf : 0 < saving / 2 := half_pos saving_pos
  have hpow := (isLittleO_log_rpow_rpow_atTop power hhalf).bound (show (0 : ℝ) < 1 by norm_num)
  have hlog := (isLittleO_log_rpow_atTop hhalf).bound (show (0 : ℝ) < 1 by norm_num)
  have hdouble : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  filter_upwards [hdouble.eventually hpow, hlog,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hp hl hlogx hx
  have hxpos : 0 < x := by linarith
  have hlogtwo : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hp' : (Real.log (2 * x)) ^ power ≤ (2 * x) ^ (saving / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogtwo power), one_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 2 * x) (saving / 2))] using hp
  have hl' : Real.log x ≤ x ^ (saving / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log x), one_mul,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le (saving / 2))] using hl
  refine ⟨hx, hlogx, ?_⟩
  calc
    _ ≤ (2 * x) ^ (saving / 2) * x ^ (saving / 2) :=
      mul_le_mul hp' hl' (by linarith) (Real.rpow_nonneg (by linarith) _)
    _ = (2 : ℝ) ^ (saving / 2) *
        (x ^ (saving / 2) * x ^ (saving / 2)) := by
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      ring
    _ = (2 : ℝ) ^ (saving / 2) * x ^ saving := by
      rw [← Real.rpow_add hxpos]
      congr 2
      ring

/-- Paper: master:B, global:uniform.
An exponential defect gain with fixed positive defect absorbs the
logarithmic weight loss and any bounded initial error, including the
additional `1 / log x` saving required for prime starts. -/
theorem eventually_envelope_power_saving (C₀ power gain initial : ℝ)
    (C₀_pos : 0 < C₀) (gain_pos : 0 < gain) (initial_nonneg : 0 ≤ initial) :
    ∃ eta C : ℝ, 0 < eta ∧ 0 < C ∧
      ∀ᶠ x : ℝ in atTop,
        2 ≤ x ∧ 1 ≤ Real.log x ∧
        C₀ * x * (Real.log (2 * x)) ^ power * Real.exp (-gain * Real.log x) + initial ≤
          C * x ^ (1 - eta) / Real.log x := by
  let eta : ℝ := min (gain / 2) (1 / 2)
  have heta : 0 < eta := lt_min (half_pos gain_pos) (by norm_num)
  have heta_gain : eta ≤ gain / 2 := min_le_left _ _
  have heta_half : eta ≤ 1 / 2 := min_le_right _ _
  have hremain : 0 < 1 - eta := by linarith
  let factor : ℝ := (2 : ℝ) ^ ((gain / 2) / 2)
  have hfactor : 0 < factor := Real.rpow_pos_of_pos (by norm_num) _
  let C : ℝ := C₀ * factor + initial
  have hC : 0 < C := add_pos_of_pos_of_nonneg (mul_pos C₀_pos hfactor) initial_nonneg
  refine ⟨eta, C, heta, hC, ?_⟩
  have hlogprefix := (isLittleO_log_rpow_atTop hremain).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_log_power_mul_log_le power (gain / 2) (half_pos gain_pos),
    hlogprefix] with x hx hprefix
  rcases hx with ⟨hx, hlogx, hp⟩
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hprefix' : Real.log x ≤ x ^ (1 - eta) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogpos.le, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le (1 - eta))] using hprefix
  have hexp : Real.exp (-gain * Real.log x) = x ^ (-gain) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  have hweight :
      (C₀ * x * (Real.log (2 * x)) ^ power * Real.exp (-gain * Real.log x)) *
        Real.log x ≤ C₀ * factor * x ^ (1 - eta) := by
    calc
      _ = C₀ * x * x ^ (-gain) *
          ((Real.log (2 * x)) ^ power * Real.log x) := by rw [hexp]; ring
      _ ≤ C₀ * x * x ^ (-gain) * (factor * x ^ (gain / 2)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = C₀ * factor * x ^ (1 - gain / 2) := by
        rw [show (1 - gain / 2 : ℝ) = 1 + (-gain) + gain / 2 by ring,
          Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_one]
        ring
      _ ≤ C₀ * factor * x ^ (1 - eta) := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos C₀_pos hfactor).le
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine ⟨hx, hlogx, (le_div_iff₀ hlogpos).mpr ?_⟩
  calc
    _ = (C₀ * x * (Real.log (2 * x)) ^ power * Real.exp (-gain * Real.log x)) *
        Real.log x + initial * Real.log x := by ring
    _ ≤ C₀ * factor * x ^ (1 - eta) + initial * x ^ (1 - eta) :=
      add_le_add hweight (mul_le_mul_of_nonneg_left hprefix' initial_nonneg)
    _ = C * x ^ (1 - eta) := by dsimp [C]; ring

end
end Targets
end GelfondSarnak
