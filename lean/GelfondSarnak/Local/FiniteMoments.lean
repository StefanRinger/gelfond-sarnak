module

public import GelfondSarnak.Local.FiniteCarryMeasure
public import GelfondSarnak.Local.PowerClosing
public import GelfondSarnak.Differencing.Cubes
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Good-event completion and Jensen for arbitrary finite original measures -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set

namespace GelfondSarnak.Local

private theorem integrable_unit_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hnonneg : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall
    (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)] using hone x))

/-- Paper: final roots in b:local-window.
Jensen applies to the actual original probability law and nonnegative values. -/
theorem probability_real_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hnonneg : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1) (n : ℕ) :
    (∫ x, f x ∂μ) ^ n ≤ ∫ x, f x ^ n ∂μ := by
  have hFi := integrable_unit_real μ f hf hnonneg hone
  have hPi := integrable_unit_real μ (fun x => f x ^ n) (hf.pow_const n)
    (fun x => pow_nonneg (hnonneg x) n) (fun x => pow_le_one₀ (hnonneg x) (hone x))
  exact (convexOn_pow (𝕜 := ℝ) n).map_integral_le (continuous_pow n).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall hnonneg) hFi hPi

/-- Paper: final roots in b:local-window.
An arbitrary finite original measure has the same power-saving conclusion
with the explicit constant max(total mass, moment constant). Normalization
is global; no conditioning on a good event takes place. -/
theorem finite_measure_power_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hnonneg : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1)
    {Q ξ K : ℝ} (hQ : 0 < Q) (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    (hmoment : (∫ x, f x ^ n ∂μ) ≤ K * Q ^ (-ξ)) :
    (∫ x, f x ∂μ) ≤ max (μ.real univ) K * Q ^ (-ξ / (n : ℝ)) := by
  by_cases hμ : μ = 0
  · subst μ
    simp only [integral_zero_measure, measureReal_zero_apply, max_eq_right hK]
    positivity
  · letI : NeZero μ := ⟨hμ⟩
    let M := μ.real univ
    have hM : 0 < M := measureReal_univ_pos
    let ν : Measure Ω := (μ univ)⁻¹ • μ
    letI : IsProbabilityMeasure ν := ⟨by
      change ((μ univ)⁻¹ • μ) univ = 1
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (NeZero.ne (μ univ)) (by finiteness)⟩
    have hJ := probability_real_moment ν f hf hnonneg hone n
    have hnorm : (∫ x, f x ∂ν) ^ n ≤ (K / M) * Q ^ (-ξ) := by
      apply hJ.trans
      simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      change M⁻¹ * (∫ x, f x ^ n ∂μ) ≤ (K / M) * Q ^ (-ξ)
      have h := mul_le_mul_of_nonneg_left hmoment (inv_nonneg.mpr hM.le)
      simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hroot := power_bound_root hQ (div_nonneg hK hM.le) hn hnorm
    simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hroot
    have hscaled := mul_le_mul_of_nonneg_left hroot hM.le
    calc
      (∫ x, f x ∂μ) = M * (M⁻¹ * ∫ x, f x ∂μ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      _ ≤ M * (max 1 (K / M) * Q ^ (-ξ / (n : ℝ))) := hscaled
      _ = _ := by rw [← mul_assoc, mass_mul_normalized_constant hM]

/-- Paper: lower elimination and final roots in b:local-window.
The original bad-event mass is added by the unit bound, without changing
any drawing or offset law on the good event. -/
theorem complete_good_event_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hnonneg : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1) (n : ℕ)
    (E : Set Ω) (hE : MeasurableSet E) {K B σ : ℝ}
    (hgood : (∫ x in E, f x ^ n ∂μ) ≤ K * σ)
    (hbad : μ.real Eᶜ ≤ B * σ) : (∫ x, f x ^ n ∂μ) ≤ (K + B) * σ := by
  have hPi := integrable_unit_real μ (fun x => f x ^ n) (hf.pow_const n)
    (fun x => pow_nonneg (hnonneg x) n) (fun x => pow_le_one₀ (hnonneg x) (hone x))
  have hcomp : (∫ x in Eᶜ, f x ^ n ∂μ) ≤ μ.real Eᶜ := by
    have h := setIntegral_mono_on hPi.integrableOn (integrable_const (1 : ℝ)).integrableOn
      hE.compl (fun x _ => pow_le_one₀ (hnonneg x) (hone x) (n := n))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  rw [← integral_add_compl hE hPi]
  nlinarith

end GelfondSarnak.Local
