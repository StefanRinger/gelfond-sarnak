module

public import GelfondSarnak.Local.FiniteMoments

@[expose] public section

/-! # Exact replacement of a bounded original quantity on an unnormalized good event -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
namespace GelfondSarnak.Local

/-- Paper: b:sp-base, final good-event completion in b:local-window.
Replacing one unit-bounded nonnegative finite observable by an equal one on the original good event
costs only the original bad-event mass. The measure and every original marginal remain unchanged. -/
theorem integral_unit_replace_on_good {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : Ω → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (E : Set Ω) (heq : ∀ x ∈ E, f x = g x) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + μ.real Eᶜ := by
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hfi : Integrable f μ := Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf x).1] using (hf x).2))
  have hgi : Integrable g μ := Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hg x).1] using (hg x).2))
  have hgood : (∫ x in E, f x ∂μ) = ∫ x in E, g x ∂μ := setIntegral_congr_fun hE heq
  have hbad : (∫ x in Eᶜ, f x ∂μ) ≤ μ.real Eᶜ := by
    have h := setIntegral_mono_on hfi.integrableOn (integrable_const (1 : ℝ)).integrableOn
      hE.compl (fun x _ => (hf x).2)
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  rw [← integral_add_compl hE hfi]
  exact add_le_add (hgood.le.trans (setIntegral_le_integral hgi (Filter.Eventually.of_forall (fun x => (hg x).1)))) hbad

end GelfondSarnak.Local
