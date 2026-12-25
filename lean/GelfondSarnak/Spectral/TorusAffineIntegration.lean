import GelfondSarnak.Spectral.AffineTorusPolynomials
import Mathlib.MeasureTheory.Group.Prod

/-!
# Haar and Fubini transfer from actual affine circles

The affine averaging map preserves the original probability Haar measure.
Uniform one-dimensional logarithmic bounds therefore imply genuine
integrability on the full letter torus. Almost-everywhere nonvanishing is
transferred by the same map and the measurable product theorem.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory MeasureTheory.Measure

/-- Paper: e:scalar. The original affine circle depends continuously
on both its basepoint and its circle parameter. -/
theorem continuous_torusAffineLine {d : ℕ} (v : Fin d → ℤ) :
    Continuous (fun z : (Fin d → FrequencyCircle) × FrequencyCircle =>
      torusAffineLine v z.1 z.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : (Fin d → FrequencyCircle) × FrequencyCircle =>
    z.1 i + v i • z.2)
  fun_prop

/-- Paper: e:scalar. Averaging actual affine circles over all
basepoints preserves the original full-torus probability Haar measure. -/
theorem torusAffineLine_measurePreserving {d : ℕ} (v : Fin d → ℤ) :
    MeasurePreserving
      (fun z : (Fin d → FrequencyCircle) × FrequencyCircle => torusAffineLine v z.1 z.2)
      ((letterTorusHaar d).prod circleHaar) (letterTorusHaar d) := by
  letI : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  letI : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar
    infer_instance
  have hm : Measurable (fun z : FrequencyCircle × (Fin d → FrequencyCircle) =>
      torusAffineLine v z.2 z.1) :=
    ((continuous_torusAffineLine v).comp continuous_swap).measurable
  have hs : MeasurePreserving
      (fun z : FrequencyCircle × (Fin d → FrequencyCircle) =>
        (z.1, torusAffineLine v z.2 z.1))
      (circleHaar.prod (letterTorusHaar d)) (circleHaar.prod (letterTorusHaar d)) := by
    refine (MeasurePreserving.id circleHaar).skew_product
      (g := fun t x => torusAffineLine v x t) hm ?_
    exact Filter.Eventually.of_forall fun t =>
      (measurePreserving_add_right (letterTorusHaar d) (fun i => v i • t)).map_eq
  exact measurePreserving_snd.comp (hs.comp measurePreserving_swap)

/-- Paper: e:scalar. Actual affine almost-everywhere nonvanishing
implies nonvanishing for the original full-torus Haar measure. -/
theorem torus_nonzero_ae_of_affine {d : ℕ}
    (f : C((Fin d → FrequencyCircle), ℂ)) (v : Fin d → ℤ)
    (hline : ∀ x : Fin d → FrequencyCircle,
      ∀ᵐ t ∂circleHaar, f (torusAffineLine v x t) ≠ 0) :
    ∀ᵐ x ∂letterTorusHaar d, f x ≠ 0 := by
  have hmeas : MeasurableSet {x | f x ≠ 0} :=
    (isClosed_eq f.continuous continuous_const).measurableSet.compl
  have hprod : ∀ᵐ z ∂(letterTorusHaar d).prod circleHaar,
      f (torusAffineLine v z.1 z.2) ≠ 0 := by
    apply (ae_prod_iff_ae_ae ((continuous_torusAffineLine v).measurable hmeas)).mpr
    exact Filter.Eventually.of_forall hline
  have hp := torusAffineLine_measurePreserving v
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable hmeas).mpr hprod

/-- Paper: e:scalar. Uniform L1 bounds for the real logarithms on
the actual affine circles give real-log integrability on the full torus. -/
theorem torus_log_integrable_of_affine_bound {d : ℕ}
    (f : C((Fin d → FrequencyCircle), ℂ)) (v : Fin d → ℤ) (C : ℝ)
    (hline : ∀ x : Fin d → FrequencyCircle,
      Integrable (fun t => Real.log ‖f (torusAffineLine v x t)‖) circleHaar)
    (hbound : ∀ x : Fin d → FrequencyCircle,
      (∫ t : FrequencyCircle, |Real.log ‖f (torusAffineLine v x t)‖| ∂circleHaar) ≤ C) :
    Integrable (fun x => Real.log ‖f x‖) (letterTorusHaar d) := by
  have hm : AEStronglyMeasurable
      (fun z : (Fin d → FrequencyCircle) × FrequencyCircle =>
        Real.log ‖f (torusAffineLine v z.1 z.2)‖)
      ((letterTorusHaar d).prod circleHaar) :=
    (Real.measurable_log.comp
      (f.continuous.comp (continuous_torusAffineLine v)).norm.measurable).aestronglyMeasurable
  have hb : Integrable (fun x : Fin d → FrequencyCircle =>
      ∫ t : FrequencyCircle, ‖Real.log ‖f (torusAffineLine v x t)‖‖ ∂circleHaar)
      (letterTorusHaar d) := by
    refine (integrable_const C).mono' hm.norm.integral_prod_right' ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simpa only [Real.norm_eq_abs] using hbound x
  have hi := (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall hline, hb⟩
  exact (torusAffineLine_measurePreserving v).integrable_comp
    (Real.measurable_log.comp f.continuous.norm.measurable).aestronglyMeasurable |>.mp hi

end GelfondSarnak.Spectral
