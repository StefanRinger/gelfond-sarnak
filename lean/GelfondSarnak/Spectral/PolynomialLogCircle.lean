import GelfondSarnak.Spectral.ScalarMass
import GelfondSarnak.Spectral.AdditiveCocycle
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Topology.Perfect

/-!
# Logarithmic inputs on the original frequency circle

The normalized Haar measure and the unit-circle parametrization used by
the Fourier cocycle are connected to Mathlib's logarithmic integrability
result for meromorphic functions. A nonzero polynomial has only finitely
many zeros on this circle. Consequently its genuine extended logarithmic
mean agrees with the integrable real logarithm, despite the different
conventions at zero.

These are the one-dimensional logarithmic inputs to scalar strictness.
The corresponding multivariable theorem and the transfer-polynomial
construction are not asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped ENNReal Topology Polynomial

/-- Paper: e:conventions. On the period-one frequency circle, the
specified probability Haar measure is exactly the standard volume. -/
theorem circleHaar_eq_volume : circleHaar = (volume : Measure FrequencyCircle) := by
  simpa [circleHaar] using
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

/-- Paper: e:scalar. The original first Fourier character is the
unit-circle parametrization after the exact change of variable `2*pi*t`. -/
theorem fourier_one_coe_eq_circleMap (t : ℝ) :
    fourier 1 (t : FrequencyCircle) = circleMap (0 : ℂ) 1 (2 * Real.pi * t) := by
  rw [fourier_coe_apply, circleMap]
  simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one, zero_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

/-- Paper: e:scalar. The real logarithm of a polynomial on the original
frequency circle is integrable. The zero polynomial is included because
`Real.log 0 = 0`; genuine extended logarithms are treated separately. -/
theorem integrable_log_norm_polynomial_circle (p : ℂ[X]) :
    Integrable (fun t : FrequencyCircle => Real.log ‖p.eval (fourier 1 t)‖)
      circleHaar := by
  have hi : IntervalIntegrable
      (fun θ : ℝ => Real.log ‖p.eval (circleMap 0 1 θ)‖)
      volume 0 (2 * Real.pi) := by
    rw [← circleIntegrable_def (fun z => Real.log ‖p.eval z‖)]
    exact (analyticOnNhd_id.aeval_polynomial p).meromorphicOn.circleIntegrable_log_norm
  have hi' : IntervalIntegrable
      (fun t : ℝ => Real.log ‖p.eval (fourier 1 (t : FrequencyCircle))‖)
      volume 0 1 := by
    simpa only [zero_div, div_self (ne_of_gt Real.two_pi_pos),
      fourier_one_coe_eq_circleMap] using hi.comp_mul_left (c := 2 * Real.pi)
  have hc : Continuous (fun t : FrequencyCircle => p.eval (fourier 1 t)) :=
    p.continuous.comp (fourier 1).continuous
  have hm : Measurable
      (fun t : FrequencyCircle => Real.log ‖p.eval (fourier 1 t)‖) :=
    Real.measurable_log.comp hc.norm.measurable
  have hq : MeasurePreserving ((↑) : ℝ → FrequencyCircle)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) volume := by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [circleHaar_eq_volume]
  exact (hq.integrable_comp hm.aestronglyMeasurable).mp hi'.1

/-- Paper: e:scalar. A nonzero polynomial is nonzero almost everywhere
for the actual frequency-circle Haar measure: its circle zero set is
finite because the first Fourier character is injective. -/
theorem polynomial_circle_nonzero_ae (p : ℂ[X]) (hp : p ≠ 0) :
    ∀ᵐ t ∂circleHaar, p.eval (fourier 1 t) ≠ 0 := by
  have hfinite : {t : FrequencyCircle | p.eval (fourier 1 t) = 0}.Finite := by
    simpa only [Set.preimage_setOf_eq, Polynomial.IsRoot] using
      Set.Finite.preimage fourier_one_injective.injOn
        (Polynomial.finite_setOfPred_isRoot hp)
  letI : Measure.IsAddHaarMeasure circleHaar := by
    unfold circleHaar
    infer_instance
  letI : Nontrivial Circle := by
    refine ⟨⟨1, -1, ?_⟩⟩
    intro h
    have hc := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at hc
  letI : Nontrivial FrequencyCircle :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toEquiv.nontrivial
  letI : PerfectSpace FrequencyCircle := inferInstance
  letI : NullSingletonClass circleHaar := inferInstance
  simpa only [Set.mem_setOf_eq] using hfinite.countable.ae_notMem circleHaar

/-- Paper: e:scalar and e:uniform-fibres. If a phase function is nonzero
almost everywhere and its real log norm is integrable, its genuine
extended logarithmic mean is exactly that real integral. -/
theorem extendedLogMean_eq_integral_log {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ)
    (hnonzero : ∀ᵐ x ∂μ, f x ≠ 0)
    (hlog : Integrable (fun x => Real.log ‖f x‖) μ) :
    extendedLogMean μ f = ((∫ x, Real.log ‖f x‖ ∂μ : ℝ) : EReal) := by
  have hpos : (fun x => (ENNReal.log (ENNReal.ofReal ‖f x‖)).toENNReal) =ᵐ[μ]
      (fun x => ENNReal.ofReal (Real.log ‖f x‖)) := by
    filter_upwards [hnonzero] with x hx
    rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hx), EReal.real_coe_toENNReal]
  have hneg : (fun x => (-ENNReal.log (ENNReal.ofReal ‖f x‖)).toENNReal) =ᵐ[μ]
      (fun x => ENNReal.ofReal (-Real.log ‖f x‖)) := by
    filter_upwards [hnonzero] with x hx
    rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hx), ← EReal.coe_neg,
      EReal.real_coe_toENNReal]
  have hposfin : (∫⁻ x, ENNReal.ofReal (Real.log ‖f x‖) ∂μ) ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hlog.2).ne
  have hneglog : Integrable (fun x => -Real.log ‖f x‖) μ := hlog.neg
  have hnegfin : (∫⁻ x, ENNReal.ofReal (-Real.log ‖f x‖) ∂μ) ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hneglog.2).ne
  unfold extendedLogMean
  rw [lintegral_congr_ae hpos, lintegral_congr_ae hneg,
    ← EReal.coe_ennreal_toReal hposfin, ← EReal.coe_ennreal_toReal hnegfin,
    ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hlog]

/-- Paper: e:scalar and e:uniform-fibres. For a nonzero polynomial on
the original frequency circle, the actual extended logarithmic mean is
finite and is represented by the usual real logarithmic integral. -/
theorem polynomial_circle_extendedLogMean (p : ℂ[X]) (hp : p ≠ 0) :
    extendedLogMean circleHaar (fun t : FrequencyCircle => p.eval (fourier 1 t)) =
      ((∫ t : FrequencyCircle, Real.log ‖p.eval (fourier 1 t)‖ ∂circleHaar : ℝ) :
        EReal) := by
  exact extendedLogMean_eq_integral_log circleHaar _
    (polynomial_circle_nonzero_ae p hp) (integrable_log_norm_polynomial_circle p)

end GelfondSarnak.Spectral
