module

public import GelfondSarnak.Differencing.FiniteLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! # Exact measures for finite original nonnegative weights -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Probability

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The original weighted measure, without normalization or removal of zero weights. -/
def finiteWeightMeasure (w : Ω → ℝ) : Measure Ω :=
  Measure.sum (fun x => ENNReal.ofReal (w x) • Measure.dirac x)

instance finiteWeightMeasure_finite (w : Ω → ℝ) : IsFiniteMeasure (finiteWeightMeasure w) := by
  letI (x : Ω) : IsFiniteMeasure (ENNReal.ofReal (w x) • Measure.dirac x) :=
    ⟨by simp⟩
  unfold finiteWeightMeasure
  infer_instance

/-- Paper: original data measures in b:local-window.
The Bochner integral is exactly the original finite weighted sum. -/
theorem finiteWeightMeasure_integral (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    (∫ x, f x ∂finiteWeightMeasure w) = ∑ x, w x * f x := by
  rw [finiteWeightMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]

/-- Paper: original data measures in b:local-window.
Complex integrals have the same literal finite-sum interpretation. -/
theorem finiteWeightMeasure_complex (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → ℂ) :
    (∫ x, f x ∂finiteWeightMeasure w) = ∑ x, (w x : ℂ) * f x := by
  rw [finiteWeightMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (hw _), Complex.real_smul]

/-- Paper: original data measures in b:local-window.
The original total mass is the sum of its nonnegative weights. -/
theorem finiteWeightMeasure_mass (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (finiteWeightMeasure w).real univ = ∑ x, w x := by
  have h := finiteWeightMeasure_integral w hw (fun _ => 1)
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- Paper: b:sp-base, b:sp-marg, b:sp-mix.
Every original event mass is exactly its finite weighted indicator sum. -/
theorem finiteWeightMeasure_event (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (E : Set Ω) :
    (finiteWeightMeasure w).real E = ∑ x, w x * (if x ∈ E then 1 else 0) := by
  have hE : MeasurableSet E := Set.toFinite E |>.measurableSet
  have h := finiteWeightMeasure_integral w hw (E.indicator (fun _ => (1 : ℝ)))
  rw [integral_indicator hE, setIntegral_const] at h
  simpa only [smul_eq_mul, mul_one, Set.indicator_apply] using h

end GelfondSarnak.Probability
