module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Haar averaging and the Cauchy--Schwarz cube step

Independent finite grid translations may be inserted into a Haar
integral without changing it. This avoids conditioning a Haar input on
its cell: the finite carry estimate is applied to every fixed translated
input, and then integrated.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

/-- Paper: `b:lem-randomoffsets`, Cauchy--Schwarz against the constant function on a probability
space. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have hlin : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul (2 * c)
  have hsub : Integrable (fun x => f x ^ 2 - (2 * c) * f x) μ := hf₂.sub hlin
  have heq : (∫ x, (f x - c) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - c ^ 2 := by
    calc
      (∫ x, (f x - c) ^ 2 ∂μ) =
          ∫ x, (f x ^ 2 - (2 * c) * f x) + c ^ 2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by
        rw [integral_add hsub (integrable_const (c ^ 2)),
          integral_sub hf₂ hlin, integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
        change (∫ x, f x ^ 2 ∂μ) - 2 * c * c + c ^ 2 = _
        ring
  have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [heq] at hnonneg
  exact sub_nonneg.1 hnonneg

/-- Paper: `b:lem-randomoffsets`, replacing the second base point by an independent increment. -/
theorem haar_double_correlation_eq_norm_sq {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] (μ : Measure G) [IsAddLeftInvariant μ]
    (f : G → ℂ) :
    (∫ x, ∫ t, f x * conj (f (x + t)) ∂μ ∂μ) = (‖∫ x, f x ∂μ‖ ^ 2 : ℝ) := by
  have htrans (x : G) : (∫ t, conj (f (x + t)) ∂μ) = conj (∫ t, f t ∂μ) := by
    rw [integral_conj, integral_add_left_eq_self]
  simp_rw [integral_const_mul, htrans]
  rw [integral_mul_const, Complex.mul_conj']
  norm_cast

/-- Paper: `b:lem-randomoffsets`, the square of the norm-averaged cube is bounded by the next cube.
-/
theorem sq_mean_norm_le_haar_correlation {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (f : Z → G → ℂ) (hfm : Measurable (fun p : Z × G => f p.1 p.2))
    (hbound : ∀ z x, ‖f z x‖ ≤ 1) :
    (∫ z, ‖∫ x, f z x ∂μ‖ ∂ν) ^ 2 ≤
      (∫ z, ∫ x, ∫ t, f z x * conj (f z (x + t)) ∂μ ∂μ ∂ν).re := by
  have hfi : Integrable (fun p : Z × G => f p.1 p.2) (ν.prod μ) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hbound p.1 p.2)
  have hi : Integrable (fun z => ∫ x, f z x ∂μ) ν := hfi.integral_prod_left
  have hb (z : Z) : ‖∫ x, f z x ∂μ‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := μ) (Filter.Eventually.of_forall fun x => hbound z x)
  have hi₂ : Integrable (fun z => ‖∫ x, f z x ∂μ‖ ^ 2) ν := by
    apply Integrable.of_bound (hi.norm.aestronglyMeasurable.pow 2) 1
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖∫ x, f z x ∂μ‖ ^ 2 ≤ 1
    nlinarith [norm_nonneg (∫ x, f z x ∂μ), hb z]
  have hcs := sq_integral_le_integral_sq ν (fun z => ‖∫ x, f z x ∂μ‖) hi.norm hi₂
  simp_rw [haar_double_correlation_eq_norm_sq]
  rw [integral_complex_ofReal]
  exact hcs

/-- Paper: `b:lem-randomoffsets`, inserting uniform finite translations preserves a Haar average. -/
theorem integral_uniform_translate {G ι : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [Fintype ι] [Nonempty ι]
    (μ : Measure G) [IsAddLeftInvariant μ] (f : G → ℂ) (hf : Integrable f μ)
    (shift : ι → G) :
    (∫ x, (Fintype.card ι : ℂ)⁻¹ * ∑ u : ι, f (shift u + x) ∂μ) = ∫ x, f x ∂μ := by
  rw [integral_const_mul, integral_finsetSum _ (fun u _ => hf.comp_add_left (shift u))]
  simp_rw [integral_add_left_eq_self]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Paper: `b:lem-randomoffsets`, a uniform finite-translation bound controls the original Haar
integral. -/
theorem norm_haar_integral_le_of_uniform_translate {G ι : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [Fintype ι] [Nonempty ι]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (f : G → ℂ) (hf : Integrable f μ) (shift : ι → G) (B : ℝ)
    (hbound : ∀ x, ‖(Fintype.card ι : ℂ)⁻¹ * ∑ u : ι, f (shift u + x)‖ ≤ B) :
    ‖∫ x, f x ∂μ‖ ≤ B := by
  rw [← integral_uniform_translate μ f hf shift]
  simpa using norm_integral_le_of_norm_le_const
    (μ := μ) (Filter.Eventually.of_forall hbound)

end GelfondSarnak
