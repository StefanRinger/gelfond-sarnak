module

public import GelfondSarnak.Fourier.FejerMeasure

@[expose] public section

/-! # Finite Fourier smoothing of arbitrary measurable circle sets -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Complex Finset
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Fourier

/-- Paper: a:fejer. -/
theorem fourier_sub_argument (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x - y) = fourier n x * fourier (-n) y := by
  simp only [fourier_apply, smul_sub, sub_eq_add_neg, AddCircle.toCircle_add,
    Circle.coe_mul, fourier_neg', fourier_neg, neg_smul, smul_add, smul_neg]

/-- The finite Fejér convolution of a set indicator. -/
def fejerSmoothedSet (L : ℕ) (A : Set UnitAddCircle) (x : UnitAddCircle) : ℝ :=
  ∫ y in A, fejerKernel L (x - y)

/-- Fourier coefficients of the finite smoothing, written as exact integrals. -/
def fejerSetCoefficient (L : ℕ) (A : Set UnitAddCircle) (n : ℤ) : ℂ :=
  (fejerWeight L n : ℂ) * ∫ y in A, fourier (-n) y

/-- Paper: a:fejer. Exact finite expansion of the smoothed indicator. -/
theorem fejerSmoothedSet_expansion (L : ℕ) (A : Set UnitAddCircle) (x : UnitAddCircle) :
    (fejerSmoothedSet L A x : ℂ) =
      ∑ n ∈ fejerFrequencies L, fejerSetCoefficient L A n * fourier n x := by
  classical
  unfold fejerSmoothedSet
  rw [← integral_complex_ofReal]
  simp_rw [← fejer_fourier_expansion, fourier_sub_argument, ← mul_assoc]
  have hint (n : ℤ) : Integrable
      (fun y : UnitAddCircle => (fejerWeight L n : ℂ) * fourier n x * fourier (-n) y)
      (volume.restrict A) :=
    ((fourier (-n)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_finsetSum _ (fun n _ => hint n)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  unfold fejerSetCoefficient
  ring

/-- Paper: a:fejer. -/
theorem continuous_fejerSmoothedSet (L : ℕ) (A : Set UnitAddCircle) :
    Continuous (fejerSmoothedSet L A) := by
  have hc : Continuous fun x : UnitAddCircle =>
      ∑ n ∈ fejerFrequencies L, fejerSetCoefficient L A n * fourier n x :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul (fourier n).continuous)
  have heq : fejerSmoothedSet L A = fun x =>
      (∑ n ∈ fejerFrequencies L, fejerSetCoefficient L A n * fourier n x).re := by
    funext x
    rw [← fejerSmoothedSet_expansion]
    rfl
  rw [heq]
  exact Complex.continuous_re.comp hc

/-- Paper: a:fejer. -/
theorem fejerSmoothedSet_nonneg (L : ℕ) (A : Set UnitAddCircle) (x : UnitAddCircle) :
    0 ≤ fejerSmoothedSet L A x :=
  integral_nonneg (fun _ => fejer_kernel_nonneg _ _)

/-- Paper: a:fejer. -/
theorem fejerSetCoefficient_zero {L : ℕ} (hL : 0 < L) (A : Set UnitAddCircle) :
    fejerSetCoefficient L A 0 = (volume.real A : ℂ) := by
  simp [fejerSetCoefficient, fejer_weight_zero hL, fourier_zero, Measure.real]

/-- Paper: a:fejer. Every smoothed coefficient is bounded by its
nonnegative Fejér weight, uniformly in the chosen set. -/
theorem norm_fejerSetCoefficient_le (L : ℕ) (A : Set UnitAddCircle) (n : ℤ) :
    ‖fejerSetCoefficient L A n‖ ≤ fejerWeight L n := by
  have hint : ‖∫ y in A, fourier (-n) y‖ ≤ 1 := by
    calc
      _ ≤ ∫ y in A, ‖fourier (-n) y‖ := norm_integral_le_integral_norm _
      _ = volume.real A := by simp [fourier_apply, Circle.norm_coe]
      _ ≤ 1 := by
        have h := measureReal_mono (μ := (volume : Measure UnitAddCircle)) (subset_univ A)
        simpa only [measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one] using h
  unfold fejerSetCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejer_weight_nonneg L n)]
  simpa using mul_le_mul_of_nonneg_left hint (fejer_weight_nonneg L n)

/-- Paper: a:fejer. Fourier control bounds the error of every finite
Fejér-smoothed set by `L * B`. -/
theorem integral_fejerSmoothedSet_error_le
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (A : Set UnitAddCircle) {B : ℝ} (hB : 0 ≤ B)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) → ‖circleFourierMoment μ n‖ ≤ B) :
    |(∫ x, fejerSmoothedSet L A x ∂μ) - volume.real A| ≤ (L : ℝ) * B := by
  classical
  have h := norm_integral_fourier_polynomial_sub_constant μ (fejerFrequencies L)
    (zero_mem_fejer_frequencies hL) (fejerSetCoefficient L A) B hB
    (fun n hn hnzero => hmode n hnzero (fejer_frequency_bound hn))
  simp_rw [← fejerSmoothedSet_expansion] at h
  rw [integral_complex_ofReal, fejerSetCoefficient_zero hL, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  apply h.trans
  calc
    _ ≤ B * ∑ n ∈ (fejerFrequencies L).erase 0, fejerWeight L n := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact Finset.sum_le_sum (fun n _ => norm_fejerSetCoefficient_le L A n)
    _ ≤ B * ∑ n ∈ fejerFrequencies L, fejerWeight L n := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun n _ _ => fejer_weight_nonneg L n)
    _ = _ := by rw [sum_fejer_weights hL]; ring

end GelfondSarnak.Fourier
