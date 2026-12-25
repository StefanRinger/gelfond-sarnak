module

public import GelfondSarnak.Fourier.GeometricSum
public import GelfondSarnak.Foundation.CircleMeasure

@[expose] public section

/-! # The finite Fejér kernel as a probability density

The statements below compute the frequency support and the Haar integral
directly from the finite expansion.
-/

set_option autoImplicit false

noncomputable section

open Finset MeasureTheory Complex
open scoped BigOperators

namespace GelfondSarnak.Fourier

/-- Paper: a:fejer. -/
theorem fejer_frequency_bound {L : ℕ} {c : ℤ} (hc : c ∈ fejerFrequencies L) :
    |c| < (L : ℤ) := by
  classical
  obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hc
  have ha := a.isLt
  have hb := b.isLt
  rw [abs_lt]
  constructor <;> omega

/-- Paper: a:fejer. -/
theorem fejer_multiple_zero (L : ℕ) : fejerMultiple L 0 = L := by
  classical
  unfold fejerMultiple
  have hset : (univ : Finset (Fin L × Fin L)).filter
      (fun ab => (ab.1.val : ℤ) - (ab.2.val : ℤ) = 0) =
      (univ : Finset (Fin L)).diag := by
    ext ab
    simp only [mem_filter, mem_univ, true_and, mem_diag]
    constructor
    · intro h
      exact Fin.ext (by omega)
    · intro h
      rw [h]
      omega
  rw [hset]
  simp [Finset.diag]

/-- Paper: a:fejer. -/
theorem fejer_weight_zero {L : ℕ} (hL : 0 < L) : fejerWeight L 0 = 1 := by
  rw [fejerWeight, fejer_multiple_zero]
  exact div_self (by exact_mod_cast hL.ne')

/-- Paper: a:fejer. -/
theorem zero_mem_fejer_frequencies {L : ℕ} (hL : 0 < L) :
    0 ∈ fejerFrequencies L := by
  classical
  exact mem_image.mpr ⟨(⟨0, hL⟩, ⟨0, hL⟩), mem_univ _, by simp⟩

/-- Paper: a:fejer. -/
theorem continuous_fejer_kernel (L : ℕ) : Continuous (fejerKernel L) := by
  unfold fejerKernel
  exact ((continuous_finset_sum _ (fun a _ => (fourier (a.val : ℤ)).continuous)).norm.pow 2).div_const _

/-- Paper: a:fejer. -/
theorem integrable_fejer_kernel (L : ℕ) : Integrable (fejerKernel L) :=
  (continuous_fejer_kernel L).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The two standard Haar normalizations coincide on the unit circle. -/
theorem volume_eq_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  norm_num

/-- Paper: a:fejer. -/
theorem integral_circle_fourier (n : ℤ) :
    (∫ x : UnitAddCircle, fourier n x) = if n = 0 then 1 else 0 := by
  rw [volume_eq_haar]
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, eq_comm] using h

/-- Paper: a:fejer. The positive finite kernel has total mass one. -/
theorem integral_fejer_kernel {L : ℕ} (hL : 0 < L) :
    (∫ x : UnitAddCircle, fejerKernel L x) = 1 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hint (c : ℤ) : Integrable (fun x : UnitAddCircle =>
      (fejerWeight L c : ℂ) * fourier c x) :=
    ((fourier c).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [← fejer_fourier_expansion]
  rw [integral_finsetSum _ (fun c _ => hint c)]
  simp_rw [integral_const_mul, integral_circle_fourier]
  simp [fejer_weight_zero hL, zero_mem_fejer_frequencies hL]

/-- Paper: a:fejer. The sum of the nonnegative Fourier weights is `L`. -/
theorem sum_fejer_weights {L : ℕ} (hL : 0 < L) :
    (∑ c ∈ fejerFrequencies L, fejerWeight L c) = L := by
  have h := fejer_fourier_expansion L 0
  simp only [fourier_eval_zero, mul_one, fejerKernel, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast] at h
  have hreal : (L : ℝ) ^ 2 / L = L := by
    field_simp
  rw [hreal] at h
  exact_mod_cast h

/-- The Fourier moment of any finite measure on the circle. -/
def circleFourierMoment (μ : Measure UnitAddCircle) (n : ℤ) : ℂ :=
  ∫ x, fourier n x ∂μ

/-- Paper: a:fejer. -/
theorem circleFourierMoment_zero (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    circleFourierMoment μ 0 = 1 := by
  simp [circleFourierMoment, fourier_zero]

/-- Paper: a:fejer. Exact finite-polynomial discrepancy under Fourier control. -/
theorem norm_integral_fourier_polynomial_sub_constant
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (frequencies : Finset ℤ) (hzero : 0 ∈ frequencies) (coefficient : ℤ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hmode : ∀ n ∈ frequencies, n ≠ 0 → ‖circleFourierMoment μ n‖ ≤ B) :
    ‖(∫ x, ∑ n ∈ frequencies, coefficient n * fourier n x ∂μ) - coefficient 0‖ ≤
      B * ∑ n ∈ frequencies.erase 0, ‖coefficient n‖ := by
  classical
  have hint (n : ℤ) : Integrable (fun x : UnitAddCircle => coefficient n * fourier n x) μ :=
    ((fourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_finsetSum _ (fun n _ => hint n)]
  simp_rw [integral_const_mul]
  change ‖(∑ n ∈ frequencies, coefficient n * circleFourierMoment μ n) - coefficient 0‖ ≤ _
  rw [← Finset.sum_erase_add _ _ hzero, circleFourierMoment_zero, mul_one, add_sub_cancel_right]
  calc
    _ ≤ ∑ n ∈ frequencies.erase 0, ‖coefficient n * circleFourierMoment μ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ frequencies.erase 0, B * ‖coefficient n‖ := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hmode n (Finset.mem_of_mem_erase hn)
        (Finset.ne_of_mem_erase hn)) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end GelfondSarnak.Fourier
