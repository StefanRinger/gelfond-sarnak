import GelfondSarnak.Spectral.MatrixExpansion

/-!
# The actual inverse frequency operator of an expanding integral matrix

The matrix acts on the original integral Fourier rows. Its real inverse
is represented by the transpose inverse acting on coordinate columns.
Exact operator-norm identities connect that action to the proved matrix
power summability, retaining the original supremum norm throughout.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix Matrix.Norms.Operator

/-- The continuous real operator given by actual matrix-vector action. -/
def realMatrixOperator {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.mk (Matrix.mulVecLin M)

/-- Paper: e:scalar. The constructed real operator is exactly
the original matrix-vector action. -/
theorem realMatrixOperator_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : realMatrixOperator M x = M *ᵥ x := rfl

/-- Paper: e:scalar. Every operator power is the corresponding
actual matrix power, including the identity power. -/
theorem realMatrixOperator_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    realMatrixOperator M ^ n = realMatrixOperator (M ^ n) := by
  induction n with
  | zero =>
      ext x
      simp only [pow_zero, ContinuousLinearMap.one_apply, realMatrixOperator_apply,
        Matrix.one_mulVec]
  | succ n ih =>
      rw [pow_succ, ih]
      apply ContinuousLinearMap.ext
      intro x
      change (M ^ n) *ᵥ (M *ᵥ x) = (M ^ (n + 1)) *ᵥ x
      rw [Matrix.mulVec_mulVec, pow_succ]

/-- Paper: e:scalar. The operator power norm is exactly the
row-sum norm of the corresponding actual matrix power. -/
theorem realMatrixOperator_pow_norm {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    ‖realMatrixOperator M ^ n‖ = ‖M ^ n‖ := by
  rw [realMatrixOperator_pow]
  exact (Matrix.linfty_opNorm_eq_opNorm (M ^ n)).symm

/-- The actual real inverse of the original integral frequency-row map. -/
def inverseFrequencyOperator {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  realMatrixOperator ((M.map (Int.castRingHom ℝ)).transpose⁻¹)

/-- Paper: e:scalar. Casting the original integral frequency
pullback gives exactly the transpose matrix-vector action. -/
theorem realFrequency_integer_pullback {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ) :
    realFrequency (integerFrequencyPullback M k) =
      (M.map (Int.castRingHom ℝ)).transpose *ᵥ realFrequency k := by
  rw [Matrix.mulVec_transpose]
  ext i
  simp [realFrequency, integerFrequencyPullback, Matrix.vecMul, dotProduct,
    Matrix.map_apply]

/-- Paper: e:scalar. The original nonsingular integer matrix stays
nonsingular under the exact real coefficient inclusion. -/
theorem integer_matrix_real_det_ne_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) :
    (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
  change ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0
  rw [← (Int.castRingHom ℝ).map_det]
  change (M.det : ℝ) ≠ 0
  exact_mod_cast hdet

/-- Paper: e:scalar. The actual real inverse operator inverts every
original integral Fourier-frequency pullback. -/
theorem inverseFrequencyOperator_inverts {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) (k : Fin d → ℤ) :
    inverseFrequencyOperator M (realFrequency (integerFrequencyPullback M k)) =
      realFrequency k := by
  have hr : IsUnit (M.map (Int.castRingHom ℝ)).transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (integer_matrix_real_det_ne_zero M hdet)
  rw [inverseFrequencyOperator, realMatrixOperator_apply, realFrequency_integer_pullback,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hr, Matrix.one_mulVec]

/-- Paper: e:scalar. Expanding complex spectral values of the
original integer matrix imply summability of the actual real inverse
frequency operator norms. This discharges the inverse-power hypothesis. -/
theorem inverseFrequencyOperator_norm_summable {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (hexpanding : ∀ z ∈ spectrum ℂ (M.map (Int.castRingHom ℂ)), 1 < ‖z‖) :
    Summable (fun n : ℕ => ‖inverseFrequencyOperator M ^ n‖) := by
  have hmap : (M.map (Int.castRingHom ℝ)).map Complex.ofReal =
      M.map (Int.castRingHom ℂ) := by
    ext i j
    change ((M i j : ℝ) : ℂ) = (M i j : ℂ)
    exact Complex.ofReal_intCast (M i j)
  have hs := real_transpose_inverse_norm_summable hd (M.map (Int.castRingHom ℝ))
    (integer_matrix_real_det_ne_zero M hdet) (by simpa only [hmap] using hexpanding)
  apply hs.congr
  intro n
  exact (realMatrixOperator_pow_norm _ n).symm

/-- Paper: e:scalar. The original expanding matrix supplies both
the actual inverse frequency action and summable powers; neither is
left as an independent analytic assumption. -/
theorem exists_inverse_frequency_operator_of_expanding {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (hexpanding : ∀ z ∈ spectrum ℂ (M.map (Int.castRingHom ℂ)), 1 < ‖z‖) :
    ∃ L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ),
      (∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k) ∧
      Summable (fun n : ℕ => ‖L ^ n‖) :=
  ⟨inverseFrequencyOperator M, inverseFrequencyOperator_inverts M hdet,
    inverseFrequencyOperator_norm_summable hd M hdet hexpanding⟩

end GelfondSarnak.Spectral
