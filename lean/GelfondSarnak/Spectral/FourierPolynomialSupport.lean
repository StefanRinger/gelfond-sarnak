import GelfondSarnak.Spectral.MatrixFourierTransfer

/-!
# The frequency step of the original polynomial transfer

Finite character multiplication is evaluated through the original Haar
Fourier coefficients. Combining it with the constructed matrix transfer
gives the exact one-step relation between the original integral rows.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Paper: e:scalar. Scalar multiplication acts on the original
Haar Fourier coefficients by the same scalar. -/
theorem torusFourierCoeff_smul {d : ℕ} (c : ℂ)
    (f : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (c • f) k = c * torusFourierCoeff f k := by
  unfold torusFourierCoeff
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

/-- Paper: e:scalar. The original Haar coefficient commutes with
finite sums of continuous functions. -/
theorem torusFourierCoeff_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (∑ i ∈ s, f i : C((Fin d → FrequencyCircle), ℂ)) k =
      ∑ i ∈ s, torusFourierCoeff (f i) k := by
  unfold torusFourierCoeff
  simp only [ContinuousMap.sum_apply, Finset.mul_sum]
  apply integral_finsetSum
  intro i _
  exact ((continuous_star.comp (torusPhase k).continuous).mul
    (f i).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Paper: e:scalar. Original character coefficients are the exact
Kronecker coefficients on the original product Haar torus. -/
theorem torusFourierCoeff_phase {d : ℕ} (k l : Fin d → ℤ) :
    torusFourierCoeff (torusPhase l) k = if k = l then 1 else 0 := by
  unfold torusFourierCoeff
  simpa only [mul_comm, eq_comm] using torusPhase_orthogonality l k

/-- Paper: e:scalar. The original coefficients of a given finite
trigonometric polynomial are exactly its displayed coefficient table. -/
theorem torusFourierCoeff_polynomial {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff (∑ a ∈ S, c a • torusPhase a : C((Fin d → FrequencyCircle), ℂ)) k =
      if k ∈ S then c k else 0 := by
  classical
  rw [torusFourierCoeff_finsetSum]
  simp only [torusFourierCoeff_smul, torusFourierCoeff_phase, mul_ite, mul_one, mul_zero]
  simp

private theorem torusPhase_neg {d : ℕ} (k : Fin d → ℤ)
    (x : Fin d → FrequencyCircle) : torusPhase (-k) x = conj (torusPhase k x) := by
  exact UnitAddTorus.mFourier_neg

/-- Paper: e:scalar. Multiplication by one original character
shifts the original Fourier row by exactly that character's row. -/
theorem torusFourierCoeff_phase_mul {d : ℕ} (l : Fin d → ℤ)
    (f : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (torusPhase l * f) k = torusFourierCoeff f (k - l) := by
  unfold torusFourierCoeff
  apply integral_congr_ae
  filter_upwards [] with x
  change conj (torusPhase k x) * (torusPhase l x * f x) =
    conj (torusPhase (k - l) x) * f x
  rw [← mul_assoc, mul_comm (conj (torusPhase k x)) (torusPhase l x),
    torusPhase_mul_conj, ← torusPhase_neg]
  congr 2
  abel

/-- Paper: e:scalar. Multiplication by the actual finite polynomial
gives the original finite convolution formula for every Fourier coefficient. -/
theorem torusFourierCoeff_polynomial_mul {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (f : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff ((∑ a ∈ S, c a • torusPhase a) * f) k =
      ∑ a ∈ S, c a * torusFourierCoeff f (k - a) := by
  rw [Finset.sum_mul, torusFourierCoeff_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_mul_assoc, torusFourierCoeff_smul, torusFourierCoeff_phase_mul]

/-- Paper: e:scalar. A nonzero coefficient after multiplication by
an original finite polynomial has a genuine contributing input frequency. -/
theorem torusFourierCoeff_polynomial_mul_nonzero {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (f : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ)
    (hk : torusFourierCoeff ((∑ a ∈ S, c a • torusPhase a) * f) k ≠ 0) :
    ∃ a ∈ S, torusFourierCoeff f (k - a) ≠ 0 := by
  classical
  by_contra! h
  apply hk
  rw [torusFourierCoeff_polynomial_mul]
  exact Finset.sum_eq_zero (fun a ha => by rw [h a ha, mul_zero])

/-- Paper: e:scalar. The actual normalized continuous matrix
transfer with a specified original polynomial multiplier. Taking the
multiplier to be `|D|^2` gives the scalar strictness operator. -/
def polynomialMatrixTransfer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) (growth : ℝ) (Q : C((Fin d → FrequencyCircle), ℂ)) :
    C((Fin d → FrequencyCircle), ℂ) →L[ℝ] C((Fin d → FrequencyCircle), ℂ) :=
  ((growth⁻¹ : ℝ) : ℂ) • (complexIntegerTorusTransfer M hdet).comp
    (ContinuousLinearMap.mul ℝ C((Fin d → FrequencyCircle), ℂ) Q)

/-- Paper: e:scalar. Every original coefficient of the normalized
polynomial matrix transfer is computed at the actual pulled-back row. -/
theorem torusFourierCoeff_polynomialMatrixTransfer {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (growth : ℝ) (Q f : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (polynomialMatrixTransfer M hdet growth Q f) k =
      ((growth⁻¹ : ℝ) : ℂ) * torusFourierCoeff (Q * f) (integerFrequencyPullback M k) := by
  change torusFourierCoeff (((growth⁻¹ : ℝ) : ℂ) •
    complexIntegerTorusTransfer M hdet (Q * f)) k = _
  rw [torusFourierCoeff_smul, torusFourierCoeff_matrix_transfer]

/-- Paper: e:scalar. The actual one-step frequency relation of the
original normalized polynomial transfer: every output row pulls back to
one multiplier row plus a genuine input row. -/
theorem polynomialMatrixTransfer_frequency_step {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (growth : ℝ) (Q f : C((Fin d → FrequencyCircle), ℂ))
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hQ : Q = ∑ a ∈ S, c a • torusPhase a) (k : Fin d → ℤ)
    (hk : torusFourierCoeff (polynomialMatrixTransfer M hdet growth Q f) k ≠ 0) :
    ∃ a ∈ S, ∃ v : Fin d → ℤ,
      torusFourierCoeff f v ≠ 0 ∧ integerFrequencyPullback M k = v + a := by
  have hbase : torusFourierCoeff ((∑ a ∈ S, c a • torusPhase a) * f)
      (integerFrequencyPullback M k) ≠ 0 := by
    intro hz
    apply hk
    rw [torusFourierCoeff_polynomialMatrixTransfer, hQ, hz, mul_zero]
  obtain ⟨a, ha, hv⟩ := torusFourierCoeff_polynomial_mul_nonzero S c f
    (integerFrequencyPullback M k) hbase
  refine ⟨a, ha, integerFrequencyPullback M k - a, hv, ?_⟩
  abel

end GelfondSarnak.Spectral
