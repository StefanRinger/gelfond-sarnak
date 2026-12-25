import GelfondSarnak.Spectral.FrobeniusNormBounds
import GelfondSarnak.Spectral.AdditiveCocycle

/-!
# The original descending binary triangular products

The scalar-to-matrix step uses an actual triangular change of frame.
The product order is the descending order of the Fourier cocycle. Its
upper-right coefficient is the original sum of one off-diagonal entry
times the entire preceding diagonal product.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

/-- The original descending product of a sequence of binary matrices. -/
def descendingBinaryProduct (B : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => B n * descendingBinaryProduct B n

/-- The triangular one-step matrix in the actual invariant-section frame. -/
def binaryTriangularMatrix (c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, c; 0, d]

/-- Paper: e:binary-matrix-products. The descending triangular
product has the original exact diagonal product and upper-right sum. -/
theorem descending_binary_triangular_formula (c d : ℕ → ℂ) (n : ℕ) :
    descendingBinaryProduct (fun j => binaryTriangularMatrix (c j) (d j)) n =
      !![1, ∑ j ∈ Finset.range n, c j * ∏ l ∈ Finset.range j, d l;
        0, ∏ l ∈ Finset.range n, d l] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [descendingBinaryProduct]
  | succ n ih =>
      rw [descendingBinaryProduct, ih, Finset.sum_range_succ, Finset.prod_range_succ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [binaryTriangularMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Paper: e:binary-matrix-products. The exact descending
triangular product is controlled by the original scalar products. -/
theorem descending_binary_triangular_norm_bound (c d : ℕ → ℂ) (n : ℕ) :
    frobeniusNorm (descendingBinaryProduct
      (fun j => binaryTriangularMatrix (c j) (d j)) n) ≤
      1 + (∑ j ∈ Finset.range n, ‖c j‖ * ∏ l ∈ Finset.range j, ‖d l‖) +
        ∏ l ∈ Finset.range n, ‖d l‖ := by
  rw [descending_binary_triangular_formula]
  have h := frobeniusNorm_binary_triangular_le (1 : ℂ)
    (∑ j ∈ Finset.range n, c j * ∏ l ∈ Finset.range j, d l)
    (∏ l ∈ Finset.range n, d l)
  simp only [norm_one, norm_prod] at h
  apply h.trans
  gcongr
  calc
    ‖∑ j ∈ Finset.range n, c j * ∏ l ∈ Finset.range j, d l‖ ≤
        ∑ j ∈ Finset.range n, ‖c j * ∏ l ∈ Finset.range j, d l‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, norm_prod]

/-- Paper: e:binary-matrix-products. Changing every actual frame
telescopes in the original descending product order. -/
theorem descending_binary_frame_identity
    (B R S : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hRS : ∀ j, R j * S j = 1) (hSR : ∀ j, S j * R j = 1) (n : ℕ) :
    descendingBinaryProduct (fun j => S (j + 1) * B j * R j) n =
      S n * descendingBinaryProduct B n * R 0 := by
  induction n with
  | zero => simp only [descendingBinaryProduct, mul_one, hSR]
  | succ n ih =>
      rw [descendingBinaryProduct, ih, descendingBinaryProduct]
      calc
        (S (n + 1) * B n * R n) * (S n * descendingBinaryProduct B n * R 0) =
            S (n + 1) * B n * (R n * S n) * descendingBinaryProduct B n * R 0 := by
          simp only [mul_assoc]
        _ = _ := by rw [hRS, mul_one]; simp only [mul_assoc]

/-- The actual frame with invariant section as its first column. -/
def binarySectionFrame (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u, 0; v, 1]

/-- The exact inverse frame off the original first-coordinate zero set. -/
def binarySectionFrameInverse (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u⁻¹, 0; -(v / u), 1]

/-- Paper: e:binary-matrix-products. The original frame and its
explicit inverse multiply to the identity on both sides. -/
theorem binary_section_frame_inverse (u v : ℂ) (hu : u ≠ 0) :
    binarySectionFrame u v * binarySectionFrameInverse u v = 1 ∧
      binarySectionFrameInverse u v * binarySectionFrame u v = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [binarySectionFrame, binarySectionFrameInverse, Matrix.mul_apply,
      Fin.sum_univ_two, hu, div_eq_mul_inv] <;> ring

/-- Paper: e:binary-matrix-products. The invariant-section
identity gives the original one-step triangularization, with its exact
determinant ratio and original upper-right entry. -/
theorem binary_section_triangularization
    (B : Matrix (Fin 2) (Fin 2) ℂ) (u v u' v' : ℂ) (hu' : u' ≠ 0)
    (hsection : B *ᵥ ![u, v] = ![u', v']) :
    binarySectionFrameInverse u' v' * B * binarySectionFrame u v =
      binaryTriangularMatrix (B 0 1 / u') (B.det * u / u') := by
  have hzero := congrFun hsection (0 : Fin 2)
  have hone := congrFun hsection (1 : Fin 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const] at hzero hone
  have hnonzero : B 0 0 * u + B 0 1 * v ≠ 0 := by rwa [hzero]
  rw [← hzero, ← hone]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binarySectionFrameInverse, binarySectionFrame, binaryTriangularMatrix,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  all_goals field_simp [hnonzero] <;> ring
  all_goals have hden : u * B 0 0 + v * B 0 1 ≠ 0 := by simpa [mul_comm] using hnonzero
  all_goals field_simp [hden] <;> ring
  all_goals have hden' : u * B 0 0 + B 0 1 * v ≠ 0 := by simpa [mul_comm] using hnonzero
  all_goals field_simp [hden'] <;> ring

/-- Paper: eq:main-cocycle and e:binary-matrix-products. The original
binary Fourier product is precisely the descending product along its
actual count-row torus orbit. -/
theorem additiveFourierProduct_eq_descending (σ : Substitution (Fin 2))
    (z : Fin 2 → FrequencyCircle) (n : ℕ) :
    additiveFourierProduct σ n z =
      descendingBinaryProduct
        (fun j => additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[j] z)) n := by
  induction n with
  | zero => rw [additiveFourierProduct_zero, descendingBinaryProduct]
  | succ n ih => rw [additiveFourierProduct_succ, descendingBinaryProduct, ih]

end GelfondSarnak.Spectral
