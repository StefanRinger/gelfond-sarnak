import GelfondSarnak.Spectral.FourierParseval
import Mathlib.Analysis.Matrix.Normed

/-!
# Bounds for the original unnormalized Frobenius norm

The norm specified in the paper is identified exactly with the standard
Frobenius matrix norm. Its triangle inequality and submultiplicativity
therefore apply to the original Fourier matrices without a normalization
or a change to a pointwise matrix norm.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-- Paper: e:conventions. The original unnormalized square-root
formula is precisely the standard Frobenius matrix norm. -/
theorem frobeniusNorm_eq_matrix_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm M = ‖M‖ := by
  rw [frobeniusNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- Paper: e:conventions. The original Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ frobeniusNorm M := by
  rw [frobeniusNorm_eq_matrix_norm]
  exact norm_nonneg M

/-- Paper: e:torus-amplification and e:binary-matrix-products.
The actual unnormalized Frobenius norm is submultiplicative. -/
theorem frobeniusNorm_mul_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm (M * N) ≤ frobeniusNorm M * frobeniusNorm N := by
  simp only [frobeniusNorm_eq_matrix_norm]
  exact norm_mul_le M N

/-- Paper: e:binary-matrix-products. The original Frobenius norm
satisfies the triangle inequality for actual matrices. -/
theorem frobeniusNorm_add_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm (M + N) ≤ frobeniusNorm M + frobeniusNorm N := by
  simp only [frobeniusNorm_eq_matrix_norm]
  exact norm_add_le M N

/-- Paper: e:binary-matrix-products. Conjugating back from the
actual triangular frame loses exactly the two frame norms. -/
theorem frobeniusNorm_triple_mul_le {d : ℕ}
    (A B C : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm (A * B * C) ≤
      frobeniusNorm A * frobeniusNorm B * frobeniusNorm C := by
  exact (frobeniusNorm_mul_le (A * B) C).trans
    (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le A B) (frobeniusNorm_nonneg C))

/-- Paper: e:binary-matrix-products. An actual upper triangular
binary matrix has its Frobenius norm bounded by its three entry norms. -/
theorem frobeniusNorm_binary_triangular_le (a b c : ℂ) :
    frobeniusNorm !![a, b; 0, c] ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have hs := frobeniusNorm_sq !![a, b; 0, c]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add] at hs
  have hn := frobeniusNorm_nonneg !![a, b; 0, c]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hc := norm_nonneg c
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

end GelfondSarnak.Spectral
