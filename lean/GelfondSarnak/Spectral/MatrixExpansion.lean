import GelfondSarnak.Spectral.PowerNormSummability
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Inverse matrix powers for an expanding integral matrix

The complex spectrum supplies a strict bound for the inverse spectral
radius. The row-sum matrix norm is unchanged by the real-to-complex
inclusion, so Gelfand's formula proves summability in the original real
matrix norm rather than in an unspecified equivalent norm.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped Matrix Matrix.Norms.Operator

/-- Paper: e:scalar. Real-to-complex inclusion preserves the actual
row-sum operator norm of a finite matrix exactly. -/
theorem real_matrix_complexification_norm {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.nnnorm_real]

/-- Paper: e:scalar. Every real matrix whose complex spectral values
have modulus greater than one has summable inverse matrix power norms.
The determinant premise specifies the actual nonsingular inverse. -/
theorem real_matrix_inverse_norm_summable {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0)
    (hexpanding : ∀ z ∈ spectrum ℂ (M.map Complex.ofReal), 1 < ‖z‖) :
    Summable (fun n : ℕ => ‖(M⁻¹) ^ n‖) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let u : (Matrix (Fin d) (Fin d) ℝ)ˣ :=
    Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet)
  let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hu : (u : Matrix (Fin d) (Fin d) ℝ) = M := rfl
  have hc : (↑(Units.map f.toMonoidHom u) : Matrix (Fin d) (Fin d) ℂ) = M.map Complex.ofReal := by
    change f (u : Matrix (Fin d) (Fin d) ℝ) = _
    rw [hu]
    rfl
  have hs := summable_norm_inverse_powers_of_expanding_spectrum (Units.map f.toMonoidHom u)
    (by simpa only [hc] using hexpanding)
  apply hs.congr
  intro n
  have hpow : (↑(Units.map f.toMonoidHom u)⁻¹ : Matrix (Fin d) (Fin d) ℂ) ^ n =
      f ((↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) ^ n) := by
    rw [← map_inv, Units.coe_map, map_pow]
    rfl
  rw [hpow]
  change ‖(((↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) ^ n).map Complex.ofReal)‖ = _
  rw [real_matrix_complexification_norm, Matrix.coe_units_inv, hu]

/-- Paper: e:scalar. The same inverse-power summability holds for
the transpose, which acts on the original Fourier frequency rows. -/
theorem real_transpose_inverse_norm_summable {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0)
    (hexpanding : ∀ z ∈ spectrum ℂ (M.map Complex.ofReal), 1 < ‖z‖) :
    Summable (fun n : ℕ => ‖(M.transpose⁻¹) ^ n‖) := by
  apply real_matrix_inverse_norm_summable hd M.transpose
    (by simpa only [Matrix.det_transpose] using hdet)
  simpa only [Matrix.transpose_map, Matrix.spectrum_transpose] using hexpanding

end GelfondSarnak.Spectral
