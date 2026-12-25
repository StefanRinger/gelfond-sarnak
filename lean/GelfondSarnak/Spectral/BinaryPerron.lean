import GelfondSarnak.Spectral.BinaryPrimitiveMatrix
import GelfondSarnak.Spectral.Statements
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Positive Perron data for every primitive binary substitution

The two-by-two quadratic formula supplies the positive eigenvector
explicitly. Primitivity is used only through the two positive off-diagonal
entries and the positive integral trace.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

noncomputable section
open scoped Matrix

/-- Paper: e:conventions and e:binary. Every primitive binary substitution has the positive Perron
data required by the quantitative spectral theorem. The eigenvalue and eigenvector are constructed
by the quadratic formula. -/
theorem exists_positivePerron_of_primitive_binary
    (σ : Substitution (Fin 2)) (h : IsPrimitive σ) :
    ∃ θ : ℝ, IsPositivePerronValue σ θ := by
  obtain ⟨hbNat, hcNat, htrace⟩ :=
    primitive_binary_matrix_entries (incidenceMatrix σ) h
  let a : ℝ := incidenceMatrix σ 0 0
  let b : ℝ := incidenceMatrix σ 0 1
  let c : ℝ := incidenceMatrix σ 1 0
  let d : ℝ := incidenceMatrix σ 1 1
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast hbNat
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast hcNat
  have hbc : 0 < b * c := mul_pos hb hc
  let discriminant : ℝ := (a - d) ^ 2 + 4 * b * c
  have hdiscriminant : 0 ≤ discriminant := by
    dsimp [discriminant]
    nlinarith [sq_nonneg (a - d)]
  let root : ℝ := Real.sqrt discriminant
  have hroot_nonneg : 0 ≤ root := Real.sqrt_nonneg discriminant
  have hroot_sq : root ^ 2 = (a - d) ^ 2 + 4 * b * c := by
    exact Real.sq_sqrt hdiscriminant
  have hroot_abs : |a - d| < root := by
    apply (sq_lt_sq₀ (abs_nonneg (a - d)) hroot_nonneg).mp
    rw [sq_abs, hroot_sq]
    nlinarith
  let θ : ℝ := (a + d + root) / 2
  have htheta_a : a < θ := by
    dsimp [θ]
    linarith [le_abs_self (a - d)]
  have htheta_d : d < θ := by
    dsimp [θ]
    linarith [neg_le_abs (a - d)]
  have hdiagonal : (1 : ℝ) ≤ a ∨ (1 : ℝ) ≤ d := by
    by_cases haNat : 0 < incidenceMatrix σ 0 0
    · left
      dsimp [a]
      exact_mod_cast (show 1 ≤ incidenceMatrix σ 0 0 from haNat)
    · right
      have hdNat : 1 ≤ incidenceMatrix σ 1 1 := by omega
      dsimp [d]
      exact_mod_cast hdNat
  have htheta_one : 1 < θ := by
    rcases hdiagonal with ha | hd
    · exact lt_of_le_of_lt ha htheta_a
    · exact lt_of_le_of_lt hd htheta_d
  have hquadratic : (θ - a) * (θ - d) = b * c := by
    dsimp [θ]
    nlinarith [hroot_sq]
  refine ⟨θ, htheta_one, ![b, θ - a], ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hb
    · simpa using sub_pos.mpr htheta_a
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      change a * b + b * (θ - a) = θ * b
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      change c * b + d * (θ - a) = θ * (θ - a)
      nlinarith [hquadratic]

end
end GelfondSarnak.Spectral
