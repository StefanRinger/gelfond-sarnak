module

public import GelfondSarnak.Local.CubeCancellation
public import GelfondSarnak.Differencing.Polynomial

@[expose] public section

/-! # The exact affine branch and disappearance of the lower-degree twist -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Polynomial

/-- Paper: `b:sp-aff`, degree at most one gives the exact affine formula on every real input. -/
theorem affine_polynomial_eval_shift (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) (z D y : ℝ) :
    P.eval (z + D * y) = P.eval z + D * P.derivative.eval z * y := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hP
  simp only [eval_add, eval_mul, eval_C, eval_X, derivative_add, derivative_mul,
    derivative_C, derivative_X, zero_mul, mul_one, zero_add, add_zero]
  ring

/-- Paper: `b:sp-aff`, in the affine regime the residual is exactly zero for every label, base and
height. -/
theorem affine_upper_window_form (P : Polynomial ℝ) (hP : P.natDegree ≤ 1)
    (z D M : ℝ) (Q : ℕ) :
    ∃ g : Polynomial ℝ, g.natDegree ≤ 1 ∧
      (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
        P.eval z / M + D * P.derivative.eval z / M * (y : ℝ) + g.eval (y : ℝ) + n) ∧
      ∀ y : ℝ, |g.eval y| ≤ ((Q : ℝ) ^ 10)⁻¹ := by
  refine ⟨0, by simp, ?_, ?_⟩
  · intro y
    refine ⟨0, ?_⟩
    rw [affine_polynomial_eval_shift P hP]
    simp only [eval_zero, Int.cast_zero, add_zero]
    ring
  · intro y
    simp only [eval_zero, abs_zero]
    positivity

/-- Paper: `b:sp-iteration`, more differences than the twist degree annihilate the actual
polynomial, including zero increments. -/
theorem drawPolynomial_eq_zero_of_degree_lt {B a : ℕ} (t : DrawSamples B a)
    (P : Polynomial ℝ) (hP : P.natDegree < a) : drawPolynomial t P = 0 := by
  cases a with
  | zero => omega
  | succ a =>
    have hd : (drawPolynomial t.1 P).natDegree ≤ 0 :=
      natDegree_drawPolynomial_le t.1 P (by omega)
    have hc := eq_C_of_natDegree_le_zero hd
    change polynomialDifference (drawDifference t.2) (drawPolynomial t.1 P) = 0
    rw [hc]
    simp [polynomialDifference]

/-- Paper: `b:sp-iteration`, the original twist character is identically one after the first
allocated cube. -/
theorem complexCube_polynomial_eq_one {B a : ℕ} (t : DrawSamples B a)
    (P : Polynomial ℝ) (hP : P.natDegree < a) (y : ℤ) :
    complexCube (fun z => e (P.eval (z : ℝ))) (drawVector t) y = 1 := by
  rw [← drawCube_eq_complexCube t, drawCube_polynomial,
    drawPolynomial_eq_zero_of_degree_lt t P hP, eval_zero, e_zero]

/-- Paper: `b:sp-iteration`, removing the twist leaves precisely the same lower-factor cube. -/
theorem complexCube_remove_twist {B a : ℕ} (t : DrawSamples B a)
    (P : Polynomial ℝ) (hP : P.natDegree < a) (R : ℤ → ℂ) (y : ℤ) :
    complexCube (fun z => e (P.eval (z : ℝ)) * R z) (drawVector t) y =
      complexCube R (drawVector t) y := by
  rw [complexCube_mul, complexCube_polynomial_eq_one t P hP, one_mul]

end GelfondSarnak.Local
