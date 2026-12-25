module

public import GelfondSarnak.Local.FormalEvaluation
public import GelfondSarnak.Local.TaylorCoefficients
public import GelfondSarnak.Drawing.Upper.Statement
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! # Actual future-polynomial slopes and their original drawing laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Drawing Polynomial

/-- The actual affine-window slope as a polynomial in all still-future integer variables. -/
def upperSlopePolynomial {vars : ℕ} (P : Polynomial ℝ) (D M fixedShift : ℝ)
    (steps : Fin vars → ℝ) : MvPolynomial (Fin vars) ℝ :=
  MvPolynomial.C M⁻¹ * formalDerivativePolynomial P 1 D fixedShift steps

/-- Paper: `b:sp-aff`, `b:sp-upperdraw`, the literal future slope has degree at most `s-1`. -/
theorem upperSlopePolynomial_degree {vars s : ℕ} (P : Polynomial ℝ) (hP : P.natDegree ≤ s)
    (D M fixedShift : ℝ) (steps : Fin vars → ℝ) :
    (upperSlopePolynomial P D M fixedShift steps).totalDegree ≤ s - 1 := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa only [MvPolynomial.totalDegree_C, zero_add] using formalDerivativePolynomial_degree P hP 1 D fixedShift steps

/-- Paper: `b:sp-upperdraw`, evaluating the formal future slope gives the exact unchanged derivative
slope. -/
theorem upperSlopePolynomial_eval {vars : ℕ} (P : Polynomial ℝ) (D M fixedShift : ℝ)
    (steps : Fin vars → ℝ) (z : Fin vars → ℤ) :
    MvPolynomial.eval (fun j => (z j : ℝ)) (upperSlopePolynomial P D M fixedShift steps) =
      D * P.derivative.eval (fixedShift + ∑ j, steps j * (z j : ℝ)) / M := by
  rw [upperSlopePolynomial, MvPolynomial.eval_mul, MvPolynomial.eval_C, formalDerivativePolynomial_eval]
  simp only [pow_one, dividedDerivative, Nat.factorial_one, Nat.cast_one, inv_one,
    Function.iterate_one, one_smul]
  ring

/-- Paper: `b:sp-upperdraw`, the actual slope has a frequency-independent monomial count. -/
theorem support_card_le_degree_power {vars s : ℕ} (hs : 1 ≤ s)
    (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ s - 1) :
    P.support.card ≤ (vars + s) ^ s := by
  apply (support_card_le_boundedExponent P hP).trans
  apply (Nat.choose_le_pow _ _).trans
  apply (Nat.pow_le_pow_left (show vars + (s - 1) ≤ vars + s by omega) _).trans
  exact Nat.pow_le_pow_right (by omega : 1 ≤ vars + s) (by omega)

/-- Paper: `b:sp-upperdraw`.
Every actual multivariate slope has an original finite drawing law chosen before all future integer
tuples. The law simultaneously gives the precise support return and the Fourier domination used for
original offset marginals. -/
theorem upper_draw_mvPolynomial {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ s - 1) :
    ∃ law : FiniteLaw (Fin B),
      (∀ p p' : Fin B, 0 < law.weight p → 0 < law.weight p' →
        ∀ z : Fin vars → ℤ, (∀ j, |(z j : ℝ)| ≤ U) →
        circleNorm (((p.val : ℝ) - p'.val) * MvPolynomial.eval (fun j => (z j : ℝ)) P) ≤
          2 * (P.support.card : ℝ) / (Q : ℝ) ^ 2) ∧
      (∀ H : Fin B → ℂ, ‖law.complex H‖ ≤
        (upperRadius Q U (s - 1) ^ P.support.card)⁻¹ * linearPeak H) := by
  let E := Fintype.equivFin P.support
  let d (j : Fin (Fintype.card P.support)) := (E.symm j).val
  let c (j : Fin (Fintype.card P.support)) : ℝ := P.coeff (d j)
  let alpha (j : Fin (Fintype.card P.support)) (i : Fin vars) : ℕ := d j i
  have hd (j : Fin (Fintype.card P.support)) : ∑ i, alpha j i ≤ s - 1 := by
    have hh := (MvPolynomial.le_totalDegree (E.symm j).property).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
    exact hh
  have heval (z : Fin vars → ℤ) : listedPolynomial c alpha z = MvPolynomial.eval (fun j => (z j : ℝ)) P := by
    simp only [listedPolynomial, integerMonomial_cast, MvPolynomial.eval_eq']
    calc
      (∑ j, c j * ∏ i, (z i : ℝ) ^ alpha j i) =
          ∑ d' : P.support, P.coeff d'.val * ∏ i, (z i : ℝ) ^ d'.val i :=
        Fintype.sum_equiv E.symm _ _ (by intro j; rfl)
      _ = _ := Finset.sum_coe_sort P.support (fun d' : Fin vars →₀ ℕ => P.coeff d' * ∏ i, (z i : ℝ) ^ d' i)
  obtain ⟨law, hsupport, hfourier⟩ := upper_draw hB hQ U hU c alpha hd
  refine ⟨law, ?_, ?_⟩
  · intro p p' hp hp' z hz
    simpa only [heval, Fintype.card_coe] using hsupport p p' hp hp' z hz
  · intro H
    simpa only [Fintype.card_coe] using hfourier H

/-- Paper: `b:sp-upperdraw`, actual original polynomial derivatives supply the law without any
additional drawing assumption. -/
theorem upper_draw_actual_slope {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) (P : Polynomial ℝ) (hP : P.natDegree ≤ s)
    (D M fixedShift : ℝ) (steps : Fin vars → ℝ) :
    ∃ law : FiniteLaw (Fin B),
      (∀ p p' : Fin B, 0 < law.weight p → 0 < law.weight p' →
        ∀ z : Fin vars → ℤ, (∀ j, |(z j : ℝ)| ≤ U) →
        circleNorm (((p.val : ℝ) - p'.val) *
          (D * P.derivative.eval (fixedShift + ∑ j, steps j * (z j : ℝ)) / M)) ≤
            2 * ((upperSlopePolynomial P D M fixedShift steps).support.card : ℝ) / (Q : ℝ) ^ 2) ∧
      (∀ H : Fin B → ℂ, ‖law.complex H‖ ≤
        (upperRadius Q U (s - 1) ^ (upperSlopePolynomial P D M fixedShift steps).support.card)⁻¹ * linearPeak H) := by
  simpa only [upperSlopePolynomial_eval] using upper_draw_mvPolynomial hB hQ U hU
    (upperSlopePolynomial P D M fixedShift steps) (upperSlopePolynomial_degree P hP D M fixedShift steps)

end GelfondSarnak.Local
