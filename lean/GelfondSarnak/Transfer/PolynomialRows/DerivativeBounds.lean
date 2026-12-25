module

public import GelfondSarnak.Transfer.PolynomialRows.DerivativeExpansion

@[expose] public section

/-! Genuine normalized derivative models have all stated coefficient and real-interval error bounds.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Normalization and the integer binomial multiplier preserve the error degree. -/
theorem RowRepresentation.derivativeExpansion_error_degree {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ)
    (v a : κ) (l c : ℕ) (hl : 1 ≤ l)
    (hv : order v ≤ degree) (horder : order a = order v + l)
    (hderivative : hasseDeriv l (rows v) = C (c : ℝ) * rows a)
    (hE : (representation.error a).natDegree ≤ degree) :
    (representation.derivativeExpansion degree v a l c hl hv horder hderivative).error.natDegree ≤ degree :=
  (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hE)

/-- Paper: b:sp-avoid.
The actual rationally normalized derivative error is uniformly small
on the enlarged original real interval, including its binomial multiplier. -/
theorem RowRepresentation.derivativeExpansion_error_eval {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ)
    (v a : κ) (l c : ℕ) (hl : 1 ≤ l)
    (hv : order v ≤ degree) (horder : order a = order v + l)
    (hderivative : hasseDeriv l (rows v) = C (c : ℝ) * rows a)
    {Y H E x : ℝ} (control : RepresentationControl representation degree Y H E)
    (hY : 0 < Y) (hE : 0 ≤ E) (hc : c ≤ 2 ^ degree)
    (hx : Y / 2 ≤ x ∧ x ≤ 3 * Y) :
    |(representation.derivativeExpansion degree v a l c hl hv horder hderivative).error.eval x| ≤
      ((degree : ℝ) + 1) * 6 ^ degree * E := by
  change |(C (c : ℝ) * (C (((representation.denominator : ℝ) ^ (order v + 1))⁻¹) * representation.error a)).eval x| ≤ _
  rw [eval_mul, eval_C, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
  calc
    _ ≤ (c : ℝ) * |(representation.error a).eval x| :=
      mul_le_mul_of_nonneg_left (normalized_error_eval_le _ representation.denominator_pos _ _) (Nat.cast_nonneg _)
    _ ≤ (2 : ℝ) ^ degree * (((degree : ℝ) + 1) * 3 ^ degree * E) :=
      mul_le_mul (by exact_mod_cast hc) (control.error_eval_le hY hE a hx) (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring

/-- Paper: b:sp-rows, b:sp-avoid.
Every divided derivative of every normalized actual original row admits
the required triangular integer expansion, a single cleared rational
denominator, and the complete quantitative error bound. This is built
from the real original derivative list and the selected row identities. -/
theorem eventually_original_derivative_models {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree : ℕ) (hdegree : 2 ≤ degree) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (polynomial : Position → ℝ[X]) (constant : Group → ℝ),
        (∀ i, (polynomial i).natDegree ≤ degree) →
      ∀ (active : Finset (OriginalLabel Position Group degree))
        (representation : RowRepresentation (originalRows degree polynomial constant) (originalOrder degree) active)
        (Y E : ℝ), 0 < Y → 0 ≤ E →
        RepresentationControl representation degree Y (N ^ (rowOmega degree ^ 4)) E →
      ∀ (v : OriginalLabel Position Group degree) (l : ℕ), 1 ≤ l →
        ∃ expansion : DerivativeExpansion (originalRows degree polynomial constant) (originalOrder degree)
            active degree representation.denominator v l,
          expansion.error.natDegree ≤ degree ∧
          (∀ a, |(expansion.coefficient a : ℝ)| ≤ N ^ (1 / 10 : ℝ)) ∧
          ∀ x : ℝ, Y / 2 ≤ x ∧ x ≤ 3 * Y →
            |expansion.error.eval x| ≤ ((degree : ℝ) + 1) * 6 ^ degree * E := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_normalized_coefficient_bound degree (by omega)] with N hN hcoefficient
  intro polynomial constant hpolynomial active representation Y E hY hE control v l hl
  rcases originalRows_derivative_closure_bound hdegree polynomial constant hpolynomial v l hl with hz | ⟨a, c, ha, hc, hderivative⟩
  · refine ⟨DerivativeExpansion.zero _ _ _ degree representation.denominator v l hz, ?_, ?_, ?_⟩
    · simp [DerivativeExpansion.zero]
    · intro a
      simp only [DerivativeExpansion.zero, Int.cast_zero, abs_zero]
      exact Real.rpow_nonneg (by linarith : 0 ≤ N) _
    · intro x hx
      simp only [DerivativeExpansion.zero, eval_zero, abs_zero]
      positivity
  · refine ⟨representation.derivativeExpansion degree v a l c hl (originalOrder_bounds hdegree v).2 ha hderivative,
      representation.derivativeExpansion_error_degree degree v a l c hl (originalOrder_bounds hdegree v).2 ha hderivative
        (control.error_degree a), ?_, ?_⟩
    · intro w
      exact hcoefficient representation.denominator (originalOrder degree v) (originalOrder degree w)
        (representation.coefficient a w) c control.height.1 (control.height.2 a w)
        (originalOrder_bounds hdegree w).2 hc
    · intro x hx
      exact representation.derivativeExpansion_error_eval degree v a l c hl (originalOrder_bounds hdegree v).2 ha hderivative
        control hY hE hc hx

end
end GelfondSarnak.Transfer.PolynomialRows
