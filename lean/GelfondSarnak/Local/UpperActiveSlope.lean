module

public import GelfondSarnak.Local.UpperPool
public import GelfondSarnak.Local.UpperSlope

@[expose] public section

/-! # Exact future-only polynomial slopes at the original upper prefixes -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Zero coordinates whose affine coefficient has already been removed by the prefix. -/
def UpperLinearState.activeInput {κ : Type*} (state : UpperLinearState κ) (x : κ → ℤ) (j : κ) : ℤ :=
  if state.coefficient j = 0 then 0 else x j

/-- Paper: b:sp-upperdraw. Removing zero-coefficient inputs leaves the actual affine point
unchanged. -/
theorem UpperLinearState.activeInput_eval {κ : Type*} [Fintype κ]
    (state : UpperLinearState κ) (x : κ → ℤ) : state.eval (state.activeInput x) = state.eval x := by
  unfold eval
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : state.coefficient j = 0 <;> simp [activeInput, hj]

/-- Paper: b:sp-upperdraw. Only genuinely future interval lengths enter the polynomial drawing
radius. -/
theorem UpperLinearState.activeInput_bound {κ : Type*} [Fintype κ]
    (state : UpperLinearState κ) (length : κ → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hlength : ∀ j, state.coefficient j ≠ 0 → (length j : ℝ) ≤ U)
    (x : UpperUniformPool length) (j : κ) :
    |(state.activeInput (upperPoolInput length x) j : ℝ)| ≤ U := by
  by_cases hj : state.coefficient j = 0
  · simpa [activeInput, hj] using hU
  · simp only [activeInput, if_neg hj, upperPoolInput, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (show ((x j).val : ℝ) ≤ length j by exact_mod_cast (x j).isLt.le).trans (hlength j hj)

/-- The selected slope is computed solely from the current prefix, actual window and signed-copy
displacement. -/
def upperPrefixSlope {vars : ℕ} (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copy : UpperCopy) (P : Polynomial ℝ) (M : ℝ) : MvPolynomial (Fin vars) ℝ :=
  upperSlopePolynomial P (state.coefficient current : ℝ) M
    (((state.fix current 0).origin + copy.offset : ℤ) : ℝ)
    (fun j => ((state.fix current 0).coefficient j : ℝ))

/-- Paper: b:sp-aff, b:sp-upperdraw. The actual prefix slope has the required degree, independently
of every current or future input. -/
theorem upperPrefixSlope_degree {vars degree : ℕ} (state : UpperLinearState (Fin vars))
    (current : Fin vars) (copy : UpperCopy) (P : Polynomial ℝ) (hP : P.natDegree ≤ degree) (M : ℝ) :
    (upperPrefixSlope state current copy P M).totalDegree ≤ degree - 1 :=
  upperSlopePolynomial_degree P hP _ _ _ _

/-- Paper: b:sp-aff, b:sp-upperdraw. Evaluating the future-only slope yields precisely the
derivative of the unchanged original polynomial at the current copied origin. -/
theorem upperPrefixSlope_eval {vars : ℕ} (state : UpperLinearState (Fin vars))
    (current : Fin vars) (copy : UpperCopy) (P : Polynomial ℝ) (M : ℝ) (x : Fin vars → ℤ) :
    MvPolynomial.eval (fun j => (((state.fix current 0).activeInput x j : ℤ) : ℝ))
      (upperPrefixSlope state current copy P M) =
        (state.coefficient current : ℝ) * P.derivative.eval
          ((((state.fix current 0).eval x + copy.offset : ℤ) : ℝ)) / M := by
  rw [upperPrefixSlope, upperSlopePolynomial_eval]
  congr 2
  congr 1
  have heq := congrArg (fun z : ℤ => (z : ℝ)) ((state.fix current 0).activeInput_eval x)
  simp only [UpperLinearState.eval, Int.cast_add, Int.cast_sum, Int.cast_mul] at heq ⊢
  linarith

/-- Paper: b:sp-iteration. Every preceding coordinate has vanished from the future slope
coefficients, without imposing any value on future uniform variables. -/
theorem upperHistoryState_past_coefficient {κ : Type*} [DecidableEq κ] {υ : Type*}
    (coordinate : ℕ → κ) (read : (n : ℕ) → υ → ℤ) (initial : UpperLinearState κ)
    (n : ℕ) (h : Probability.History υ n) (i : ℕ) (hi : i < n) :
    (upperHistoryState coordinate read initial n h).coefficient (coordinate i) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Function.update _ (coordinate n) 0 (coordinate i) = 0
    by_cases heq : coordinate i = coordinate n
    · simp [heq]
    · rw [Function.update_of_ne heq]
      apply ih h.1
      by_contra hn
      have hieq : i = n := by omega
      exact heq (congrArg coordinate hieq)

end GelfondSarnak.Local
