module

public import GelfondSarnak.Transfer.RowPolynomial

@[expose] public section

/-! From the original independent-row tests to every higher-degree Fourier mode. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-adm. Every original nonzero bounded integer row
combination stays separated from the integers. -/
def RowNonresonance {κ : Type*} [Fintype κ] (value : κ → ℝ) (bound gap : ℝ) : Prop :=
  ∀ f : κ → ℤ, f ≠ 0 → (∀ a, |(f a : ℝ)| ≤ bound) →
    gap ≤ circleNorm (∑ a, (f a : ℝ) * value a)

/-- The nonresonance input is monotone in its tested coefficient range. -/
theorem RowNonresonance.mono {κ : Type*} [Fintype κ] {value : κ → ℝ}
    {large small gap : ℝ} (h : RowNonresonance value large gap) (hbound : small ≤ large) :
    RowNonresonance value small gap := by
  intro f hf hcoeff
  exact h f hf (fun a => (hcoeff a).trans hbound)

/-- The original row tests apply after the exact integer multiplier generated
by Weyl differencing, with its true coefficient budget. -/
theorem RowCoordinates.scaled_row_nonresonance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (value : κ → ℝ)
    {H C F gap : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (hrow : data.rowCombination frequency degree ≠ 0)
    (multiple : ℤ) (hmultiple : multiple ≠ 0)
    (hbudget : |(multiple : ℝ)| * (H * C) ≤ F)
    (tests : RowNonresonance value F gap) :
    gap ≤ circleNorm ((multiple : ℝ) *
      ∑ a, (data.rowCombination frequency degree a : ℝ) * value a) := by
  have hnonzero : (fun a => multiple * data.rowCombination frequency degree a) ≠ 0 := by
    intro hzero
    apply hrow
    funext a
    have ha := congrFun hzero a
    exact (mul_eq_zero.mp ha).resolve_left hmultiple
  have htest := tests (fun a => multiple * data.rowCombination frequency degree a) hnonzero
    (fun a => (by
      rw [Int.cast_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (data.rowCombination_bound frequency degree a hH hC hfrequency hmultiplier) (abs_nonneg _)).trans hbudget))
  simpa only [Int.cast_mul, Finset.mul_sum, mul_assoc] using htest

/-- Paper: b:sp-bil, b:sp-adm.
Every occupied degree at least two obeys the proved interval Weyl bound.
The row tests cover the exact factorial and difference-product multiplier;
the lower coefficients, target phases and linear twist remain arbitrary. -/
theorem RowCoordinates.phasePolynomial_weyl {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (twist : ℝ)
    {degree B L : ℕ} (hdegree : 2 ≤ degree) (hB : 0 < B) (hL : 0 < L) (A : ℤ)
    (hactive : ∀ i, frequency i ≠ 0 → data.order i ≤ degree)
    (hrow : data.rowCombination frequency degree ≠ 0)
    {H C gap : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hgap : 0 < gap)
    (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C)
    (tests : RowNonresonance value
      ((degree.factorial : ℝ) * (B : ℝ) ^ (degree - 1) * (H * C)) gap) :
    ‖intervalMean A L (fun n => e ((data.phasePolynomial frequency value target twist).eval (n : ℝ)))‖ ^
      (2 ^ (degree - 1)) ≤
        (degree - 1 : ℕ) / (B : ℝ) + vdError (degree - 1) B L + 1 / (2 * L * gap) := by
  apply interval_weyl hdegree hB hL (data.phasePolynomial frequency value target twist)
    (data.phasePolynomial_natDegree frequency value target twist (by omega) hactive) A gap hgap
  intro h hh
  let multiple : ℤ := (degree.factorial : ℤ) * ∏ i, (h i : ℤ)
  have hmultiplePos : 0 < multiple := mul_pos (by exact_mod_cast degree.factorial_pos)
    (Finset.prod_pos (fun i _ => by exact_mod_cast (hh i).1))
  have hprod : (∏ i : Fin (degree - 1), (h i : ℝ)) ≤ (B : ℝ) ^ (degree - 1) := by
    calc
      _ ≤ ∏ _i : Fin (degree - 1), (B : ℝ) := Finset.prod_le_prod₀
        (fun i _ => Nat.cast_nonneg _) (fun i _ => by exact_mod_cast (hh i).2)
      _ = _ := by simp
  have hmultipleBound : |(multiple : ℝ)| ≤ (degree.factorial : ℝ) * (B : ℝ) ^ (degree - 1) := by
    rw [abs_of_pos (by exact_mod_cast hmultiplePos : (0 : ℝ) < multiple)]
    dsimp [multiple]
    push_cast
    exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
  have htest := data.scaled_row_nonresonance frequency degree value hH hC hfrequency hmultiplier
    hrow multiple hmultiplePos.ne'
    (mul_le_mul_of_nonneg_right hmultipleBound (mul_nonneg hH hC)) tests
  rw [data.phasePolynomial_coeff frequency value target twist (by omega), if_neg (by omega : degree ≠ 1), add_zero]
  convert htest using 1
  congr 1
  dsimp [multiple]
  push_cast
  ring

end
end GelfondSarnak.Transfer
