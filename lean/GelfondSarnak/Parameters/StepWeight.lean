module

public import GelfondSarnak.Parameters.MonomialWeyl
public import GelfondSarnak.Recurrence.SimultaneousReturn

@[expose] public section

/-! # The exact positive weights used to choose the next integer multiplier -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Fourier Drawing Filter
open scoped BigOperators

/-- The paper's product of genuine periodic tents on the positive integers `1,...,L`. -/
def stepWeight {m L : ℕ} (radius : ℝ) (degree : ℕ) (coefficients : Fin m → ℝ)
    (p : Fin L) : ℝ :=
  ∏ i, circleTent radius ((coefficients i * positiveSample p ^ degree : ℝ) : UnitAddCircle)

/-- Paper: `b:sp-step`, every candidate multiplier has nonnegative weight. -/
theorem stepWeight_nonneg {m L : ℕ} (radius : ℝ) (degree : ℕ) (coefficients : Fin m → ℝ)
    (p : Fin L) : 0 ≤ stepWeight radius degree coefficients p :=
  Finset.prod_nonneg (fun _ _ => circleTent_nonneg _ _)

/-- Paper: `b:sp-step`, the product weight is bounded by one. -/
theorem stepWeight_le_one {m L : ℕ} {radius : ℝ} (hradius : 0 < radius)
    (degree : ℕ) (coefficients : Fin m → ℝ) (p : Fin L) : stepWeight radius degree coefficients p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => circleTent_nonneg _ _) (fun _ _ => circleTent_le_one hradius _)

/-- Paper: `b:sp-step`, every positively weighted multiplier satisfies all required simultaneous
return inequalities. -/
theorem stepWeight_support {m L : ℕ} {radius : ℝ} (hradius : 0 < radius)
    (degree : ℕ) (coefficients : Fin m → ℝ) (p : Fin L)
    (hp : stepWeight radius degree coefficients p ≠ 0) :
    ∀ i, circleNorm (coefficients i * positiveSample p ^ degree) < radius := by
  intro i
  have hi := (Finset.prod_ne_zero_iff.1 hp) i (Finset.mem_univ _)
  exact norm_lt_of_circleTent_ne_zero hradius _ hi

/-- Paper: `b:sp-step`, the original positive interval sum equals the indexed finite weight sum. -/
theorem stepWeight_sum {m L : ℕ} (radius : ℝ) (degree : ℕ) (coefficients : Fin m → ℝ) :
    (∑ p : Fin L, stepWeight radius degree coefficients p) =
      ∑ z ∈ Finset.Icc 1 L, ∏ i, Recurrence.periodicTent radius (coefficients i * (z : ℝ) ^ degree) := by
  apply Finset.sum_bij (fun p _ => p.val + 1)
  · intro p _
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro p _ q _ hpq
    exact Fin.ext (by omega)
  · intro z hz
    have hz' := Finset.mem_Icc.1 hz
    refine ⟨⟨z - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro p _
    simp only [stepWeight, positiveSample, Nat.cast_add, Nat.cast_one]
    rfl

/-- Paper: `b:sp-step`, the actual uniform mass is exactly the mean covered by simultaneous return.
-/
theorem stepWeight_mean {m L : ℕ} (radius : ℝ) (degree : ℕ) (coefficients : Fin m → ℝ) :
    weightMean (B := L) (stepWeight radius degree coefficients) =
      (∑ z ∈ Finset.Icc 1 L, ∏ i, Recurrence.periodicTent radius (coefficients i * (z : ℝ) ^ degree)) / L := by
  rw [weightMean, stepWeight_sum]
  ring

/-- Paper: `b:sp-step`, the true tentative multiplier law has a positive mass supplied by
simultaneous return. -/
theorem stepWeight_mass_lower (degree : ℕ) (hdegree : 2 ≤ degree) (m : ℕ) :
    ∀ᶠ U : ℝ in atTop, ∀ (coefficients : Fin m → ℝ) (L : ℕ),
      2 * U ^ Recurrence.returnExponent m degree ≤ (L : ℝ) →
        (1 / 2 : ℝ) ^ (m + 1) / U ^ (2 * Recurrence.returnExponent m degree) ≤
          weightMean (B := L) (stepWeight (1 / U) degree coefficients) := by
  filter_upwards [Recurrence.simultaneous_tent_mean degree hdegree m] with U hU
  intro coefficients L hL
  rw [stepWeight_mean]
  exact hU coefficients L hL

/-- Paper: `b:sp-inherit`, the nonroot Fourier estimate applies to the actual product weight. -/
theorem stepWeight_nonroot_fourier {s k B L m : ℕ} (hs : 2 ≤ s) (hk : k < s)
    (hB : 0 < B) (hL : 0 < L) {radius : ℝ} (hradius : 0 < radius) (hhalf : radius ≤ 1 / 2)
    (coefficients : Fin m → ℝ) (beta gap C : ℝ) (hgap : 0 < gap) (hC : 0 ≤ C)
    (hbudget : weylBudget s B L gap ≤ C ^ (2 ^ (s - 1)))
    (hsep : ∀ h : Fin (s - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((s.factorial : ℝ) * beta * ∏ i, (h i : ℝ))) :
    ‖sampleMean (fun p : Fin L => (stepWeight radius k coefficients p : ℂ) *
      e (beta * positiveSample p ^ s))‖ ≤ C := by
  simpa only [stepWeight, Complex.ofReal_prod] using
    nonroot_tent_weighted_weyl hs hk hB hL hradius hhalf coefficients beta gap C hgap hC hbudget hsep

end GelfondSarnak.Parameters
