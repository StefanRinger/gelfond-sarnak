module

public import GelfondSarnak.Parameters.PhaseSpectral
public import GelfondSarnak.Differencing.Weyl

@[expose] public section

/-! # The Weyl estimate used under the actual step-selection weights -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Polynomial Drawing Fourier
open scoped BigOperators

/-- The positive sample convention used to select the multiplier. -/
def positiveSample {L : ℕ} (p : Fin L) : ℝ := (p.val : ℝ) + 1

/-- The explicit right side of the interval Weyl inequality. -/
def weylBudget (degree differences length : ℕ) (gap : ℝ) : ℝ :=
  (degree - 1 : ℕ) / (differences : ℝ) + vdError (degree - 1) differences length +
    1 / (2 * length * gap)

/-- Paper: `b:sp-step`, the finite positive sample mean is exactly the original integer interval
mean. -/
theorem sampleMean_positive_polynomial (L : ℕ) (P : ℝ[X]) :
    sampleMean (fun p : Fin L => e (P.eval (positiveSample p))) =
      intervalMean 1 L (fun z => e (P.eval (z : ℝ))) := by
  unfold sampleMean intervalMean intervalSum
  dsimp only
  rw [Finset.sum_range (fun n : ℕ => e (P.eval (((1 : ℤ) + (n : ℤ) : ℤ) : ℝ)))]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp only [positiveSample, Int.cast_add, Int.cast_one, Int.cast_natCast, add_comm]

/-- Paper: `b:sp-inherit`, the pure monomial Fourier test has the exact Weyl budget. -/
theorem positive_monomial_weyl {s B L : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hL : 0 < L)
    (beta gap : ℝ) (hgap : 0 < gap)
    (hsep : ∀ h : Fin (s - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((s.factorial : ℝ) * beta * ∏ i, (h i : ℝ))) :
    ‖sampleMean (fun p : Fin L => e (beta * positiveSample p ^ s))‖ ^ (2 ^ (s - 1)) ≤
      weylBudget s B L gap := by
  let P : ℝ[X] := C beta * X ^ s
  have hP : P.natDegree ≤ s := natDegree_C_mul_X_pow_le _ _
  have hcoeff : P.coeff s = beta := by simp [P]
  have hh := interval_weyl hs hB hL P hP 1 gap hgap (by simpa only [hcoeff] using hsep)
  rw [← sampleMean_positive_polynomial L P] at hh
  simpa only [P, eval_mul, eval_C, eval_pow, eval_X, weylBudget] using hh

/-- Paper: `b:sp-inherit`, every lower-degree monomial perturbation leaves the tested top
coefficient unchanged. -/
theorem lower_monomial_weyl {s k B L : ℕ} (hs : 2 ≤ s) (hk : k < s) (hB : 0 < B) (hL : 0 < L)
    (beta xi gap : ℝ) (hgap : 0 < gap)
    (hsep : ∀ h : Fin (s - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((s.factorial : ℝ) * beta * ∏ i, (h i : ℝ))) :
    ‖phaseSampleMean (fun p : Fin L => positiveSample p ^ k)
      (fun p => e (beta * positiveSample p ^ s)) xi‖ ^ (2 ^ (s - 1)) ≤
        weylBudget s B L gap := by
  let P : ℝ[X] := C beta * X ^ s + C xi * X ^ k
  have hP : P.natDegree ≤ s :=
    (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
      ((natDegree_C_mul_X_pow_le _ _).trans hk.le))
  have hcoeff : P.coeff s = beta := by
    simp [P, coeff_add, coeff_C_mul_X_pow, show s ≠ k by omega]
  have hh := interval_weyl hs hB hL P hP 1 gap hgap (by simpa only [hcoeff] using hsep)
  rw [← sampleMean_positive_polynomial L P] at hh
  simpa only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X, e_add, phaseSampleMean, weylBudget] using hh

/-- Paper: `b:sp-step`, the nonroot product of genuine tents costs no extra factor before
normalization. -/
theorem nonroot_tent_weighted_weyl {s k B L m : ℕ} (hs : 2 ≤ s) (hk : k < s)
    (hB : 0 < B) (hL : 0 < L) {rho : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (coefficients : Fin m → ℝ) (beta gap C : ℝ) (hgap : 0 < gap) (hC : 0 ≤ C)
    (hbudget : weylBudget s B L gap ≤ C ^ (2 ^ (s - 1)))
    (hsep : ∀ h : Fin (s - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((s.factorial : ℝ) * beta * ∏ i, (h i : ℝ))) :
    ‖sampleMean (fun p : Fin L =>
      (∏ i, (circleTent rho ((coefficients i * positiveSample p ^ k : ℝ) : UnitAddCircle) : ℂ)) *
        e (beta * positiveSample p ^ s))‖ ≤ C := by
  apply phase_tent_product_bound hrho hhalf
  intro xi
  exact le_of_pow_le_pow_left₀ (by positivity) hC
    ((lower_monomial_weyl hs hk hB hL beta xi gap hgap hsep).trans hbudget)

/-- Paper: `b:sp-step`, the root's single genuine tent has exactly the stated truncation cost. -/
theorem root_tent_weighted_weyl {s B L cutoff : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hL : 0 < L)
    (hcutoff : 1 ≤ cutoff) {rho : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (alpha beta gap C : ℝ) (hgap : 0 < gap) (hC : 0 ≤ C)
    (hbudget : weylBudget s B L gap ≤ C ^ (2 ^ (s - 1)))
    (hsep : ∀ i : ℤ, |i| ≤ cutoff →
      ∀ h : Fin (s - 1) → ℕ, (∀ j, 1 ≤ h j ∧ h j ≤ B) →
        gap ≤ circleNorm ((s.factorial : ℝ) * (beta + (i : ℝ) * alpha) * ∏ j, (h j : ℝ))) :
    ‖sampleMean (fun p : Fin L =>
      (circleTent rho ((alpha * positiveSample p ^ s : ℝ) : UnitAddCircle) : ℂ) *
        e (beta * positiveSample p ^ s))‖ ≤ C + 2 / (rho * cutoff) := by
  apply phase_single_tent_bound hL hcutoff hrho hhalf _ alpha _ (fun p => by simp) C hC
  intro i hi
  have hh := positive_monomial_weyl hs hB hL (beta + (i : ℝ) * alpha) gap hgap (hsep i hi)
  have heq : phaseSampleMean (fun p : Fin L => positiveSample p ^ s)
      (fun p => e (beta * positiveSample p ^ s)) ((i : ℝ) * alpha) =
      sampleMean (fun p : Fin L => e ((beta + (i : ℝ) * alpha) * positiveSample p ^ s)) := by
    unfold phaseSampleMean
    simp only [add_mul, e_add]
  rw [heq]
  exact le_of_pow_le_pow_left₀ (by positivity) hC (hh.trans hbudget)

end GelfondSarnak.Parameters
