module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Budget

@[expose] public section

/-! The exact original return radii give the full quantitative real lower affine form. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Every order at least two has return radius bounded by the second-order radius. -/
theorem original_return_radius_le_second (degree : ℕ) {j : ℕ} (hj : 2 ≤ j) {N : ℝ} (hN : 1 ≤ N) :
    N ^ (-((weightH degree * j : ℕ) : ℝ) + 1) ≤ N ^ (-2 * (weightH degree : ℝ) + 1) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hh : (2 * weightH degree : ℕ) ≤ weightH degree * j := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (weightH degree) hj
  have hreal : 2 * (weightH degree : ℝ) ≤ ((weightH degree * j : ℕ) : ℝ) := by exact_mod_cast hh
  linarith

/-- Paper: b:sp-lowform.
For all original return constraints at their stated radii, the true local
affine error has an actual polynomial remainder bounded by `Q^(-10)` on
the entire real interval `[-3N,3N]`. The congruence holds at every integer
time, and the threshold is uniform in all polynomial coefficients. -/
theorem eventually_quantitative_lower_form (degree : ℕ) (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop,
      ∀ P : ℝ[X], P.natDegree ≤ degree →
      ∀ (linear d M R : ℕ), 1 ≤ M → 1 ≤ R → linear * M = R * d →
        (M : ℝ) ≤ N ^ ((weightC degree : ℝ) + 2) →
      ∀ Q : ℝ, 0 < Q → Q ≤ N →
      ∀ x z : ℤ, |(x : ℝ)| ≤ 2 * N ^ 2 → |(z : ℝ)| ≤ 2 * N ^ 2 →
        Int.ModEq (R : ℤ) z x →
        (∀ j, 2 ≤ j → j ≤ degree → circleNorm ((linear : ℝ) * P.coeff j) ≤
          N ^ (-((weightH degree * j : ℕ) : ℝ) + 1)) →
        (∀ j, 2 ≤ j → j ≤ degree → ∀ k, 2 ≤ k → k ≤ j → circleNorm ((d : ℝ) ^ k * P.coeff j / M) ≤
          N ^ (-((weightH degree * j : ℕ) : ℝ) + 1)) →
      ∃ remainder : ℝ[X], remainder.natDegree ≤ degree ∧
        (∀ t : ℤ, ∃ multiple : ℤ, P.eval ((z : ℝ) + (d : ℝ) * t) = P.eval (z : ℝ) +
          (d : ℝ) * P.derivative.eval (x : ℝ) * t + remainder.eval (t : ℝ) + (multiple : ℝ) * M) ∧
        (∀ t : ℝ, |t| ≤ 3 * N → |remainder.eval t| ≤ (Q ^ 10)⁻¹) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_lower_form_error_budget degree hdegree]
    with N hN hbudget
  intro P hP linear d M R hM hR hrelation hMHeight Q hQ hQN x z hx hz hcongruent hlinear hhigher
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨remainder, hdegreeR, hcongruence, herror⟩ :=
    lower_affine_form_from_returns P degree hdegree hP linear d M R hM hR hrelation x z hcongruent
      (by nlinarith [sq_nonneg N] : 1 ≤ 2 * N ^ 2) (Real.rpow_nonneg hNpos.le _)
      (by linarith : 1 ≤ 3 * N) hx hz
      (fun j hj hjs => (hlinear j hj hjs).trans (original_return_radius_le_second degree hj hN))
      (fun j hj hjs k hk hkj => (hhigher j hj hjs k hk hkj).trans (original_return_radius_le_second degree hj hN))
  refine ⟨remainder, hdegreeR, hcongruence, ?_⟩
  intro t ht
  apply (herror t ht).trans
  apply (hbudget M hMHeight).trans
  calc
    N ^ (-10 : ℝ) ≤ Q ^ (-10 : ℝ) := Real.rpow_le_rpow_of_nonpos hQ hQN (by norm_num)
    _ = _ := by rw [Real.rpow_neg hQ.le]; norm_num

end
end GelfondSarnak.Transfer.PolynomialRows
