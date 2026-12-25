module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Actual

@[expose] public section

/-! # Auxiliary row degrees do not enlarge the actual local remainder degree -/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Rounding through any cutoff introduces no coefficient beyond the actual polynomial degree. -/
theorem nearestIntegerPolynomial_actual_degree (cutoff : ℕ) (P : ℝ[X]) :
    (nearestIntegerPolynomial cutoff P).natDegree ≤ P.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  by_cases h : i ≤ P.natDegree
  · exact (natDegree_monomial_le _).trans h
  · have hz : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hz, round_zero, map_zero, natDegree_zero]
    exact Nat.zero_le _

/-- The coefficient-rounding error preserves every genuine polynomial degree bound. -/
theorem integerApproximationError_actual_degree (cutoff : ℕ) (P : ℝ[X]) :
    (integerApproximationError cutoff P).natDegree ≤ P.natDegree := by
  apply (natDegree_sub_le _ _).trans
  exact max_le le_rfl (natDegree_map_le.trans (nearestIntegerPolynomial_actual_degree cutoff P))

/-- Paper: b:sp-lowform. The actual rounded remainder has the input degree even when its
construction uses a larger auxiliary cutoff. -/
theorem lowerAffineRemainder_actual_degree (cutoff : ℕ) (P : ℝ[X]) {degree : ℕ}
    (hdegree : 1 ≤ degree) (hP : P.natDegree ≤ degree) (d x z : ℝ) (M : ℕ) :
    (lowerAffineRemainder cutoff P d x z M).natDegree ≤ degree := by
  apply (natDegree_C_mul_le _ _).trans
  apply (integerApproximationError_actual_degree cutoff _).trans
  apply (natDegree_C_mul_le _ _).trans
  exact lowerAffineDifference_natDegree P hdegree hP d x z

/-- Paper: b:sp-lowform. Original return estimates may use an auxiliary degree while the congruence
remainder retains the actual input degree. -/
theorem lower_affine_form_from_returns_exact_degree (P : ℝ[X]) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hcutoff : degree ≤ cutoff) (hP : P.natDegree ≤ degree)
    (linear d M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hrelation : linear * M = R * d) (x z : ℤ) (hcongruent : Int.ModEq (R : ℤ) z x)
    {V delta U : ℝ} (hV : 1 ≤ V) (hdelta : 0 ≤ delta) (hU : 1 ≤ U)
    (hx : |(x : ℝ)| ≤ V) (hz : |(z : ℝ)| ≤ V)
    (linearReturns : ∀ j, 2 ≤ j → j ≤ cutoff → circleNorm ((linear : ℝ) * P.coeff j) ≤ delta)
    (higherReturns : ∀ j, 2 ≤ j → j ≤ cutoff → ∀ k, 2 ≤ k → k ≤ j →
      circleNorm ((d : ℝ) ^ k * P.coeff j / M) ≤ delta) :
    ∃ remainder : ℝ[X], remainder.natDegree ≤ degree ∧
      (∀ t : ℤ, ∃ multiple : ℤ, P.eval ((z : ℝ) + (d : ℝ) * t) = P.eval (z : ℝ) +
        (d : ℝ) * P.derivative.eval (x : ℝ) * t + remainder.eval (t : ℝ) + (multiple : ℝ) * M) ∧
      (∀ t : ℝ, |t| ≤ U → |remainder.eval (t : ℝ)| ≤
        (M : ℝ) * ((cutoff : ℝ) + 1) * U ^ cutoff *
          (((cutoff : ℝ) + 1) * (2 * cutoff + (2 : ℝ) ^ cutoff) * V ^ cutoff * delta)) := by
  refine ⟨lowerAffineRemainder cutoff P d x z M,
    lowerAffineRemainder_actual_degree cutoff P hdegree hP d x z M,
    lowerAffineRemainder_congruence P cutoff d x z M hM, ?_⟩
  intro t ht
  exact lowerAffineRemainder_eval_le P (hdegree.trans hcutoff) (hP.trans hcutoff) d x z M
    (by positivity) hU
    (fun k _ => lower_affine_coefficients P cutoff (hP.trans hcutoff) linear d M R hM hR hrelation
      x z hcongruent hV hdelta hx hz linearReturns higherReturns k) ht

/-- Paper: b:sp-lowform. The full real-interval error uses the auxiliary analytic budgets but the
original, smaller polynomial degree in the local conclusion. -/
theorem eventually_quantitative_lower_form_exact_degree (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hcutoff : degree ≤ cutoff) :
    ∀ᶠ N : ℝ in atTop,
      ∀ P : ℝ[X], P.natDegree ≤ degree →
      ∀ (linear d M R : ℕ), 1 ≤ M → 1 ≤ R → linear * M = R * d →
        (M : ℝ) ≤ N ^ ((weightC cutoff : ℝ) + 2) →
      ∀ Q : ℝ, 0 < Q → Q ≤ N →
      ∀ x z : ℤ, |(x : ℝ)| ≤ 2 * N ^ 2 → |(z : ℝ)| ≤ 2 * N ^ 2 →
        Int.ModEq (R : ℤ) z x →
        (∀ j, 2 ≤ j → j ≤ cutoff → circleNorm ((linear : ℝ) * P.coeff j) ≤
          N ^ (-((weightH cutoff * j : ℕ) : ℝ) + 1)) →
        (∀ j, 2 ≤ j → j ≤ cutoff → ∀ k, 2 ≤ k → k ≤ j → circleNorm ((d : ℝ) ^ k * P.coeff j / M) ≤
          N ^ (-((weightH cutoff * j : ℕ) : ℝ) + 1)) →
      ∃ remainder : ℝ[X], remainder.natDegree ≤ degree ∧
        (∀ t : ℤ, ∃ multiple : ℤ, P.eval ((z : ℝ) + (d : ℝ) * t) = P.eval (z : ℝ) +
          (d : ℝ) * P.derivative.eval (x : ℝ) * t + remainder.eval (t : ℝ) + (multiple : ℝ) * M) ∧
        (∀ t : ℝ, |t| ≤ 3 * N → |remainder.eval t| ≤ (Q ^ 10)⁻¹) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_lower_form_error_budget cutoff (hdegree.trans hcutoff)] with N hN hbudget
  intro P hP linear d M R hM hR hrelation hMHeight Q hQ hQN x z hx hz hcongruent hlinear hhigher
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨remainder, hdegreeR, hcongruence, herror⟩ :=
    lower_affine_form_from_returns_exact_degree P degree cutoff hdegree hcutoff hP
      linear d M R hM hR hrelation x z hcongruent
      (by nlinarith [sq_nonneg N] : 1 ≤ 2 * N ^ 2) (Real.rpow_nonneg hNpos.le _)
      (by linarith : 1 ≤ 3 * N) hx hz
      (fun j hj hjs => (hlinear j hj hjs).trans (original_return_radius_le_second cutoff hj hN))
      (fun j hj hjs k hk hkj => (hhigher j hj hjs k hk hkj).trans (original_return_radius_le_second cutoff hj hN))
  refine ⟨remainder, hdegreeR, hcongruence, ?_⟩
  intro t ht
  apply (herror t ht).trans
  apply (hbudget M hMHeight).trans
  calc
    N ^ (-10 : ℝ) ≤ Q ^ (-10 : ℝ) := Real.rpow_le_rpow_of_nonpos hQ hQN (by norm_num)
    _ = _ := by rw [Real.rpow_neg hQ.le]; norm_num

end
end GelfondSarnak.Transfer.PolynomialRows
