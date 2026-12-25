module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Actual

@[expose] public section

/-! Original row nonresonance forces a small rational perturbation of an integer vector to vanish.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- A rational perturbation strictly smaller than one cannot cancel a
nonzero integer coefficient after the common denominator is cleared. -/
theorem integer_zero_of_small_rational_cancellation {R : ℕ} (hR : 1 ≤ R) (c a : ℤ)
    (hc : (R : ℤ) * c + a = 0) (ha : |(a : ℝ) / R| < 1) : c = 0 := by
  have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hcReal : (R : ℝ) * c + a = 0 := by exact_mod_cast hc
  have he : (c : ℝ) = -((a : ℝ) / R) := by
    apply (eq_neg_iff_add_eq_zero).mpr
    apply (mul_left_cancel₀ hRne)
    field_simp
    linarith
  have hsmall : |(c : ℝ)| < 1 := by rw [he, abs_neg]; exact ha
  have hsmallInt : |c| < (1 : ℤ) := by exact_mod_cast hsmall
  have := abs_lt.mp hsmallInt
  omega

/-- Clearing a rational original-row identity preserves the unbounded
integer constant exactly and leaves only the controlled real error. -/
theorem rational_combination_clear {κ : Type*} [Fintype κ]
    (value : κ → ℝ) (c a : κ → ℤ) (b : ℤ) {R : ℕ} (hR : 1 ≤ R)
    {beta error : ℝ}
    (hidentity : beta = (∑ v, ((a v : ℝ) / R) * value v) + (b : ℝ) / R + error) :
    (∑ v, (((R : ℤ) * c v + a v : ℤ) : ℝ) * value v) =
      (R : ℝ) * (beta + (∑ v, (c v : ℝ) * value v) - error) - b := by
  have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hsum : (∑ v, (((R : ℤ) * c v + a v : ℤ) : ℝ) * value v) =
      (R : ℝ) * (∑ v, (c v : ℝ) * value v) + (R : ℝ) * (∑ v, ((a v : ℝ) / R) * value v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    push_cast
    field_simp
  rw [hsum, hidentity]
  field_simp
  ring

/-- Paper: b:sp-scalar, b:sp-avoid.
An original nonresonant row list forbids a small nontrivial integer
combination even after a rational perturbation and a controlled error.
There is no bound on the integer constant in the rational identity. -/
theorem rational_nonresonance_forces_zero {κ : Type*} [Fintype κ]
    (value : κ → ℝ) (c a : κ → ℤ) (b : ℤ) {R : ℕ} (hR : 1 ≤ R)
    {beta error H gap epsilon : ℝ}
    (tests : RowNonresonance value H gap)
    (hidentity : beta = (∑ v, ((a v : ℝ) / R) * value v) + (b : ℝ) / R + error)
    (hsmall : ∀ v, |(a v : ℝ) / R| < 1)
    (hheight : ∀ v, |(((R : ℤ) * c v + a v : ℤ) : ℝ)| ≤ H)
    (herror : (R : ℝ) * (epsilon + |error|) < gap)
    (hnear : circleNorm (beta + ∑ v, (c v : ℝ) * value v) ≤ epsilon) :
    c = 0 ∧ circleNorm beta ≤ epsilon := by
  let frequency : κ → ℤ := fun v => (R : ℤ) * c v + a v
  have hzero : frequency = 0 := by
    by_contra hn
    have hlower := tests frequency hn hheight
    have hupper : circleNorm (∑ v, (frequency v : ℝ) * value v) ≤ (R : ℝ) * (epsilon + |error|) := by
      rw [show (∑ v, (frequency v : ℝ) * value v) =
          (R : ℝ) * (beta + (∑ v, (c v : ℝ) * value v) - error) - b from rational_combination_clear value c a b hR hidentity,
        circleNorm_sub_int]
      apply (circleNorm_nat_mul_le R _).trans
      apply mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
      exact (circleNorm_sub_le _ _).trans (add_le_add hnear (circleNorm_le_abs error))
    exact (not_lt_of_ge (hlower.trans hupper)) herror
  have hc : c = 0 := by
    funext v
    exact integer_zero_of_small_rational_cancellation hR (c v) (a v) (congrFun hzero v) (hsmall v)
  refine ⟨hc, ?_⟩
  simpa only [hc, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] using hnear

/-- Paper: b:sp-scalar, b:sp-avoid.
A scalar separation strictly larger than the allowed error forces the
complete original linear-avoidance test in the rational reduction. -/
theorem scalar_separation_implies_avoidance {κ : Type*} [Fintype κ]
    (value : κ → ℝ) (c a : κ → ℤ) (b : ℤ) {R : ℕ} (hR : 1 ≤ R)
    {beta error H gap epsilon : ℝ}
    (tests : RowNonresonance value H gap)
    (hidentity : beta = (∑ v, ((a v : ℝ) / R) * value v) + (b : ℝ) / R + error)
    (hsmall : ∀ v, |(a v : ℝ) / R| < 1)
    (hheight : ∀ v, |(((R : ℤ) * c v + a v : ℤ) : ℝ)| ≤ H)
    (herror : (R : ℝ) * (epsilon + |error|) < gap)
    (hscalar : epsilon < circleNorm beta) :
    epsilon < circleNorm (beta + ∑ v, (c v : ℝ) * value v) := by
  by_contra hn
  have hh := rational_nonresonance_forces_zero value c a b hR tests hidentity hsmall hheight herror (le_of_not_gt hn)
  exact (not_lt_of_ge hh.2) hscalar

end
end GelfondSarnak.Transfer.PolynomialRows
