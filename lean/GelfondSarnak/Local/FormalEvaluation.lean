module

public import GelfondSarnak.Parameters.FormalCoefficients
public import GelfondSarnak.Parameters.PositiveFrequencies

@[expose] public section

/-! # Evaluating simultaneous formal returns at bounded integer tuples -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters
open scoped BigOperators

/-- Paper: `b:sp-aff`, circle distance is subadditive under every finite sum. -/
theorem circleNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    circleNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, circleNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (circleNorm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add (le_refl _) ih)

/-- Paper: `b:sp-aff`, multiplying a return by a signed integer costs its absolute value. -/
theorem circleNorm_int_mul_le (n : ℤ) (x : ℝ) :
    circleNorm ((n : ℝ) * x) ≤ |(n : ℝ)| * circleNorm x := by
  rw [circleNorm_int_mul_natAbs]
  simpa only [Nat.cast_natAbs, Int.cast_abs] using circleNorm_nat_mul_le n.natAbs x

/-- Paper: `b:sp-formal`, every bounded integer monomial is bounded by the matching power of the
common variable bound. -/
theorem integer_monomial_abs_le {ι : Type*} [Fintype ι] (z : ι → ℤ) (d : ι → ℕ)
    {U : ℝ} (hU : 0 ≤ U) (hz : ∀ i, |(z i : ℝ)| ≤ U) :
    |((∏ i, z i ^ d i : ℤ) : ℝ)| ≤ U ^ (∑ i, d i) := by
  push_cast
  rw [Finset.abs_prod]
  simp only [abs_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hz i) _)

/-- Paper: `b:sp-formal`, the support has no more entries than the exact padded monomial list. -/
theorem support_card_le_boundedExponent {vars degree : ℕ} (P : MvPolynomial (Fin vars) ℝ)
    (hP : P.totalDegree ≤ degree) : P.support.card ≤ (vars + degree).choose degree := by
  let encode : {d // d ∈ P.support} → BoundedExponent vars degree :=
    fun d => Classical.choose (support_has_boundedExponent P hP d.property)
  have hencode (d : {d // d ∈ P.support}) : boundedExponentFinsupp (encode d) = d.val :=
    Classical.choose_spec (support_has_boundedExponent P hP d.property)
  have hinj : Function.Injective encode := by
    intro d e hde
    apply Subtype.ext
    rw [← hencode d, ← hencode e, hde]
  have hh := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_coe, card_boundedExponent] using hh

/-- Paper: `b:sp-aff`, a full list of simultaneous formal returns controls the value at every
bounded integer tuple. -/
theorem formal_return_eval_le {vars degree : ℕ} (P : MvPolynomial (Fin vars) ℝ)
    (hP : P.totalDegree ≤ degree) (z : Fin vars → ℤ) {U delta scale : ℝ}
    (hU : 1 ≤ U) (hdelta : 0 ≤ delta) (hz : ∀ i, |(z i : ℝ)| ≤ U)
    (hcoeff : ∀ d, circleNorm (P.coeff d * scale) ≤ delta) :
    circleNorm (MvPolynomial.eval (fun i => (z i : ℝ)) P * scale) ≤
      ((vars + degree).choose degree : ℝ) * U ^ degree * delta := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  apply (circleNorm_sum_le P.support _).trans
  calc
    _ ≤ ∑ _d ∈ P.support, U ^ degree * delta := by
      apply Finset.sum_le_sum
      intro d hd
      let n : ℤ := ∏ i, z i ^ d i
      have hsum : ∑ i, d i ≤ degree := by
        have hh := (MvPolynomial.le_totalDegree hd).trans hP
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
      have hn : |(n : ℝ)| ≤ U ^ degree :=
        (integer_monomial_abs_le z d (zero_le_one.trans hU) hz).trans (pow_le_pow_right₀ hU hsum)
      have hnorm := circleNorm_int_mul_le n (P.coeff d * scale)
      have heq : P.coeff d * (∏ i, (z i : ℝ) ^ d i) * scale = (n : ℝ) * (P.coeff d * scale) := by
        dsimp only [n]
        push_cast
        ring
      rw [heq]
      exact hnorm.trans (mul_le_mul hn (hcoeff d) (circleNorm_nonneg _) (by positivity))
    _ = (P.support.card : ℝ) * U ^ degree * delta := by simp; ring
    _ ≤ _ := by
      have hc : (P.support.card : ℝ) ≤ (vars + degree).choose degree := by
        exact_mod_cast support_card_le_boundedExponent P hP
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hdelta

end GelfondSarnak.Local
