module

public import GelfondSarnak.Transfer.PolynomialRows.Relations

@[expose] public section

/-! One genuine row removal follows from the proved inverse theorem, with exact coefficient budgets.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The selected denominator is exactly the original frequency size times
the inverse lemma's positive multiplier. -/
theorem removed_denominator_bound {κ : Type*} (frequency : κ → ℤ) (removed : κ) (q : ℕ)
    {Q H : ℝ} (hQ : (q : ℝ) ≤ Q) (hH : 0 ≤ H) (hfrequency : |(frequency removed : ℝ)| ≤ H) :
    ((q * (frequency removed).natAbs : ℕ) : ℝ) ≤ Q * H := by
  have habs : ((frequency removed).natAbs : ℝ) = |(frequency removed : ℝ)| := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (frequency removed))
    simpa only [Int.cast_natCast, Int.cast_abs] using hh
  rw [Nat.cast_mul, habs]
  exact mul_le_mul hQ hfrequency (abs_nonneg _) (le_trans (Nat.cast_nonneg q) hQ)

/-- The oriented coefficient preserves the single frequency bound. -/
theorem removed_coefficient_bound {κ : Type*} (frequency : κ → ℤ)
    (removed : κ) (hremoved : frequency removed ≠ 0) (q : ℕ) (a : κ)
    {Q H : ℝ} (hQ : (q : ℝ) ≤ Q) (hH : 0 ≤ H) (hfrequency : |(frequency a : ℝ)| ≤ H) :
    |((-(q : ℤ) * (frequency removed).sign * frequency a : ℤ) : ℝ)| ≤ Q * H := by
  rw [Int.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_natCast, abs_mul, abs_mul,
    abs_neg, abs_of_nonneg (Nat.cast_nonneg q), sign_abs_one hremoved, mul_one]
  exact mul_le_mul hQ hfrequency (abs_nonneg _) (le_trans (Nat.cast_nonneg q) hQ)

/-- The sign change used for a positive denominator does not amplify any error coefficient. -/
theorem oriented_error_coeff {f : ℤ} (hf : f ≠ 0) (E : ℝ[X]) (i : ℕ) :
    |(C (f.sign : ℝ) * E).coeff i| = |E.coeff i| := by
  rw [Polynomial.coeff_C_mul, abs_mul, sign_abs_one hf, one_mul]

/-- Paper: b:sp-rows.
A frequently resonant original combination eliminates one active original
row of least participating order. The denominator and every remaining
integer coefficient obey the true inverse-multiplier times frequency bound;
the coefficientwise polynomial error is the one proved by `a:weyl-inverse`. -/
theorem remove_resonant_row {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
    (frequency : κ → ℤ) (hf : frequency ≠ 0)
    (hsupport : ∀ a, a ∉ active → frequency a = 0)
    {d : ℕ} (hdegree : ∀ a, (rows a).natDegree ≤ d)
    (delta Y eta H : ℝ) (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 1 / 8)
    (hY : (delta ^ inverseExponent d)⁻¹ ≤ Y)
    (heta : 0 ≤ eta) (hetaUpper : eta ≤ delta ^ inverseExponent d)
    (hH : 0 ≤ H) (hfrequency : ∀ a, |(frequency a : ℝ)| ≤ H)
    (sample : Finset ℤ) (hdense : delta * Y ≤ sample.card)
    (hsample : ∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ sample, circleNorm (∑ a, (frequency a : ℝ) * (rows a).eval (n : ℝ)) ≤ eta) :
    ∃ removed ∈ active, ∃ relation : RowSubstitution rows order active removed,
      (relation.denominator : ℝ) ≤ (delta ^ inverseExponent d)⁻¹ * H ∧
      (∀ a, |(relation.coefficient a : ℝ)| ≤ (delta ^ inverseExponent d)⁻¹ * H) ∧
      relation.integerPart.natDegree ≤ d ∧ relation.error.natDegree ≤ d ∧
      ∀ i ≤ d, |relation.error.coeff i| ≤ eta * (delta ^ inverseExponent d)⁻¹ / Y ^ i := by
  obtain ⟨removed, hremoved, hmin⟩ := exists_least_order_row order frequency hf
  have hactive : removed ∈ active := by
    by_contra hn
    exact hremoved (hsupport removed hn)
  obtain ⟨q, J, E, hq, hqbound, hidentity, hJ, hE, herror⟩ :=
    integer_polynomial_approximation d delta Y eta hdelta hdeltaSmall hY heta hetaUpper
      (rowPolynomial rows frequency) (rowPolynomial_natDegree rows frequency hdegree) sample hdense hsample
      (fun n hn => by simpa only [rowPolynomial_eval] using hnear n hn)
  obtain ⟨relation, hdenom, hcoeff, hJrel, hErel⟩ := solve_original_row rows order active frequency
    hsupport removed hremoved hmin q hq J E hidentity
  refine ⟨removed, hactive, relation, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdenom]
    exact removed_denominator_bound frequency removed q hqbound hH (hfrequency removed)
  · intro a
    rw [hcoeff]
    split_ifs
    · simp only [Int.cast_zero, abs_zero]
      positivity
    · exact removed_coefficient_bound frequency removed hremoved q a hqbound hH (hfrequency a)
  · rw [hJrel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hJ
  · rw [hErel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hE
  · intro i hi
    rw [hErel, oriented_error_coeff hremoved]
    exact herror i hi

end
end GelfondSarnak.Transfer.PolynomialRows
