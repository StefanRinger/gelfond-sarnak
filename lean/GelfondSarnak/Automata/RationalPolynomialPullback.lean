import GelfondSarnak.Automata.RationalPolynomialDenominator
import GelfondSarnak.Automata.ScaledPolynomialPeriods

/-!
# The shifted low pullback for integer-valued rational polynomials

The denominator, integer polynomial and original integer values are all
constructed. One common saving controls the actual complete denominator
period and every positive prefix, uniformly in target sets and shifts.
The finitely many short windows are absorbed explicitly, so the final
statement has no lower-window cutoff.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:z1-pull. An exceptional subset of the original
positive prefix contains at most its original number of input indices. -/
theorem positive_predicate_card_le (predicate : ℕ → Prop) (N : ℕ) :
    ((Finset.Icc 1 N).filter predicate).card ≤ N := by
  exact (Finset.card_filter_le (Finset.Icc 1 N) predicate).trans_eq (by simp)

/-- Paper: b:z1-pull. A fixed short-window prefactor absorbs
all windows before a fixed cutoff in the original base-power bound. -/
theorem short_window_power_absorption (base length cutoff : ℕ) (hbase : 2 ≤ base)
    (hlength : length ≤ cutoff) (saving : ℝ) (hsaving : 0 < saving) :
    1 ≤ (((base : ℝ) ^ cutoff) ^ saving) * (((base : ℝ) ^ length) ^ (-saving)) := by
  have hb : (0 : ℝ) < base := by exact_mod_cast (show 0 < base by omega)
  have hbasePower : (base : ℝ) ^ length ≤ (base : ℝ) ^ cutoff :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ base by omega)) hlength
  have hnegative := Real.rpow_le_rpow_of_nonpos (pow_pos hb length) hbasePower (by linarith : -saving ≤ 0)
  have hinverse : (((base : ℝ) ^ cutoff) ^ saving) * (((base : ℝ) ^ cutoff) ^ (-saving)) = 1 := by
    rw [← Real.rpow_add (pow_pos hb cutoff), add_neg_cancel, Real.rpow_zero]
  rw [← hinverse]
  exact mul_le_mul_of_nonneg_left hnegative (Real.rpow_nonneg (pow_nonneg hb.le cutoff) saving)

/-- Paper: b:z1-pull. Every nonconstant rational polynomial
which is integer-valued on the original positive inputs has the uniform
shifted low-pullback bound in the original complete denominator period
and on every original positive prefix. The denominator is constructed;
all constants precede every window length, target and integer shift. -/
theorem rational_polynomial_shifted_pullback (polynomial : Polynomial ℚ)
    (hinteger : IntegerValuedOnPositive polynomial) (hdegree : 1 ≤ polynomial.natDegree)
    (base : ℕ) (hbase : 2 ≤ base) (targetSaving : ℝ) (htargetSaving : 0 < targetSaving) :
    ∃ denominator : ℕ, 0 < denominator ∧ ∃ saving constant : ℝ,
      0 < saving ∧ 0 < constant ∧
      ∀ length : ℕ, ∀ targetConstant : ℝ, 0 ≤ targetConstant →
        ∀ (shift : ℤ) (target : ZMod (base ^ length) → Prop),
          (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) ≤
            targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) →
          Function.Periodic (fun n : ℕ => target
              ((rationalPolynomialIntegerValue polynomial (n + 1) + shift : ℤ) : ZMod (base ^ length)))
            (denominator * base ^ length) ∧
          ((((Finset.Icc 1 (denominator * base ^ length)).filter (fun n => target
              ((rationalPolynomialIntegerValue polynomial n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) /
              (denominator * base ^ length : ℕ) ≤
            constant * (targetConstant + 1) * ((base : ℝ) ^ length) ^ (-saving)) ∧
          (∀ N : ℕ,
            (((Finset.Icc 1 N).filter (fun n => target
              ((rationalPolynomialIntegerValue polynomial n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
              constant * (targetConstant + 1) * (N : ℝ) * ((base : ℝ) ^ length) ^ (-saving) +
                2 * (base : ℝ) ^ length) := by
  obtain ⟨denominator, hdenominator, integerPolynomial, hsameDegree, hscaled⟩ :=
    exists_integer_valued_polynomial_presentation polynomial hinteger
  have hintegerDegree : 1 ≤ integerPolynomial.natDegree := by rwa [hsameDegree]
  obtain ⟨saving, firstConstant, cutoff, hsaving, hfirstConstant, hbound⟩ :=
    scaled_polynomial_shifted_pullback integerPolynomial hintegerDegree base hbase targetSaving htargetSaving
  let padding : ℝ := ((base : ℝ) ^ cutoff) ^ saving
  let constant : ℝ := firstConstant + padding
  have hpadding : 0 < padding := by dsimp only [padding]; positivity
  have hconstant : 0 < constant := by dsimp only [constant]; positivity
  refine ⟨denominator, hdenominator, saving, constant, hsaving, hconstant, ?_⟩
  intro length targetConstant htargetConstant shift target hcard
  refine ⟨scaled_positive_residue_periodic integerPolynomial denominator (base ^ length)
    hdenominator (rationalPolynomialIntegerValue polynomial) hscaled shift target, ?_⟩
  have hnonnegativePower : 0 ≤ ((base : ℝ) ^ length) ^ (-saving) := by positivity
  by_cases hlength : cutoff ≤ length
  · obtain ⟨hcomplete, hprefix⟩ := hbound denominator hdenominator
      (rationalPolynomialIntegerValue polynomial) hscaled length hlength targetConstant htargetConstant
      shift target hcard
    have hcoefficient : firstConstant ≤ constant := by dsimp only [constant]; linarith
    have hfactor : firstConstant * (targetConstant + 1) * ((base : ℝ) ^ length) ^ (-saving) ≤
        constant * (targetConstant + 1) * ((base : ℝ) ^ length) ^ (-saving) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoefficient (by linarith)) hnonnegativePower
    refine ⟨hcomplete.trans hfactor, ?_⟩
    intro N
    apply (hprefix N).trans
    have h := add_le_add (mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg N))
      (le_refl (2 * (base : ℝ) ^ length))
    convert h using 1 <;> ring
  · have hshort : length ≤ cutoff := by omega
    have hbudget : 1 ≤ constant * (targetConstant + 1) * ((base : ℝ) ^ length) ^ (-saving) := by
      have hbaseBudget := short_window_power_absorption base length cutoff hbase hshort saving hsaving
      have hcoefficient : padding ≤ constant * (targetConstant + 1) := by
        dsimp only [constant]
        nlinarith
      exact hbaseBudget.trans (mul_le_mul_of_nonneg_right hcoefficient hnonnegativePower)
    refine ⟨?_, ?_⟩
    · have hcount : (((Finset.Icc 1 (denominator * base ^ length)).filter (fun n => target
          ((rationalPolynomialIntegerValue polynomial n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
          (denominator * base ^ length : ℕ) := by
        exact_mod_cast positive_predicate_card_le
          (fun n => target ((rationalPolynomialIntegerValue polynomial n + shift : ℤ) : ZMod (base ^ length)))
          (denominator * base ^ length)
      have hdenom : (0 : ℝ) < (denominator * base ^ length : ℕ) := by positivity
      exact ((div_le_one hdenom).mpr hcount).trans hbudget
    · intro N
      have hcount : (((Finset.Icc 1 N).filter (fun n => target
          ((rationalPolynomialIntegerValue polynomial n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
          (N : ℝ) := by
        exact_mod_cast positive_predicate_card_le
          (fun n => target ((rationalPolynomialIntegerValue polynomial n + shift : ℤ) : ZMod (base ^ length))) N
      have h := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg N)
      have htail : 0 ≤ 2 * (base : ℝ) ^ length := by positivity
      nlinarith

end
end GelfondSarnak.Automata
