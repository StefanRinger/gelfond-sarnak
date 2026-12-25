import GelfondSarnak.GRH.PolynomialRationalWeyl
import GelfondSarnak.GRH.PolynomialMixedDifferences
import GelfondSarnak.GRH.LinearMinorTypeI

/-! # The actual higher Type I rational kernel

Dilation of the polynomial and every interval endpoint are retained. The differencing window
is free; it is optimized in the higher-degree minor-arc bound
(`GRH/PolynomialHigherMinorArcs.lean`).
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Polynomial
open scoped BigOperators

/-- Paper: a:classical-prime-minor-leading. The actual dilated phase
`P(m*n)` has the rational Weyl kernel with multiplier `s! * m^s`.
Both the free differencing window and its boundary error remain explicit. -/
theorem polynomial_dilated_interval_weyl
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier length : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier) (hlength : 0 < length)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha)
    (start : ℤ) :
    ‖intervalMean start length
        (fun n => e (polynomial.eval ((multiplier : ℝ) * (n : ℝ))))‖ ^
        (2 ^ (count + 1)) ≤
      ((count + 1 : ℕ) : ℝ) / (bound : ℝ) + vdError (count + 1) bound length +
        (2 : ℝ) ^ (count + 1) *
          Real.sqrt (rationalProductGridBudget approximation.den
            ((count + 2).factorial * multiplier ^ (count + 2))
            (bound ^ (count + 1)) (count + 1) (length : ℝ)) := by
  have hm : 1 ≤ multiplier ^ (count + 2) := one_le_pow₀ hmultiplier
  have hcoeff : (polynomial.comp (C (multiplier : ℝ) * X)).coeff (count + 2) =
      alpha * ((multiplier ^ (count + 2) : ℕ) : ℝ) := by
    simp only [comp_C_mul_X_coeff, hcoefficient, Nat.cast_pow]
  have h := interval_weyl_rational_window approximation hdenominator alpha happroximation
    bound count (multiplier ^ (count + 2)) length hbound hm hlength
    (polynomial.comp (C (multiplier : ℝ) * X))
    (natDegree_dilated_polynomial_le polynomial (multiplier : ℝ) (count + 2) hdegree)
    hcoeff start
  simpa only [eval_comp, eval_mul, eval_C, eval_X] using h

/-- Paper: a:classical-prime-minor-leading. The unnormalized rational
Type I kernel holds on the original natural interval, with its exact
length rather than a substituted enclosing scale. -/
theorem polynomial_dilated_sum_Icc_weyl
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier lower upper : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier) (hinterval : lower ≤ upper)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha) :
    ‖∑ n ∈ Finset.Icc lower upper,
        e (polynomial.eval ((multiplier * n : ℕ) : ℝ))‖ ^ (2 ^ (count + 1)) ≤
      ((upper + 1 - lower : ℕ) : ℝ) ^ (2 ^ (count + 1)) *
        (((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
          vdError (count + 1) bound (upper + 1 - lower) +
          (2 : ℝ) ^ (count + 1) *
            Real.sqrt (rationalProductGridBudget approximation.den
              ((count + 2).factorial * multiplier ^ (count + 2))
              (bound ^ (count + 1)) (count + 1)
              ((upper + 1 - lower : ℕ) : ℝ))) := by
  have hlength : 0 < upper + 1 - lower := by omega
  have hlengthReal : (0 : ℝ) < (upper + 1 - lower : ℕ) := by exact_mod_cast hlength
  let phase : ℤ → ℂ := fun n => e (polynomial.eval ((multiplier : ℝ) * (n : ℝ)))
  have hsum : intervalSum (lower : ℤ) (upper + 1 - lower) phase =
      ∑ n ∈ Finset.Icc lower upper,
        e (polynomial.eval ((multiplier * n : ℕ) : ℝ)) := by
    have hset : Finset.Icc lower upper = Finset.Ico lower (upper + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro n hn
    simp only [phase, Int.cast_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
  have hnorm :
      ‖∑ n ∈ Finset.Icc lower upper,
        e (polynomial.eval ((multiplier * n : ℕ) : ℝ))‖ =
      ((upper + 1 - lower : ℕ) : ℝ) *
        ‖intervalMean (lower : ℤ) (upper + 1 - lower) phase‖ := by
    rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast, hsum]
    field_simp [hlengthReal.ne']
  rw [hnorm, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (polynomial_dilated_interval_weyl approximation hdenominator alpha happroximation
      bound count multiplier (upper + 1 - lower) hbound hmultiplier hlength
      polynomial hdegree hcoefficient (lower : ℤ)) (by positivity)

/-- Paper: a:classical-prime-minor-leading. Every actual finite
order-connected cutoff has the same rational kernel at its own exact
cardinality, including the empty cutoff. -/
theorem polynomial_dilated_sum_ordConnected_weyl
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha)
    (indices : Finset ℕ) (hconnected : Set.OrdConnected (indices : Set ℕ)) :
    ‖∑ n ∈ indices, e (polynomial.eval ((multiplier * n : ℕ) : ℝ))‖ ^
        (2 ^ (count + 1)) ≤
      (indices.card : ℝ) ^ (2 ^ (count + 1)) *
        (((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
          vdError (count + 1) bound indices.card +
          (2 : ℝ) ^ (count + 1) *
            Real.sqrt (rationalProductGridBudget approximation.den
              ((count + 2).factorial * multiplier ^ (count + 2))
              (bound ^ (count + 1)) (count + 1) (indices.card : ℝ))) := by
  classical
  by_cases hempty : indices = ∅
  · simp only [hempty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, norm_zero,
      zero_pow (by positivity : 2 ^ (count + 1) ≠ 0), zero_mul, le_refl]
  have hnonempty : indices.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  have hinterval : indices.min' hnonempty ≤ indices.max' hnonempty :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hset : indices = Finset.Icc (indices.min' hnonempty) (indices.max' hnonempty) := by
    ext n
    constructor
    · intro hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
    · intro hn
      exact hconnected.out (Finset.min'_mem _ _) (Finset.max'_mem _ _)
        (Finset.mem_Icc.mp hn)
  rw [hset, Nat.card_Icc]
  exact polynomial_dilated_sum_Icc_weyl approximation hdenominator alpha happroximation
    bound count multiplier _ _ hbound hmultiplier hinterval polynomial hdegree hcoefficient

/-- The original natural indices of the arithmetic Type I sum. -/
def polynomialTypeIIndices {scale : ℝ} (interval : Arithmetic.SummationInterval scale)
    (multiplier : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * scale⌋₊).filter (fun n => multiplier * n ∈ interval.indices)

/-- Paper: a:classical-prime-minor-leading. The actual inner Type I
cutoff has at most `2X/m` elements, at every endpoint convention. -/
theorem polynomialTypeIIndices_card_le {scale : ℝ}
    (interval : Arithmetic.SummationInterval scale) (hscale : 0 ≤ scale)
    (multiplier : ℕ) (hmultiplier : 1 ≤ multiplier) :
    ((polynomialTypeIIndices interval multiplier).card : ℝ) ≤
      2 * scale / (multiplier : ℝ) := by
  classical
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast hmultiplier
  have hsubset : polynomialTypeIIndices interval multiplier ⊆
      Finset.Icc 1 ⌊2 * scale / (multiplier : ℝ)⌋₊ := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, ?_⟩
    apply Nat.le_floor
    apply (le_div_iff₀ hm).mpr
    have hupper := (interval.upper (multiplier * n) hmem.2).le
    simpa only [Nat.cast_mul, mul_comm] using hupper
  have hcard := Finset.card_le_card hsubset
  have hcard' : (polynomialTypeIIndices interval multiplier).card ≤
      ⌊2 * scale / (multiplier : ℝ)⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard
  have hcardReal : ((polynomialTypeIIndices interval multiplier).card : ℝ) ≤
      (⌊2 * scale / (multiplier : ℝ)⌋₊ : ℝ) := by exact_mod_cast hcard'
  exact hcardReal.trans (Nat.floor_le (by positivity))

/-- Paper: a:classical-prime-minor-leading. Short actual Type I
intervals obey their exact cardinality bound, independently of every
polynomial coefficient. -/
theorem polynomial_typeISum_norm_le_card {scale : ℝ}
    (interval : Arithmetic.SummationInterval scale) (multiplier : ℕ)
    (polynomial : Polynomial ℝ) :
    ‖Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier‖ ≤
      ((polynomialTypeIIndices interval multiplier).card : ℝ) := by
  classical
  have hsum : Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier =
      ∑ n ∈ polynomialTypeIIndices interval multiplier,
        e (polynomial.eval ((multiplier * n : ℕ) : ℝ)) := by
    unfold Arithmetic.typeISum polynomialTypeIIndices
    rw [Finset.sum_filter]
  rw [hsum]
  calc
    _ ≤ ∑ n ∈ polynomialTypeIIndices interval multiplier,
        ‖e (polynomial.eval ((multiplier * n : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Paper: a:classical-prime-minor-leading. The actual higher Type I
sum, with its original product cutoff, obeys the rational kernel at the
exact cutoff cardinality. Window optimization and the minor-arc exponent
budget are separate steps. -/
theorem polynomial_typeI_rational_window
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha)
    {scale : ℝ} (interval : Arithmetic.SummationInterval scale) :
    ‖Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier‖ ^
        (2 ^ (count + 1)) ≤
      ((polynomialTypeIIndices interval multiplier).card : ℝ) ^ (2 ^ (count + 1)) *
        (((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
          vdError (count + 1) bound (polynomialTypeIIndices interval multiplier).card +
          (2 : ℝ) ^ (count + 1) *
            Real.sqrt (rationalProductGridBudget approximation.den
              ((count + 2).factorial * multiplier ^ (count + 2))
              (bound ^ (count + 1)) (count + 1)
              ((polynomialTypeIIndices interval multiplier).card : ℝ))) := by
  classical
  have hconnected : Set.OrdConnected
      ((polynomialTypeIIndices interval multiplier : Finset ℕ) : Set ℕ) := by
    refine ⟨fun first hfirst last hlast middle hmiddle => ?_⟩
    simp only [polynomialTypeIIndices, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      at hfirst hlast ⊢
    refine ⟨⟨hfirst.1.1.trans hmiddle.1, hmiddle.2.trans hlast.1.2⟩, ?_⟩
    exact interval.orderConnected.out hfirst.2 hlast.2
      ⟨Nat.mul_le_mul_left multiplier hmiddle.1, Nat.mul_le_mul_left multiplier hmiddle.2⟩
  have hsum : Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier =
      ∑ n ∈ polynomialTypeIIndices interval multiplier,
        e (polynomial.eval ((multiplier * n : ℕ) : ℝ)) := by
    unfold Arithmetic.typeISum polynomialTypeIIndices
    rw [Finset.sum_filter]
  rw [hsum]
  exact polynomial_dilated_sum_ordConnected_weyl approximation hdenominator alpha happroximation
    bound count multiplier hbound hmultiplier polynomial hdegree hcoefficient _ hconnected

end

end GelfondSarnak.GRH
