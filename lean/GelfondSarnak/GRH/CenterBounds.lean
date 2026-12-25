import GelfondSarnak.GRH.RegularizedL
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Uniform normalization at the centers of the GRH disks

Absolute convergence on `Re s = 2` bounds both the Dirichlet series and
its Mobius inverse. Consequently the principal logarithm at each center
has a bound independent of the character, modulus, and height.
-/

set_option autoImplicit false

open Complex
open scoped BigOperators Classical LSeries.notation ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. Mobius values are uniformly one-bounded. -/
theorem norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

/-- A fixed convergent positive series, used only as an absolute constant. -/
def squareSeriesConstant : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

/-- Paper: a:grh-progression. The center majorant is summable. -/
theorem summable_squareSeries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

/-- Paper: a:grh-progression. The fixed center constant is at least one. -/
theorem one_le_squareSeriesConstant : 1 ≤ squareSeriesConstant := by
  have h := summable_squareSeries.le_tsum (1 : ℕ) (fun n _ => by positivity)
  simpa only [squareSeriesConstant, Nat.cast_one, one_pow, div_one] using h

/-- Paper: a:grh-progression. Every one-bounded Dirichlet series is
uniformly bounded on the line of real part two. -/
theorem norm_LSeries_re_two_le {coefficients : ℕ → ℂ}
    (hcoefficients : ∀ n : ℕ, ‖coefficients n‖ ≤ 1) {s : ℂ} (hs : s.re = 2) :
    ‖LSeries coefficients s‖ ≤ squareSeriesConstant := by
  apply tsum_of_norm_bounded summable_squareSeries.hasSum
  intro n
  rw [LSeries.norm_term_eq, hs]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn, Real.rpow_two]
    exact div_le_div_of_nonneg_right (hcoefficients n) (by positivity)

/-- Paper: a:grh-progression. All Dirichlet characters, including
imprimitive characters, have the same center bound. -/
theorem norm_LFunction_re_two_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s.re = 2) :
    ‖character.LFunction s‖ ≤ squareSeriesConstant := by
  rw [DirichletCharacter.LFunction_eq_LSeries character (by rw [hs]; norm_num)]
  exact norm_LSeries_re_two_le (fun n => character.norm_le_one _) hs

/-- Paper: a:grh-progression. The reciprocal is the absolutely
convergent Mobius-twisted Dirichlet series on the center line. -/
theorem norm_inv_LFunction_re_two_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s.re = 2) :
    ‖(character.LFunction s)⁻¹‖ ≤ squareSeriesConstant := by
  have hsone : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries character hsone,
    inv_eq_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one character hsone)]
  apply norm_LSeries_re_two_le _ hs
  intro n
  change ‖character (n : ZMod modulus) * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul (character.norm_le_one _) (norm_moebius_le_one n)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Paper: a:grh-progression. Both the pole-removing factor and its
reciprocal are absolutely bounded on the center line. -/
theorem pole_factor_bounds_re_two {s : ℂ} (hs : s.re = 2) :
    ‖(s - 1) / s‖ ≤ 2 ∧ ‖s / (s - 1)‖ ≤ 2 := by
  have hsbound : (2 : ℝ) ≤ ‖s‖ := by simpa [hs] using Complex.abs_re_le_norm s
  have hdifference : (1 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    norm_num [hs] at h
    exact h
  constructor
  · rw [norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖s‖)).mpr
    have h := norm_sub_le s 1
    norm_num at h
    linarith
  · rw [norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖s - 1‖)).mpr
    have h : ‖s‖ ≤ ‖s - 1‖ + 1 := by
      simpa using norm_le_norm_sub_add s 1
    linarith

/-- Paper: a:grh-progression. The regularized L-function and its
reciprocal have an absolute, modulus-independent center bound. -/
theorem regularizedL_center_bounds {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s.re = 2) :
    ‖regularizedL character s‖ ≤ 2 * squareSeriesConstant ∧
      ‖(regularizedL character s)⁻¹‖ ≤ 2 * squareSeriesConstant := by
  have hsne : s ≠ 1 := by intro h; norm_num [h] at hs
  have hconstant : 0 ≤ squareSeriesConstant := zero_le_one.trans one_le_squareSeriesConstant
  rw [regularizedL_eq_formula character hsne]
  by_cases hcharacter : character = 1
  · rw [if_pos hcharacter]
    constructor
    · rw [norm_mul]
      exact (mul_le_mul (norm_LFunction_re_two_le character hs)
        (pole_factor_bounds_re_two hs).1 (norm_nonneg _) hconstant).trans_eq (mul_comm _ _)
    · rw [mul_inv_rev, inv_div, norm_mul]
      exact mul_le_mul (pole_factor_bounds_re_two hs).2
        (norm_inv_LFunction_re_two_le character hs) (norm_nonneg _) (by norm_num)
  · simp only [if_neg hcharacter, mul_one]
    constructor
    · exact (norm_LFunction_re_two_le character hs).trans (by linarith)
    · exact (norm_inv_LFunction_re_two_le character hs).trans (by linarith)

/-- The absolute normalization constant used in Borel--Caratheodory. -/
def logCenterConstant : ℝ := Real.log (2 * squareSeriesConstant) + Real.pi

/-- Paper: a:grh-progression. The principal logarithm at each disk
center is uniformly bounded, with no GRH used in this normalization. -/
theorem norm_log_regularizedL_center_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : s.re = 2) :
    ‖Complex.log (regularizedL character s)‖ ≤ logCenterConstant := by
  have hsone : 1 < s.re := by rw [hs]; norm_num
  have hsne : s ≠ 1 := by intro h; norm_num [h] at hs
  have hsnonzero : s ≠ 0 := by intro h; norm_num [h] at hs
  have hLnonzero : character.LFunction s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries character hsone]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re character hsone
  have hnonzero : regularizedL character s ≠ 0 := by
    rw [regularizedL_eq_formula character hsne]
    apply mul_ne_zero hLnonzero
    split_ifs
    · exact div_ne_zero (sub_ne_zero.mpr hsne) hsnonzero
    · exact one_ne_zero
  have hpositive : 0 < ‖regularizedL character s‖ := norm_pos_iff.mpr hnonzero
  have hbounds := regularizedL_center_bounds character hs
  have hupper : Real.log ‖regularizedL character s‖ ≤
      Real.log (2 * squareSeriesConstant) := Real.log_le_log hpositive hbounds.1
  have hlower : -Real.log (2 * squareSeriesConstant) ≤
      Real.log ‖regularizedL character s‖ := by
    have h := Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero hnonzero)) hbounds.2
    rw [norm_inv, Real.log_inv] at h
    linarith
  have habsolute : |Real.log ‖regularizedL character s‖| ≤
      Real.log (2 * squareSeriesConstant) := abs_le.mpr ⟨hlower, hupper⟩
  calc
    _ ≤ |(Complex.log (regularizedL character s)).re| +
        |(Complex.log (regularizedL character s)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ logCenterConstant := by
      rw [Complex.log_re, Complex.log_im]
      exact add_le_add habsolute (Complex.abs_arg_le_pi _)

end

end GelfondSarnak.GRH
