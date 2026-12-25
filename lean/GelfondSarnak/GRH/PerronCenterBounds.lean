import GelfondSarnak.GRH.CenterBounds

/-!
# Uniform normalization to the right of `9/8`

A fixed absolutely convergent Dirichlet series controls both the actual
L-function and its Mobius inverse on the whole half-plane `Re s ≥ 9/8`.
The smaller abscissa enables the sublinear-growth Perron argument.
-/

set_option autoImplicit false

open Complex
open scoped BigOperators Classical LSeries.notation ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

noncomputable section

/-- The absolutely convergent majorant for the alternative disk centers. -/
def perronSeriesConstant : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (9 / 8 : ℝ)

/-- Paper: a:grh-progression. The center majorant at `9/8` is summable. -/
theorem summable_perronSeries :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ (9 / 8 : ℝ)) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

/-- Paper: a:grh-progression. The alternative center constant is at least one. -/
theorem one_le_perronSeriesConstant : 1 ≤ perronSeriesConstant := by
  have h := summable_perronSeries.le_tsum (1 : ℕ) (fun n _ => by positivity)
  simpa only [perronSeriesConstant, Nat.cast_one, Real.one_rpow, div_one] using h

/-- Paper: a:grh-progression. Uniform absolute convergence bounds every
one-bounded Dirichlet series on `Re s ≥ 9/8`. -/
theorem norm_LSeries_re_nine_eighths_le {coefficients : ℕ → ℂ}
    (hcoefficients : ∀ n : ℕ, ‖coefficients n‖ ≤ 1) {s : ℂ}
    (hs : (9 / 8 : ℝ) ≤ s.re) : ‖LSeries coefficients s‖ ≤ perronSeriesConstant := by
  apply tsum_of_norm_bounded summable_perronSeries.hasSum
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn]
    have hnpositive : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnone : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    calc
      _ ≤ 1 / (n : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right (hcoefficients n) (Real.rpow_nonneg hnpositive.le _)
      _ ≤ 1 / (n : ℝ) ^ (9 / 8 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hnpositive _)
          (Real.rpow_le_rpow_of_exponent_le hnone hs)

/-- Paper: a:grh-progression. All characters satisfy the alternative
center bound throughout `Re s ≥ 9/8`. -/
theorem norm_LFunction_re_nine_eighths_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : (9 / 8 : ℝ) ≤ s.re) :
    ‖character.LFunction s‖ ≤ perronSeriesConstant := by
  rw [DirichletCharacter.LFunction_eq_LSeries character (by linarith)]
  exact norm_LSeries_re_nine_eighths_le (fun n => character.norm_le_one _) hs

/-- Paper: a:grh-progression. The Mobius inverse gives a uniform
reciprocal bound throughout `Re s ≥ 9/8`, independently of GRH. -/
theorem norm_inv_LFunction_re_nine_eighths_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : (9 / 8 : ℝ) ≤ s.re) :
    ‖(character.LFunction s)⁻¹‖ ≤ perronSeriesConstant := by
  have hsone : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries character hsone,
    inv_eq_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one character hsone)]
  apply norm_LSeries_re_nine_eighths_le _ hs
  intro n
  change ‖character (n : ZMod modulus) * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul (character.norm_le_one _) (norm_moebius_le_one n)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Paper: a:grh-progression. The pole-removing factor and its
reciprocal have an absolute bound on the alternative center half-plane. -/
theorem pole_factor_bounds_re_nine_eighths {s : ℂ} (hs : (9 / 8 : ℝ) ≤ s.re) :
    ‖(s - 1) / s‖ ≤ 9 ∧ ‖s / (s - 1)‖ ≤ 9 := by
  have hspositive : 0 < s.re := by linarith
  have hsbound : (9 / 8 : ℝ) ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [abs_of_pos hspositive] at h
    linarith
  have hdifference : (1 / 8 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    simp only [Complex.sub_re, Complex.one_re] at h
    rw [abs_of_pos (by linarith : 0 < s.re - 1)] at h
    linarith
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

/-- Paper: a:grh-progression. Both regularized values are bounded by
one fixed absolute constant at every alternative disk center. -/
theorem regularizedL_perron_center_bounds {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : (9 / 8 : ℝ) ≤ s.re) :
    ‖regularizedL character s‖ ≤ 9 * perronSeriesConstant ∧
      ‖(regularizedL character s)⁻¹‖ ≤ 9 * perronSeriesConstant := by
  have hsne : s ≠ 1 := by intro h; norm_num [h] at hs
  have hconstant : 0 ≤ perronSeriesConstant := zero_le_one.trans one_le_perronSeriesConstant
  rw [regularizedL_eq_formula character hsne]
  by_cases hcharacter : character = 1
  · rw [if_pos hcharacter]
    constructor
    · rw [norm_mul]
      exact (mul_le_mul (norm_LFunction_re_nine_eighths_le character hs)
        (pole_factor_bounds_re_nine_eighths hs).1 (norm_nonneg _) hconstant).trans_eq
          (mul_comm _ _)
    · rw [mul_inv_rev, inv_div, norm_mul]
      exact mul_le_mul (pole_factor_bounds_re_nine_eighths hs).2
        (norm_inv_LFunction_re_nine_eighths_le character hs) (norm_nonneg _) (by norm_num)
  · simp only [if_neg hcharacter, mul_one]
    constructor
    · exact (norm_LFunction_re_nine_eighths_le character hs).trans (by linarith)
    · exact (norm_inv_LFunction_re_nine_eighths_le character hs).trans (by linarith)

/-- The absolute normalization constant for the alternative disks. -/
def perronLogCenterConstant : ℝ := Real.log (9 * perronSeriesConstant) + Real.pi

/-- Paper: a:grh-progression. The principal logarithm is uniformly
bounded at all centers of real part at least `9/8`. -/
theorem norm_log_regularizedL_perron_center_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : (9 / 8 : ℝ) ≤ s.re) :
    ‖Complex.log (regularizedL character s)‖ ≤ perronLogCenterConstant := by
  have hsone : 1 < s.re := by linarith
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
  have hbounds := regularizedL_perron_center_bounds character hs
  have hupper : Real.log ‖regularizedL character s‖ ≤
      Real.log (9 * perronSeriesConstant) := Real.log_le_log hpositive hbounds.1
  have hlower : -Real.log (9 * perronSeriesConstant) ≤
      Real.log ‖regularizedL character s‖ := by
    have h := Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero hnonzero)) hbounds.2
    rw [norm_inv, Real.log_inv] at h
    linarith
  have habsolute : |Real.log ‖regularizedL character s‖| ≤
      Real.log (9 * perronSeriesConstant) := abs_le.mpr ⟨hlower, hupper⟩
  calc
    _ ≤ |(Complex.log (regularizedL character s)).re| +
        |(Complex.log (regularizedL character s)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ perronLogCenterConstant := by
      rw [Complex.log_re, Complex.log_im]
      exact add_le_add habsolute (Complex.abs_arg_le_pi _)

end

end GelfondSarnak.GRH
