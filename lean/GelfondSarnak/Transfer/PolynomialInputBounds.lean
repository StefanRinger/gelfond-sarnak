module

public import GelfondSarnak.Transfer.PolynomialData
public import GelfondSarnak.Targets.Global
public import GelfondSarnak.Transfer.PolynomialRows.ErrorEvaluation
public import GelfondSarnak.Transfer.FloorWindowProduct
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

/-! # Original polynomial input bounds, with fixed and varying coefficients separated -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Polynomial PolynomialRows Parameters Targets Filter

/-- A positive explicit coefficient bound for one fixed polynomial. -/
def fixedPolynomialCoefficientBound (P : ℝ[X]) : ℝ :=
  1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|

/-- Paper: b:sp-pol. The original polynomial has an explicit positive coefficient cap. -/
theorem fixedPolynomialCoefficientBound_pos (P : ℝ[X]) :
    0 < fixedPolynomialCoefficientBound P := by
  unfold fixedPolynomialCoefficientBound
  positivity

/-- Paper: b:sp-pol. The cap bounds every original coefficient, without modifying lower
coefficients. -/
theorem coeff_le_fixedPolynomialCoefficientBound (P : ℝ[X]) {i : ℕ}
    (hi : i ≤ P.natDegree) : |P.coeff i| ≤ fixedPolynomialCoefficientBound P := by
  have hterm : |P.coeff i| ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (P.coeff j)) (Finset.mem_range.mpr (by omega))
  unfold fixedPolynomialCoefficientBound
  linarith

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. A coefficient cap gives a full real-box
evaluation bound. -/
theorem polynomial_eval_abs_le_of_coefficient_bound (P : ℝ[X]) (degree : ℕ)
    {H R x : ℝ} (hdegree : P.natDegree ≤ degree) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (hcoeff : ∀ i ≤ degree, |P.coeff i| ≤ H) (hx : |x| ≤ R) :
    |P.eval x| ≤ ((degree : ℝ) + 1) * R ^ degree * H := by
  exact polynomial_error_eval_le P degree hdegree (by norm_num : (0 : ℝ) < 1)
    hH hR (by simpa only [one_pow, div_one] using hcoeff) (by simpa using hx)

/-- Paper: b:sp-bil, b:sp-pol. The original multiplier, center, position and translated displacement
stay in a concrete input box. -/
theorem actual_polynomial_argument_bounds {X Y m center position shift : ℝ}
    (hY : 0 < Y) (hcenter : Y ≤ center ∧ center ≤ 2 * Y)
    (hm : 1 ≤ m) (hmY : m * Y ≤ 2 * X)
    (hposition : 0 ≤ position ∧ position ≤ X) (hshift : |shift| ≤ Y / 2) :
    Y / 2 ≤ m * (center + shift) + position ∧
      |m * (center + shift) + position| ≤ 6 * X := by
  have hshift' := abs_le.mp hshift
  have hcenterlow : Y / 2 ≤ center + shift := by linarith
  have hcenterhigh : center + shift ≤ (5 / 2 : ℝ) * Y := by linarith
  have hmpos : 0 ≤ m := by linarith
  have hlow := mul_le_mul_of_nonneg_left hcenterlow hmpos
  have hhigh := mul_le_mul_of_nonneg_left hcenterhigh hmpos
  have hYmul : Y ≤ m * Y := by nlinarith
  have hnonneg : 0 ≤ m * (center + shift) + position := by nlinarith
  rw [abs_of_nonneg hnonneg]
  constructor <;> nlinarith

/-- Paper: b:sp-small, b:sp-pol. The actual signed translation scale is eventually below half of the
original interval length. -/
theorem eventually_original_shift_small {tau : ℝ} (htau : 3 * tau < 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ shift : ℝ, |shift| ≤ Y ^ (3 * tau) → |shift| ≤ Y / 2 := by
  filter_upwards [eventually_const_mul_rpow_le 2 htau] with Y hY
  intro shift hshift
  rw [Real.rpow_one] at hY
  linarith

/-- Paper: b:sp-pol. A fixed positive-leading polynomial is nonnegative on every original translated
input at one common threshold. -/
theorem eventually_fixed_polynomial_inputs_nonnegative (P : ℝ[X])
    (hdegree : 1 ≤ P.natDegree) (hleading : 0 < P.leadingCoeff) :
    ∀ᶠ Y : ℝ in atTop, ∀ X m center position shift : ℝ,
      Y ≤ center → center ≤ 2 * Y → 1 ≤ m → m * Y ≤ 2 * X →
      0 ≤ position → position ≤ X → |shift| ≤ Y / 2 →
      0 ≤ Int.floor (P.eval (m * (center + shift) + position)) := by
  have htendsto := P.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)) hleading.le
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (htendsto.eventually (eventually_ge_atTop (0 : ℝ)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * B)] with Y hY hBbig
  intro X m center position shift hn hn' hm hmY hj hj' hshift
  apply Int.floor_nonneg.mpr
  apply hB
  have harg := (actual_polynomial_argument_bounds hY ⟨hn, hn'⟩ hm hmY ⟨hj, hj'⟩ hshift).1
  linarith

/-- Paper: b:sp-pol. Fixed polynomial evaluation has an explicit original-scale growth constant. -/
theorem fixed_polynomial_input_growth (P : ℝ[X]) {X x : ℝ}
    (hX : 1 ≤ X) (hx : |x| ≤ 6 * X) :
    |P.eval x| ≤ (((P.natDegree : ℝ) + 1) * 6 ^ P.natDegree *
      fixedPolynomialCoefficientBound P) * X ^ P.natDegree := by
  have hbound := polynomial_eval_abs_le_of_coefficient_bound P P.natDegree le_rfl
    (fixedPolynomialCoefficientBound_pos P).le (show 1 ≤ 6 * X by linarith)
    (fun i hi => coeff_le_fixedPolynomialCoefficientBound P hi) hx
  rw [mul_pow] at hbound
  nlinarith only [hbound]

/-- Paper: b:sp-pol. One fixed threshold bounds every original translated argument by the next
degree power. -/
theorem eventually_fixed_polynomial_input_growth (P : ℝ[X]) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, |x| ≤ 6 * X →
      |P.eval x| < X ^ (P.natDegree + 1) := by
  let C := ((P.natDegree : ℝ) + 1) * 6 ^ P.natDegree * fixedPolynomialCoefficientBound P
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop C] with X hX hC
  intro x hx
  apply (fixed_polynomial_input_growth P hX hx).trans_lt
  change C * X ^ P.natDegree < X ^ (P.natDegree + 1)
  rw [pow_succ]
  simpa only [mul_comm] using mul_lt_mul_of_pos_right hC
    (pow_pos (zero_lt_one.trans_le hX) P.natDegree)

/-- Paper: b:glob-coefficient-uniformity. The exact target coefficient restrictions give a uniform
cap for every coefficient. -/
theorem coefficientBounds_all_coefficients {degree N : ℕ} {a₀ B₀ epsilon : ℝ}
    (ha₀ : 0 < a₀) (hN : 1 ≤ N) (P : ℝ[X])
    (hP : CoefficientBounds degree a₀ B₀ epsilon N P) :
    ∀ i ≤ degree, |P.coeff i| ≤ (N : ℝ) ^ max B₀ epsilon := by
  rcases hP with ⟨hdegree, hleadingLow, hleadingHigh, hcoeff⟩
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  intro i hi
  by_cases hitop : i = degree
  · subst i
    rw [← hdegree, coeff_natDegree, abs_of_pos (ha₀.trans_le hleadingLow)]
    exact hleadingHigh.trans
      (Real.rpow_le_rpow_of_exponent_le hNreal (le_max_right B₀ epsilon))
  · exact (hcoeff i (by omega)).trans
      (Real.rpow_le_rpow_of_exponent_le hNreal (le_max_left B₀ epsilon))

/-- Paper: b:glob-coefficient-uniformity. All varying input polynomials satisfy the same
enlarged-box bound before any sign restriction. -/
theorem uniform_polynomial_input_growth (degree : ℕ) {X B kappa : ℝ}
    (hX : 1 ≤ X) (hkappa : 0 ≤ kappa) (P : ℝ[X])
    (hdegree : P.natDegree ≤ degree)
    (hcoeff : ∀ i ≤ degree, |P.coeff i| ≤ X ^ B)
    {x : ℝ} (hx : |x| ≤ 6 * X ^ kappa) :
    |P.eval x| ≤ (((degree : ℝ) + 1) * 6 ^ degree) * X ^ (B + kappa * degree) := by
  have hpow : 1 ≤ X ^ kappa := Real.one_le_rpow hX hkappa
  have hbound := polynomial_eval_abs_le_of_coefficient_bound P degree hdegree
    (Real.rpow_nonneg (zero_le_one.trans hX) B) (show 1 ≤ 6 * X ^ kappa by linarith)
    hcoeff hx
  rw [mul_pow, rpow_nat_power (zero_le_one.trans hX)] at hbound
  calc
    |P.eval x| ≤ ((degree : ℝ) + 1) * (6 ^ degree * X ^ (kappa * degree)) * X ^ B := hbound
    _ = (((degree : ℝ) + 1) * 6 ^ degree) * X ^ (B + kappa * degree) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hX)]
      ring

/-- Paper: b:glob-coefficient-uniformity. A strict exponent margin gives a single truncation
threshold before all polynomial coefficients and all translated inputs. -/
theorem eventually_uniform_polynomial_input_growth (degree : ℕ) (B kappa exponent : ℝ)
    (hkappa : 0 ≤ kappa) (hmargin : B + kappa * degree < exponent) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ[X], P.natDegree ≤ degree →
      (∀ i ≤ degree, |P.coeff i| ≤ X ^ B) →
      ∀ x : ℝ, |x| ≤ 6 * X ^ kappa → |P.eval x| < X ^ exponent := by
  let middle := (B + kappa * degree + exponent) / 2
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_const_mul_rpow_le (((degree : ℝ) + 1) * 6 ^ degree)
      (show B + kappa * degree < middle by dsimp [middle]; linarith)] with X hX hbudget
  intro P hdegree hcoeff x hx
  exact (uniform_polynomial_input_growth degree hX.le hkappa P hdegree hcoeff hx).trans_lt
    (hbudget.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hX
      (show middle < exponent by dsimp [middle]; linarith)))

end GelfondSarnak.Transfer
