import GelfondSarnak.GRH.Exponents
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The logarithmic budget in the local polynomial minor arcs -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. Every fixed natural logarithmic power
is bounded by any positive power, with a constant chosen before the scale. -/
theorem logarithm_power_le_const_rpow (logPower : ℕ) (budget : ℝ)
    (hbudget : 0 < budget) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (Real.log x) ^ logPower ≤ C * x ^ budget := by
  let delta : ℝ := budget / ((logPower : ℝ) + 1)
  have hlength : (0 : ℝ) < (logPower : ℝ) + 1 := by positivity
  have hdelta : 0 < delta := div_pos hbudget hlength
  have hdeltaScale : delta * ((logPower : ℝ) + 1) = budget :=
    div_mul_cancel₀ _ hlength.ne'
  have hdeltaBudget : delta * (logPower : ℝ) ≤ budget := by nlinarith
  refine ⟨delta⁻¹ ^ logPower, pow_pos (inv_pos.mpr hdelta) _, ?_⟩
  intro x hx
  have hxzero : 0 ≤ x := zero_le_one.trans hx
  have hlog := Real.log_le_rpow_div hxzero hdelta
  calc
    (Real.log x) ^ logPower ≤ (x ^ delta / delta) ^ logPower :=
      pow_le_pow_left₀ (Real.log_nonneg hx) hlog _
    _ = x ^ (delta * (logPower : ℝ)) / delta ^ logPower := by
      rw [div_pow, ← Real.rpow_mul_natCast hxzero]
    _ ≤ x ^ budget / delta ^ logPower :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx hdeltaBudget) (pow_pos hdelta _).le
    _ = delta⁻¹ ^ logPower * x ^ budget := by
      rw [div_eq_mul_inv, ← inv_pow, mul_comm]

/-- Paper: a:classical-prime-minor-leading. The common local
minor-arc exponent is strictly positive in every positive degree. -/
theorem polynomialMinorExponent_pos (degree : ℕ) (hdegree : 1 ≤ degree) :
    0 < polynomialMinorExponent degree := by
  unfold polynomialMinorExponent
  have hreal : (0 : ℝ) < degree := by exact_mod_cast (show 0 < degree by omega)
  positivity

/-- Paper: a:polynomial-twist. The target saving is smaller than the
major-arc cutoff exponent; this also controls bounded local cutoffs. -/
theorem polynomialExponent_succ_le_quarter (degree : ℕ) :
    polynomialExponent (degree + 1) ≤ polynomialExponent degree / 4 := by
  have hdegree : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos degree
  have hsquare : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hdegree
  have hpower : (1 : ℝ) ≤ (4 : ℝ) ^ (degree + 1) := one_le_pow₀ (by norm_num)
  have hproduct : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1) :=
    le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1)
      (mul_le_mul hsquare hpower (by norm_num) (by positivity))
  change polynomialExponent degree /
      (1024 * ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1)) ≤
    polynomialExponent degree / 4
  exact div_le_div_of_nonneg_left (polynomialExponent_pos degree).le
    (by norm_num) (by nlinarith [hproduct])

/-- Paper: a:polynomial-twist. The local cutoff is rescaled by the
full factor `2^degree`, so the minor-arc exponent retains its factor-eight
reserve at the ambient endpoint. -/
theorem local_minorArc_cutoff_rpow (degree : ℕ) (N : ℝ) (hN : 0 < N) :
    (N ^ (polynomialExponent degree / 4) / (2 : ℝ) ^ (degree + 1)) ^
        (-polynomialMinorExponent (degree + 1)) =
      ((2 : ℝ) ^ (degree + 1)) ^ polynomialMinorExponent (degree + 1) *
        N ^ (-8 * polynomialExponent (degree + 1)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hN.le _) (by positivity),
    ← Real.rpow_mul hN.le]
  have hexponent : polynomialExponent degree / 4 *
      (-polynomialMinorExponent (degree + 1)) = -8 * polynomialExponent (degree + 1) := by
    nlinarith [polynomialExponent_minor_budget degree]
  rw [hexponent, Real.rpow_neg (by positivity)]
  simp only [div_eq_mul_inv, inv_inv, mul_comm]

/-- Paper: a:polynomial-twist. The raw local minor-arc estimate at
scale `X` and cutoff `(2X)^(epsilon/4)/2^degree` gives the prescribed
next-degree power after an explicit fixed logarithmic loss. -/
theorem local_minorArc_power_budget (degree logPower : ℕ) (coefficient : ℝ)
    (hcoefficient : 0 < coefficient) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ X : ℝ, 1 ≤ X →
      coefficient * X * (Real.log (2 * X)) ^ logPower *
        ((2 * X) ^ (polynomialExponent degree / 4) / (2 : ℝ) ^ (degree + 1)) ^
          (-polynomialMinorExponent (degree + 1)) ≤
      bound * (2 * X) ^ (1 - polynomialExponent (degree + 1)) := by
  obtain ⟨logConstant, hlogConstant, hlogBound⟩ :=
    logarithm_power_le_const_rpow logPower (polynomialExponent (degree + 1))
      (polynomialExponent_pos _)
  let constant : ℝ := coefficient * logConstant *
    ((2 : ℝ) ^ (degree + 1)) ^ polynomialMinorExponent (degree + 1)
  have hconstant : 0 < constant := by dsimp [constant]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro X hX
  have hN : 0 < 2 * X := by linarith
  have hNone : 1 ≤ 2 * X := by linarith
  have hlog := hlogBound (2 * X) hNone
  have hlogNonneg : 0 ≤ (Real.log (2 * X)) ^ logPower :=
    pow_nonneg (Real.log_nonneg hNone) _
  have hrawPower : 0 ≤
      ((2 * X) ^ (polynomialExponent degree / 4) / (2 : ℝ) ^ (degree + 1)) ^
        (-polynomialMinorExponent (degree + 1)) := Real.rpow_nonneg (by positivity) _
  have hproduct : (2 * X) * (2 * X) ^ polynomialExponent (degree + 1) *
      (2 * X) ^ (-8 * polynomialExponent (degree + 1)) =
      (2 * X) ^ (1 - 7 * polynomialExponent (degree + 1)) := by
    calc
      _ = (2 * X) ^ (1 : ℝ) * (2 * X) ^ polynomialExponent (degree + 1) *
          (2 * X) ^ (-8 * polynomialExponent (degree + 1)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN]
        congr 1
        ring
  calc
    _ ≤ coefficient * (2 * X) *
        (logConstant * (2 * X) ^ polynomialExponent (degree + 1)) *
        ((2 * X) ^ (polynomialExponent degree / 4) / (2 : ℝ) ^ (degree + 1)) ^
          (-polynomialMinorExponent (degree + 1)) := by
      apply mul_le_mul_of_nonneg_right _ hrawPower
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hcoefficient.le)
        hlog hlogNonneg (by positivity)
    _ = constant * (2 * X) ^ (1 - 7 * polynomialExponent (degree + 1)) := by
      rw [local_minorArc_cutoff_rpow degree (2 * X) hN]
      dsimp [constant]
      rw [← hproduct]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNone (by
        nlinarith [polynomialExponent_pos (degree + 1)])) hconstant.le

end
end GelfondSarnak.GRH
