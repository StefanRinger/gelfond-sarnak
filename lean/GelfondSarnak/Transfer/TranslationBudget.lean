module

public import GelfondSarnak.Transfer.WeightYScales
public import GelfondSarnak.Transfer.LocalWeightedTranslation

@[expose] public section

/-! Absorb the original exceptional count, endpoints and movement errors at the paper's scales. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters

/-- The complete unnormalized common-weight error with length at most twice the original dyadic
scale, original exceptional count, and original companion mean. -/
def commonTranslationError (Y N : ℝ) (G : ℕ) (tau badConstant moveConstant : ℝ) : ℝ :=
  (2 * Y) * (2 * N ^ (-(10 * (G : ℝ)))) +
    (badConstant * Y * N ^ (-(10 * (G : ℝ)))) * (N ^ (G : ℝ) + 1) +
    2 * Y ^ (3 * tau) * N ^ (G : ℝ) +
    (moveConstant * N ^ (-(3 : ℝ))) *
      ((2 * Y) * (1 + 2 * N ^ (-(10 * (G : ℝ)))) +
        (badConstant * Y * N ^ (-(10 * (G : ℝ)))) * N ^ (G : ℝ))

/-- Exact expansion into the seven terms, without suppressing any error source. -/
theorem commonTranslationError_div {Y N : ℝ} (hY : 0 < Y) (hN : 0 < N)
    (G : ℕ) (tau badConstant moveConstant : ℝ) :
    commonTranslationError Y N G tau badConstant moveConstant / Y =
      4 * N ^ (-(10 * (G : ℝ))) + badConstant * N ^ (-(9 * (G : ℝ))) +
      badConstant * N ^ (-(10 * (G : ℝ))) +
      2 * Y ^ (3 * tau - 1) * N ^ (G : ℝ) +
      2 * moveConstant * N ^ (-(3 : ℝ)) +
      4 * moveConstant * N ^ (-(3 + 10 * (G : ℝ))) +
      badConstant * moveConstant * N ^ (-(3 + 9 * (G : ℝ))) := by
  have h9 : N ^ (-(9 * (G : ℝ))) = N ^ (-(10 * (G : ℝ))) * N ^ (G : ℝ) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have h3a : N ^ (-(3 + 10 * (G : ℝ))) = N ^ (-(3 : ℝ)) * N ^ (-(10 * (G : ℝ))) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have h3b : N ^ (-(3 + 9 * (G : ℝ))) =
      N ^ (-(3 : ℝ)) * N ^ (-(10 * (G : ℝ))) * N ^ (G : ℝ) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]; congr 1; ring
  rw [h9, h3a, h3b, Real.rpow_sub hY, Real.rpow_one]
  unfold commonTranslationError
  field_simp [hY.ne']
  ring

/-- The exact paper smallness conditions leave a strict endpoint margin,
even after paying the original weight height. -/
theorem weight_endpoint_margin {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B)
    {tau zeta : ℝ} (htau : tau ≤ 1 / (100 * r)) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF r B)) :
    3 * tau - 1 + zeta * (weightG r B : ℝ) < -zeta := by
  have hp := weight_parameters_pos hr hB
  have hd := weight_differencing_margin hr hB
  have hl := weight_length_margin hr hB
  have hKG : weightG r B + 1 ≤ weightK r B := by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow' r 1
    have hGM : weightG r B ≤ weightModePower r B := by
      unfold weightModePower
      nlinarith [Nat.mul_le_mul_left (weightG r B) hpow]
    omega
  have hK : (0 : ℝ) < weightK r B := by exact_mod_cast hp.2.2.2.2.2
  have hden : 1000 * (B : ℝ) * weightF r B = (weightK r B : ℝ) := by simp [weightK]
  rw [hden] at hsmall
  have hzK := (le_div_iff₀ hK).mp hsmall
  have hzG : zeta * ((weightG r B : ℝ) + 1) ≤ tau := by
    apply le_trans _ hzK
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKG) hzeta.le
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have htau' : tau ≤ 1 / 100 := htau.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith : (100 : ℝ) ≤ 100 * r))
  linarith

/-- Paper: b:sp-trans.
The complete original exceptional-set, endpoint and companion-weight error
is at most `N^(-1)` above a threshold depending only on the fixed shape,
small exponents and the two displayed constants. -/
theorem eventually_commonTranslationError {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B)
    {tau zeta : ℝ} (htau : tau ≤ 1 / (100 * r)) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF r B))
    (badConstant moveConstant : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      commonTranslationError Y (Y ^ zeta) (weightG r B) tau badConstant moveConstant / Y ≤
        (Y ^ zeta) ^ (-(1 : ℝ)) := by
  have hp := weight_parameters_pos hr hB
  have hG : (1 : ℝ) ≤ weightG r B := by exact_mod_cast hp.2.1
  have h10 : zeta * (-(10 * (weightG r B : ℝ))) < -zeta := by nlinarith
  have h9 : zeta * (-(9 * (weightG r B : ℝ))) < -zeta := by nlinarith
  have h3 : zeta * (-(3 : ℝ)) < -zeta := by linarith
  have h3a : zeta * (-(3 + 10 * (weightG r B : ℝ))) < -zeta := by nlinarith
  have h3b : zeta * (-(3 + 9 * (weightG r B : ℝ))) < -zeta := by nlinarith
  have hend := weight_endpoint_margin hr hB htau hzeta hsmall
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 28 h10,
    eventually_const_mul_rpow_le (7 * badConstant) h9,
    eventually_const_mul_rpow_le (7 * badConstant) h10,
    eventually_const_mul_rpow_le 14 hend,
    eventually_const_mul_rpow_le (14 * moveConstant) h3,
    eventually_const_mul_rpow_le (28 * moveConstant) h3a,
    eventually_const_mul_rpow_le (7 * badConstant * moveConstant) h3b]
    with Y hY h1 h2 h3 h4 h5 h6 h7
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  rw [commonTranslationError_div hYpos hNpos]
  simp_rw [← Real.rpow_mul hYpos.le]
  rw [mul_assoc (2 : ℝ), ← Real.rpow_add hYpos]
  have he : zeta * (-(1 : ℝ)) = -zeta := by ring
  rw [he]
  linarith

end
end GelfondSarnak.Transfer
