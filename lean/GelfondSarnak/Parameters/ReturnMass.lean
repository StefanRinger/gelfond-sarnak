module

public import GelfondSarnak.Parameters.PowerBudgets
public import GelfondSarnak.Parameters.StepWeight

@[expose] public section

/-! # The uniform positive mass at the paper's actual power scales -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Filter Drawing
open scoped BigOperators

/-- Paper: `b:sp-step`, the rounded multiplier interval contains two complete return blocks. -/
theorem eventually_return_length {nu gamma : ℝ} (hnu : 0 < nu) (R : ℕ)
    (hfit : gamma * (R : ℝ) < nu) :
    ∀ᶠ N : ℝ in atTop,
      2 * (N ^ gamma) ^ R ≤ (⌊N ^ nu⌋₊ : ℝ) := by
  filter_upwards [eventually_const_mul_rpow_le 4 hfit, eventually_floor_rpow_bounds hnu,
    eventually_ge_atTop (1 : ℝ)] with N hpower hfloor hN
  rw [rpow_nat_power (zero_le_one.trans hN)]
  linarith [hfloor.2.1]

/-- Paper: `b:sp-step`, simultaneous return supplies a uniform power lower bound
for the actual positive-integer tent mass, independently of every coefficient. -/
theorem eventually_stepWeight_mass {nu gamma theta : ℝ} (hnu : 0 < nu) (hgamma : 0 < gamma)
    (degree : ℕ) (hdegree : 2 ≤ degree) (m : ℕ)
    (hfit : gamma * (Recurrence.returnExponent m degree : ℝ) < nu)
    (htheta : 2 * gamma * (Recurrence.returnExponent m degree : ℝ) < theta) :
    ∀ᶠ N : ℝ in atTop, ∀ coefficients : Fin m → ℝ,
      N ^ (-theta) ≤ weightMean (B := ⌊N ^ nu⌋₊)
        (stepWeight (N ^ (-gamma)) degree coefficients) := by
  let c : ℝ := (1 / 2) ^ (m + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hmargin : -theta < -(2 * gamma * (Recurrence.returnExponent m degree : ℝ)) := by linarith
  filter_upwards [(tendsto_rpow_atTop hgamma).eventually (stepWeight_mass_lower degree hdegree m),
    eventually_return_length hnu (Recurrence.returnExponent m degree) hfit,
    eventually_rpow_le_const_mul_rpow hc hmargin, eventually_ge_atTop (1 : ℝ)]
    with N hreturn hlength hconstant hN
  intro coefficients
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hweight := hreturn coefficients ⌊N ^ nu⌋₊ hlength
  have hradius : 1 / N ^ gamma = N ^ (-gamma) := by rw [Real.rpow_neg hNpos.le, one_div]
  rw [hradius] at hweight
  apply hconstant.trans
  convert hweight using 1
  rw [rpow_nat_power hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
  congr 2
  push_cast
  ring

/-- Paper: `b:sp-step`, the exact selected `γ` leaves the strict interval and mass margins needed
for normalization. -/
theorem nodeGamma_mass_margins {kappa nu : ℝ} (hκ : 0 < kappa) (hκone : kappa ≤ 1)
    (hν : 0 < nu) (m k : ℕ) :
    nodeGamma kappa nu m k * (Recurrence.returnExponent m k : ℝ) < nu ∧
      2 * nodeGamma kappa nu m k * (Recurrence.returnExponent m k : ℝ) < kappa * nu / 400 := by
  have hmargin := nodeGamma_return_margin hκ hν m k
  have hprod : 0 < kappa * nu := mul_pos hκ hν
  have hle : kappa * nu ≤ nu := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hκone hν.le
  constructor <;> nlinarith

/-- Paper: `b:sp-step`, for the paper's actual node parameter the positive mass is at least
`J^(-κ/400)` for all sufficiently large scales. -/
theorem eventually_node_stepWeight_mass {kappa nu : ℝ} (hκ : 0 < kappa) (hκone : kappa ≤ 1)
    (hν : 0 < nu) (degree : ℕ) (hdegree : 2 ≤ degree) (m : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ coefficients : Fin m → ℝ,
      N ^ (-(kappa * nu / 400)) ≤ weightMean (B := ⌊N ^ nu⌋₊)
        (stepWeight (N ^ (-nodeGamma kappa nu m degree)) degree coefficients) := by
  have hm := nodeGamma_mass_margins hκ hκone hν m degree
  exact eventually_stepWeight_mass hν (nodeGamma_pos hκ hν m degree) degree hdegree m hm.1 hm.2

end GelfondSarnak.Parameters
