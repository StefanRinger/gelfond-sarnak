module

public import GelfondSarnak.Parameters.Epsilon
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Uniform eventual power inequalities and exact floor losses -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Filter

/-- Paper: `b:window-tree`, a fixed constant is absorbed by any strictly larger power. -/
theorem eventually_const_mul_rpow_le (constant : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ N : ℝ in atTop, constant * N ^ a ≤ N ^ b := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.2 hab)).eventually (eventually_ge_atTop constant)] with N hN hpow
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have heq : N ^ b = N ^ a * N ^ (b - a) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [heq]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hNpos.le a)

/-- Paper: `b:window-tree`, a positive fixed lower-bound constant is absorbed by a strictly smaller
exponent. -/
theorem eventually_rpow_le_const_mul_rpow {constant a b : ℝ} (hc : 0 < constant) (hab : a < b) :
    ∀ᶠ N : ℝ in atTop, N ^ a ≤ constant * N ^ b := by
  filter_upwards [eventually_const_mul_rpow_le constant⁻¹ hab] with N h
  have hh := mul_le_mul_of_nonneg_left h hc.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using hh

/-- Paper: `b:window-tree`, a positive power is eventually above every fixed real threshold. -/
theorem eventually_constant_le_rpow {power : ℝ} (hpower : 0 < power) (constant : ℝ) :
    ∀ᶠ N : ℝ in atTop, constant ≤ N ^ power :=
  (tendsto_rpow_atTop hpower).eventually (eventually_ge_atTop constant)

/-- Paper: `b:window-tree`, rounding down a scale at least two loses at most a factor two. -/
theorem half_le_floor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hh := Nat.lt_floor_add_one x
  linarith

/-- Paper: `b:window-tree`, the integer power scale is positive and has the explicit factor-two
lower bound. -/
theorem eventually_floor_rpow_bounds {power : ℝ} (hpower : 0 < power) :
    ∀ᶠ N : ℝ in atTop, 0 < ⌊N ^ power⌋₊ ∧
      N ^ power / 2 ≤ (⌊N ^ power⌋₊ : ℝ) ∧ (⌊N ^ power⌋₊ : ℝ) ≤ N ^ power := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_constant_le_rpow hpower 2] with N hN hscale
  have hb := half_le_floor hscale
  have hp : (0 : ℝ) < ⌊N ^ power⌋₊ := by linarith
  exact ⟨by exact_mod_cast hp, hb, Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hN) _)⟩

/-- Paper: `b:window-tree`, an integer power of a real power has its exact multiplied exponent. -/
theorem rpow_nat_power {N : ℝ} (hN : 0 ≤ N) (a : ℝ) (n : ℕ) :
    (N ^ a) ^ n = N ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]

/-- Paper: `b:sp-step`, the return-exponent product has a strict margin below `κν/1000`. -/
theorem nodeGamma_return_margin {kappa nu : ℝ} (hκ : 0 < kappa) (hν : 0 < nu) (b k : ℕ) :
    nodeGamma kappa nu b k * (Recurrence.returnExponent b k : ℝ) < kappa * nu / 1000 := by
  have hR : (0 : ℝ) ≤ Recurrence.returnExponent b k := Nat.cast_nonneg _
  have hden : 0 < 1000 * ((Recurrence.returnExponent b k : ℝ) + 1) := by positivity
  unfold nodeGamma
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ hden).2
  have hprod : 0 < kappa * nu := mul_pos hκ hν
  nlinarith

end GelfondSarnak.Parameters
