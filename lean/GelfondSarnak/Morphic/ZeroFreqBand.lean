import GelfondSarnak.MorphicInputs.ShortIntervals
import GelfondSarnak.Morphic.ZeroFreqHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Frequency zero on one band

Paper, proof of Lemma d:short-projected: "On every band `[X,2X)` with `X = c'N_j`, apply
[MR, Theorem 1.7] to `f_j = a_jb`, `ρ = 1/20`, `h = H`, and `δ = (log H)^{−1/2}`. For
sufficiently large fixed `H`, `δ < 1/1000`, and for large `j`, `H ≤ √X`. … Outside proportion
`O(H^{−δ/15} + X^{−δ⁴/10¹⁶})` the error is at most `δ + C' log log H/log H + (log X)^{−ρ/36}`.
Both expressions are bounded, so the limiting mean square error is `O(1/log H)`."

This file contains the elementary estimates for one band. The library uses the mean square with the
rate `(log H)^{−1/2}` (`ZeroFreqRepelled.lean`), which suffices for the lemma.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators

/-- The short mean `h⁻¹∑_{x<n≤x+h} f(n)`. -/
def shortMean (f : ℕ → ℂ) (h x : ℕ) : ℂ := (h : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc x (x + h), f n

theorem norm_shortMean_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {h : ℕ} (hh : 1 ≤ h) (x : ℕ) :
    ‖shortMean f h x‖ ≤ 1 := by
  rw [shortMean, norm_mul, norm_inv, Complex.norm_natCast]
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : ‖∑ n ∈ Finset.Ioc x (x + h), f n‖ ≤ h := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc x (x + h), ‖f n‖ ≤ ∑ _n ∈ Finset.Ioc x (x + h), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hf n
      _ = h := by simp
  calc (h : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ioc x (x + h), f n‖ ≤ (h : ℝ)⁻¹ * h :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ h0.ne'

theorem norm_mrIntegralFactor_le (x : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖mrIntegralFactor x h t‖ ≤ 1 := by
  rw [mrIntegralFactor, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh]
  have h1 : ‖∫ v in x..(x + h), Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I)‖ ≤
      1 * |x + h - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => by
      rw [Complex.norm_exp_ofReal_mul_I]
  rw [add_sub_cancel_left, abs_of_pos hh, one_mul] at h1
  calc h⁻¹ * ‖∫ v in x..(x + h), Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I)‖
      ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ hh.ne'

theorem norm_mrMean_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {X : ℝ} (hX : 1 ≤ X) (t : ℝ) :
    ‖mrMean f X t‖ ≤ 2 := by
  have hX0 : (0 : ℝ) < X := by linarith
  rw [mrMean, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
  have hcard : ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) ≤ 2 * X := by
    rw [Nat.card_Ioc]
    have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
    have h2 : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
    rcases le_total ⌊2 * X⌋₊ ⌊X⌋₊ with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; positivity
    · rw [Nat.cast_sub h]; linarith
  have h1 : ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      f n * Complex.exp (((-(t * Real.log n)) : ℝ) * Complex.I)‖ ≤ 2 * X := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          ‖f n * Complex.exp (((-(t * Real.log n)) : ℝ) * Complex.I)‖
        ≤ ∑ _n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hf n
      _ = ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) := by simp
      _ ≤ 2 * X := hcard
  calc X⁻¹ * ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        f n * Complex.exp (((-(t * Real.log n)) : ℝ) * Complex.I)‖ ≤ X⁻¹ * (2 * X) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 := by field_simp

theorem card_Icc_band_le {X : ℝ} (hX : 1 ≤ X) :
    ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card : ℝ) ≤ 2 * X := by
  rw [Nat.card_Icc]
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  rcases le_total (⌊2 * X⌋₊ + 1) ⌈X⌉₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h]; push_cast; positivity
  · rw [Nat.cast_sub h]; push_cast; linarith

/-- `(log y)² ≤ 4y` for `y ≥ 1`. -/
theorem log_sq_le (y : ℝ) (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hy0 : 0 < y := by linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy0.le]; ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h3 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h4 : Real.log y ≤ 2 * Real.sqrt y := by linarith
  have h5 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  nlinarith

/-- `exp(−s/15) ≤ 450/s²` for `s > 0`. -/
theorem exp_neg_div_le (s : ℝ) (hs : 0 < s) : Real.exp (-(s / 15)) ≤ 450 / s ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := s / 15) (by positivity)
  have h2 : s ^ 2 / 450 ≤ Real.exp (s / 15) := by nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (450 / s ^ 2)⁻¹ = s ^ 2 / 450 := by rw [inv_div]
    _ ≤ Real.exp (s / 15) := h2

theorem rho_lt : (1 / 20 : ℝ) < 1 / 3 - 2 / (3 * π) := by
  have hπ := Real.pi_gt_three
  have : 2 / (3 * π) < 2 / 9 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

set_option maxHeartbeats 1000000 in

end

end GelfondSarnak.Morphic
