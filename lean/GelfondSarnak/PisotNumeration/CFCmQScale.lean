import GelfondSarnak.PisotNumeration.CFCmQPair
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The prime-pair transfer at one scale, in `o(Z)` form

Paper, proof of Lemma `ccost:pair-transfer`, end: "First let `X → ∞`, then `b ↓ 0`."

* `cfcmq_eventually`: for fixed `b, κ > 0` and `C_b`, the error
  `R(Z) = 50/log Z + 50 Z^{-b/2} + 1280 √C_b log²Z · Z^{-κ/2}` is eventually below every `ε₁ > 0`;
* `cfcmq_scale_le`: if `R(Z) ≤ ε₁` and the Type II estimate at scale `Z` holds with
  `E = Z^{-κ/2}`, then `|∑_{n∈I} u(n)F(n)| ≤ C² Z (25 b + ε₁)` for every interval `I ⊂ [Z, 2Z)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset Real Filter Topology GelfondSarnak.Arithmetic

/-- The error of the prime-pair transfer at scale `Z` tends to zero. -/
theorem cfcmq_eventually {b κ Cb ε₁ : ℝ} (hb : 0 < b) (hκ : 0 < κ) (hε₁ : 0 < ε₁) :
    ∃ Z₁ : ℝ, ∀ Z : ℝ, Z₁ ≤ Z →
      50 * (Real.log Z)⁻¹ + 50 * Z ^ (-(b / 2)) + 1280 * √Cb * (Real.log Z ^ 2 * Z ^ (-(κ / 2)))
        ≤ ε₁ := by
  have t1 : Tendsto (fun Z : ℝ => (Real.log Z)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have t2 : Tendsto (fun Z : ℝ => Z ^ (-(b / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have t3 : Tendsto (fun Z : ℝ => Real.log Z ^ 2 * Z ^ (-(κ / 2))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show 0 < κ / 2 by positivity)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    rw [Real.rpow_neg hZ.le, ← div_eq_mul_inv, Real.rpow_two]
  have t := ((t1.const_mul 50).add (t2.const_mul 50)).add (t3.const_mul (1280 * √Cb))
  simp only [mul_zero, add_zero] at t
  obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 t).2 ε₁ hε₁)
  exact ⟨Z₁, fun Z hZ => (hZ₁ Z hZ).le⟩

/-- Paper, `ccost:pair-transfer` at one scale: with the error `R(Z) ≤ ε₁` and the Type II
estimate at scale `Z` (`U = Z^b`, `E = Z^{-κ/2}`), `|∑_{n∈I} u(n)F(n)| ≤ C² Z (25 b + ε₁)`. -/
theorem cfcmq_scale_le {Z b κ Cb C ε₁ : ℝ} (hZ : 2 ≤ Z) (hb0 : 0 < b) (hb1 : b ≤ 1 / 4)
    (hC : 1 ≤ C)
    (hR : 50 * (Real.log Z)⁻¹ + 50 * Z ^ (-(b / 2)) +
      1280 * √Cb * (Real.log Z ^ 2 * Z ^ (-(κ / 2))) ≤ ε₁)
    (I : SummationInterval Z) {u F : ℕ → ℂ} (huC : ∀ n, ‖u n‖ ≤ C) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y)
    (hII : TypeIIEstimate Z (Z ^ b) (Z ^ (-(κ / 2))) Cb F) :
    ‖∑ n ∈ I.indices, u n * F n‖ ≤ C ^ 2 * Z * (25 * b + ε₁) := by
  have hZ0 : 0 < Z := by linarith
  have hE : 0 ≤ Z ^ (-(κ / 2)) := Real.rpow_nonneg hZ0.le _
  have hpt := cfcmq_pair_transfer hZ hb0 hb1 hC hE I huC hF hu hII
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ
  have hlog2 : Real.log (2 * Z) ≤ 2 * Real.log Z := by
    rw [Real.log_mul (by norm_num) hZ0.ne']; linarith
  have hlog8 : Real.log (8 * Z) ≤ 4 * Real.log Z := by
    rw [Real.log_mul (by norm_num) hZ0.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; linarith
  have hlog80 : 0 ≤ Real.log (8 * Z) := Real.log_nonneg (by linarith)
  have hlog8c : Real.log (8 * Z) ^ 3 ≤ 64 * Real.log Z ^ 3 := by
    have := pow_le_pow_left₀ hlog80 hlog8 3
    nlinarith
  set s := Z ^ (-(b / 2)) with hs
  set t := Z ^ (-(κ / 2)) with ht
  have hs0 : 0 ≤ s := Real.rpow_nonneg hZ0.le _
  have hsC : 0 ≤ √Cb := Real.sqrt_nonneg _
  -- `R(Z) log Z ≤ ε₁ log Z`
  have hRl : 50 + 50 * s * Real.log Z + 1280 * √Cb * (Real.log Z ^ 3 * t) ≤ ε₁ * Real.log Z := by
    have := mul_le_mul_of_nonneg_right hR hlog.le
    have hinv : (Real.log Z)⁻¹ * Real.log Z = 1 := inv_mul_cancel₀ hlog.ne'
    have : (50 * (Real.log Z)⁻¹ + 50 * s + 1280 * √Cb * (Real.log Z ^ 2 * t)) * Real.log Z =
        50 + 50 * s * Real.log Z + 1280 * √Cb * (Real.log Z ^ 3 * t) := by
      rw [add_mul, add_mul, mul_assoc 50, hinv]; ring
    linarith
  have hkey : C ^ 2 * Z * (50 + 25 * b * Real.log Z + 25 * Real.log (2 * Z) * s) +
      20 * C ^ 2 * √Cb * t * Z * Real.log (8 * Z) ^ 3 ≤
      C ^ 2 * Z * (25 * b + ε₁) * Real.log Z := by
    have hCZ : 0 ≤ C ^ 2 * Z := by positivity
    have h1 : 25 * Real.log (2 * Z) * s ≤ 50 * s * Real.log Z := by nlinarith
    have h2 : 20 * √Cb * t * Real.log (8 * Z) ^ 3 ≤ 1280 * √Cb * (Real.log Z ^ 3 * t) := by
      have : 0 ≤ √Cb * t := by positivity
      nlinarith
    have h3 : 50 + 25 * b * Real.log Z + 25 * Real.log (2 * Z) * s +
        20 * √Cb * t * Real.log (8 * Z) ^ 3 ≤ (25 * b + ε₁) * Real.log Z := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 hCZ
    nlinarith
  have hfin := hpt.trans hkey
  exact le_of_mul_le_mul_right (by linarith) hlog

end GelfondSarnak.PisotNumeration
