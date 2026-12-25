import GelfondSarnak.PisotNumeration.COstSTypeIIg

/-!
# Ostrowski sampling: the scales of Type II

Paper, proof of Proposition `c:ostrowski-sampling`, Type II (`M, Y > X^b/2`,
`X/4 < MY < 2X`, `N = Y^{ζ_2}`, `ζ_2 = b ζ_1`): the eventual scale conditions in `Y`
(`costs_typeII_ev`), and the three consequences of the box conditions used in the assembly:
`X ≤ (2Y)^{1/b}` (`costs_X_le`), `(MY)^s ≤ Y^{ζ_2 L_*}` (`costs_XL_bound`) and
`N^{K^{11}} ≤ M` (`costs_Mbox`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Filter

/-- `X^b/2 < Y` gives `X ≤ (2Y)^{1/b}`. -/
theorem costs_X_le {X Y b : ℝ} (hb0 : 0 < b) (hX0 : 0 ≤ X) (h : X ^ b / 2 < Y) :
    X ≤ (2 * Y) ^ (1 / b) := by
  have h1 : X ^ b ≤ 2 * Y := by linarith
  have h2 : (X ^ b) ^ (1 / b) ≤ (2 * Y) ^ (1 / b) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) h1 (by positivity)
  rw [one_div, Real.rpow_rpow_inv hX0 hb0.ne'] at h2
  rwa [one_div]

/-- `(MY)^s ≤ Y^{ζ L_*}` from `MY ≤ 2 (2Y)^{1/b}`. -/
theorem costs_XL_bound {Λ Y b ζ Lstar : ℝ} {s : ℕ} (hY1 : 1 ≤ Y) (hb0 : 0 < b) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 2 * (2 * Y) ^ (1 / b))
    (e9 : (2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b) * Y ^ ((s : ℝ) / b) ≤ Y ^ (((s : ℝ) + 1) / b))
    (hLs : ((s : ℝ) + 1) / b ≤ ζ * Lstar) : Λ ^ s ≤ Y ^ (ζ * Lstar) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Λ ^ s ≤ (2 * (2 * Y) ^ (1 / b)) ^ s := pow_le_pow_left₀ hΛ0 hΛ s
  have h2 : (2 * (2 * Y) ^ (1 / b)) ^ s = (2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b) * Y ^ ((s : ℝ) / b) := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Real.mul_rpow (by norm_num) hY0.le]
    have : 1 / b * (s : ℝ) = (s : ℝ) / b := by ring
    rw [this]; ring
  rw [h2] at h1
  exact h1.trans (e9.trans (costs_rpow_le hY1 hLs))

/-- The multiplier range of the Type II box: `N^{K^{11}} ≤ M`. -/
theorem costs_Mbox {X Y M b ζ K11 : ℝ} (hY1 : 1 ≤ Y) (hb0 : 0 < b) (hb1 : b ≤ 1) (hX0 : 0 ≤ X)
    (hYX : Y ≤ 2 * X) (hM : X ^ b / 2 < M) (hζ0 : 0 ≤ ζ) (hζK : ζ * K11 ≤ b / 200)
    (e8 : 4 * Y ^ (b / 200) ≤ Y ^ b) : (Y ^ ζ) ^ K11 ≤ M := by
  have hY0 : 0 < Y := by linarith
  rw [← Real.rpow_mul hY0.le]
  have h1 : Y ^ (ζ * K11) ≤ Y ^ (b / 200) := costs_rpow_le hY1 hζK
  have h2 : Y ^ b ≤ (2 * X) ^ b := Real.rpow_le_rpow hY0.le hYX hb0.le
  have h3 : (2 * X) ^ b = 2 ^ b * X ^ b := Real.mul_rpow (by norm_num) hX0
  have h4 : (2 : ℝ) ^ b ≤ 2 := by
    calc (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
      _ = 2 := Real.rpow_one 2
  have h5 : 0 ≤ X ^ b := Real.rpow_nonneg hX0 _
  have h6 : 2 ^ b * X ^ b ≤ 2 * X ^ b := mul_le_mul_of_nonneg_right h4 h5
  linarith

/-- The eventual scale conditions of Type II. -/
theorem costs_typeII_ev {s : ℕ} (hs : 1 ≤ s) (A Bp : ℕ) (L₀ x₀ JS Ca : ℝ) {ε ζ b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 200)
    (hζτ : 2 * csmp3Tau s + 2 * ζ < 1) (hb0 : 0 < b) :
    ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
      ((A : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (ζ * ε) ∧
      2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ) ∧
      (1 + (Bp : ℝ)) * Y ^ (2 * csmp3Tau s + 2 * ζ) ≤ Y ^ (1 : ℝ) ∧
      2 * Y ^ (ζ / 10) ≤ Y ^ ζ ∧
      L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ) ∧
      6 * Ca * Y ^ (ζ * ε * 5) ≤ Y ^ (3 * ζ / 4) ∧
      8 * ((A : ℝ) + 1) ^ 2 * Bp * Y ^ (ζ * ε * 5 + ζ / 4) ≤ Y ^ (1 / 100 : ℝ) ∧
      4 * Y ^ (b / 200) ≤ Y ^ b ∧
      (2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b) * Y ^ ((s : ℝ) / b) ≤ Y ^ (((s : ℝ) + 1) / b) := by
  have hζε : ζ * ε ≤ ζ * (1 / 100000) := mul_le_mul_of_nonneg_left hε1 hζ0.le
  have e1 := csamp_ev_mul_le ((A : ℝ) + 2) (show (0 : ℝ) < ζ * ε by positivity)
  have e2 := csamp_ev_mul_le (2 * (x₀ + JS + 2)) (show (0 : ℝ) < 1 by norm_num)
  have e3 := csamp_ev_mul_le (1 + (Bp : ℝ)) hζτ
  have e4 := csamp_ev_mul_le 2 (show ζ / 10 < ζ by linarith)
  have e5 := csamp_ev_mul_le L₀ (show (0 : ℝ) < 1 by norm_num)
  have e6 := csamp_ev_mul_le (6 * Ca) (show ζ * ε * 5 < 3 * ζ / 4 by nlinarith)
  have e7 := csamp_ev_mul_le (8 * ((A : ℝ) + 1) ^ 2 * Bp)
    (show ζ * ε * 5 + ζ / 4 < 1 / 100 by nlinarith)
  have e8 := csamp_ev_mul_le 4 (show b / 200 < b by linarith)
  have e9 := csamp_ev_mul_le ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b))
    (show (s : ℝ) / b < ((s : ℝ) + 1) / b from div_lt_div_of_pos_right (by linarith) hb0)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and e9))))))))
  exact ⟨max Y₁ 1, le_max_right _ _, fun Y hY => hY₁ Y (le_trans (le_max_left _ _) hY)⟩

end GelfondSarnak.PisotNumeration.COst
