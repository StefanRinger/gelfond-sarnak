import GelfondSarnak.PisotNumeration.COstSTypeII
import GelfondSarnak.PisotNumeration.CSmp4GridII
import GelfondSarnak.PisotNumeration.CSmp4AsymII

/-!
# Ostrowski sampling: the elementary estimates of Type II

Paper, proof of Proposition `c:ostrowski-sampling`, Type II, on the scale `Λ = MY`
(`Y ≤ Λ ≤ 2(2Y)^{1/b}`), `Q = Y^c`, `c = ζ ε`:

* `costs_gbII_err`: the grid-bad points of all pairs, counted through `w = m y` with the
  divisor bound `d(w) ≪ w^{bc}`, give `≪ M² Y^{-c}`;
* `costs_hupII`, `costs_hlowII`: the two scale conditions of the grid count of the single copy
  on `[MY, 4MY)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration

/-- `(c Λ)^{x} ≤ c' Y^{x/b}` on the scale `Λ ≤ 2(2Y)^{1/b}`. -/
theorem costs_scale_pow {Y Λ b x : ℝ} (hY1 : 1 ≤ Y) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 2 * (2 * Y) ^ (1 / b)) (hb0 : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxb : x / b ≤ 1) : Λ ^ x ≤ 4 * Y ^ (x / b) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Λ ^ x ≤ (2 * (2 * Y) ^ (1 / b)) ^ x := Real.rpow_le_rpow hΛ0 hΛ hx0
  have h2 : (2 * (2 * Y) ^ (1 / b)) ^ x = 2 ^ x * (2 ^ (x / b) * Y ^ (x / b)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) hY0.le]
    congr 3 <;> field_simp
  have h3 : (2 : ℝ) ^ x ≤ 2 := by
    calc (2 : ℝ) ^ x ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1
      _ = 2 := Real.rpow_one 2
  have h4 : (2 : ℝ) ^ (x / b) ≤ 2 := by
    calc (2 : ℝ) ^ (x / b) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hxb
      _ = 2 := Real.rpow_one 2
  have hYx : 0 ≤ Y ^ (x / b) := by positivity
  rw [h2] at h1
  calc Λ ^ x ≤ 2 ^ x * (2 ^ (x / b) * Y ^ (x / b)) := h1
    _ ≤ 2 * (2 * Y ^ (x / b)) := by
        apply mul_le_mul h3 (mul_le_mul_of_nonneg_right h4 hYx) (by positivity) (by norm_num)
    _ = 4 * Y ^ (x / b) := by ring

/-- The averaged grid-bad error of Type II. -/
theorem costs_gbII_err {Y Λ M R B CAA Cdiv κ κ' c b S GBc : ℝ} (hY1 : 1 ≤ Y) (hYΛ : Y ≤ Λ)
    (hΛ : Λ ≤ 2 * (2 * Y) ^ (1 / b)) (hΛM : Λ = M * Y) (hb0 : 0 < b) (hb4 : b ≤ 1 / 4)
    (hc : 0 < c) (hc1 : c ≤ 1) (hR5 : (Y ^ c) ^ (5 : ℕ) ≤ R) (hR2 : R ≤ 2 * (Y ^ c) ^ (5 : ℕ))
    (hκ' : κ' ≤ κ) (hκ'0 : 0 ≤ κ') (hκ'1 : κ' ≤ 1) (h8 : 8 * c ≤ κ') (hB : 0 ≤ B)
    (hCAA : 0 ≤ CAA) (hCdiv : 0 ≤ Cdiv)
    (hGBc : GBc ≤ B * (CAA * Y ^ c * (3 * Λ / R + R * (3 * Λ) ^ (1 - κ))))
    (hS : S ≤ 2 * M * (GBc * (Cdiv * (4 * Λ) ^ (b * c)))) :
    2 * S / Y ≤ 576 * B * CAA * Cdiv * M ^ 2 * Y ^ (-c) := by
  have hY0 : 0 < Y := by linarith
  have hΛ1 : 1 ≤ Λ := hY1.trans hYΛ
  have hΛ0 : 0 < Λ := by linarith
  have hM0 : 0 < M := by
    rw [hΛM] at hΛ0; exact pos_of_mul_pos_left hΛ0 hY0.le
  set q := Y ^ c with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hY1 hc.le
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR5
  -- the divisor factor
  have hbc1 : b * c ≤ 1 := by nlinarith
  have hbc : b * c / b = c := by field_simp
  have hW : (4 * Λ) ^ (b * c) ≤ 16 * q := by
    have h1 := costs_scale_pow hY1 hΛ0.le hΛ hb0 (by positivity) hbc1 (by rw [hbc]; exact hc1)
    rw [hbc] at h1
    have h2 : (4 : ℝ) ^ (b * c) ≤ 4 := by
      calc (4 : ℝ) ^ (b * c) ≤ 4 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hbc1
        _ = 4 := Real.rpow_one 4
    rw [Real.mul_rpow (by norm_num) hΛ0.le]
    calc (4 : ℝ) ^ (b * c) * Λ ^ (b * c) ≤ 4 * (4 * q) :=
          mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ = 16 * q := by ring
  -- the bracket
  have hκ1' : (3 * Λ) ^ (1 - κ) ≤ 3 * (Λ * Y ^ (-κ')) := by
    have h1 : (3 * Λ) ^ (1 - κ) ≤ (3 * Λ) ^ (1 - κ') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hΛ0.le (z := 1 - κ')] at h1
    have h2 : (3 : ℝ) ^ (1 - κ') ≤ 3 := by
      calc (3 : ℝ) ^ (1 - κ') ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have h3 : Λ ^ (1 - κ') = Λ * Λ ^ (-κ') := by
      rw [Real.rpow_sub hΛ0, Real.rpow_one, Real.rpow_neg hΛ0.le, div_eq_mul_inv]
    have h4 : Λ ^ (-κ') ≤ Y ^ (-κ') := Real.rpow_le_rpow_of_nonpos hY0 hYΛ (by linarith)
    calc (3 * Λ) ^ (1 - κ) ≤ 3 ^ (1 - κ') * Λ ^ (1 - κ') := h1
      _ ≤ 3 * (Λ * Y ^ (-κ')) := by
          rw [h3]
          exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 hΛ0.le) (by positivity)
            (by norm_num)
  have hbr : 3 * Λ / R + R * (3 * Λ) ^ (1 - κ) ≤
      3 * Λ * (1 / q ^ 5 + 2 * q ^ 5 * Y ^ (-κ')) := by
    have h1 : 3 * Λ / R ≤ 3 * Λ / q ^ 5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR5
    have h2 : R * (3 * Λ) ^ (1 - κ) ≤ 2 * q ^ 5 * (3 * (Λ * Y ^ (-κ'))) :=
      mul_le_mul hR2 hκ1' (by positivity) (by positivity)
    calc 3 * Λ / R + R * (3 * Λ) ^ (1 - κ) ≤
        3 * Λ / q ^ 5 + 2 * q ^ 5 * (3 * (Λ * Y ^ (-κ'))) := add_le_add h1 h2
      _ = 3 * Λ * (1 / q ^ 5 + 2 * q ^ 5 * Y ^ (-κ')) := by ring
  have hS' : S ≤ 2 * M * (B * (CAA * q * (3 * Λ * (1 / q ^ 5 + 2 * q ^ 5 * Y ^ (-κ')))) *
      (Cdiv * (16 * q))) := by
    refine hS.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hW hCdiv) (by positivity) (by positivity)
    exact hGBc.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbr (by positivity)) hB)
  have he1 : 1 / q ^ 3 ≤ Y ^ (-c) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, one_div, ← Real.rpow_neg hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; linarith)
  have he2 : q ^ 7 * Y ^ (-κ') ≤ Y ^ (-c) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; linarith)
  have hfin : 2 * (2 * M * (B * (CAA * q * (3 * Λ * (1 / q ^ 5 + 2 * q ^ 5 * Y ^ (-κ')))) *
      (Cdiv * (16 * q)))) / Y =
      192 * B * CAA * Cdiv * M ^ 2 * (1 / q ^ 3 + 2 * (q ^ 7 * Y ^ (-κ'))) := by
    rw [hΛM]; field_simp; ring
  have hK : 0 ≤ 192 * B * CAA * Cdiv * M ^ 2 := by positivity
  calc 2 * S / Y ≤ 2 * (2 * M * (B * (CAA * q * (3 * Λ * (1 / q ^ 5 + 2 * q ^ 5 *
        Y ^ (-κ')))) * (Cdiv * (16 * q)))) / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le; linarith
    _ = 192 * B * CAA * Cdiv * M ^ 2 * (1 / q ^ 3 + 2 * (q ^ 7 * Y ^ (-κ'))) := hfin
    _ ≤ 192 * B * CAA * Cdiv * M ^ 2 * (Y ^ (-c) + 2 * Y ^ (-c)) := by
        apply mul_le_mul_of_nonneg_left _ hK; linarith
    _ = 576 * B * CAA * Cdiv * M ^ 2 * Y ^ (-c) := by ring

/-- The upper scale condition of the single-copy grid count. -/
theorem costs_hupII {Y L₁ R Ca ζ ε b : ℝ} {H : ℕ} (hY1 : 1 ≤ Y) (hL₁0 : 0 < L₁)
    (hL₁ : L₁ / 3 ≤ 2 * (2 * Y) ^ (1 / b)) (hb0 : 0 < b) (hb4 : b ≤ 1 / 4) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1) (hε : 0 < ε) (hεH : 1 ≤ ε * H) (hR : R ≤ 2 * (Y ^ (ζ * ε)) ^ (5 : ℕ))
    (hCa : 0 ≤ Ca) (e : 6 * Ca * Y ^ (ζ * ε * 5) ≤ Y ^ (3 * ζ / 4)) :
    R * Ca ≤ 4 * (Y ^ (ζ * ε)) ^ (H + 1) * L₁ ^ (-(b * ζ / 4)) := by
  have hY0 : 0 < Y := by linarith
  set x := b * ζ / 4 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx]; nlinarith
  have hxb : x / b = ζ / 4 := by rw [hx]; field_simp
  have hL3 := costs_scale_pow hY1 (by linarith) hL₁ hb0 hx0 hx1 (by rw [hxb]; linarith)
  rw [hxb] at hL3
  have h3x : (3 : ℝ) ^ x ≤ 3 := by
    calc (3 : ℝ) ^ x ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1
      _ = 3 := Real.rpow_one 3
  have hLx : L₁ ^ x ≤ 12 * Y ^ (ζ / 4) := by
    have e1 : L₁ = 3 * (L₁ / 3) := by ring
    rw [e1, Real.mul_rpow (by norm_num) (by linarith)]
    calc (3 : ℝ) ^ x * (L₁ / 3) ^ x ≤ 3 * (4 * Y ^ (ζ / 4)) :=
          mul_le_mul h3x hL3 (by positivity) (by norm_num)
      _ = 12 * Y ^ (ζ / 4) := by ring
  have hYz : 0 < Y ^ (ζ / 4) := by positivity
  have hQH : Y ^ ζ ≤ (Y ^ (ζ * ε)) ^ (H + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    apply Real.rpow_le_rpow_of_exponent_le hY1; push_cast; nlinarith
  have hsplit : Y ^ ζ = Y ^ (3 * ζ / 4) * Y ^ (ζ / 4) := by
    rw [← Real.rpow_add hY0]; ring_nf
  -- `RHS ≥ Y^{3ζ/4} / 3`
  have hR3 : Y ^ (3 * ζ / 4) / 3 ≤ 4 * (Y ^ (ζ * ε)) ^ (H + 1) * L₁ ^ (-(b * ζ / 4)) := by
    rw [Real.rpow_neg hL₁0.le]
    have hLx0 : 0 < L₁ ^ x := Real.rpow_pos_of_pos hL₁0 _
    rw [← hx, le_mul_inv_iff₀ hLx0]
    calc Y ^ (3 * ζ / 4) / 3 * L₁ ^ x ≤ Y ^ (3 * ζ / 4) / 3 * (12 * Y ^ (ζ / 4)) :=
          mul_le_mul_of_nonneg_left hLx (by positivity)
      _ = 4 * Y ^ ζ := by rw [hsplit]; ring
      _ ≤ 4 * (Y ^ (ζ * ε)) ^ (H + 1) := by linarith
  have hL5 : (Y ^ (ζ * ε)) ^ (5 : ℕ) = Y ^ (ζ * ε * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hl : R * Ca ≤ 2 * Ca * Y ^ (ζ * ε * 5) := by
    rw [← hL5]; nlinarith
  linarith

/-- The lower scale condition of the single-copy grid count. -/
theorem costs_hlowII {Y Λ L₁ R QJ Tst ζ ε b Ap Bp : ℝ} {s : ℕ} (hY1 : 1 ≤ Y) (hYΛ : Y ≤ Λ)
    (hΛ : Λ ≤ 2 * (2 * Y) ^ (1 / b)) (hL₁ : L₁ = 3 * Λ) (hb0 : 0 < b) (hb4 : b ≤ 1 / 4)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hs : 1 ≤ s) (hR : R ≤ 2 * (Y ^ (ζ * ε)) ^ (5 : ℕ))
    (hR0 : 0 ≤ R) (hQJ0 : 0 ≤ QJ) (hQJ : QJ ≤ Tst)
    (hTst : Tst = Λ ^ s * Y ^ (-(1 / 100 : ℝ))) (hAp : 0 ≤ Ap) (hBp : 0 ≤ Bp)
    (e : 8 * Ap * Bp * Y ^ (ζ * ε * 5 + ζ / 4) ≤ Y ^ (1 / 100 : ℝ)) :
    Ap * QJ * R * Bp ≤ L₁ ^ ((s : ℝ) - b * ζ / 4) := by
  have hY0 : 0 < Y := by linarith
  have hΛ1 : 1 ≤ Λ := hY1.trans hYΛ
  have hΛ0 : 0 < Λ := by linarith
  set x := b * ζ / 4 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx]; nlinarith
  have hxb : x / b = ζ / 4 := by rw [hx]; field_simp
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hΛx := costs_scale_pow hY1 hΛ0.le hΛ hb0 hx0 hx1 (by rw [hxb]; linarith)
  rw [hxb] at hΛx
  -- `L₁^{s-x} ≥ Λ^s / (4 Y^{ζ/4})`
  have hL : Λ ^ s * (4 * Y ^ (ζ / 4))⁻¹ ≤ L₁ ^ ((s : ℝ) - x) := by
    have h1 : Λ ^ ((s : ℝ) - x) ≤ L₁ ^ ((s : ℝ) - x) :=
      Real.rpow_le_rpow hΛ0.le (by rw [hL₁]; linarith) (by linarith)
    have h2 : Λ ^ ((s : ℝ) - x) = Λ ^ s * (Λ ^ x)⁻¹ := by
      rw [Real.rpow_sub hΛ0, Real.rpow_natCast, div_eq_mul_inv]
    have h3 : (4 * Y ^ (ζ / 4))⁻¹ ≤ (Λ ^ x)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hΛ0 _) hΛx
    calc Λ ^ s * (4 * Y ^ (ζ / 4))⁻¹ ≤ Λ ^ s * (Λ ^ x)⁻¹ :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Λ ^ ((s : ℝ) - x) := h2.symm
      _ ≤ L₁ ^ ((s : ℝ) - x) := h1
  have hL5 : (Y ^ (ζ * ε)) ^ (5 : ℕ) = Y ^ (ζ * ε * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hl : Ap * QJ * R * Bp ≤ Ap * Tst * (2 * Y ^ (ζ * ε * 5)) * Bp := by
    rw [← hL5]
    apply mul_le_mul_of_nonneg_right _ hBp
    exact mul_le_mul (mul_le_mul_of_nonneg_left hQJ hAp) hR hR0 (by rw [hTst]; positivity)
  -- `2 Ap Bp Y^{5c} Y^{-1/100} ≤ (4 Y^{ζ/4})⁻¹`
  have hk : 2 * Ap * Bp * Y ^ (ζ * ε * 5) * Y ^ (-(1 / 100 : ℝ)) ≤ (4 * Y ^ (ζ / 4))⁻¹ := by
    have hYz : 0 < Y ^ (ζ / 4) := by positivity
    rw [← one_div, le_div_iff₀ (by positivity)]
    have e1 : Y ^ (ζ * ε * 5 + ζ / 4) = Y ^ (ζ * ε * 5) * Y ^ (ζ / 4) := Real.rpow_add hY0 _ _
    have e2 : Y ^ (1 / 100 : ℝ) * Y ^ (-(1 / 100 : ℝ)) = 1 := by
      rw [← Real.rpow_add hY0]; norm_num
    calc 2 * Ap * Bp * Y ^ (ζ * ε * 5) * Y ^ (-(1 / 100 : ℝ)) * (4 * Y ^ (ζ / 4)) =
        (8 * Ap * Bp * Y ^ (ζ * ε * 5 + ζ / 4)) * Y ^ (-(1 / 100 : ℝ)) := by rw [e1]; ring
      _ ≤ Y ^ (1 / 100 : ℝ) * Y ^ (-(1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right e (by positivity)
      _ = 1 := e2
  calc Ap * QJ * R * Bp ≤ Ap * Tst * (2 * Y ^ (ζ * ε * 5)) * Bp := hl
    _ = Λ ^ s * (2 * Ap * Bp * Y ^ (ζ * ε * 5) * Y ^ (-(1 / 100 : ℝ))) := by rw [hTst]; ring
    _ ≤ Λ ^ s * (4 * Y ^ (ζ / 4))⁻¹ := mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ L₁ ^ ((s : ℝ) - x) := hL

end GelfondSarnak.PisotNumeration.COst
