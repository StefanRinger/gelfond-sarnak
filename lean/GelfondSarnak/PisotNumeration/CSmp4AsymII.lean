import GelfondSarnak.PisotNumeration.CSmp4RepI

/-!
# Real estimates for the Type II statement

Paper, Proposition `c:arithmetic-sampling`, Type II: the scale relations of the ranges
`M, Y > X^b/2`, `MY ≍ X` (`csmp4_scaleII`), and the bookkeeping of the error function
`e(m₁, m₂)` (`csmp4_final_II`, `csmp4_sum_e`, `csmp4_esum_le`, `csmp4_bad_le`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- The scale relations of the Type II ranges. -/
theorem csmp4_scaleII {X M Y bexp ζK : ℝ} (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4)
    (hX1 : 1 ≤ X) (hY8 : 8 ≤ Y) (hM1 : 1 ≤ M) (hYX : X ^ bexp / 2 < Y)
    (hMX : X ^ bexp / 2 < M) (hMY : M * Y < 2 * X) (hv : 16 ≤ X ^ bexp) (hζK : 0 ≤ ζK)
    (hζKb : ζK ≤ bexp / 200) :
    4 * (M * Y) ≤ Y ^ (3 / bexp) ∧ Y ^ ζK ≤ M := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hv0 : 0 < X ^ bexp := Real.rpow_pos_of_pos hX0 _
  have hib : 1 ≤ 1 / bexp := by rw [le_div_iff₀ hb0]; linarith
  constructor
  · have hXlt : X < (2 * Y) ^ (1 / bexp) := by
      have h1 : (X ^ bexp) ^ (1 / bexp) = X := by
        rw [← Real.rpow_mul hX0.le, mul_one_div_cancel hb0.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_lt_rpow hv0.le (by linarith) (by positivity)
    have h2 : (2 * Y) ^ (1 / bexp) = 2 ^ (1 / bexp) * Y ^ (1 / bexp) :=
      Real.mul_rpow (by norm_num) hY0.le
    have h3 : Y ^ (3 / bexp) = Y ^ (1 / bexp) * (Y ^ (1 / bexp) * Y ^ (1 / bexp)) := by
      rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; ring_nf
    have h4 : (8 : ℝ) ≤ Y ^ (1 / bexp) := by
      calc (8 : ℝ) = 8 ^ (1 : ℝ) := (Real.rpow_one 8).symm
        _ ≤ 8 ^ (1 / bexp) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hib
        _ ≤ Y ^ (1 / bexp) := Real.rpow_le_rpow (by norm_num) hY8 (by positivity)
    have h5 : (2 : ℝ) ^ (1 / bexp) ≤ Y ^ (1 / bexp) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
    have h6 : 0 ≤ Y ^ (1 / bexp) := Real.rpow_nonneg hY0.le _
    have h7 : 0 ≤ (2 : ℝ) ^ (1 / bexp) := Real.rpow_nonneg (by norm_num) _
    rw [h3]
    have h8 : 8 * X ≤ 8 * (2 ^ (1 / bexp) * Y ^ (1 / bexp)) := by
      rw [← h2]; linarith
    have h9 : 8 * (2 ^ (1 / bexp) * Y ^ (1 / bexp)) ≤
        Y ^ (1 / bexp) * (Y ^ (1 / bexp) * Y ^ (1 / bexp)) := by
      have := mul_le_mul h4 h5 h7 h6
      nlinarith
    linarith
  · have hY2X : Y < 2 * X := by
      have : Y ≤ M * Y := le_mul_of_one_le_left hY0.le hM1
      linarith
    have h1 : Y ^ ζK ≤ Y ^ (bexp / 200) := Real.rpow_le_rpow_of_exponent_le hY1 hζKb
    have h2 : Y ^ (bexp / 200) ≤ (2 * X) ^ (bexp / 200) :=
      Real.rpow_le_rpow hY0.le hY2X.le (by positivity)
    have h3 : (2 * X) ^ (bexp / 200) = 2 ^ (bexp / 200) * (X ^ bexp) ^ (1 / 200 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX0.le, ← Real.rpow_mul hX0.le]; ring_nf
    have h4 : (2 : ℝ) ^ (bexp / 200) ≤ 2 := by
      calc (2 : ℝ) ^ (bexp / 200) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h5 : (X ^ bexp) ^ (1 / 200 : ℝ) ≤ (X ^ bexp) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h6 : (X ^ bexp) ^ (1 / 2 : ℝ) * (X ^ bexp) ^ (1 / 2 : ℝ) = X ^ bexp := by
      rw [← Real.rpow_add hv0]; norm_num
    have h7 : (4 : ℝ) ≤ (X ^ bexp) ^ (1 / 2 : ℝ) := by
      calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hv (by norm_num)
    have h8 : 0 ≤ (X ^ bexp) ^ (1 / 200 : ℝ) := Real.rpow_nonneg hv0.le _
    have h9 : 2 * (X ^ bexp) ^ (1 / 2 : ℝ) ≤ X ^ bexp / 2 := by
      have := mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hv0.le (1 / 2 : ℝ))
      linarith
    have h10 : 2 ^ (bexp / 200) * (X ^ bexp) ^ (1 / 200 : ℝ) ≤ 2 * (X ^ bexp) ^ (1 / 2 : ℝ) :=
      mul_le_mul h4 h5 h8 (by norm_num)
    linarith

theorem csmp4_final_II {Y N Cbox C3 cerr ζ g : ℝ} (hY1 : 1 ≤ Y) (hN : N = Y ^ ζ)
    (hCbox : 0 ≤ Cbox) (hC3 : 0 ≤ C3) (h1 : cerr ≤ 2 * ζ) (h4 : cerr ≤ 1 / 2) :
    Cbox * N ^ (-2 : ℝ) + 2 * g / Y + C3 * Y ^ (-(1 / 2 : ℝ)) + 1 / Y ≤
      (Cbox + C3 + 3) * Y ^ (-cerr) + 2 * g / Y := by
  have hf := csmp4_final_I (C2 := 0) (a := cerr) (b := cerr) hY1 hN hCbox le_rfl hC3 h1
    le_rfl le_rfl h4
  linarith

theorem csmp4_sum_e (I : Finset ℕ) (a Y : ℝ) (g : ℕ → ℕ → ℝ) :
    (∑ m₁ ∈ I, ∑ m₂ ∈ I, (a + 2 * g m₁ m₂ / Y)) =
      (I.card : ℝ) ^ 2 * a + 2 * (∑ m₁ ∈ I, ∑ m₂ ∈ I, g m₁ m₂) / Y := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
    Finset.sum_div]
  ring

theorem csmp4_esum_le {M Y a S2 G K2 cerr ea eb : ℝ} (hY1 : 1 ≤ Y) (ha : 0 ≤ a)
    (hS2 : S2 ≤ 2 * M * G) (hT : 2 * (2 * M * G) / Y ≤ 12 * M ^ 2 * K2 * (Y ^ (-ea) + Y ^ (-eb)))
    (hK2 : 0 ≤ K2) (hea : cerr ≤ ea) (heb : cerr ≤ eb) :
    M ^ 2 * (a * Y ^ (-cerr)) + 2 * S2 / Y ≤ (a + 24 * K2 + 3) * M ^ 2 * Y ^ (-cerr) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Y ^ (-ea) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 hea
  have h2 : Y ^ (-eb) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 heb
  have hYc : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have h3 : 2 * S2 / Y ≤ 2 * (2 * M * G) / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le; linarith
  have h4 : 12 * M ^ 2 * K2 * (Y ^ (-ea) + Y ^ (-eb)) ≤ 12 * M ^ 2 * K2 * (2 * Y ^ (-cerr)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 0 ≤ M ^ 2 * Y ^ (-cerr) := mul_nonneg hM2 hYc
  nlinarith

theorem csmp4_bad_le {M Y ζ κ cerr C : ℝ} (hY1 : 1 ≤ Y) (hζ : 0 ≤ ζ)
    (h : cerr ≤ ζ * κ / 4) (hC : 3 ≤ C) :
    3 * M ^ 2 * (Y ^ ζ) ^ (-(κ / 4)) ≤ C * M ^ 2 * Y ^ (-cerr) := by
  have hY0 : 0 < Y := by linarith
  have e : (Y ^ ζ) ^ (-(κ / 4)) = Y ^ (-(ζ * κ / 4)) := by
    rw [← Real.rpow_mul hY0.le]; ring_nf
  rw [e]
  have h1 : Y ^ (-(ζ * κ / 4)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hYc : 0 ≤ Y ^ (-(ζ * κ / 4)) := Real.rpow_nonneg hY0.le _
  have h2 : 3 * M ^ 2 * Y ^ (-(ζ * κ / 4)) ≤ 3 * M ^ 2 * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 3 * M ^ 2 * Y ^ (-cerr) ≤ C * M ^ 2 * Y ^ (-cerr) := by
    have : 0 ≤ M ^ 2 * Y ^ (-cerr) := mul_nonneg hM2 (Real.rpow_nonneg hY0.le _)
    nlinarith
  linarith

end GelfondSarnak.PisotNumeration
