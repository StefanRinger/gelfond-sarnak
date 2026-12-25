import GelfondSarnak.PisotNumeration.COstLNum

/-!
# Ostrowski local estimate: the scale conditions

For `N ≥ N₀(A, J, C₀, ε)` and `Q^{-1/10} ≤ σ ≤ 1` (`Q = N^ε`, `Δ = σ/Q`), the numerical
hypotheses of `costl_unit_bound` and `costl_err_le` hold.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak

/-- The threshold `N₀`. -/
def costlN₀ (A J : ℕ) (C₀ ε : ℝ) : ℝ :=
  max ((2 * (J : ℝ) + A + C₀ + 12) ^ (1 / ε)) ((2 * (A : ℝ) + 3) ^ 2 + 2)

section

variable {A J : ℕ} {C₀ ε N σ : ℝ}

lemma costl_N_ge (hN : costlN₀ A J C₀ ε ≤ N) : (2 * (A : ℝ) + 3) ^ 2 + 2 ≤ N :=
  le_trans (le_max_right _ _) hN

lemma costl_Q_ge (hC₀ : 0 ≤ C₀) (hε0 : 0 < ε) (hN : costlN₀ A J C₀ ε ≤ N) :
    2 * (J : ℝ) + A + C₀ + 12 ≤ costlQ ε N := by
  have h0 : (0 : ℝ) ≤ 2 * (J : ℝ) + A + C₀ + 12 := by positivity
  have h1 : (2 * (J : ℝ) + A + C₀ + 12) ^ (1 / ε) ≤ N := le_trans (le_max_left _ _) hN
  have h2 := Real.rpow_le_rpow (by positivity) h1 hε0.le
  rw [← Real.rpow_mul h0, one_div_mul_cancel hε0.ne', Real.rpow_one] at h2
  exact h2

lemma costl_rpow_tenth (hQ : 1 ≤ costlQ ε N) (hσ : costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ) :
    costlQ ε N ^ (-(11 / 10) : ℝ) ≤ σ / costlQ ε N := by
  have hQ0 : 0 < costlQ ε N := by linarith
  rw [le_div_iff₀ hQ0]
  calc costlQ ε N ^ (-(11 / 10) : ℝ) * costlQ ε N =
      costlQ ε N ^ (-(1 / 10) : ℝ) := by
        rw [show (-(1 / 10) : ℝ) = -(11 / 10) + 1 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
    _ ≤ σ := hσ

lemma costl_N_pos (hN : costlN₀ A J C₀ ε ≤ N) : 0 < N := by
  have := costl_N_ge hN; nlinarith

/-- `Q^{-11/10} ≥ N^{-11/10}`. -/
lemma costl_Q_rpow_ge (hε1 : ε < 1) (hε0 : 0 < ε) (hN1 : 1 ≤ N) :
    N ^ (-(11 / 10) : ℝ) ≤ costlQ ε N ^ (-(11 / 10) : ℝ) := by
  unfold costlQ
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)

/-- `N^{-4} ≤ Δ/2`. -/
lemma costl_N4_le (hε1 : ε < 1) (hε0 : 0 < ε) (hN : costlN₀ A J C₀ ε ≤ N) (hC₀ : 0 ≤ C₀)
    (hσ : costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ) :
    N ^ (-4 : ℝ) ≤ σ / costlQ ε N / 2 := by
  have hN2 : 2 ≤ N := by have := costl_N_ge hN; nlinarith
  have hQ := costl_Q_ge hC₀ hε0 hN
  have hQ1 : 1 ≤ costlQ ε N := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J),
    (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have h1 := costl_rpow_tenth hQ1 hσ
  have h2 := costl_Q_rpow_ge hε1 hε0 (by linarith : (1 : ℝ) ≤ N)
  have hN0 : 0 < N := by linarith
  have h3 : N ^ (-4 : ℝ) * 2 ≤ N ^ (-(11 / 10) : ℝ) := by
    have e : N ^ (-(11 / 10) : ℝ) = N ^ (-4 : ℝ) * N ^ ((29 / 10) : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN0.le _)
    calc (2 : ℝ) ≤ N := hN2
      _ = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ ((29 / 10) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith

/-- `2 N^{-4} q_{h_r} < Δ` for `r ≤ H`. -/
lemma costl_q_small {a : ℕ → ℕ} (hb : Bounded a A) (hε1 : ε < 1) (hε0 : 0 < ε)
    (hN : costlN₀ A J C₀ ε ≤ N) (hC₀ : 0 ≤ C₀) (hσ : costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrH : r ≤ costlH ε) :
    2 * N ^ (-4 : ℝ) * q a (costlh a ε N r) < σ / costlQ ε N := by
  have hNg := costl_N_ge hN
  have hN1 : 1 ≤ N := by nlinarith
  have hN0 : 0 < N := by linarith
  have hQ := costl_Q_ge hC₀ hε0 hN
  have hQ1 : 1 < costlQ ε N := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J),
    (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  -- `q_{h_r} ≤ (A+1) Q^r ≤ (A+1) N^2`
  have hQr : 1 < costlQ ε N ^ r := one_lt_pow₀ hQ1 (by omega)
  have hqb := (costl_first_bounds hb hQr).2.2
  have hQH : costlQ ε N ^ r ≤ N ^ (2 : ℝ) := by
    have e : costlQ ε N ^ r = N ^ (ε * r) := by
      unfold costlQ; rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have hH : (costlH ε : ℝ) < 1 / ε + 1 := by
      unfold costlH; exact Nat.ceil_lt_add_one (by positivity)
    have hr : (r : ℝ) ≤ costlH ε := by exact_mod_cast hrH
    have : ε * r < ε * (1 / ε + 1) := by nlinarith
    rw [mul_add, mul_one_div_cancel hε0.ne'] at this
    linarith
  have hq : (q a (costlh a ε N r) : ℝ) ≤ (A + 1) * N ^ (2 : ℝ) := by
    unfold costlh
    calc (q a (costcFirst a (costlQ ε N ^ r)) : ℝ) ≤ (A + 1) * costlQ ε N ^ r := hqb
      _ ≤ (A + 1) * N ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hQH (by positivity)
  -- `2 (A+1) N^{-2} < N^{-11/10} ≤ Δ`
  have h1 := costl_rpow_tenth hQ1.le hσ
  have h2 := costl_Q_rpow_ge hε1 hε0 hN1
  have hsq : (2 * (A : ℝ) + 3) ≤ N ^ ((1 / 2) : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) (show (2 * (A : ℝ) + 3) ^ 2 ≤ N by linarith)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    |> fun h => by norm_num at h; exact h
  have h3 : N ^ ((1 / 2) : ℝ) ≤ N ^ ((9 / 10) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have e1 : 2 * N ^ (-4 : ℝ) * ((A + 1) * N ^ (2 : ℝ)) =
      2 * (A + 1) * N ^ (-(11 / 10) : ℝ) * N ^ (-(9 / 10) : ℝ) := by
    rw [mul_assoc (2 * ((A : ℝ) + 1)), ← Real.rpow_add hN0]
    have : N ^ (-4 : ℝ) * N ^ (2 : ℝ) = N ^ (-2 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    rw [show (-(11 / 10) + -(9 / 10) : ℝ) = -2 by norm_num, ← this]
    ring
  have h4 : 2 * ((A : ℝ) + 1) * N ^ (-(9 / 10) : ℝ) < 1 := by
    have hpos : 0 < N ^ ((9 / 10) : ℝ) := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have hNq : 2 * N ^ (-4 : ℝ) * q a (costlh a ε N r) ≤
      2 * N ^ (-4 : ℝ) * ((A + 1) * N ^ (2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have h5 : 2 * (A + 1) * N ^ (-(11 / 10) : ℝ) * N ^ (-(9 / 10) : ℝ) <
      N ^ (-(11 / 10) : ℝ) := by
    have hp : 0 < N ^ (-(11 / 10) : ℝ) := Real.rpow_pos_of_pos hN0 _
    nlinarith
  linarith

end

/-- The discrepancy bound: `C₀ Q^{-300} ≤ σ Δ`. -/
lemma costl_D_le {Q σ C₀ : ℝ} (hQ : C₀ + 1 ≤ Q) (hQ1 : 1 ≤ Q) (hC₀ : 0 ≤ C₀)
    (hσ : Q ^ (-(1 / 10) : ℝ) ≤ σ) : C₀ * Q ^ (-300 : ℝ) ≤ σ * (σ / Q) := by
  have hQ0 : 0 < Q := by linarith
  have hs0 : 0 ≤ Q ^ (-(1 / 10) : ℝ) := Real.rpow_nonneg hQ0.le _
  have h1 : Q ^ (-(1 / 10) : ℝ) * (Q ^ (-(1 / 10) : ℝ) / Q) ≤ σ * (σ / Q) := by
    have := div_le_div_of_nonneg_right hσ hQ0.le
    exact mul_le_mul hσ this (by positivity) (by linarith)
  have e : Q ^ (-(1 / 10) : ℝ) * (Q ^ (-(1 / 10) : ℝ) / Q) = Q ^ (-(6 / 5) : ℝ) := by
    rw [mul_div_assoc', ← Real.rpow_add hQ0, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hQ0]
    norm_num
  rw [e] at h1
  refine le_trans ?_ h1
  have e2 : Q ^ (-(6 / 5) : ℝ) = Q ^ (-300 : ℝ) * Q ^ ((1494 / 5) : ℝ) := by
    rw [← Real.rpow_add hQ0]; norm_num
  rw [e2]
  have hp : 0 ≤ Q ^ (-300 : ℝ) := Real.rpow_nonneg hQ0.le _
  have h3 : C₀ ≤ Q ^ ((1494 / 5) : ℝ) := by
    calc C₀ ≤ Q := by linarith
      _ = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
      _ ≤ Q ^ ((1494 / 5) : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  nlinarith

lemma costl_T_ge {Q : ℝ} (hQ1 : 1 ≤ Q) : Q ^ (10000 : ℕ) ≤ (costcT Q : ℝ) := by
  have := costcT_ge (Q := Q)
  rwa [show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this

lemma costl_P_le {Q : ℝ} (hQ1 : 1 ≤ Q) : (costcP Q : ℝ) ≤ 2 * Q ^ (7000 : ℕ) := by
  unfold costcP
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q ^ (7000 : ℝ) by positivity)
  rw [show (7000 : ℝ) = ((7000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1 ⊢
  have h2 : (1 : ℝ) ≤ Q ^ (7000 : ℕ) := one_le_pow₀ hQ1
  linarith

/-- `P ≤ 2σT`. -/
lemma costl_PT {Q σ : ℝ} (hQ1 : 1 ≤ Q) (hσ : Q ^ (-(1 / 10) : ℝ) ≤ σ) :
    (costcP Q : ℝ) ≤ 2 * σ * costcT Q := by
  have hQ0 : 0 < Q := by linarith
  have hP := costl_P_le hQ1
  have hT := costl_T_ge hQ1
  have h1 : Q ^ (7000 : ℕ) ≤ Q ^ (-(1 / 10) : ℝ) * Q ^ (10000 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have h2 : Q ^ (-(1 / 10) : ℝ) * Q ^ (10000 : ℕ) ≤ σ * costcT Q :=
    mul_le_mul hσ hT (by positivity) (le_trans (Real.rpow_nonneg hQ0.le _) hσ)
  linarith

/-- `1 + T + (J+1) P ≤ 3T`. -/
lemma costl_range {Q : ℝ} {J : ℕ} (hQ : 2 * (J : ℝ) + 3 ≤ Q) :
    1 + (costcT Q : ℝ) + ((J : ℝ) + 1) * costcP Q ≤ 3 * costcT Q := by
  have hQ1 : 1 ≤ Q := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hP := costl_P_le hQ1
  have hT := costl_T_ge hQ1
  have h7 : (1 : ℝ) ≤ Q ^ (7000 : ℕ) := one_le_pow₀ hQ1
  have h1 : Q * Q ^ (7000 : ℕ) ≤ Q ^ (10000 : ℕ) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hQ1 (by norm_num)
  have h2 : (2 * (J : ℝ) + 3) * Q ^ (7000 : ℕ) ≤ Q * Q ^ (7000 : ℕ) :=
    mul_le_mul_of_nonneg_right hQ (by positivity)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  nlinarith

lemma costl_T_pos {Q : ℝ} (hQ1 : 1 ≤ Q) : 0 < costcT Q := by
  have hT := costl_T_ge hQ1
  have h1 : (1 : ℝ) ≤ Q ^ (10000 : ℕ) := one_le_pow₀ hQ1
  exact_mod_cast (show (0 : ℝ) < costcT Q by linarith)

end GelfondSarnak.PisotNumeration.COst
