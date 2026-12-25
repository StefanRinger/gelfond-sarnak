import GelfondSarnak.PisotNumeration.COstSBoxI
import GelfondSarnak.PisotNumeration.COstSAct
import GelfondSarnak.PisotNumeration.COstSJt
import GelfondSarnak.PisotNumeration.COstSRepAux
import GelfondSarnak.PisotNumeration.CSmp4Asym

/-!
# Ostrowski sampling: the constants and error estimates of the box representation

Paper, proof of Proposition `c:ostrowski-sampling`: the row weights are `≤ N^{K_w}`; the
grid-bad error is `O(Q^{-4} + Q^6 Y^{-κ})`, the high-word error `O(N^{K_w+2} Y^{2τ+1/100} Q/Y)`.

* `costsKw`, `costs_weight_le`: the weight bound `N^{K_w}`, `K_w = 20 s · s · 2(s+1)^2`;
* `costs_Kw_le`: `K_w + 3 ≤ K`;
* `costs_gb_err`: the grid-bad error;
* `costs_rpow_le`: comparison of powers of `Y ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- `K_w = A_r s · s · 2(s+1)^2`, `A_r = 20`. -/
def costsKw (s : ℕ) : ℕ := 20 * s * (s * (2 * 1 * (s + 1) ^ 2))

/-- The row weights are at most `N^{K_w}`. -/
theorem costs_weight_le {g : ℕ} (hg : g ≤ 2) {s : ℕ} (lset : Finset ℕ) {N : ℝ} (hN : 1 ≤ N)
    (mm : Fin g → ℤ) (y : ℝ) (u : ℤ) :
    csampRowWeight g 1 s lset 1 N 20 (costsAlpha a) mm y u ≤ N ^ ((costsKw s : ℕ) : ℝ) := by
  unfold csampRowWeight
  set ordC := csampConstrOrder (g := g) (r := 1) (s := s) (lset := lset) with hordC
  have hord : ∀ R, ordC R ≤ s := fun R => csampRowOrder_le R.1
  refine (csampWeight_le le_rfl hN 20 s ordC hord _ u).trans
    (Real.rpow_le_rpow_of_exponent_le hN ?_)
  have hcard := (csamp_card_tent_le s ordC hord).trans
    (Nat.mul_le_mul_left s (csamp_card_constr_le (g := g) (r := 1) (s := s) (lset := lset) hg))
  have hc : (Fintype.card (CSampTent ordC) : ℝ) ≤ (s : ℝ) * (2 * 1 * ((s : ℝ) + 1) ^ 2) := by
    exact_mod_cast hcard
  have hK : ((costsKw s : ℕ) : ℝ) = 20 * s * (s * (2 * 1 * ((s : ℝ) + 1) ^ 2)) := by
    unfold costsKw; push_cast; ring
  rw [hK]
  have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [h20]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem costs_Kw_le (s : ℕ) : costsKw s + 3 ≤ costsK s := by
  unfold costsKw costsK
  have h1 : s * s ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 20 * s * (s * (2 * 1 * (s + 1) ^ 2)) ≤ 40 * ((s + 1) * (s + 1) * (s + 1) ^ 2) := by
    calc 20 * s * (s * (2 * 1 * (s + 1) ^ 2)) = 40 * (s * s * (s + 1) ^ 2) := by ring
      _ ≤ 40 * ((s + 1) * (s + 1) * (s + 1) ^ 2) := by gcongr
  have h3 : (s + 1) * (s + 1) * (s + 1) ^ 2 ≤ (20 + 4 + s + 1) * (s + 1) ^ 3 := by
    calc (s + 1) * (s + 1) * (s + 1) ^ 2 = (s + 1) * (s + 1) ^ 3 := by ring
      _ ≤ (20 + 4 + s + 1) * (s + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
  have h4 : 1 ≤ (20 + 4 + s + 1) * (s + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h5 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  calc 20 * s * (s * (2 * 1 * (s + 1) ^ 2)) + 3
      ≤ 40 * ((20 + 4 + s + 1) * (s + 1) ^ 3) + 3 * ((20 + 4 + s + 1) * (s + 1) ^ 3) := by
        have := Nat.mul_le_mul_left 40 h3
        omega
    _ = 43 * ((20 + 4 + s + 1) * (s + 1) ^ 3) * 1 := by ring
    _ ≤ 10 ^ 6 * (1 + 1) * ((20 + 4 + s + 1) * (s + 1) ^ 3) * 4 ^ s := by
        gcongr
        · norm_num
    _ = 10 ^ 6 * (1 + 1) * (20 + 4 + s + 1) * (s + 1) ^ 3 * 4 ^ s := by ring

theorem costs_rpow_le {Y p q : ℝ} (hY : 1 ≤ Y) (h : p ≤ q) : Y ^ p ≤ Y ^ q :=
  Real.rpow_le_rpow_of_exponent_le hY h

/-- Paper: c:ostrowski-sampling, the grid-bad error `2 B C_A (A+1) Q (L/R + R L^{1−κ})/Y`
is at most `6 B C_A (A+1) Y^{−ζε}`. -/
theorem costs_gb_err {Y L R Q B κ κ' c : ℝ} (hY : 1 ≤ Y) (hL1 : 1 ≤ L) (hLY : L ≤ Y)
    (hQY : Q = Y ^ c) (hc : 0 < c) (hR5 : Q ^ (5 : ℕ) ≤ R) (hR2 : R ≤ 2 * Q ^ (5 : ℕ))
    (hκ' : κ' ≤ κ) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1 / 2) (h7 : 7 * c ≤ κ') (hB : 0 ≤ B) :
    2 * (B * (costsCA A * (((A : ℝ) + 1) * Q) * (L / R + R * L ^ (1 - κ)))) / Y ≤
      6 * B * costsCA A * ((A : ℝ) + 1) * Y ^ (-c) := by
  have hY0 : 0 < Y := by linarith
  have hQ1 : 1 ≤ Q := by rw [hQY]; exact Real.one_le_rpow hY hc.le
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR5
  have hCA : 0 ≤ costsCA A := by unfold costsCA; positivity
  -- `L^{1−κ} ≤ Y^{1−κ'}`
  have hLk : L ^ (1 - κ) ≤ Y ^ (1 - κ') :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) hLY (by linarith))
  have hYk : Y ^ (1 - κ') = Y * Y ^ (-κ') := by
    rw [sub_eq_add_neg, Real.rpow_add hY0, Real.rpow_one]
  -- the two terms
  have t1 : Q * (L / R) / Y ≤ Y ^ (-c) := by
    have : Q * (L / R) / Y ≤ Q / Q ^ (5 : ℕ) := by
      rw [div_le_div_iff₀ hY0 (by positivity)]
      have : Q * (L / R) * Q ^ (5 : ℕ) ≤ Q * L := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hQ0.le
        rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
        exact mul_le_mul_of_nonneg_left hR5 (by linarith)
      nlinarith
    refine this.trans ?_
    have e : Q / Q ^ (5 : ℕ) = Y ^ (-(4 * c)) := by
      rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_sub hY0]
      congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have t2 : Q * (R * L ^ (1 - κ)) / Y ≤ 2 * Y ^ (-c) := by
    have h1 : Q * (R * L ^ (1 - κ)) / Y ≤ Q * (2 * Q ^ (5 : ℕ)) * Y ^ (-κ') := by
      rw [div_le_iff₀ hY0]
      calc Q * (R * L ^ (1 - κ)) ≤ Q * (2 * Q ^ (5 : ℕ) * (Y * Y ^ (-κ'))) := by
            refine mul_le_mul_of_nonneg_left ?_ hQ0.le
            rw [← hYk]
            exact mul_le_mul hR2 hLk (by positivity) (by positivity)
        _ = Q * (2 * Q ^ (5 : ℕ)) * Y ^ (-κ') * Y := by ring
    refine h1.trans ?_
    have e : Q * (2 * Q ^ (5 : ℕ)) * Y ^ (-κ') = 2 * Y ^ (6 * c - κ') := by
      rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, sub_eq_add_neg,
        Real.rpow_add hY0]
      have : Y ^ (6 * c) = Y ^ c * Y ^ (c * ((5 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hY0]; congr 1; push_cast; ring
      rw [this]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
      (by norm_num)
  have hsplit : 2 * (B * (costsCA A * (((A : ℝ) + 1) * Q) * (L / R + R * L ^ (1 - κ)))) / Y =
      2 * B * costsCA A * ((A : ℝ) + 1) * (Q * (L / R) / Y + Q * (R * L ^ (1 - κ)) / Y) := by
    field_simp
  rw [hsplit]
  have hK0 : 0 ≤ 2 * B * costsCA A * ((A : ℝ) + 1) := by positivity
  calc 2 * B * costsCA A * ((A : ℝ) + 1) * (Q * (L / R) / Y + Q * (R * L ^ (1 - κ)) / Y)
      ≤ 2 * B * costsCA A * ((A : ℝ) + 1) * (Y ^ (-c) + 2 * Y ^ (-c)) :=
        mul_le_mul_of_nonneg_left (add_le_add t1 t2) hK0
    _ = 6 * B * costsCA A * ((A : ℝ) + 1) * Y ^ (-c) := by ring

end GelfondSarnak.PisotNumeration.COst
