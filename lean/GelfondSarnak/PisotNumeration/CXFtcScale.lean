import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-!
# Scale arithmetic for the bad negative grid cells

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quantitative
evaluation of the tables" (case (B)), with the cell count of `c:arithmetic-sampling`, case (B).
Pure real arithmetic at a depth `j` with `Y^δ ≤ ρ^j Y^s ≤ Y^{4δ}` (`ℓ = log Y`):

* `cxftc_scale_logs`, `cxftc_jl`: `δℓ ≤ j log ρ + sℓ ≤ 4δℓ`, hence `j·log(1/ρ) ≥ (3/4)ℓ`;
* `cxftc_low`: the lower bound `L^{δ/4−s} ≤ ρ^j e^{−δ_F j} lc` with `δ_F = δ log(1/ρ)/(2s)`;
* `cxftc_up`: the upper bound `R M ρ^j lc ≤ L^{−δ/4}` for `R ≤ 2Y^{10κ}`;
* `cxftc_R_exp`, `cxftc_j_ge`: the side conditions `2Y^{10κ} ≤ e^{ηj}` and `j ≥ j₀`;
* `cxftc_count_arith`: `L + R^d L^{1−κ_N} ≤ (1 + 2^d)·2Y` when `20dκ ≤ κ_N`;
* `cxftc_card_shift`: re-indexing a filtered interval `[a, a + L)` to `[0, L)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- The logarithms of the scale conditions `Y^δ ≤ ρ^j Y^s ≤ Y^{4δ}`. -/
theorem cxftc_scale_logs {ρ Y δ : ℝ} {s j : ℕ} (hρ0 : 0 < ρ) (hY1 : 1 ≤ Y)
    (hlo : Y ^ δ ≤ ρ ^ j * Y ^ s) (hup : ρ ^ j * Y ^ s ≤ Y ^ (4 * δ)) :
    δ * Real.log Y ≤ j * Real.log ρ + s * Real.log Y ∧
      j * Real.log ρ + s * Real.log Y ≤ 4 * δ * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have e : Real.log (ρ ^ j * Y ^ s) = j * Real.log ρ + s * Real.log Y := by
    rw [Real.log_mul (pow_pos hρ0 _).ne' (pow_pos hY0 _).ne', Real.log_pow, Real.log_pow]
  constructor
  · have := Real.log_le_log (Real.rpow_pos_of_pos hY0 _) hlo
    rwa [Real.log_rpow hY0, e] at this
  · have := Real.log_le_log (mul_pos (pow_pos hρ0 _) (pow_pos hY0 _)) hup
    rwa [Real.log_rpow hY0, e] at this

/-- The upper scale condition forces `j·log(1/ρ) ≥ (3/4) log Y`. -/
theorem cxftc_jl {ρ Y δ : ℝ} {s j : ℕ} (hs : 1 ≤ s) (hδ1 : δ ≤ 1 / 16) (hρ0 : 0 < ρ)
    (hY1 : 1 ≤ Y) (hup : ρ ^ j * Y ^ s ≤ Y ^ (4 * δ)) :
    3 / 4 * Real.log Y ≤ j * (-Real.log ρ) := by
  have hY0 : 0 < Y := by linarith
  have hℓ : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have e : Real.log (ρ ^ j * Y ^ s) = j * Real.log ρ + s * Real.log Y := by
    rw [Real.log_mul (pow_pos hρ0 _).ne' (pow_pos hY0 _).ne', Real.log_pow, Real.log_pow]
  have h := Real.log_le_log (mul_pos (pow_pos hρ0 _) (pow_pos hY0 _)) hup
  rw [Real.log_rpow hY0, e] at h
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : 1 * Real.log Y ≤ s * Real.log Y := mul_le_mul_of_nonneg_right hs' hℓ
  have h2 : δ * Real.log Y ≤ 1 / 16 * Real.log Y := mul_le_mul_of_nonneg_right hδ1 hℓ
  nlinarith

/-- The lower bound of the negative frequency condition, in the form supplied by
`c:negative-frequency` with `δ_F = δ log(1/ρ) / (2s)`. -/
theorem cxftc_low {ρ Y δ lc : ℝ} {s j L : ℕ} (hs : 1 ≤ s) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hρ0 : 0 < ρ)
    (hlc : 0 < lc) (hY1 : 1 ≤ Y) (hlo : Y ^ δ ≤ ρ ^ j * Y ^ s) (hL : Y / 2 ≤ L)
    (hT : s * Real.log 2 - Real.log lc ≤ δ / 4 * Real.log Y) :
    (L : ℝ) ^ (δ / 4 - s) ≤ ρ ^ j * Real.exp (-(δ * (-Real.log ρ) / (2 * s) * j)) * lc := by
  have hY0 : 0 < Y := by linarith
  have hℓ : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hL0 : (0 : ℝ) < L := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the scale condition
  have e : Real.log (ρ ^ j * Y ^ s) = j * Real.log ρ + s * Real.log Y := by
    rw [Real.log_mul (pow_pos hρ0 _).ne' (pow_pos hY0 _).ne', Real.log_pow, Real.log_pow]
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hY0 _) hlo
  rw [Real.log_rpow hY0, e] at h1
  -- `log L ≥ log Y − log 2`
  have hlogL : Real.log Y - Real.log 2 ≤ Real.log L := by
    have := Real.log_le_log (by positivity) hL
    rwa [Real.log_div hY0.ne' (by norm_num)] at this
  have hp1 : (δ / 4 - s) * Real.log L ≤ (δ / 4 - s) * (Real.log Y - Real.log 2) :=
    mul_le_mul_of_nonpos_left hlogL (by linarith)
  -- `δ_F j ≤ δ ℓ / 2`
  have hjρ : (j : ℝ) * (-Real.log ρ) ≤ s * Real.log Y := by
    have : δ * Real.log Y ≥ 0 := by positivity
    linarith
  have hp2 : δ * (-Real.log ρ) / (2 * s) * j ≤ δ / 2 * Real.log Y := by
    have e2 : δ * (-Real.log ρ) / (2 * s) * j = δ / (2 * s) * ((j : ℝ) * (-Real.log ρ)) := by
      ring
    rw [e2]
    calc δ / (2 * s) * ((j : ℝ) * (-Real.log ρ)) ≤ δ / (2 * s) * (s * Real.log Y) :=
          mul_le_mul_of_nonneg_left hjρ (by positivity)
      _ = δ / 2 * Real.log Y := by field_simp
  -- compare the logarithms
  have hA : 0 < (L : ℝ) ^ (δ / 4 - s) := Real.rpow_pos_of_pos hL0 _
  have hB : 0 < ρ ^ j * Real.exp (-(δ * (-Real.log ρ) / (2 * s) * j)) * lc := by positivity
  rw [← Real.log_le_log_iff hA hB, Real.log_rpow hL0, Real.log_mul (by positivity) hlc.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  have hδ2 : 0 ≤ δ / 4 * Real.log 2 := by positivity
  nlinarith

/-- The upper bound of the negative frequency condition: `R M ρ^j lc ≤ L^{−δ/4}`. -/
theorem cxftc_up {ρ Y δ κ M lc : ℝ} {s j L : ℕ} {R : ℝ} (hs : 1 ≤ s) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hκ1 : κ ≤ 1 / 100) (hρ0 : 0 < ρ) (hM : 0 ≤ M)
    (hlc : 0 < lc) (hY1 : 1 ≤ Y) (hup : ρ ^ j * Y ^ s ≤ Y ^ (4 * δ)) (hL1 : 1 ≤ L)
    (hL : (L : ℝ) ≤ 2 * Y) (hR : R ≤ 2 * Y ^ (10 * κ))
    (hT : 2 * (2 * Real.log 2 + Real.log (M + 1) + Real.log lc) ≤ Real.log Y) :
    R * M * ρ ^ j * lc ≤ (L : ℝ) ^ (-(δ / 4)) := by
  have hY0 : 0 < Y := by linarith
  have hℓ : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log (ρ ^ j * Y ^ s) = j * Real.log ρ + s * Real.log Y := by
    rw [Real.log_mul (pow_pos hρ0 _).ne' (pow_pos hY0 _).ne', Real.log_pow, Real.log_pow]
  have h1 := Real.log_le_log (mul_pos (pow_pos hρ0 _) (pow_pos hY0 _)) hup
  rw [Real.log_rpow hY0, e] at h1
  have hlogL : Real.log L ≤ Real.log 2 + Real.log Y := by
    have := Real.log_le_log hL0 hL
    rwa [Real.log_mul (by norm_num) hY0.ne'] at this
  have hstep : R * M * ρ ^ j * lc ≤ 2 * Y ^ (10 * κ) * (M + 1) * ρ ^ j * lc := by
    have h2 : R * M ≤ 2 * Y ^ (10 * κ) * (M + 1) :=
      mul_le_mul hR (by linarith) hM (by positivity)
    have h3 : 0 ≤ ρ ^ j * lc := by positivity
    calc R * M * ρ ^ j * lc = R * M * (ρ ^ j * lc) := by ring
      _ ≤ 2 * Y ^ (10 * κ) * (M + 1) * (ρ ^ j * lc) := mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  refine hstep.trans ?_
  have hA : 0 < 2 * Y ^ (10 * κ) * (M + 1) * ρ ^ j * lc := by positivity
  have hB : 0 < (L : ℝ) ^ (-(δ / 4)) := Real.rpow_pos_of_pos hL0 _
  rw [← Real.log_le_log_iff hA hB, Real.log_rpow hL0, Real.log_mul (by positivity) hlc.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hY0, Real.log_pow]
  have h4 : κ * Real.log Y ≤ 1 / 100 * Real.log Y := mul_le_mul_of_nonneg_right hκ1 hℓ
  have h5 : δ * Real.log Y ≤ 1 / 16 * Real.log Y := mul_le_mul_of_nonneg_right hδ1 hℓ
  have h6 : 1 * Real.log Y ≤ s * Real.log Y := mul_le_mul_of_nonneg_right hs' hℓ
  have h7 : δ * Real.log L ≤ δ * (Real.log 2 + Real.log Y) :=
    mul_le_mul_of_nonneg_left hlogL hδ0.le
  have h8 : δ * Real.log 2 ≤ 1 / 16 * Real.log 2 := mul_le_mul_of_nonneg_right hδ1 hlog2.le
  nlinarith

/-- The side condition `‖k‖ ≤ R ≤ 2Y^{10κ} ≤ e^{ηj}` of `c:negative-frequency`. -/
theorem cxftc_R_exp {ρ Y δ κ η : ℝ} {s j : ℕ} (hs : 1 ≤ s) (hδ1 : δ ≤ 1 / 16) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hY1 : 1 ≤ Y) (hup : ρ ^ j * Y ^ s ≤ Y ^ (4 * δ)) (hη : 0 < η)
    (hκ : 10 * κ * (-Real.log ρ) ≤ 3 * η / 8)
    (hT : 8 * Real.log 2 * (-Real.log ρ) ≤ 3 * η * Real.log Y) :
    2 * Y ^ (10 * κ) ≤ Real.exp (η * j) := by
  have hY0 : 0 < Y := by linarith
  have hℓ : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlρ : 0 < -Real.log ρ := by have := Real.log_neg hρ0 hρ1; linarith
  have hjl := cxftc_jl hs hδ1 hρ0 hY1 hup
  have hA : 0 < 2 * Y ^ (10 * κ) := by positivity
  rw [← Real.exp_log hA, Real.exp_le_exp, Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hY0]
  refine le_of_mul_le_mul_left ?_ hlρ
  have h1 : η * (3 / 4 * Real.log Y) ≤ η * ((j : ℝ) * (-Real.log ρ)) :=
    mul_le_mul_of_nonneg_left hjl hη.le
  have h2 : 10 * κ * (-Real.log ρ) * Real.log Y ≤ 3 * η / 8 * Real.log Y :=
    mul_le_mul_of_nonneg_right hκ hℓ
  nlinarith

/-- The side condition `j ≥ j₀` of `c:negative-frequency`. -/
theorem cxftc_j_ge {ρ Y δ : ℝ} {s j j₀ : ℕ} (hs : 1 ≤ s) (hδ1 : δ ≤ 1 / 16) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hY1 : 1 ≤ Y) (hup : ρ ^ j * Y ^ s ≤ Y ^ (4 * δ))
    (hT : 4 / 3 * j₀ * (-Real.log ρ) ≤ Real.log Y) : j₀ ≤ j := by
  have hlρ : 0 < -Real.log ρ := by have := Real.log_neg hρ0 hρ1; linarith
  have hjl := cxftc_jl hs hδ1 hρ0 hY1 hup
  have h : (j₀ : ℝ) * (-Real.log ρ) ≤ j * (-Real.log ρ) := by linarith
  exact_mod_cast le_of_mul_le_mul_right h hlρ

/-- The final arithmetic of the cell count: `L + R^d L^{1−κ_N} ≤ (1 + 2^d)·2Y` for
`Y/2 ≤ L ≤ 2Y`, `R ≤ 2Y^{10κ}` and `20dκ ≤ κ_N`. -/
theorem cxftc_count_arith {d : ℕ} {Y L R κ κN : ℝ} (hY : 4 ≤ Y) (hL1 : Y / 2 ≤ L)
    (hL2 : L ≤ 2 * Y) (hR0 : 0 ≤ R) (hR : R ≤ 2 * Y ^ (10 * κ)) (hκN : 0 < κN)
    (hκd : 20 * d * κ ≤ κN) :
    L + R ^ d * L ^ (1 - κN) ≤ (1 + 2 ^ d) * (2 * Y) := by
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := by linarith
  have hsq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]; norm_num
  have hsq2 : (2 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hY (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hsqL : Y ^ (1 / 2 : ℝ) ≤ L := by
    have h0 : 0 ≤ Y ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  -- `R^d ≤ 2^d Y^{10κd}`
  have hRd : R ^ d ≤ 2 ^ d * Y ^ (10 * κ * d) := by
    calc R ^ d ≤ (2 * Y ^ (10 * κ)) ^ d := pow_le_pow_left₀ hR0 hR d
      _ = 2 ^ d * Y ^ (10 * κ * d) := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ (10 * κ)), ← Real.rpow_mul hY0.le]
  -- `L^{1−κ_N} ≤ L Y^{−κ_N/2}`
  have hLk : L ^ (1 - κN) ≤ L * Y ^ (-(κN / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    calc L ^ (-κN) ≤ (Y ^ (1 / 2 : ℝ)) ^ (-κN) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsqL (by linarith)
      _ = Y ^ (-(κN / 2)) := by rw [← Real.rpow_mul hY0.le]; ring_nf
  have hYY : Y ^ (10 * κ * d) * Y ^ (-(κN / 2)) ≤ 1 := by
    rw [← Real.rpow_add hY0]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    nlinarith
  have hprod : R ^ d * L ^ (1 - κN) ≤ 2 ^ d * L := by
    calc R ^ d * L ^ (1 - κN) ≤ 2 ^ d * Y ^ (10 * κ * d) * (L * Y ^ (-(κN / 2))) :=
          mul_le_mul hRd hLk (by positivity) (by positivity)
      _ = 2 ^ d * L * (Y ^ (10 * κ * d) * Y ^ (-(κN / 2))) := by ring
      _ ≤ 2 ^ d * L * 1 := mul_le_mul_of_nonneg_left hYY (by positivity)
      _ = 2 ^ d * L := mul_one _
  have h2d : (0 : ℝ) ≤ 2 ^ d := by positivity
  nlinarith

/-- Re-indexing a filtered interval `[a, a + L)` to `[0, L)`. -/
theorem cxftc_card_shift {a L : ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ m < L, p (a + m) → q m) :
    ((Ico a (a + L)).filter p).card ≤ ((range L).filter q).card := by
  refine Finset.card_le_card_of_injOn (fun n => n - a) ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨by simp only; omega, h _ (by simp only; omega) ?_⟩
    simp only
    rw [Nat.add_sub_cancel' hn.1.1]
    exact hn.2
  · intro n hn n' hn' hnn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn hn'
    simp only at hnn
    omega

end GelfondSarnak.PisotNumeration
