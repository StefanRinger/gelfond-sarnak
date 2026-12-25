import GelfondSarnak.LocalLaws.RankGridParam

/-!
# Eventual inequalities for the parameters of `cllt:pisot-inner`

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`: `t = log L`, `u = ⌈t⁵⌉`,
`w = ⌈t⁹⌉`, `h = ⌈L⌉`, `H = β^u`, `J = 2⌈t²⌉`. The text uses "`u ≫ (log log X)²` and
`H = X^{o(1)}`", "the unweighted marker error times `O(log X)` is absorbed", "`exp(O(t⁷))` is
absorbed by the saving in `w`" and "`(h + μ_+L)^j = exp(O(t³))`". Here these are the eventual
inequalities in `X`:

* `rmom_ev_pow`, `rmom_ev_exp`: `a(t^k + 1) ≤ ct^m` for `k < m`, `a(t^k + 1) ≤ ce^t`;
* `rmom_ev_H_two`, `rmom_ev_u_ge`: `H ≥ 2`, `u ≥ N`;
* `rmom_ev_HX`: `H^a(1 + log 2X)^a ≤ X^b` (`H = X^{o(1)}`, logarithms absorbed);
* `rmom_ev_logH`: `1 + log 2X ≤ H^b`;
* `rmom_H_rpow_neg_le`: `H^{−c} ≤ exp(−c log β · t⁵)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Filter Topology

/-- `a(t^k + 1) ≤ ct^m` for all large `t`, if `k < m`. -/
theorem rmom_ev_pow (a c : ℝ) (hc : 0 < c) {k m : ℕ} (hkm : k < m) :
    ∀ᶠ t : ℝ in atTop, a * (t ^ k + 1) ≤ c * t ^ m := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a| / c))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * |a| / c ≤ t := le_trans (le_max_right _ _) ht
  have hk1 : 1 ≤ t ^ k := one_le_pow₀ ht1
  have h1 : a * (t ^ k + 1) ≤ |a| * (2 * t ^ k) :=
    mul_le_mul (le_abs_self a) (by linarith) (by positivity) (abs_nonneg a)
  have h2 : 2 * |a| ≤ c * t := by rw [div_le_iff₀ hc] at ht2; linarith
  have h3 : t ^ (k + 1) ≤ t ^ m := pow_le_pow_right₀ ht1 hkm
  have h4 : |a| * (2 * t ^ k) ≤ c * t ^ (k + 1) := by
    rw [pow_succ]
    have : 0 ≤ t ^ k := by positivity
    nlinarith
  calc a * (t ^ k + 1) ≤ c * t ^ (k + 1) := h1.trans h4
    _ ≤ c * t ^ m := mul_le_mul_of_nonneg_left h3 hc.le

/-- `a(t^k + 1) ≤ ce^t` for all large `t`. -/
theorem rmom_ev_exp (a c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, a * (t ^ k + 1) ≤ c * Real.exp t := by
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
  have hε : (0 : ℝ) < c / (2 * |a| + 1) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (gt_mem_nhds hε)] with t ht1 hlt
  have hk1 : 1 ≤ t ^ k := one_le_pow₀ ht1
  have hkk : t ^ k ≤ t ^ (k + 1) := pow_le_pow_right₀ ht1 (Nat.le_succ k)
  have hexp := Real.exp_pos t
  have h10 : t ^ (k + 1) ≤ c / (2 * |a| + 1) * Real.exp t := by
    have := hlt.le
    rw [Real.exp_neg] at this
    rwa [← div_eq_mul_inv, div_le_iff₀ hexp] at this
  have h1 : a * (t ^ k + 1) ≤ |a| * (2 * t ^ (k + 1)) :=
    mul_le_mul (le_abs_self a) (by linarith) (by positivity) (abs_nonneg a)
  have h2 : |a| * (2 * t ^ (k + 1)) ≤ (2 * |a| + 1) * t ^ (k + 1) := by
    have : 0 ≤ t ^ (k + 1) := by positivity
    nlinarith [abs_nonneg a]
  have h3 : (2 * |a| + 1) * t ^ (k + 1) ≤ (2 * |a| + 1) * (c / (2 * |a| + 1) * Real.exp t) :=
    mul_le_mul_of_nonneg_left h10 (by positivity)
  have h4 : (2 * |a| + 1) * (c / (2 * |a| + 1) * Real.exp t) = c * Real.exp t := by
    field_simp
  linarith

variable {β : ℝ} {s : ℕ}

/-- `H = β^u ≥ 2` for large `X`. -/
theorem rmom_ev_H_two (hβ : 1 < β) (hs : 1 ≤ s) : ∀ᶠ X : ℝ in atTop, 2 ≤ innerH β s X := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  filter_upwards [rgrid_param_facts hβ hs,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop (max 1 (1 / Real.log β)))]
    with X hf ht
  obtain ⟨-, -, -, -, -, hu, -, -, -, -, -, hH⟩ := hf
  have ht1 : 1 ≤ innerT β s X := le_trans (le_max_left _ _) ht
  have ht2 : 1 / Real.log β ≤ innerT β s X := le_trans (le_max_right _ _) ht
  have h5 : innerT β s X ≤ innerT β s X ^ 5 := by
    calc innerT β s X = innerT β s X ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ ht1 (by norm_num)
  have hu1 : 1 ≤ (innerU β s X : ℝ) * Real.log β := by
    rw [div_le_iff₀ hlβ] at ht2
    nlinarith
  rw [hH]
  have : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  exact this.trans (Real.exp_le_exp.2 hu1)

/-- `u ≥ N` for large `X`. -/
theorem rmom_ev_u_ge (hβ : 1 < β) (hs : 1 ≤ s) (N : ℕ) :
    ∀ᶠ X : ℝ in atTop, N ≤ innerU β s X := by
  filter_upwards [(rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop ((N : ℝ) + 1))]
    with X ht
  have ht1 : 1 ≤ innerT β s X := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h5 : innerT β s X ≤ innerT β s X ^ 5 := by
    calc innerT β s X = innerT β s X ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ ht1 (by norm_num)
  have : (N : ℝ) ≤ innerU β s X := by
    have := Nat.le_ceil (innerT β s X ^ 5)
    unfold innerU
    linarith
  exact_mod_cast this

/-- `1 + log 2X ≤ 2L log β/s + 1 ≤ 3 e^t log β/s` style bound: `1 + log 2X ≤ e^t (log β/s) + 2`. -/
theorem rmom_log_le (hβ : 1 < β) (hs : 1 ≤ s) :
    ∀ᶠ X : ℝ in atTop, 1 + Real.log (2 * X) ≤
      Real.exp (innerT β s X) * (Real.log β / s) + 2 := by
  filter_upwards [rgrid_param_facts hβ hs] with X hf
  obtain ⟨hX1, -, hL, hlog, -⟩ := hf
  have hX0 : 0 < X := by linarith
  rw [Real.log_mul (by norm_num) hX0.ne', hlog, hL]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have e : Real.exp (innerT β s X) * Real.log β / s =
      Real.exp (innerT β s X) * (Real.log β / s) := by ring
  rw [e]
  linarith

/-- `H^a(1 + log 2X)^a ≤ X^b` for large `X`, for every `a ∈ ℕ` and `b > 0`. -/
theorem rmom_ev_HX (hβ : 1 < β) (hs : 1 ≤ s) (a : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, innerH β s X ^ a * (1 + Real.log (2 * X)) ^ a ≤ X ^ b := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set κ : ℝ := Real.log β / s with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  -- `log(e^tκ + 2) ≤ t + log(κ + 2)` for `t ≥ 0`
  have hev := rmom_ev_exp ((a : ℝ) * (Real.log β + 1 + |Real.log (κ + 2)|)) (b * κ) (by positivity) 5
  filter_upwards [rgrid_param_facts hβ hs, rmom_log_le hβ hs,
    (rgrid_tendsto_innerT hβ hs).eventually hev,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop 1)] with X hf hlg hlt ht1
  obtain ⟨hX1, ht0, hL, hlog, -, -, hu, -, -, -, -, hH⟩ := hf
  have hX0 : 0 < X := by linarith
  set t := innerT β s X with ht
  have hl0 : 0 < 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); linarith
  -- logarithms of both sides
  have hlhs : Real.log (innerH β s X ^ a * (1 + Real.log (2 * X)) ^ a) =
      a * ((innerU β s X : ℝ) * Real.log β) + a * Real.log (1 + Real.log (2 * X)) := by
    rw [Real.log_mul (by rw [hH]; positivity) (by positivity), Real.log_pow, Real.log_pow, hH,
      Real.log_exp]
  have hrhs : Real.log (X ^ b) = b * (Real.exp t * κ) := by
    rw [Real.log_rpow hX0, hlog, hL, hκ]; ring
  have hl2 : Real.log (1 + Real.log (2 * X)) ≤ t + |Real.log (κ + 2)| := by
    have h1 : Real.log (1 + Real.log (2 * X)) ≤ Real.log (Real.exp t * κ + 2) :=
      Real.log_le_log hl0 (by rw [← hκ] at hlg; exact hlg)
    have h2 : Real.exp t * κ + 2 ≤ Real.exp t * (κ + 2) := by
      have : 1 ≤ Real.exp t := Real.one_le_exp ht0
      nlinarith
    have h3 : Real.log (Real.exp t * κ + 2) ≤ Real.log (Real.exp t * (κ + 2)) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h3
    linarith [le_abs_self (Real.log (κ + 2))]
  have hu' : (innerU β s X : ℝ) ≤ t ^ 5 + 1 := hu
  have hkey : a * ((innerU β s X : ℝ) * Real.log β) + a * Real.log (1 + Real.log (2 * X)) ≤
      b * (Real.exp t * κ) := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h1 : (innerU β s X : ℝ) * Real.log β ≤ (t ^ 5 + 1) * Real.log β :=
      mul_le_mul_of_nonneg_right hu' hlβ.le
    have h5 : t ≤ t ^ 5 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have h2 : (t ^ 5 + 1) * Real.log β + (t + |Real.log (κ + 2)|) ≤
        (Real.log β + 1 + |Real.log (κ + 2)|) * (t ^ 5 + 1) := by
      have : 0 ≤ |Real.log (κ + 2)| := abs_nonneg _
      have : 1 ≤ t ^ 5 := one_le_pow₀ ht1
      nlinarith
    have h3 : a * ((innerU β s X : ℝ) * Real.log β) + a * Real.log (1 + Real.log (2 * X)) ≤
        a * ((Real.log β + 1 + |Real.log (κ + 2)|) * (t ^ 5 + 1)) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) ha0
    calc _ ≤ a * ((Real.log β + 1 + |Real.log (κ + 2)|) * (t ^ 5 + 1)) := h3
      _ = (a : ℝ) * (Real.log β + 1 + |Real.log (κ + 2)|) * (t ^ 5 + 1) := by ring
      _ ≤ b * κ * Real.exp t := hlt
      _ = _ := by ring
  rw [← Real.exp_log (show 0 < innerH β s X ^ a * (1 + Real.log (2 * X)) ^ a by
      rw [hH]; positivity), ← Real.exp_log (Real.rpow_pos_of_pos hX0 b), hlhs, hrhs]
  exact Real.exp_le_exp.2 hkey

/-- `1 + log 2X ≤ H^b` for large `X`, for every `b > 0`. -/
theorem rmom_ev_logH (hβ : 1 < β) (hs : 1 ≤ s) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, 1 + Real.log (2 * X) ≤ innerH β s X ^ b := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set κ : ℝ := Real.log β / s with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hev := rmom_ev_pow (1 + |Real.log (κ + 2)|) (b * Real.log β) (by positivity)
    (show 1 < 5 by norm_num)
  filter_upwards [rgrid_param_facts hβ hs, rmom_log_le hβ hs,
    (rgrid_tendsto_innerT hβ hs).eventually hev,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop 1)] with X hf hlg hlt ht1
  obtain ⟨hX1, ht0, hL, hlog, -, hu, -, -, -, -, -, hH⟩ := hf
  set t := innerT β s X with ht
  have hl0 : 0 < 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); linarith
  have hHb : innerH β s X ^ b = Real.exp (b * ((innerU β s X : ℝ) * Real.log β)) := by
    rw [hH, ← Real.exp_mul]; ring_nf
  rw [hHb, ← Real.exp_log hl0]
  refine Real.exp_le_exp.2 ?_
  have hl2 : Real.log (1 + Real.log (2 * X)) ≤ t + |Real.log (κ + 2)| := by
    have h1 : Real.log (1 + Real.log (2 * X)) ≤ Real.log (Real.exp t * κ + 2) :=
      Real.log_le_log hl0 (by rw [← hκ] at hlg; exact hlg)
    have h2 : Real.exp t * κ + 2 ≤ Real.exp t * (κ + 2) := by
      have : 1 ≤ Real.exp t := Real.one_le_exp ht0
      nlinarith
    have h3 : Real.log (Real.exp t * κ + 2) ≤ Real.log (Real.exp t * (κ + 2)) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h3
    linarith [le_abs_self (Real.log (κ + 2))]
  have hu' : t ^ 5 ≤ (innerU β s X : ℝ) := hu
  have h1 : b * Real.log β * t ^ 5 ≤ b * ((innerU β s X : ℝ) * Real.log β) := by
    have := mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ b * Real.log β)
    linarith
  have h2 : t + |Real.log (κ + 2)| ≤ (1 + |Real.log (κ + 2)|) * (t ^ 1 + 1) := by
    have : 0 ≤ |Real.log (κ + 2)| := abs_nonneg _
    rw [pow_one]
    nlinarith
  linarith

/-- `H^{−c} ≤ exp(−c log β · t⁵)` for `c ≥ 0` and large `X`. -/
theorem rmom_H_rpow_neg_le (hβ : 1 < β) (hs : 1 ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ X : ℝ in atTop,
      innerH β s X ^ (-c) ≤ Real.exp (-(c * Real.log β) * innerT β s X ^ 5) := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  filter_upwards [rgrid_param_facts hβ hs] with X hf
  obtain ⟨-, -, -, -, -, hu, -, -, -, -, -, hH⟩ := hf
  have hHc : innerH β s X ^ (-c) = Real.exp (-c * ((innerU β s X : ℝ) * Real.log β)) := by
    rw [hH, ← Real.exp_mul]; ring_nf
  rw [hHc]
  refine Real.exp_le_exp.2 ?_
  have : c * Real.log β * innerT β s X ^ 5 ≤ c * ((innerU β s X : ℝ) * Real.log β) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c * Real.log β)
    linarith
  linarith

end GelfondSarnak.LocalLaws
