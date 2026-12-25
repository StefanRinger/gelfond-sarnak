import GelfondSarnak.LocalLaws.RankInnerStatements

/-!
# The parameters of the inner comparison

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`: `t = log L`, `u = ⌈t⁵⌉`,
`w = ⌈t⁹⌉`, `h = ⌈L⌉`, `H = β^u`, `L = s log_β X`. All asymptotic claims of the section
("`log H = O(t⁵) = o(w)`", "all fixed powers of `log(2X)` are absorbed into the exponential
saving", "for large `L`") reduce to two elementary eventual inequalities in `t`:
`a(t⁵ + t + 1) ≤ ct⁹` and `a(t⁹ + t + 1) ≤ ce^t` (`rgrid_ev_poly`, `rgrid_ev_exp`), and to the
exact relations `L = e^t`, `log X = L log β/s`, `X^s = e^{L log β}` and the ceiling bounds
(`rgrid_param_facts`). `rgrid_tendsto_innerT`: `t → ∞` as `X → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Filter Topology

/-- `a(t⁵ + t + 1) ≤ ct⁹` for all large `t`. -/
theorem rgrid_ev_poly (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, a * (t ^ 5 + t + 1) ≤ c * t ^ 9 := by
  filter_upwards [eventually_ge_atTop (max 1 (3 * |a| / c))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 3 * |a| / c ≤ t := le_trans (le_max_right _ _) ht
  have h5 : t ≤ t ^ 5 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
  have h15 : 1 ≤ t ^ 5 := one_le_pow₀ ht1
  have hsum : t ^ 5 + t + 1 ≤ 3 * t ^ 5 := by linarith
  have hpos : 0 ≤ t ^ 5 + t + 1 := by positivity
  have h1 : a * (t ^ 5 + t + 1) ≤ |a| * (3 * t ^ 5) :=
    (le_abs_self a |>.trans_eq rfl |> fun h => mul_le_mul h hsum hpos (abs_nonneg a))
  have ht4 : t ≤ t ^ 4 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
  have h3 : 3 * |a| ≤ c * t ^ 4 := by
    rw [div_le_iff₀ hc] at ht2
    nlinarith
  have h9 : t ^ 9 = t ^ 4 * t ^ 5 := by ring
  rw [h9]
  have : 0 ≤ t ^ 5 := by positivity
  nlinarith

/-- `a(t⁹ + t + 1) ≤ ce^t` for all large `t`. -/
theorem rgrid_ev_exp (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, a * (t ^ 9 + t + 1) ≤ c * Real.exp t := by
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10
  have hε : (0 : ℝ) < c / (3 * |a| + 1) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (gt_mem_nhds hε)] with t ht1 hlt
  have h9 : t ≤ t ^ 9 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have h19 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
  have hsum : t ^ 9 + t + 1 ≤ 3 * t ^ 10 := by
    have : t ^ 9 ≤ t ^ 10 := pow_le_pow_right₀ ht1 (by norm_num)
    linarith
  have hpos : 0 ≤ t ^ 9 + t + 1 := by positivity
  have hexp := Real.exp_pos t
  have h10 : t ^ 10 ≤ c / (3 * |a| + 1) * Real.exp t := by
    have := hlt.le
    rw [Real.exp_neg] at this
    rwa [← div_eq_mul_inv, div_le_iff₀ hexp] at this
  have h1 : a * (t ^ 9 + t + 1) ≤ |a| * (3 * t ^ 10) :=
    mul_le_mul (le_abs_self a) hsum hpos (abs_nonneg a)
  have h2 : |a| * (3 * t ^ 10) ≤ (3 * |a| + 1) * (c / (3 * |a| + 1) * Real.exp t) := by
    have : |a| * (3 * t ^ 10) ≤ (3 * |a| + 1) * t ^ 10 := by
      have : 0 ≤ t ^ 10 := by positivity
      nlinarith [abs_nonneg a]
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left h10 (by positivity)
  have h3 : (3 * |a| + 1) * (c / (3 * |a| + 1) * Real.exp t) = c * Real.exp t := by
    field_simp
  linarith

/-- `t = log(s log_β X) → ∞` as `X → ∞`. -/
theorem rgrid_tendsto_innerT {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (innerT β s) atTop atTop := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : Tendsto (fun X => plawL β s X) atTop atTop := by
    unfold plawL
    exact (Real.tendsto_logb_atTop hβ).const_mul_atTop hs0
  exact Real.tendsto_log_atTop.comp h1

/-- The exact relations between `X`, `L`, `t`, `u`, `w`, `h` and `H` for large `X`. -/
theorem rgrid_param_facts {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ X : ℝ in atTop,
      1 < X ∧ 0 ≤ innerT β s X ∧
      plawL β s X = Real.exp (innerT β s X) ∧
      Real.log X = plawL β s X * Real.log β / s ∧
      X ^ s = Real.exp (plawL β s X * Real.log β) ∧
      innerT β s X ^ 5 ≤ innerU β s X ∧ (innerU β s X : ℝ) ≤ innerT β s X ^ 5 + 1 ∧
      innerT β s X ^ 9 ≤ innerW β s X ∧ (innerW β s X : ℝ) ≤ innerT β s X ^ 9 + 1 ∧
      plawL β s X ≤ innerLen β s X ∧ (innerLen β s X : ℝ) ≤ plawL β s X + 1 ∧
      innerH β s X = Real.exp (innerU β s X * Real.log β) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop 0)] with X hX ht
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hL : plawL β s X = s * (Real.log X / Real.log β) := by
    unfold plawL Real.logb; rfl
  have hLpos : 0 < plawL β s X := by rw [hL]; positivity
  have hLexp : plawL β s X = Real.exp (innerT β s X) := by
    unfold innerT; rw [Real.exp_log hLpos]
  have hlog : Real.log X = plawL β s X * Real.log β / s := by
    rw [hL]; field_simp
  refine ⟨hX, ht, hLexp, hlog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos hXpos, hlog]
    congr 1; field_simp
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one hLpos.le).le
  · unfold innerH
    rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < β) _), Real.log_pow]

end GelfondSarnak.LocalLaws
