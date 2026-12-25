import GelfondSarnak.LocalLaws.RankGridParam

/-!
# Eventual inequalities for the digit readout

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`: "`log H = O(t⁵) = o(w)`" and
"for large `L`". Consequences of `rgrid_param_facts`, `rgrid_ev_poly`, `rgrid_ev_exp`:

* `rgrid_ev_uw`: `Mu ≤ w` for every fixed `M ≥ 0`;
* `rgrid_ev_u_ge`: `u ≥ n` for every fixed `n`;
* `rgrid_ev_H_ge`: `H ≥ M` for every fixed `M`;
* `rgrid_ev_X`: `C·H·log X ≤ X` for every fixed `C` (the `O(log X/X)` cost of the finitely many
  `n` with `P(n) + b < 0` is `O(H^{−1})`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Filter Topology

/-- `Mu ≤ w` for large `X`. -/
theorem rgrid_ev_uw {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ X : ℝ in atTop, M * innerU β s X ≤ innerW β s X := by
  have hev := (rgrid_param_facts hβ hs).and ((rgrid_tendsto_innerT hβ hs).eventually
    (rgrid_ev_poly M 1 one_pos))
  filter_upwards [hev] with X hX
  obtain ⟨⟨-, ht0, -, -, -, -, hu2, hw1, -⟩, hp⟩ := hX
  have h1 : M * (innerU β s X : ℝ) ≤ M * (innerT β s X ^ 5 + innerT β s X + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hM
  linarith

/-- `u ≥ n` for large `X`. -/
theorem rgrid_ev_u_ge {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, n ≤ innerU β s X := by
  have hev := (rgrid_param_facts hβ hs).and ((rgrid_tendsto_innerT hβ hs).eventually
    (eventually_ge_atTop (max 1 (n : ℝ))))
  filter_upwards [hev] with X hX
  obtain ⟨⟨-, -, -, -, -, hu1, -⟩, ht⟩ := hX
  have ht1 : 1 ≤ innerT β s X := le_trans (le_max_left _ _) ht
  have htn : (n : ℝ) ≤ innerT β s X := le_trans (le_max_right _ _) ht
  have h5 : innerT β s X ≤ innerT β s X ^ 5 := by
    calc innerT β s X = innerT β s X ^ 1 := (pow_one _).symm
      _ ≤ innerT β s X ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
  have : (n : ℝ) ≤ innerU β s X := by linarith
  exact_mod_cast this

/-- `H = β^u ≥ M` for large `X`. -/
theorem rgrid_ev_H_ge {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) (M : ℝ) :
    ∀ᶠ X : ℝ in atTop, M ≤ innerH β s X := by
  filter_upwards [rgrid_ev_u_ge hβ hs ⌈M / (β - 1)⌉₊] with X hX
  have hb : 0 < β - 1 := by linarith
  have h1 : M / (β - 1) ≤ innerU β s X :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hX)
  have h2 : 1 + (innerU β s X : ℝ) * (β - 1) ≤ β ^ innerU β s X := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ β - 1 by linarith) (innerU β s X)
    simpa using this
  have h3 : M ≤ (innerU β s X : ℝ) * (β - 1) := by rwa [div_le_iff₀ hb] at h1
  unfold innerH
  linarith

/-- `C·H·log X ≤ X` for large `X`. -/
theorem rgrid_ev_X {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * innerH β s X * Real.log X ≤ X := by
  set lb := Real.log β with hlb
  have hlb0 : 0 < lb := Real.log_pos hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set a : ℝ := lb + |Real.log C'| + |Real.log (lb / s)| + 1 with ha
  have hev := (rgrid_param_facts hβ hs).and ((rgrid_tendsto_innerT hβ hs).eventually
    ((rgrid_ev_exp a (lb / s) (by positivity)).and (eventually_ge_atTop (1 : ℝ))))
  filter_upwards [hev] with X hX
  obtain ⟨⟨hX1, ht0, hLe, hlogX, -, -, hu2, -, -, -, -, hH⟩, hexp, ht1⟩ := hX
  simp only [← hlb] at hlogX hH
  set t := innerT β s X
  set U : ℝ := (innerU β s X : ℝ)
  have hX0 : 0 < X := by linarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  have hH0 : 0 < innerH β s X := by rw [hH]; exact Real.exp_pos _
  have h1 : C * innerH β s X * Real.log X ≤ C' * innerH β s X * Real.log X := by
    have := mul_le_mul_of_nonneg_right (le_max_left C 1) (mul_nonneg hH0.le hlogX0)
    linarith
  refine h1.trans ?_
  have hlogX' : Real.log X = Real.exp t * (lb / s) := by
    rw [hlogX, hLe]; ring
  have hC'0 : 0 < C' := by linarith
  have hls : 0 < lb / s := by positivity
  have h2 : C' * innerH β s X * Real.log X =
      Real.exp (Real.log C' + U * lb + t + Real.log (lb / s)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hC'0, Real.exp_log hls, hH,
      hlogX']
    ring
  rw [h2, ← Real.exp_log hX0, hlogX']
  refine Real.exp_le_exp.mpr ?_
  have h9 : 0 ≤ t ^ 9 := by positivity
  have hU : U * lb ≤ lb * (t ^ 9 + t + 1) := by
    have h5 : t ^ 5 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have : U ≤ t ^ 9 + t + 1 := by linarith
    nlinarith
  have hb1 : Real.log C' ≤ |Real.log C'| * (t ^ 9 + t + 1) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have hb2 : Real.log (lb / s) ≤ |Real.log (lb / s)| * (t ^ 9 + t + 1) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have hb3 : t ≤ 1 * (t ^ 9 + t + 1) := by linarith
  have hexp' : a * (t ^ 9 + t + 1) ≤ lb / s * Real.exp t := hexp
  have hsplit : a * (t ^ 9 + t + 1) = lb * (t ^ 9 + t + 1) + |Real.log C'| * (t ^ 9 + t + 1) +
      |Real.log (lb / s)| * (t ^ 9 + t + 1) + 1 * (t ^ 9 + t + 1) := by rw [ha]; ring
  have : Real.exp t * (lb / s) = lb / s * Real.exp t := by ring
  linarith

end GelfondSarnak.LocalLaws
