import GelfondSarnak.LocalLaws.MixedSparseBCount

/-!
# Mixed laws: the asymptotics of the final count in Lemma `cllt:sparse`

Paper, proof of Lemma `cllt:sparse` (`appendices/pisot-laws.tex`): "If `t < t₀` the set is empty.
Otherwise the exponent of `L` is at most `t/2 − t₀/3` for sufficiently large `L`. The logarithm
of the prefactor is `O_{C₀}((log L) log log L)`, proving the lemma."

Here `ℓ = log L`, `u = log ℓ`, `t₀ = ⌊c' ℓ / u⌋` with `c' = δ₀/(100(κ + 1))`; the final constant
is `c = c'/8`. The bound proved is
`t! (t + 1) Q^{t − t₀} A₂ AΔ^{t₀ − 1} ≤ L^{t/2} exp(−c ℓ²/u)` for
`Q ≤ e^{ℓ/2 + 14u}`, `A₂ ≤ e^{ℓ + 11u}`, `AΔ ≤ e^{ℓ/8}` and `t ≤ C₀ ℓ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open scoped BigOperators
open Filter Asymptotics

namespace SparseB

/-! ## Eventual comparisons -/

/-- `K x^s ≤ exp(b x)` eventually, `b > 0`. -/
theorem ev_mul_rpow_le_exp (K s b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, K * x ^ s ≤ Real.exp (b * x) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop s hb).bound
    (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxs, abs_of_pos (Real.exp_pos _)] at hx
  have hK1 : |K| / (|K| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc K * x ^ s ≤ |K| * x ^ s := mul_le_mul_of_nonneg_right (le_abs_self K) hxs
    _ ≤ |K| * (1 / (|K| + 1) * Real.exp (b * x)) := mul_le_mul_of_nonneg_left hx (abs_nonneg K)
    _ = |K| / (|K| + 1) * Real.exp (b * x) := by ring
    _ ≤ 1 * Real.exp (b * x) := mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
    _ = Real.exp (b * x) := one_mul _

theorem ev_const_le_exp (K b : ℝ) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, K ≤ Real.exp (b * x) := by
  filter_upwards [ev_mul_rpow_le_exp K 0 b hb] with x hx
  simpa using hx

theorem ev_log_sq_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ ε * x := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).bound hε
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_pos (by linarith : (0 : ℝ) < x),
    abs_of_nonneg (Real.rpow_nonneg hl.le _), Real.rpow_two] at hx
  exact hx

theorem ev_log_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x := by
  have h := Real.isLittleO_log_id_atTop.bound hε
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hx1), id,
    abs_of_pos (by linarith : (0 : ℝ) < x)] at hx
  exact hx

/-! ## The constants -/

/-- `a = 1/log φ + 1/log q`: the two arithmetic grids of heights. -/
def gridA (q : ℕ) : ℝ := 1 / Real.log mixedPhi + 1 / Real.log q

/-- `B₁ = 2 (6a + 2)(a + 2)`, the constant in `Q = B₁ e^{ℓ/2} ℓ^{13}`. -/
def gridB (q : ℕ) : ℝ := 2 * (6 * gridA q + 2) * (gridA q + 2)

theorem gridA_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gridA q := by
  unfold gridA
  have := log_phi_pos
  have := log_q_pos hq
  positivity

/-- The conditions on `ℓ = log L` used in the proof; all hold for large `ℓ`. -/
def AsympOK (q : ℕ) (δ₀ C κ C₀ c' ℓ : ℝ) : Prop :=
  Real.exp 1 ≤ ℓ ∧ C₀ + 1 ≤ ℓ ∧ gridA q + 2 ≤ ℓ ∧ gridB q ≤ ℓ ∧ 4 + C ≤ ℓ ∧
  16 * ℓ ^ (3 : ℝ) ≤ Real.exp (δ₀ * ℓ) ∧ 16 ≤ Real.exp (δ₀ * ℓ) ∧
  4 * C * ℓ ^ (κ + 3) ≤ Real.exp (99 / 100 * δ₀ * ℓ) ∧
  (gridA q + 2) * ℓ ^ (13 : ℝ) ≤ Real.exp (1 / 16 * ℓ) ∧
  Real.log ℓ ≤ c' * ℓ ∧
  Real.log ℓ ^ 2 ≤ c' / (4 * (16 * C₀ + 15)) * ℓ

theorem asympOK_eventually (q : ℕ) (δ₀ C κ C₀ c' : ℝ) (hδ₀ : 0 < δ₀) (hC₀ : 0 < C₀)
    (hc' : 0 < c') : ∀ᶠ ℓ : ℝ in atTop, AsympOK q δ₀ C κ C₀ c' ℓ := by
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (C₀ + 1),
    eventually_ge_atTop (gridA q + 2), eventually_ge_atTop (gridB q),
    eventually_ge_atTop (4 + C), ev_mul_rpow_le_exp 16 3 δ₀ hδ₀, ev_const_le_exp 16 δ₀ hδ₀,
    ev_mul_rpow_le_exp (4 * C) (κ + 3) (99 / 100 * δ₀) (by positivity),
    ev_mul_rpow_le_exp (gridA q + 2) 13 (1 / 16) (by norm_num), ev_log_le c' hc',
    ev_log_sq_le (c' / (4 * (16 * C₀ + 15))) (by positivity)] with ℓ h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## The final inequality -/

theorem exp_log_pow {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) : ℓ ^ n = Real.exp (n * Real.log ℓ) := by
  rw [Real.exp_nat_mul, Real.exp_log hℓ]

/-- The final count. -/
theorem final_ineq (q : ℕ) (δ₀ C κ C₀ c' : ℝ) (hC₀ : 0 < C₀) (hc' : 0 < c')
    (L : ℝ) (hL0 : 0 < L) (hok : AsympOK q δ₀ C κ C₀ c' (Real.log L))
    (t : ℕ) (htC : (t : ℝ) ≤ C₀ * Real.log L) (t₀ : ℕ)
    (ht₀ : t₀ = ⌊c' * Real.log L / Real.log (Real.log L)⌋₊) (hle : t₀ ≤ t)
    (Q A₂ AΔ : ℝ) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (Real.log L / 2 + 14 * Real.log (Real.log L)))
    (hA₂0 : 0 ≤ A₂) (hA₂ : A₂ ≤ Real.exp (Real.log L + 11 * Real.log (Real.log L)))
    (hAΔ0 : 0 ≤ AΔ) (hAΔ : AΔ ≤ Real.exp (Real.log L / 8)) :
    (t.factorial : ℝ) * ((t + 1 : ℝ) * (Q ^ (t - t₀) * (A₂ * AΔ ^ (t₀ - 1)))) ≤
      L ^ ((t : ℝ) / 2) *
        Real.exp (-(c' / 8 * Real.log L ^ 2 / Real.log (Real.log L))) := by
  obtain ⟨h1, h2, -, -, -, -, -, -, -, -, h11⟩ := hok
  set ℓ := Real.log L with hℓdef
  set u := Real.log ℓ with hudef
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hu1 : 1 ≤ u := by
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hu0 : 0 < u := by linarith
  have hC₀ℓ : C₀ ≤ ℓ := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- the factors
  have hF1 : (t.factorial : ℝ) ≤ Real.exp (t * (2 * u)) := by
    have hfac : (t.factorial : ℝ) ≤ (t : ℝ) ^ t := by exact_mod_cast Nat.factorial_le_pow t
    have htℓ : (t : ℝ) ≤ ℓ ^ 2 := by
      calc (t : ℝ) ≤ C₀ * ℓ := htC
        _ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hC₀ℓ hℓ0.le
        _ = ℓ ^ 2 := by ring
    calc (t.factorial : ℝ) ≤ (t : ℝ) ^ t := hfac
      _ ≤ (ℓ ^ 2) ^ t := pow_le_pow_left₀ ht0 htℓ t
      _ = Real.exp (t * (2 * u)) := by
          rw [← pow_mul, exp_log_pow hℓ0, ← hudef]
          congr 1
          push_cast
          ring
  have hF2 : (t + 1 : ℝ) ≤ Real.exp (2 * u) := by
    have : (t + 1 : ℝ) ≤ ℓ ^ 2 := by
      calc (t + 1 : ℝ) ≤ C₀ * ℓ + ℓ := by linarith
        _ = (C₀ + 1) * ℓ := by ring
        _ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right h2 hℓ0.le
        _ = ℓ ^ 2 := by ring
    rw [show (2 : ℝ) * u = ((2 : ℕ) : ℝ) * u by norm_num, ← exp_log_pow hℓ0]
    exact this
  have hF3 : Q ^ (t - t₀) ≤ Real.exp (((t : ℝ) - t₀) * (ℓ / 2 + 14 * u)) := by
    calc Q ^ (t - t₀) ≤ Real.exp (ℓ / 2 + 14 * u) ^ (t - t₀) := pow_le_pow_left₀ hQ0 hQ _
      _ = Real.exp (((t : ℝ) - t₀) * (ℓ / 2 + 14 * u)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub hle]
  have hF5 : AΔ ^ (t₀ - 1) ≤ Real.exp (t₀ * (ℓ / 8)) := by
    have hb1 : 1 ≤ Real.exp (ℓ / 8) := Real.one_le_exp (by linarith)
    calc AΔ ^ (t₀ - 1) ≤ Real.exp (ℓ / 8) ^ (t₀ - 1) := pow_le_pow_left₀ hAΔ0 hAΔ _
      _ ≤ Real.exp (ℓ / 8) ^ t₀ := pow_le_pow_right₀ hb1 (by omega)
      _ = Real.exp (t₀ * (ℓ / 8)) := by rw [← Real.exp_nat_mul]
  have hprod : (t.factorial : ℝ) * ((t + 1 : ℝ) * (Q ^ (t - t₀) * (A₂ * AΔ ^ (t₀ - 1)))) ≤
      Real.exp (t * (2 * u)) * (Real.exp (2 * u) *
        (Real.exp (((t : ℝ) - t₀) * (ℓ / 2 + 14 * u)) *
          (Real.exp (ℓ + 11 * u) * Real.exp (t₀ * (ℓ / 8))))) := by
    gcongr
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.rpow_def_of_pos hL0, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the exponents
  set y := c' * ℓ / u with hy
  have hfl : y < t₀ + 1 := by rw [ht₀]; exact Nat.lt_floor_add_one _
  have hyℓ : c' / 8 * ℓ ^ 2 / u = y * ℓ / 8 := by rw [hy]; field_simp
  rw [hyℓ]
  have hkey : (16 * C₀ + 15) * (u * ℓ) ≤ y * ℓ / 4 := by
    have h11' : (16 * C₀ + 15) * u ^ 2 ≤ c' * ℓ / 4 := by
      have := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ 16 * C₀ + 15 by linarith)
      calc (16 * C₀ + 15) * u ^ 2 ≤ (16 * C₀ + 15) * (c' / (4 * (16 * C₀ + 15)) * ℓ) := this
        _ = c' * ℓ / 4 := by field_simp
    have : y * ℓ / 4 = c' * ℓ / 4 * (ℓ / u) := by rw [hy]; field_simp
    rw [this]
    calc (16 * C₀ + 15) * (u * ℓ) = (16 * C₀ + 15) * u ^ 2 * (ℓ / u) := by field_simp
      _ ≤ c' * ℓ / 4 * (ℓ / u) := mul_le_mul_of_nonneg_right h11' (by positivity)
  have htu : (t : ℝ) * u ≤ C₀ * (u * ℓ) := by
    have := mul_le_mul_of_nonneg_right htC hu0.le
    linarith
  have hu13 : u ≤ u * ℓ := le_mul_of_one_le_right hu0.le hℓ1
  have hℓu : ℓ ≤ u * ℓ := le_mul_of_one_le_left hℓ0.le hu1
  have hflℓ : (y - 1) * ℓ ≤ t₀ * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
  have ht₀u : (0 : ℝ) ≤ t₀ * u := by positivity
  have huℓ : (0 : ℝ) ≤ u * ℓ := by positivity
  linarith

end SparseB

end GelfondSarnak.LocalLaws
