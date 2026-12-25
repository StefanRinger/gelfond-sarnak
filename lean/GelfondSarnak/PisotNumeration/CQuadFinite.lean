import GelfondSarnak.PisotNumeration.CQuadBasic
import GelfondSarnak.PisotNumeration.CQuadRem

/-!
# Lemma `c:quadratic-finiteness`: finite greedy expansions of nonnegative integers

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`, first paragraph of the proof:
"Normalize `t` [...] so that `x = u + vβ ∈ [0, 1)`. A greedy step sends `x` to
`βx − ⌊βx⌋`, whose coefficient of `β` is `v_new = u + av = x + γv`." For `σ = −1` the absolute
value of the coefficient strictly decreases in at most two steps unless it is zero (then
`x = 0`); for `σ = 1` and `x' ≥ 0` the coefficient is `≤ 0` and increases to `0`.

* `cquad_step`: the greedy step on `x = u + wβ`;
* `cquad_orbit_zero_pos`, `cquad_orbit_zero_neg`: the orbit reaches `0`;
* `cquad_finite`: every integer `v ≥ 0` has a finite greedy expansion in either norm: its
  remainders `r_l(v)` vanish for all `l ≤ −m`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial

namespace CQuadData

variable (q : CQuadData)

/-- The greedy step on `x = u + wβ`: `T(x) = (−σw − ⌊βx⌋) + (u + aw)β`, and the new coefficient
is `u + aw = x + γw`. -/
theorem cquad_step (u w : ℤ) :
    betaMap q.β ((u : ℝ) + w * q.β) =
      (((-q.σ * w - ⌊q.β * ((u : ℝ) + w * q.β)⌋ : ℤ) : ℝ)) + ((u + q.a * w : ℤ) : ℝ) * q.β ∧
    (((u + q.a * w : ℤ) : ℝ)) = ((u : ℝ) + w * q.β) + w * q.γ := by
  have hsq := q.sq_eq
  constructor
  · unfold betaMap
    push_cast
    have : q.β * ((u : ℝ) + w * q.β) = u * q.β + w * q.β ^ 2 := by ring
    rw [this, hsq]; ring
  · unfold γ; push_cast; ring

theorem cq_iterate_zero (β : ℝ) (m : ℕ) : (betaMap β)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, cq_betaMap_zero]

/-- Positive norm: from `x = u + wβ ∈ [0, 1)` with `w ≤ 0` the orbit reaches `0`. -/
theorem cquad_orbit_zero_pos (h : q.σ = 1) :
    ∀ n : ℕ, ∀ u w : ℤ, w ≤ 0 → -w ≤ n → 0 ≤ (u : ℝ) + w * q.β → (u : ℝ) + w * q.β < 1 →
      ∃ m : ℕ, (betaMap q.β)^[m] ((u : ℝ) + w * q.β) = 0 := by
  obtain ⟨-, -, -, hg0, hg1, -⟩ := q.pos_range h
  intro n
  induction n with
  | zero =>
    intro u w hw hn h0 h1
    have hw0 : w = 0 := by omega
    subst hw0
    have hu0 : (0 : ℤ) ≤ u := by
      have : (0 : ℝ) ≤ u := by simpa using h0
      exact_mod_cast this
    have hu1 : u < 1 := by
      have : (u : ℝ) < 1 := by simpa using h1
      exact_mod_cast this
    have : u = 0 := by omega
    exact ⟨0, by subst this; simp⟩
  | succ n ih =>
    intro u w hw hn h0 h1
    rcases eq_or_lt_of_le hw with hw0 | hw0
    · exact ih u w hw (by omega) h0 h1
    · obtain ⟨hT, hw'⟩ := q.cquad_step u w
      have hwr : (w : ℝ) < 0 := by exact_mod_cast hw0
      have hlow : (w : ℝ) < ((u + q.a * w : ℤ) : ℝ) := by
        rw [hw']; nlinarith
      have hup : ((u + q.a * w : ℤ) : ℝ) < 1 := by
        rw [hw']; nlinarith
      have hlow' : w < u + q.a * w := by exact_mod_cast hlow
      have hup' : u + q.a * w < 1 := by exact_mod_cast hup
      have hmem : 0 ≤ betaMap q.β ((u : ℝ) + w * q.β) ∧ betaMap q.β ((u : ℝ) + w * q.β) < 1 :=
        ⟨betaMap_nonneg _ _, betaMap_lt_one _ _⟩
      rw [hT] at hmem
      obtain ⟨m, hm⟩ := ih _ _ (by omega) (by omega) hmem.1 hmem.2
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hT]
      exact hm

/-- Negative norm: from any `x = u + wβ ∈ [0, 1)` the orbit reaches `0` (the measure
`2|w| + [w < 0]` decreases). -/
theorem cquad_orbit_zero_neg (h : q.σ = -1) :
    ∀ n : ℕ, ∀ u w : ℤ, 2 * |w| + (if w < 0 then 1 else 0) ≤ n →
      0 ≤ (u : ℝ) + w * q.β → (u : ℝ) + w * q.β < 1 →
      ∃ m : ℕ, (betaMap q.β)^[m] ((u : ℝ) + w * q.β) = 0 := by
  obtain ⟨-, -, -, hg0, hg1⟩ := q.neg_range h
  intro n
  induction n with
  | zero =>
    intro u w hn h0 h1
    have habs := abs_nonneg w
    have hw0 : w = 0 := by
      have : |w| = 0 := by split_ifs at hn <;> push_cast at hn <;> omega
      exact abs_eq_zero.1 this
    subst hw0
    have hu0 : (0 : ℤ) ≤ u := by
      have : (0 : ℝ) ≤ u := by simpa using h0
      exact_mod_cast this
    have hu1 : u < 1 := by
      have : (u : ℝ) < 1 := by simpa using h1
      exact_mod_cast this
    have : u = 0 := by omega
    exact ⟨0, by subst this; simp⟩
  | succ n ih =>
    intro u w hn h0 h1
    rcases lt_trichotomy w 0 with hw | hw | hw
    · obtain ⟨hT, hw'⟩ := q.cquad_step u w
      have hwr : (w : ℝ) < 0 := by exact_mod_cast hw
      have hlow : (0 : ℝ) < ((u + q.a * w : ℤ) : ℝ) := by rw [hw']; nlinarith
      have hup : ((u + q.a * w : ℤ) : ℝ) < 1 - w := by rw [hw']; nlinarith
      have hlow' : 0 < u + q.a * w := by exact_mod_cast hlow
      have hup' : u + q.a * w < 1 - w := by exact_mod_cast hup
      have hmem : 0 ≤ betaMap q.β ((u : ℝ) + w * q.β) ∧ betaMap q.β ((u : ℝ) + w * q.β) < 1 :=
        ⟨betaMap_nonneg _ _, betaMap_lt_one _ _⟩
      rw [hT] at hmem
      obtain ⟨m, hm⟩ := ih _ _ (by
        rw [if_neg (by omega), abs_of_pos hlow']
        rw [if_pos hw, abs_of_neg hw] at hn
        omega) hmem.1 hmem.2
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hT]
      exact hm
    · subst hw
      have hu0 : (0 : ℤ) ≤ u := by
        have : (0 : ℝ) ≤ u := by simpa using h0
        exact_mod_cast this
      have hu1 : u < 1 := by
        have : (u : ℝ) < 1 := by simpa using h1
        exact_mod_cast this
      have : u = 0 := by omega
      exact ⟨0, by subst this; simp⟩
    · obtain ⟨hT, hw'⟩ := q.cquad_step u w
      have hwr : (0 : ℝ) < w := by exact_mod_cast hw
      have hlow : (-w : ℝ) < ((u + q.a * w : ℤ) : ℝ) := by rw [hw']; nlinarith
      have hup : ((u + q.a * w : ℤ) : ℝ) < 1 := by rw [hw']; nlinarith
      have hlow' : -w < u + q.a * w := by exact_mod_cast hlow
      have hup' : u + q.a * w < 1 := by exact_mod_cast hup
      have hmem : 0 ≤ betaMap q.β ((u : ℝ) + w * q.β) ∧ betaMap q.β ((u : ℝ) + w * q.β) < 1 :=
        ⟨betaMap_nonneg _ _, betaMap_lt_one _ _⟩
      rw [hT] at hmem
      obtain ⟨m, hm⟩ := ih _ _ (by
        rw [if_neg (by omega), abs_of_pos hw] at hn
        have habs : |u + q.a * w| ≤ w - 1 := by rw [abs_le]; constructor <;> omega
        split_ifs <;> omega) hmem.1 hmem.2
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hT]
      exact hm

/-- `1/β^t = p(β)` with conjugate `p(γ) = (σβ)^t`, `p = (σ(a − X))^t`. -/
theorem inv_pow_poly (t : ℕ) :
    aeval q.β ((C q.σ * (C q.a - X)) ^ t) = 1 / q.β ^ t ∧
      aeval q.γ ((C q.σ * (C q.a - X)) ^ t) = (q.σ * q.β) ^ t := by
  have hb0 := q.beta_pos
  have h1 : (q.σ : ℝ) * (q.a - q.β) = 1 / q.β := by
    have hm := q.mul_eq
    have hs : (q.σ : ℝ) * q.σ = 1 := by
      rcases q.hσ with h | h <;> rw [h] <;> norm_num
    unfold γ at hm
    rw [eq_div_iff hb0.ne']
    calc (q.σ : ℝ) * (q.a - q.β) * q.β = q.σ * (q.β * (q.a - q.β)) := by ring
      _ = q.σ * q.σ := by rw [hm]
      _ = 1 := hs
  have h2 : (q.σ : ℝ) * (q.a - q.γ) = q.σ * q.β := by
    have := q.sum_eq; rw [show (q.a : ℝ) - q.γ = q.β by linarith]
  have e1 : aeval q.β ((C q.σ * (C q.a - X)) ^ t) = ((q.σ : ℝ) * (q.a - q.β)) ^ t := by simp
  have e2 : aeval q.γ ((C q.σ * (C q.a - X)) ^ t) = ((q.σ : ℝ) * (q.a - q.γ)) ^ t := by simp
  rw [e1, e2, h1, h2, one_div_pow]
  exact ⟨rfl, rfl⟩

/-- Paper: c:quadratic-finiteness. Every integer `v ≥ 0` has a finite greedy expansion (in
either norm): `r_l(v) = 0` for all `l ≤ −m`. -/
theorem cquad_finite (v : ℕ) : ∃ m : ℕ, ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β v l = 0 := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set t := topPlace q.β (v : ℝ) with ht
  -- the normalized element `v/β^t = u + wβ`
  obtain ⟨u, w, hu, hu'⟩ := q.pair (C (v : ℤ) * (C q.σ * (C q.a - X)) ^ t)
  obtain ⟨hp1, hp2⟩ := q.inv_pow_poly t
  rw [map_mul, hp1] at hu
  rw [map_mul, hp2] at hu'
  simp only [map_natCast] at hu hu'
  have hx : (v : ℝ) / q.β ^ t = u + w * q.β := by rw [← hu]; ring
  have hx0 : 0 ≤ (u : ℝ) + w * q.β := by rw [← hx]; positivity
  have hx1 : (u : ℝ) + w * q.β < 1 := by
    rw [← hx, div_lt_one (pow_pos hb0 _)]; exact lt_pow_topPlace hβ _
  -- the orbit reaches zero
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (betaMap q.β)^[m] ((u : ℝ) + w * q.β) = 0 := by
    rcases q.hσ with h | h
    · obtain ⟨-, -, -, hg0, hg1, -⟩ := q.pos_range h
      have hconj : (0 : ℝ) ≤ u + w * q.γ := by
        rw [← hu', h]; push_cast; rw [one_mul]; positivity
      have hw : w ≤ 0 := by
        have hd : 1 < q.β - q.γ := by
          obtain ⟨ha3, hb1, -, -, -, hg2⟩ := q.pos_range h
          have : (3 : ℝ) ≤ q.a := by exact_mod_cast ha3
          linarith
        have : (w : ℝ) * (q.β - q.γ) < 1 := by nlinarith
        have : (w : ℝ) < 1 := by
          by_contra hc; push Not at hc; nlinarith
        have : w < 1 := by exact_mod_cast this
        omega
      exact q.cquad_orbit_zero_pos h (-w).toNat u w hw (by omega) hx0 hx1
    · exact q.cquad_orbit_zero_neg h (2 * |w| + (if w < 0 then 1 else 0)).toNat u w
        (Int.self_le_toNat _) hx0 hx1
  refine ⟨m, fun l hl => ?_⟩
  have hz : ∀ k : ℕ, cqRem q.β v ((t : ℤ) - (m + k : ℕ)) = 0 := by
    intro k
    rw [cqRem_iter hβ hv0 t le_rfl, Nat.add_comm, Function.iterate_add_apply, hx, hm,
      cq_iterate_zero]
  have := hz (t - m - l).toNat
  rwa [show (t : ℤ) - ((m + (t - m - l).toNat : ℕ) : ℤ) = l by
    have : (0 : ℤ) ≤ t := Nat.cast_nonneg t
    push_cast; omega] at this

end CQuadData

end GelfondSarnak.PisotNumeration
