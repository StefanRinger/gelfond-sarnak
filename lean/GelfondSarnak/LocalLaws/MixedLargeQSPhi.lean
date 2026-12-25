import GelfondSarnak.LocalLaws.MixedLargeLocalZ

/-!
# The Zeckendorf frequency is `φ − 1`

Paper, Appendix `pisot-laws.tex`, Section `cllt:fibonacci-interface`: the Zeckendorf system is
the Ostrowski system of `α = 1/φ = [0; 1, 1, 1, …]`. Here `mixedZeckA_alpha`:
`alpha mixedZeckA = φ − 1` (`= 1/φ`). Hence `φ v ≡ α v (mod 1)` for integers `v`, which
connects the circle coordinate `φ v` of case Q (`cllt:mixed-translation`) with the Ostrowski
coordinate `α v` of `COst`.

Proof: `s_j = t_j − x^{j+1}` (`x = φ − 1`, `x² + x = 1`) satisfies the recursion
`s_{j+2} = s_j − s_{j+1}` of `t_j` with `s_{−1} = 0`, hence `s_j = (−1)^j F_{j+1} s_0`; since
`|s_j| ≤ 2` and `F_{j+1} → ∞`, `s_0 = α − x = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- `x = φ − 1` satisfies `x² + x = 1`, `0 < x < 1`. -/
theorem mixedQ_phi_facts :
    (mixedPhi - 1) ^ 2 + (mixedPhi - 1) = 1 ∧ 0 < mixedPhi - 1 ∧ mixedPhi - 1 < 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold mixedPhi
  refine ⟨by nlinarith, by linarith, by linarith⟩

/-- `n ≤ F_{n+1}`. -/
theorem mixedQ_le_fib (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, Nat.fib_add_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := Nat.fib_pos.mpr hn
      omega

/-- Paper: `cllt:fibonacci-interface`. The Ostrowski number of `a ≡ 1` is `φ − 1 = 1/φ`. -/
theorem mixedZeckA_alpha : alpha mixedZeckA = mixedPhi - 1 := by
  obtain ⟨hx2, hx0, hx1⟩ := mixedQ_phi_facts
  set x := mixedPhi - 1 with hx
  set a := mixedZeckA with ha
  have hb : Bounded a 1 := mixedZeckA_bounded
  set s : ℕ → ℝ := fun j => t a j - x ^ (j + 1) with hs
  -- the recursion of `t`
  have hrec : ∀ j, tPrev a j = t a j + t a (j + 1) := by
    intro j
    have := cost_t_rec (a := a) j
    simpa [ha, mixedZeckA] using this
  have h0 : tPrev a 0 = 1 := rfl
  have ht0 : t a 0 = alpha a := cost_alpha_eq_t0
  -- `s_j = (-1)^j F_{j+1} s_0`
  have key : ∀ j, s j = (-1) ^ j * (Nat.fib (j + 1) : ℝ) * s 0 ∧
      s (j + 1) = (-1) ^ (j + 1) * (Nat.fib (j + 2) : ℝ) * s 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp, ?_⟩
      have h1 := hrec 0
      rw [h0] at h1
      simp only [hs, zero_add, pow_one, Nat.fib_two, Nat.cast_one]
      have : x ^ 2 = 1 - x := by linarith
      rw [this]
      linarith
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := hrec (j + 1)
      simp only [tPrev_succ] at h1
      have e1 : s (j + 1 + 1) = s j - s (j + 1) := by
        simp only [hs]
        have hp : x ^ (j + 1 + 1 + 1) = x ^ (j + 1) - x ^ (j + 1 + 1) := by
          have : x ^ (j + 1 + 1 + 1) = x ^ (j + 1) * x ^ 2 := by ring
          rw [this, show x ^ 2 = 1 - x by linarith]; ring
        rw [hp]; linarith
      rw [e1, ih.1, ih.2, show j + 1 + 2 = (j + 1) + 2 from rfl,
        Nat.fib_add_two (n := j + 1)]
      push_cast
      rw [show j + 1 + 1 = j + 2 by ring]
      ring
  -- boundedness
  have hbd : ∀ j, |s j| ≤ 2 := by
    intro j
    have ht := cost_t_pos hb j
    have htl := cost_t_lt hb j
    have hq := cost_q_pos_real hb (j + 1)
    have hq1 : (1 : ℝ) ≤ q a (j + 1) := by
      have : 1 ≤ q a (j + 1) := cost_q_pos hb (j + 1)
      exact_mod_cast this
    have htle : t a j ≤ 1 := by
      have : 1 / (q a (j + 1) : ℝ) ≤ 1 := by rw [div_le_one hq]; exact hq1
      linarith
    have hxp : 0 < x ^ (j + 1) := pow_pos hx0 _
    have hxl : x ^ (j + 1) ≤ 1 := pow_le_one₀ hx0.le hx1.le
    simp only [hs]
    rw [abs_le]; constructor <;> linarith
  -- conclusion
  have hs0 : s 0 = 0 := by
    by_contra hne
    have hpos : 0 < |s 0| := abs_pos.mpr hne
    set j := ⌈2 / |s 0|⌉₊ + 1 with hj
    have hfib : (j : ℝ) ≤ Nat.fib (j + 1) := by exact_mod_cast mixedQ_le_fib j
    have hj2 : 2 / |s 0| < j := by
      have := Nat.le_ceil (2 / |s 0|)
      rw [hj]; push_cast; linarith
    have h1 := hbd j
    rw [(key j).1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast] at h1
    have : 2 < (Nat.fib (j + 1) : ℝ) * |s 0| := by
      rw [div_lt_iff₀ hpos] at hj2
      nlinarith
    linarith
  simp only [hs, zero_add, pow_one] at hs0
  linarith

/-- `φ v = α v + v`. -/
theorem mixedQ_phi_mul (v : ℝ) : mixedPhi * v = alpha mixedZeckA * v + v := by
  rw [mixedZeckA_alpha]; ring

end GelfondSarnak.LocalLaws
