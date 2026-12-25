import GelfondSarnak.LocalLaws.OstPeriodB

/-!
# Period constants, part C (one residue class of `L` modulo `p`)

Paper, `cllt:ostrowski-laws`, Paragraph "Period constants": "Diagonalizing analytically on a
small disc gives `log A_L(t) = (L/p) log λ(t) + O(1)` there, with bounded analytic remainder.
Indeed factor out the dominant power and bound the other by a fixed geometric ratio, treating
the finitely many remainders separately."

Here the remainder is handled through its values at zero: for `L = k + np + r`,
`A_L(t) = λ(t)^n g_n(t)`, `g_n = c_r + (λ₂/λ)^n d_r` near zero, hence
`M_L − n(log λ)'(0) = g_n'(0)/g_n(0)`, `V_L − n(log λ)''(0) = g_n''(0)/g_n(0) − (g_n'(0)/g_n(0))²`,
`log q_L − n log λ(0) = log g_n(0)`, all bounded uniformly in `n` since `|λ₂/λ| < 1` at zero and
`g_n(0)` is bounded below (`ost_period_core`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Matrix Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_pow_bounds {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |ρ| ^ n ≤ B ∧ (n : ℝ) * |ρ| ^ (n - 1) ≤ B ∧
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |ρ| ^ (n - 2) ≤ B := by
  have hρa : |(|ρ|)| < 1 := by rwa [abs_abs]
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hρa
  obtain ⟨B₀, hB₀⟩ := ht.bddAbove_range
  have hB : ∀ n : ℕ, (n : ℝ) ^ 2 * |ρ| ^ n ≤ B₀ := fun n => hB₀ ⟨n, rfl⟩
  have hB0 : 0 ≤ B₀ := by simpa using hB 0
  have hr0 : 0 < |ρ| := abs_pos.mpr hρ0
  refine ⟨1 + B₀ / |ρ| + B₀ / |ρ| ^ 2, by positivity, fun n => ⟨?_, ?_, ?_⟩⟩
  · have : |ρ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hρ.le
    have : 0 ≤ B₀ / |ρ| := by positivity
    have : 0 ≤ B₀ / |ρ| ^ 2 := by positivity
    linarith
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [Nat.cast_zero, zero_mul]; positivity
    · have he : |ρ| ^ n = |ρ| ^ (n - 1) * |ρ| := by
        rw [← pow_succ, Nat.sub_add_cancel h]
      have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
      have h1 : (n : ℝ) * |ρ| ^ (n - 1) ≤ B₀ / |ρ| := by
        rw [le_div_iff₀ hr0]
        calc (n : ℝ) * |ρ| ^ (n - 1) * |ρ| = n * |ρ| ^ n := by rw [he]; ring
          _ ≤ (n : ℝ) ^ 2 * |ρ| ^ n := mul_le_mul_of_nonneg_right hn1 (by positivity)
          _ ≤ B₀ := hB n
      have : 0 ≤ B₀ / |ρ| ^ 2 := by positivity
      linarith
  · rcases lt_or_ge n 2 with h | h
    · interval_cases n <;> simp <;> positivity
    · have he : |ρ| ^ n = |ρ| ^ (n - 2) * |ρ| ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel h]
      have hn1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |ρ| ^ (n - 2) ≤ B₀ / |ρ| ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |ρ| ^ (n - 2) * |ρ| ^ 2 =
              (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |ρ| ^ n := by rw [he]; ring
          _ ≤ (n : ℝ) ^ 2 * |ρ| ^ n := mul_le_mul_of_nonneg_right hn1 (by positivity)
          _ ≤ B₀ := hB n
      have : 0 ≤ B₀ / |ρ| := by positivity
      linarith

/-- The algebra relating `M_L, V_L` to `λ` and the remainder `g_n`. -/
theorem ost_period_alg {q M V L0 L1 L2 G0 G1 G2 : ℝ} (n : ℕ) (hL0 : 0 < L0) (hG0 : 0 < G0)
    (hq : q = L0 ^ n * G0) (hM : q * M = n * L0 ^ (n - 1) * L1 * G0 + L0 ^ n * G1)
    (hV : q * (V + M ^ 2) = n * ((n - 1 : ℕ) : ℝ) * L0 ^ (n - 2) * L1 ^ 2 * G0 +
      n * L0 ^ (n - 1) * L2 * G0 + 2 * n * L0 ^ (n - 1) * L1 * G1 + L0 ^ n * G2) :
    M - n * (L1 / L0) = G1 / G0 ∧
      V - n * (L2 / L0 - (L1 / L0) ^ 2) = G2 / G0 - (G1 / G0) ^ 2 := by
  have hP : 0 < L0 ^ n := pow_pos hL0 n
  have e1 : (n : ℝ) * L0 ^ (n - 1) = n * L0 ^ n / L0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [eq_div_iff hL0.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
  have e2 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L0 ^ (n - 2) =
      n * ((n - 1 : ℕ) : ℝ) * L0 ^ n / L0 ^ 2 := by
    rcases lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · rw [eq_div_iff (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  have e3 : 2 * (n : ℝ) * L0 ^ (n - 1) = 2 * (n * L0 ^ n / L0) := by rw [mul_assoc, e1]
  rw [e1] at hM
  rw [e2, e1, e3] at hV
  subst hq
  have hPG : L0 ^ n * G0 ≠ 0 := by positivity
  have hm : M - n * (L1 / L0) = G1 / G0 := by
    have h1 : L0 ^ n * G0 * (M - n * (L1 / L0)) = L0 ^ n * G0 * (G1 / G0) := by
      rw [mul_sub, hM]
      field_simp
      ring
    exact mul_left_cancel₀ hPG h1
  refine ⟨hm, ?_⟩
  have hX : V + M ^ 2 = n * ((n - 1 : ℕ) : ℝ) * (L1 / L0) ^ 2 + n * (L2 / L0) +
      2 * n * (L1 / L0) * (G1 / G0) + G2 / G0 := by
    have h1 : L0 ^ n * G0 * (V + M ^ 2) = L0 ^ n * G0 * (n * ((n - 1 : ℕ) : ℝ) * (L1 / L0) ^ 2 +
        n * (L2 / L0) + 2 * n * (L1 / L0) * (G1 / G0) + G2 / G0) := by
      rw [hV]
      field_simp
    exact mul_left_cancel₀ hPG h1
  have hMe : M = n * (L1 / L0) + G1 / G0 := by linarith
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · right; exact h
    · left; rw [Nat.cast_sub h]; simp
  rcases hn1 with hn1 | hn1
  · rw [hn1, hMe] at hX
    linear_combination hX
  · subst hn1
    simp only [zero_mul, zero_add, CharP.cast_eq_zero, mul_zero] at hX hMe ⊢
    rw [hMe] at hX
    linarith

/-- Derivatives at `0` of `g_n = c + ρ^n d`. -/
theorem ost_g_derivs {c ρ d : ℝ → ℝ} (hc : AnalyticAt ℝ c 0) (hρ : AnalyticAt ℝ ρ 0)
    (hd : AnalyticAt ℝ d 0) (n : ℕ) :
    deriv (fun t => c t + ρ t ^ n * d t) 0 =
        deriv c 0 + (n * ρ 0 ^ (n - 1) * deriv ρ 0 * d 0 + ρ 0 ^ n * deriv d 0) ∧
      deriv (deriv (fun t => c t + ρ t ^ n * d t)) 0 =
        deriv (deriv c) 0 + (n * ((n - 1 : ℕ) : ℝ) * ρ 0 ^ (n - 2) * deriv ρ 0 ^ 2 * d 0 +
          n * ρ 0 ^ (n - 1) * deriv (deriv ρ) 0 * d 0 +
          2 * n * ρ 0 ^ (n - 1) * deriv ρ 0 * deriv d 0 + ρ 0 ^ n * deriv (deriv d) 0) := by
  have hpd : AnalyticAt ℝ (fun t => ρ t ^ n * d t) 0 := (hρ.pow n).mul hd
  constructor
  · rw [deriv_fun_add hc.differentiableAt hpd.differentiableAt, ost_deriv_pow_mul hρ hd n]
  · have hev : deriv (fun t => c t + ρ t ^ n * d t) =ᶠ[𝓝 0]
        fun t => deriv c t + deriv (fun y => ρ y ^ n * d y) t := by
      filter_upwards [hc.eventually_analyticAt, hpd.eventually_analyticAt] with y hy1 hy2
      exact deriv_fun_add hy1.differentiableAt hy2.differentiableAt
    rw [hev.deriv_eq, deriv_fun_add hc.deriv.differentiableAt hpd.deriv.differentiableAt,
      ost_deriv2_pow_mul hρ hd n]

/-- The uniform bounds on `g_n'(0)`, `g_n''(0)`. -/
theorem ost_G_bounds {ρ0 B : ℝ} (hB : ∀ n : ℕ, |ρ0| ^ n ≤ B ∧ (n : ℝ) * |ρ0| ^ (n - 1) ≤ B ∧
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |ρ0| ^ (n - 2) ≤ B) (c1 c2 ρ1 ρ2 d0 d1 d2 : ℝ) (n : ℕ) :
    |c1 + (n * ρ0 ^ (n - 1) * ρ1 * d0 + ρ0 ^ n * d1)| ≤
        |c1| + B * (|ρ1| * |d0| + |d1|) ∧
      |c2 + (n * ((n - 1 : ℕ) : ℝ) * ρ0 ^ (n - 2) * ρ1 ^ 2 * d0 + n * ρ0 ^ (n - 1) * ρ2 * d0 +
          2 * n * ρ0 ^ (n - 1) * ρ1 * d1 + ρ0 ^ n * d2)| ≤
        |c2| + B * (|ρ1| ^ 2 * |d0| + |ρ2| * |d0| + 2 * |ρ1| * |d1| + |d2|) := by
  obtain ⟨b0, b1, b2⟩ := hB n
  set X1 := (n : ℝ) * ρ0 ^ (n - 1)
  set X2 := (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ0 ^ (n - 2)
  have a1 : |X1| ≤ B := by
    simp only [X1]; rw [abs_mul, Nat.abs_cast, abs_pow]; exact b1
  have a0 : |ρ0 ^ n| ≤ B := by rw [abs_pow]; exact b0
  have a2 : |X2| ≤ B := by
    simp only [X2]; rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_pow]; exact b2
  constructor
  · have t1 : |X1 * (ρ1 * d0)| ≤ B * (|ρ1| * |d0|) := by
      rw [abs_mul X1, abs_mul ρ1]
      exact mul_le_mul_of_nonneg_right a1 (by positivity)
    have t2 : |ρ0 ^ n * d1| ≤ B * |d1| := by
      rw [abs_mul (ρ0 ^ n)]; exact mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
    have e : (n : ℝ) * ρ0 ^ (n - 1) * ρ1 * d0 + ρ0 ^ n * d1 = X1 * (ρ1 * d0) + ρ0 ^ n * d1 := by
      simp only [X1]; ring
    rw [e]
    have s1 := abs_add_le c1 (X1 * (ρ1 * d0) + ρ0 ^ n * d1)
    have s2 := abs_add_le (X1 * (ρ1 * d0)) (ρ0 ^ n * d1)
    have e2 : B * (|ρ1| * |d0| + |d1|) = B * (|ρ1| * |d0|) + B * |d1| := by ring
    linarith
  · have e : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ0 ^ (n - 2) * ρ1 ^ 2 * d0 +
        n * ρ0 ^ (n - 1) * ρ2 * d0 + 2 * n * ρ0 ^ (n - 1) * ρ1 * d1 + ρ0 ^ n * d2 =
        X2 * (ρ1 ^ 2 * d0) + X1 * (ρ2 * d0) + X1 * (2 * ρ1 * d1) + ρ0 ^ n * d2 := by
      simp only [X1, X2]; ring
    rw [e]
    have t1 : |X2 * (ρ1 ^ 2 * d0)| ≤ B * (|ρ1| ^ 2 * |d0|) := by
      rw [abs_mul X2, abs_mul (ρ1 ^ 2), abs_pow]
      exact mul_le_mul_of_nonneg_right a2 (by positivity)
    have t2 : |X1 * (ρ2 * d0)| ≤ B * (|ρ2| * |d0|) := by
      rw [abs_mul X1, abs_mul ρ2]
      exact mul_le_mul_of_nonneg_right a1 (by positivity)
    have t3 : |X1 * (2 * ρ1 * d1)| ≤ B * (2 * |ρ1| * |d1|) := by
      have h2 : |2 * ρ1 * d1| = 2 * |ρ1| * |d1| := by rw [abs_mul, abs_mul, abs_two]
      rw [abs_mul X1, h2]
      exact mul_le_mul_of_nonneg_right a1 (by positivity)
    have t4 : |ρ0 ^ n * d2| ≤ B * |d2| := by
      rw [abs_mul (ρ0 ^ n)]; exact mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
    have s1 := abs_add_le c2 (X2 * (ρ1 ^ 2 * d0) + X1 * (ρ2 * d0) + X1 * (2 * ρ1 * d1) +
      ρ0 ^ n * d2)
    have s2 := abs_add_le (X2 * (ρ1 ^ 2 * d0) + X1 * (ρ2 * d0) + X1 * (2 * ρ1 * d1))
      (ρ0 ^ n * d2)
    have s3 := abs_add_le (X2 * (ρ1 ^ 2 * d0) + X1 * (ρ2 * d0)) (X1 * (2 * ρ1 * d1))
    have s4 := abs_add_le (X2 * (ρ1 ^ 2 * d0)) (X1 * (ρ2 * d0))
    have e2 : B * (|ρ1| ^ 2 * |d0| + |ρ2| * |d0| + 2 * |ρ1| * |d1| + |d2|) =
        B * (|ρ1| ^ 2 * |d0|) + B * (|ρ2| * |d0|) + B * (2 * |ρ1| * |d1|) + B * |d2| := by ring
    linarith

/-- A uniform positive lower bound for `g_n(0) = c + ρ^n d`. -/
theorem ost_gmin {c0 ρ0 d0 L0 : ℝ} (hc0 : 0 < c0) (hρ : |ρ0| < 1) (hL0 : 1 < L0)
    (hlow : ∀ n : ℕ, 1 / L0 ^ n ≤ c0 + ρ0 ^ n * d0) :
    ∃ gmin : ℝ, 0 < gmin ∧ ∀ n : ℕ, gmin ≤ c0 + ρ0 ^ n * d0 := by
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show 0 < c0 / (2 * (|d0| + 1)) by positivity) hρ
  refine ⟨min (c0 / 2) (1 / L0 ^ n₀), by positivity, fun n => ?_⟩
  rcases le_or_gt n₀ n with h | h
  · have h1 : |ρ0| ^ n ≤ |ρ0| ^ n₀ := pow_le_pow_of_le_one (abs_nonneg _) hρ.le h
    have h2 : |ρ0 ^ n * d0| ≤ c0 / 2 := by
      rw [abs_mul, abs_pow]
      have h3 : |ρ0| ^ n * |d0| ≤ c0 / (2 * (|d0| + 1)) * (|d0| + 1) :=
        mul_le_mul (h1.trans hn₀.le) (by linarith) (abs_nonneg _) (by positivity)
      have h4 : c0 / (2 * (|d0| + 1)) * (|d0| + 1) = c0 / 2 := by field_simp
      linarith
    have := neg_abs_le (ρ0 ^ n * d0)
    have := min_le_left (c0 / 2) (1 / L0 ^ n₀)
    linarith
  · have h1 : 1 / L0 ^ n₀ ≤ 1 / L0 ^ n := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ hL0.le h.le
    have := min_le_right (c0 / 2) (1 / L0 ^ n₀)
    linarith [hlow n]

end GelfondSarnak.LocalLaws
