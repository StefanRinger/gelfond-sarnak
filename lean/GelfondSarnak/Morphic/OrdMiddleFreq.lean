import GelfondSarnak.Morphic.OrdMiddleApprox

/-!
# Ordered lists, case `0 < L < ∞`: starts and frequencies

Paper, Appendix E, proof of Lemma `d:ordered-lists`: "`A_k/N = E(k/K) + o(1)` uniformly …
For `Θ_k = t log A_k`, Taylor's formula gives `Θ_{k+1} - Θ_k = ε B(k/K)/E(k/K) + o(1)`. The
Taylor remainder is `O_δ(s/N)`."
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

namespace MorphicPresentation

variable {Q : MorphicPresentation}

theorem ordStart_succ (dec : Bool) (v : List Q.Letter) (b K : ℕ) (A : ℝ) (k : ℕ) :
    Q.ordStart dec v b K A (k + 1) =
      Q.ordStart dec v b K A k + ((Q.tileW (ordIdx dec b K k) v).length : ℝ) := by
  unfold ordStart; rw [sum_range_succ]; ring

theorem ordStart_ge (dec : Bool) (v : List Q.Letter) (b K : ℕ) (A : ℝ) (k : ℕ) :
    A ≤ Q.ordStart dec v b K A k := by
  unfold ordStart
  have := sum_nonneg fun k' (_ : k' ∈ range k) =>
    (Nat.cast_nonneg ((Q.tileW (ordIdx dec b K k') v).length) : (0 : ℝ) ≤ _)
  linarith

end MorphicPresentation

namespace OrdSeq

variable {Q : MorphicPresentation} {v : List Q.Letter} {δ : ℝ} {D : OrdSeq Q v δ}
  {p : MidParams}

open MorphicPresentation

theorem ordStart_eq (n k : ℕ) : Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k =
    D.A n + ∑ k' ∈ range k, D.len n k' := rfl

theorem Z_nonneg (h : D.Middle p) : 0 ≤ p.Z := by
  obtain ⟨hα0, hα1⟩ := α_mem h
  exact div_nonneg (Y_nonneg h) (MidParams.β_pos h.hκ h.hL hα0 hα1).le

/-- Paper: "`A_k/N = E(k/K) + o(1)` uniformly". -/
theorem start_approx (h : D.Middle p) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ D.K n,
    |Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k / D.N n - p.E (k / D.K n)| ≤ ε := by
  intro ε hε
  obtain ⟨hα0, hα1⟩ := α_mem h
  have hβ := MidParams.β_pos h.hκ h.hL hα0 hα1
  have hZ := Z_nonneg h
  set ε₂ := min 1 (ε / (3 * (p.β + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min one_pos (by positivity)
  filter_upwards [h.lim_A.eventually (Metric.closedBall_mem_nhds p.X (show 0 < ε / 3 by positivity)),
    (tendsto_sK h).eventually (Metric.closedBall_mem_nhds p.Z hε₂0),
    partial_approx h (ε / (3 * (p.Z + 1))) (by positivity), D.eventually_K_pos,
    D.tendsto_s.eventually_gt_atTop 0, D.eventually_N_pos] with n hA hsK hP hK hs hN k hk
  rw [Real.dist_eq] at hA hsK
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  have hkK : (k : ℝ) / D.K n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk)⟩
  obtain ⟨hI0, hIβ⟩ := MidParams.integral_B_mem h.hκ h.hL hα0 hα1 hkK
  set P := (∑ k' ∈ range k, D.len n k' / D.s n) / D.K n with hPdef
  set I := ∫ u in (0 : ℝ)..((k : ℝ) / D.K n), p.B u with hIdef
  set q := D.s n * D.K n / D.N n with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ p.Z + 1 := by
    have := (abs_le.mp hsK).2; have : ε₂ ≤ 1 := min_le_left _ _; linarith
  have hsplit : Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k / D.N n - p.E (k / D.K n) =
      (D.A n / D.N n - p.X) + q * (P - I) + (q - p.Z) * I := by
    rw [ordStart_eq, MidParams.E_eq, hq, hPdef, ← sum_div]
    field_simp
    ring
  rw [hsplit]
  have t2 : |q * (P - I)| ≤ (p.Z + 1) * (ε / (3 * (p.Z + 1))) := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul hq1 (hP k hk) (abs_nonneg _) (by positivity)
  have t3 : |(q - p.Z) * I| ≤ ε / (3 * (p.β + 1)) * p.β := by
    rw [abs_mul, abs_of_nonneg hI0]
    exact mul_le_mul (hsK.trans (min_le_right _ _)) hIβ hI0 (by positivity)
  have e2 : (p.Z + 1) * (ε / (3 * (p.Z + 1))) = ε / 3 := by field_simp
  have e3 : ε / (3 * (p.β + 1)) * p.β ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |(D.A n / D.N n - p.X) + q * (P - I) + (q - p.Z) * I|
      ≤ |D.A n / D.N n - p.X| + |q * (P - I)| + |(q - p.Z) * I| := abs_add_three _ _ _
    _ ≤ ε := by linarith

/-- Paper: "Taylor's formula gives `Θ_{k+1} - Θ_k = ε B(k/K)/E(k/K) + o(1) =: ω(k/K) + o(1)`",
both for the exact increment and for its first-order term `t l_k / A_k`. -/
theorem freq_approx (hδ : 0 < δ) (h : D.Middle p) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k < D.K n,
    |D.t n * D.len n k / Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k - p.ω (k / D.K n)| ≤ ε ∧
    |D.t n * (Real.log (Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) (k + 1)) -
        Real.log (Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k)) - p.ω (k / D.K n)| ≤ ε := by
  intro ε hε
  obtain ⟨hα0, hα1⟩ := α_mem h
  have hX := X_ge hδ h
  have hY := Y_nonneg h
  have hκL : 0 < p.κ * p.L := mul_pos h.hκ h.hL
  set C := p.κ * p.L + 1 with hC
  have hC0 : 0 < C := by positivity
  filter_upwards [len_approx h (ε * δ / 4) (by positivity),
    start_approx h (ε * δ ^ 2 / (4 * C)) (by positivity), len_le h, h.sign,
    D.scale.2.1.eventually_ge_atTop (2 * C ^ 2 / (δ ^ 2 * ε)), D.eventually_K_pos,
    D.tendsto_s.eventually_gt_atTop 0, D.eventually_N_pos, D.eventually_t_pos]
    with n hl hst hle hsg htbig hK hs hN ht k hk
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  have hkK : (k : ℝ) / D.K n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk.le)⟩
  set Ak := Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k with hAk
  have hAk1 : δ * D.N n ≤ Ak := (D.lo n).trans (ordStart_ge _ _ _ _ _ _)
  have hAk0 : 0 < Ak := lt_of_lt_of_le (by positivity) hAk1
  set a := D.len n k / D.s n with ha
  set b := Ak / D.N n with hb
  set a' := p.B (k / D.K n) with ha'
  set b' := p.E (k / D.K n) with hb'
  have hbδ : δ ≤ b := by rw [hb, le_div_iff₀ hN]; exact hAk1
  have hb'δ : δ ≤ b' := hX.trans (MidParams.E_ge h.hκ h.hL hα0 hα1 hY hkK)
  have ha'0 : 0 ≤ a' := MidParams.B_nonneg h.hκ h.hL hα0 hα1 hkK
  have ha'1 : a' ≤ p.κ * p.L := MidParams.B_le h.hκ h.hL hα0 hα1 hkK
  have hts : |D.t n| * D.s n = D.N n := D.abs_t_mul_s ht
  have hfirst : D.t n * D.len n k / Ak = p.σ * (a / b) := by
    rw [ha, hb]
    conv_lhs => rw [hsg]
    rw [← hts]
    field_simp
  have hω : p.ω (k / D.K n) = p.σ * (a' / b') := by rw [MidParams.ω_eq]; ring
  have hσ : |p.σ| = 1 := h.hσ
  have h1 : |D.t n * D.len n k / Ak - p.ω (k / D.K n)| ≤ ε / 2 := by
    rw [hfirst, hω, ← mul_sub, abs_mul, hσ, one_mul]
    have hb0 : 0 < b := lt_of_lt_of_le hδ hbδ
    have hb'0 : 0 < b' := lt_of_lt_of_le hδ hb'δ
    have hsplit : a / b - a' / b' = (a - a') / b + a' * (b' - b) / (b * b') := by
      field_simp; ring
    rw [hsplit]
    have t1 : |(a - a') / b| ≤ ε * δ / 4 / δ := by
      rw [abs_div, abs_of_pos hb0]
      exact div_le_div₀ (by positivity) (hl k hk) hδ hbδ
    have t2 : |a' * (b' - b) / (b * b')| ≤ p.κ * p.L * (ε * δ ^ 2 / (4 * C)) / (δ * δ) := by
      rw [abs_div, abs_mul, abs_of_nonneg ha'0, abs_of_pos (mul_pos hb0 hb'0), abs_sub_comm]
      refine div_le_div₀ (by positivity) (mul_le_mul ha'1 (hst k hk.le) (abs_nonneg _)
        hκL.le) (by positivity) (mul_le_mul hbδ hb'δ hδ.le hb0.le)
    have e1 : ε * δ / 4 / δ = ε / 4 := by field_simp
    have e2 : p.κ * p.L * (ε * δ ^ 2 / (4 * C)) / (δ * δ) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : p.κ * p.L ≤ C := by rw [hC]; linarith
      have h3 : p.κ * p.L * (ε * δ ^ 2 / (4 * C)) ≤ C * (ε * δ ^ 2 / (4 * C)) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      have h4 : C * (ε * δ ^ 2 / (4 * C)) = ε / 4 * (δ * δ) := by field_simp
      linarith
    calc |(a - a') / b + a' * (b' - b) / (b * b')| ≤ |(a - a') / b| + |a' * (b' - b) / (b * b')| :=
          abs_add_le _ _
      _ ≤ ε / 2 := by linarith
  refine ⟨h1.trans (half_le_self hε.le), ?_⟩
  -- the Taylor remainder
  have hl0 : 0 ≤ D.len n k := len_nonneg n k
  set x := D.len n k / Ak with hx
  have hx0 : 0 ≤ x := by positivity
  have hlog : Real.log (Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) (k + 1)) - Real.log Ak =
      Real.log (1 + x) := by
    rw [ordStart_succ, ← hAk]
    change Real.log (Ak + D.len n k) - Real.log Ak = _
    rw [← Real.log_div (by positivity) hAk0.ne']
    congr 1
    rw [hx]; field_simp
  have hxle : x ≤ C * D.s n / (δ * D.N n) := by
    rw [hx]
    exact div_le_div₀ (by positivity) (hle k hk) (by positivity) hAk1
  have hrem : |D.t n * Real.log (1 + x) - D.t n * D.len n k / Ak| ≤ ε / 2 := by
    have e : D.t n * D.len n k / Ak = D.t n * x := by rw [hx]; ring
    rw [e, ← mul_sub, abs_mul]
    have h2 := abs_log_one_add_sub_le hx0
    have h3 : x ^ 2 ≤ (C * D.s n / (δ * D.N n)) ^ 2 := pow_le_pow_left₀ hx0 hxle 2
    have h4 : |D.t n| * (C * D.s n / (δ * D.N n)) ^ 2 = C ^ 2 / (δ ^ 2 * |D.t n|) := by
      rw [← hts]; field_simp
    have h5 : C ^ 2 / (δ ^ 2 * |D.t n|) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at htbig
      nlinarith
    calc |D.t n| * |Real.log (1 + x) - x| ≤ |D.t n| * (C * D.s n / (δ * D.N n)) ^ 2 :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
      _ ≤ ε / 2 := by rw [h4]; exact h5
  rw [hlog]
  calc |D.t n * Real.log (1 + x) - p.ω (k / D.K n)|
      ≤ |D.t n * Real.log (1 + x) - D.t n * D.len n k / Ak| +
          |D.t n * D.len n k / Ak - p.ω (k / D.K n)| := abs_sub_le _ _ _
    _ ≤ ε := by linarith

end OrdSeq

end

end GelfondSarnak.Morphic
