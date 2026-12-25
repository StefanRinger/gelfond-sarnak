import GelfondSarnak.LocalLaws.RankPlltSample

/-!
# Asymptotic bookkeeping for the parameters of `cllt:pisot-inner`

With `t = log L`, `w = ⌈t⁹⌉`, `h = ⌈L⌉`, `J = 2⌈t²⌉`, `r = ⌈C₁ log L⌉` and
`T = K√(log L/L)`, the finitely many size conditions used in the common inversion hold for all
large `L` (`pllt_large`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Filter Real

theorem eventually_polylog_le (n : ℕ) (C : ℝ) : ∀ᶠ L : ℝ in atTop, C * Real.log L ^ n ≤ L := by
  have h := tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have hε : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [(h.eventually (gt_mem_nhds hε)), eventually_ge_atTop (1 : ℝ)] with L hL hL1
  simp only [one_mul, add_zero] at hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L ^ n := pow_nonneg (Real.log_nonneg hL1) n
  rw [div_lt_iff₀ hL0] at hL
  have h1 : C * Real.log L ^ n ≤ |C| * Real.log L ^ n :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hlog
  have h2 : |C| * Real.log L ^ n ≤ |C| * (1 / (|C| + 1) * L) :=
    mul_le_mul_of_nonneg_left hL.le (abs_nonneg C)
  have h3 : |C| * (1 / (|C| + 1) * L) ≤ L := by
    rw [← mul_assoc, mul_one_div]
    have : |C| / (|C| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  linarith

theorem eventually_log_ge (a : ℝ) : ∀ᶠ L : ℝ in atTop, a ≤ Real.log L :=
  Real.tendsto_log_atTop.eventually (eventually_ge_atTop a)

/-- The size conditions of the common inversion, for all large `L`. -/
theorem pllt_large (C₁ μ cm Cm K δ₁ η₁ L₀ : ℝ) (hcm : 0 < cm) (hK : 0 < K) (hδ₁ : 0 < δ₁)
    (hη₁ : 0 < η₁) :
    ∃ L₁ : ℝ, 3 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
      L₀ ≤ L ∧ 1 ≤ Real.log L ∧ C₁ ≤ Real.log L ∧
      2 * ⌈C₁ * Real.log L⌉₊ ≤ 2 * ⌈Real.log L ^ 2⌉₊ ∧
      2 * ⌈Real.log L ^ 9⌉₊ < ⌈L⌉₊ ∧
      4 * μ ^ 2 * (2 * (⌈Real.log L ^ 9⌉₊ : ℝ) + 1) ^ 2 ≤ L ∧
      Cm * Real.exp (-cm * Real.log L ^ 5) ≤ Real.exp (-1 * Real.log L ^ 3) ∧
      K * Real.sqrt (Real.log L / L) ≤ δ₁ ∧ K * Real.sqrt (Real.log L / L) ≤ 1 ∧
      (⌈L⌉₊ : ℝ) * (K * Real.sqrt (Real.log L / L)) ^ 3 ≤ η₁ ∧
      Real.log L ≤ ⌈Real.log L ^ 9⌉₊ := by
  set ε : ℝ := (min δ₁ 1 / K) ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  have hev := (eventually_ge_atTop (max L₀ 3)).and ((eventually_log_ge (max (max 1 C₁)
    (max (Real.sqrt (2 / cm)) (Real.log (max Cm 1))))).and ((eventually_polylog_le 9 5).and
    ((eventually_polylog_le 18 (100 * μ ^ 2)).and ((eventually_polylog_le 1 (1 / ε)).and
    (eventually_polylog_le 3 (16 * K ^ 6 / η₁ ^ 2))))))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  refine ⟨max L₁ 3, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hL₁ L (le_trans (le_max_left _ _) hL)
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hA
  have hL0 : 0 < L := by linarith
  set t := Real.log L with ht
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have htC : C₁ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hts : Real.sqrt (2 / cm) ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have htm : Real.log (max Cm 1) ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have ht0 : 0 ≤ t := by linarith
  have hw : (⌈t ^ 9⌉₊ : ℝ) ≤ t ^ 9 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hw' : t ^ 9 ≤ (⌈t ^ 9⌉₊ : ℝ) := Nat.le_ceil _
  have ht9 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
  have htt9 : t ≤ t ^ 9 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have hhL : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hhL1 : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0.le).le
  have hsq : Real.sqrt (t / L) ≤ min δ₁ 1 / K := by
    rw [show min δ₁ 1 / K = Real.sqrt ε by rw [hε, Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hL0]
    have := hE
    simp only [pow_one] at this
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hε0] at this
    linarith
  have hT : K * Real.sqrt (t / L) ≤ min δ₁ 1 := by
    have := mul_le_mul_of_nonneg_left hsq hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  refine ⟨le_trans (le_max_left _ _) hA, ht1, htC, ?_, ?_, ?_, ?_, hT.trans (min_le_left _ _),
    hT.trans (min_le_right _ _), ?_, htt9.trans hw'⟩
  · have : C₁ * t ≤ t ^ 2 := by nlinarith
    exact Nat.mul_le_mul_left 2 (Nat.ceil_mono this)
  · have h1 : (2 * ⌈t ^ 9⌉₊ : ℝ) < L := by
      have : (2 * ⌈t ^ 9⌉₊ : ℝ) = 2 * (⌈t ^ 9⌉₊ : ℝ) := by push_cast; ring
      rw [this]
      linarith
    have h2 : (2 * ⌈t ^ 9⌉₊ : ℝ) < ⌈L⌉₊ := lt_of_lt_of_le h1 hhL
    exact_mod_cast h2
  · have h1 : 2 * (⌈t ^ 9⌉₊ : ℝ) + 1 ≤ 5 * t ^ 9 := by linarith
    have h2 : (2 * (⌈t ^ 9⌉₊ : ℝ) + 1) ^ 2 ≤ 25 * t ^ 18 := by
      have : (5 * t ^ 9) ^ 2 = 25 * t ^ 18 := by ring
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 4 * μ ^ 2 * (2 * (⌈t ^ 9⌉₊ : ℝ) + 1) ^ 2 ≤ 4 * μ ^ 2 * (25 * t ^ 18) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 4 * μ ^ 2 * (25 * t ^ 18) = 100 * μ ^ 2 * t ^ 18 := by ring
    linarith
  · have hC1 : Cm ≤ max Cm 1 := le_max_left _ _
    have hpos : 0 < max Cm 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h1 : Cm * Real.exp (-cm * t ^ 5) ≤ max Cm 1 * Real.exp (-cm * t ^ 5) :=
      mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
    refine h1.trans ?_
    rw [← Real.exp_log hpos, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h2 : 2 / cm ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hts 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h3 : 2 ≤ cm * t ^ 2 := by
      rw [div_le_iff₀ hcm] at h2; linarith [mul_comm (t ^ 2) cm]
    have h4 : t ≤ t ^ 3 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
    have h5 : cm * t ^ 5 = (cm * t ^ 2) * t ^ 3 := by ring
    have h6 : 2 * t ^ 3 ≤ (cm * t ^ 2) * t ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h7 : -cm * t ^ 5 = -(cm * t ^ 5) := by ring
    rw [h7]
    linarith
  · set S := Real.sqrt (t / L) with hS
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hsq2 : S ^ 2 = t / L := Real.sq_sqrt (div_nonneg ht0 hL0.le)
    have hc0 : (0 : ℝ) ≤ ⌈L⌉₊ := Nat.cast_nonneg _
    have hx0 : 0 ≤ (⌈L⌉₊ : ℝ) * (K * S) ^ 3 := by positivity
    have hcL : (⌈L⌉₊ : ℝ) ^ 2 ≤ 4 * L ^ 2 := by
      have : (⌈L⌉₊ : ℝ) ≤ 2 * L := by linarith
      calc (⌈L⌉₊ : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hc0 this 2
        _ = 4 * L ^ 2 := by ring
    have e1 : ((⌈L⌉₊ : ℝ) * (K * S) ^ 3) ^ 2 = (⌈L⌉₊ : ℝ) ^ 2 * (K ^ 6 * (t / L) ^ 3) := by
      rw [← hsq2]; ring
    have e2 : 4 * L ^ 2 * (K ^ 6 * (t / L) ^ 3) = 4 * K ^ 6 * t ^ 3 / L := by
      field_simp
    have hK6 : 0 ≤ K ^ 6 * (t / L) ^ 3 := by positivity
    have hx : ((⌈L⌉₊ : ℝ) * (K * S) ^ 3) ^ 2 ≤ 4 * K ^ 6 * t ^ 3 / L := by
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_right hcL hK6
    have hF' : 16 * K ^ 6 * t ^ 3 ≤ η₁ ^ 2 * L := by
      have h := hF
      have e3 : 16 * K ^ 6 / η₁ ^ 2 * t ^ 3 = (16 * K ^ 6 * t ^ 3) / η₁ ^ 2 := by ring
      rw [e3, div_le_iff₀ (by positivity)] at h
      linarith
    have hy : 4 * K ^ 6 * t ^ 3 / L ≤ η₁ ^ 2 := by
      rw [div_le_iff₀ hL0]
      have : 0 ≤ K ^ 6 * t ^ 3 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ hx0 hη₁.le two_ne_zero).1 (hx.trans hy)

end GelfondSarnak.LocalLaws
