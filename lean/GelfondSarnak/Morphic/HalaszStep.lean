import GelfondSarnak.Morphic.ZeroFreqLipschitz
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszGeneralMean

/-!
# The Halász step of Lemma d:short-projected from `LambertDigits`

Paper, proof of Lemma d:short-projected (case `|t| ≥ 1`): "a nonvanishing twisted mean up to
either `X` or `2X`, by the Halász theorem [Halasz, p. 2, (1.2)], gives bounded distance of `f_j`
to `n^{i(t+v)}` for some `|v| ≤ log(2X)`. Equation (d:unique-twist) forces `|t+v| < 1`."

`LambertDigits` proves Halász's theorem in the form `halasz_general_mean_value`
(`LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations`): for `N ≥ X₀` and every lower bound
`M ≥ 0` of the distances `𝔻(f, n^{it}; N)²` on `|t| ≤ (log N)^8`,
`|∑_{n≤N} f(n)| ≤ C N ((M+1)e^{−M} + log log N / log N)`.
Compared with the cited theorem the range of `t` is larger (`(log N)^8` instead of
`log x`) and there is the additional error `log log N / log N`. Both are harmless at the place of
use: there `X → ∞`, the twisted distances are bounded below on `1 ≤ |s| ≤ 2X`, and
`|t| + (log 2X)^8 ≤ 2X` for large `X`.

* `squaredDistance_eq_mrDistSq`: the `LambertDigits` squared distance to `n^{it}` is `mrDistSq`.
* `twistMeanSmall_holds : TwistMeanSmall` from `halasz_general_mean_value`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology GelfondSarnak.MorphicInputs Finset
open scoped ComplexConjugate

/-- The `LambertDigits` squared pretentious distance to `n^{it}` up to `⌊x⌋` is `mrDistSq x f t`. -/
theorem squaredDistance_eq_mrDistSq (x : ℝ) (f : ℕ → ℂ) (t : ℝ) :
    LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.squaredDistance f
      (LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.mrtArchimedeanTwist t) ⌊x⌋₊ =
    mrDistSq x f t := by
  unfold LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.squaredDistance mrDistSq
    LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.primesUpTo
    LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.mrtArchimedeanTwist
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 3
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem tendsto_loglog_div_log :
    Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_log_two_mul_pow_le : ∀ᶠ X : ℝ in atTop, Real.log (2 * X) ^ 8 ≤ X := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 8 (by norm_num)).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [h1.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with X h hX
  simp only [Function.comp, id] at h
  have e : (1 / 2 : ℝ) * (2 * X) + 0 = X := by ring
  rw [e, div_lt_one hX] at h
  exact h.le

theorem tendsto_add_one_mul_exp_neg :
    Tendsto (fun B : ℝ => (B + 1) * Real.exp (-B)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
  simp only [pow_one, pow_zero, one_mul, add_zero] at h
  refine h.congr fun B => ?_
  ring

/-- Proof of `TwistMeanSmall` from the `LambertDigits` Halász theorem `halasz_general_mean_value`
(Paper, proof of Lemma d:short-projected, case `|t| ≥ 1`). -/
theorem twistMeanSmall_holds : TwistMeanSmall := by
  obtain ⟨C, X₀, hC, hHal⟩ :=
    LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.halasz_general_mean_value
  intro η hη
  have hBev : ∀ᶠ B : ℝ in atTop, C * ((B + 1) * Real.exp (-B)) < η / 8 := by
    have := tendsto_add_one_mul_exp_neg.const_mul C
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨B, hB0, hBη⟩ := ((eventually_ge_atTop 0).and hBev).exists
  have hNev : ∀ᶠ N : ℕ in atTop, C * (Real.log (Real.log N) / Real.log N) < η / 8 := by
    have := tendsto_loglog_div_log.const_mul C
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hNev
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp eventually_log_two_mul_pow_le
  refine ⟨B, max (max (X₀ + 1) ((N₂ : ℝ) + 1)) X₃, ?_⟩
  intro f hf hmult hf1 X t hX1 hX ht hmin ht1 hUT
  have hXX₀ : X₀ + 1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX1)
  have hXN₂ : (N₂ : ℝ) + 1 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX1)
  have hXX₃ : X₃ ≤ X := (le_max_right _ _).trans hX1
  by_contra hcon
  push Not at hcon
  have hX0 : 0 < X := by linarith
  set F := twistBy f t with hF
  have hFb := norm_twistBy_le hf t
  have hFm := coprimeMultiplicative_twistBy hmult t
  have hF1 := twistBy_one hf1 t
  -- the twisted means up to `X` and `2X`
  have hfl : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, F n =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, F n - ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F n := by
    rw [Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
      ← Finset.sum_Ioc_consecutive F (Nat.zero_le ⌊X⌋₊) hfl]
    ring
  have hM : mrMean f X t = (X : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, F n := rfl
  have hbig : η * X ≤ ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, F n‖ +
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F n‖ := by
    have h1 : η * X ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, F n‖ := by
      rw [hM, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0] at hcon
      have := mul_le_mul_of_nonneg_left hcon hX0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hX0.ne', one_mul, mul_comm] at this
    rw [hsplit] at h1
    exact h1.trans (norm_sub_le _ _)
  -- one of the two means is large
  obtain ⟨x, hx2, hXx, hxX, hlarge⟩ : ∃ x : ℝ, 2 ≤ x ∧ X ≤ x ∧ x ≤ 2 * X ∧
      η / 4 ≤ x⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ := by
    by_cases hc : η * X / 2 ≤ ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, F n‖
    · refine ⟨2 * X, by linarith, by linarith, le_rfl, ?_⟩
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith
    · push Not at hc
      refine ⟨X, hX, le_rfl, by linarith, ?_⟩
      rw [le_inv_mul_iff₀ hX0]
      have := mul_pos hη hX0
      linarith
  have hx0 : 0 < x := by linarith
  have hfloor := Nat.lt_floor_add_one x
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hNX₀ : X₀ ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by linarith
  have hNN₂ : N₂ ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
  have hN1 : (1 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast this
  -- Halász (`LambertDigits`)
  have hnot : ¬ ∀ s ∈ Set.Icc (-(Real.log ((⌊x⌋₊ : ℕ) : ℝ) ^ 8))
      (Real.log ((⌊x⌋₊ : ℕ) : ℝ) ^ 8),
      B ≤ LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.squaredDistance F
        (LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.mrtArchimedeanTwist s)
        ⌊x⌋₊ := by
    intro hall
    have h := hHal ⌊x⌋₊ hNX₀ F hF1 (fun m n hm hn hmn => hFm m n hm hn hmn)
      (fun n _ => hFb n) B hB0 hall
    set a := (B + 1) * Real.exp (-B) with ha
    set b := Real.log (Real.log ((⌊x⌋₊ : ℕ) : ℝ)) / Real.log ((⌊x⌋₊ : ℕ) : ℝ) with hb
    have hCab : C * (a + b) < η / 4 := by
      have := hN₂ _ hNN₂
      rw [mul_add]; linarith
    have key : x⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ < η / 4 := by
      rcases le_or_gt (a + b) 0 with hab | hab
      · have h0 : C * ((⌊x⌋₊ : ℕ) : ℝ) * (a + b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hab
        have : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ ≤ 0 := h.trans h0
        have : x⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx0.le) this
        linarith
      · have h2 : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ ≤ C * x * (a + b) :=
          h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNx hC.le) hab.le)
        have h3 : x⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ ≤ C * (a + b) := by
          rw [inv_mul_le_iff₀ hx0]
          calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ ≤ C * x * (a + b) := h2
            _ = x * (C * (a + b)) := by ring
        linarith
    linarith
  push Not at hnot
  obtain ⟨y, hy, hyB⟩ := hnot
  rw [squaredDistance_eq_mrDistSq, mrDistSq_twistBy] at hyB
  have hXB : mrDistSq X f (t + y) < B := lt_of_le_of_lt (mrDistSq_mono hf _ hXx) hyB
  have hyX : |y| ≤ X := by
    have h1 : |y| ≤ Real.log ((⌊x⌋₊ : ℕ) : ℝ) ^ 8 := abs_le.mpr ⟨hy.1, hy.2⟩
    have h2 : Real.log ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * X) :=
      Real.log_le_log (by linarith) (hNx.trans hxX)
    have h3 : Real.log ((⌊x⌋₊ : ℕ) : ℝ) ^ 8 ≤ Real.log (2 * X) ^ 8 :=
      pow_le_pow_left₀ (Real.log_nonneg hN1) h2 8
    exact h1.trans (h3.trans (hX₃ X hXX₃))
  have hty : |t + y| ≤ 2 * X := by
    calc |t + y| ≤ |t| + |y| := abs_add_le t y
      _ ≤ X + X := add_le_add ht hyX
      _ = 2 * X := by ring
  by_cases h1 : 1 ≤ |t + y|
  · exact absurd (hUT (t + y) h1 hty) (not_le.mpr hXB)
  · push Not at h1
    have hcand : mrDistSq X f t ≤ mrDistSq X f (t + y) := hmin (t + y) (by linarith)
    have := hUT t ht1 (by linarith)
    linarith

end

end GelfondSarnak.Morphic
