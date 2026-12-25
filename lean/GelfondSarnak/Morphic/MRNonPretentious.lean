import GelfondSarnak.Morphic.ZeroFreqSqrt
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszFirstOriginalMean
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ShortSumSampling
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTRieszEstimate
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTWeakVKApplications
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszWeakHurwitzTheorem

/-!
# The non-pretentious case of MR Theorem 1.7 in mean square, from `LambertDigits`

The mean-square form of Matomäki–Radziwiłł, arXiv:2007.04290v1, Theorem 1.7, with the rate
`(log H)^{−1/2}`, splits at the distance `log log H`. If
`∑_{p≤X}(1 − Re f(p)p^{−is})/p > log log H` for all `|s| ≤ 2X`, then

* the short means are small on average: Matomäki–Radziwiłł–Tao [MRT 2015, Theorem A.1] in
  the `LambertDigits` form `halasz_first_original_short_mean` (with `mrt_weak_hurwitz_growth` for
  its two inputs) gives `(NH)⁻¹∫_N^{2N}|∑_{x<n≤x+H} f(n)| dx ≪ log log H/log H + e^{−M/2} + (log
  N)^{−1/700}`;
* the main term is small: Halász's theorem in the `LambertDigits` form
  `halasz_general_mean_value`, applied to `f(n)n^{−it}` at `X` and `2X`, gives
  `|X⁻¹∑_{X<n≤2X} f(n)n^{−it}| ≪ (M + 1)e^{−M} + o(1)`;

with `M = log log H` both are `O((log H)^{−1/2})`, and the minimizer `t` exists by compactness.
The pretentious case that the paper needs is `MorphicInputs.MRPretentiousNear`; both cases are
combined in `ZeroFreqRepelled.lean`.

* `integral_window_eq_sum`: the integral of the `LambertDigits` moving short sum over
  `[N, 2N]` is the sum over the integer origins `N ≤ x < 2N`;
* `exists_mrDistSq_min`: a minimizer `t_{f,X}` of Definition 1.6 exists.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset GelfondSarnak.MorphicInputs
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- The integral of the `LambertDigits` short sum over `[N, 2N]` is the sum over the integer
origins. -/
theorem integral_window_eq_sum (b : ℕ → ℂ) (N H : ℕ) :
    (∫ y in (N : ℝ)..(2 * N), ‖shortExponentialSum b H 0 y‖) =
      ∑ k ∈ range N, ‖∑ n ∈ Ioc (N + k) (N + k + H), b n‖ := by
  have hval : ∀ v : ℕ, ‖shortExponentialSum b H 0 (v : ℝ)‖ = ‖∑ n ∈ Ioc v (v + H), b n‖ := by
    intro v
    rw [shortExponentialSum_at_nat, Finset.Icc_add_one_left_eq_Ioc]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [additiveCharacter]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (a := fun k : ℕ => ((N + k : ℕ) : ℝ)) (f := fun y => ‖shortExponentialSum b H 0 y‖) (n := N)
    (fun k _ => by
      have := shortExponentialSum_unit_integrable b H 0 (N + k)
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this)
  have e0 : ((N + 0 : ℕ) : ℝ) = N := by simp
  have eN : ((N + N : ℕ) : ℝ) = 2 * N := by push_cast; ring
  rw [e0, eN] at hadj
  rw [← hadj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e1, integral_shortExponentialSum_unit, hval]

/-- The cutoff of `mrDistSq` is `⌊X⌋`. -/
theorem mrDistSq_floor (X : ℝ) (f : ℕ → ℂ) (s : ℝ) :
    mrDistSq ((⌊X⌋₊ : ℕ) : ℝ) f s = mrDistSq X f s := by
  unfold mrDistSq
  rw [Nat.floor_natCast]

/-- A minimizer `t_{f,X}` of Definition 1.6 exists. -/
theorem exists_mrDistSq_min (X : ℝ) (hX : 0 ≤ X) (f : ℕ → ℂ) :
    ∃ t : ℝ, |t| ≤ X ∧ ∀ s : ℝ, |s| ≤ X → mrDistSq X f t ≤ mrDistSq X f s := by
  have hc : Continuous fun s => mrDistSq X f s := by
    unfold mrDistSq
    fun_prop
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (-X) X)).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) hc.continuousOn
  exact ⟨t, abs_le.mpr ht, fun s hs => isMinOn_iff.mp hmin s (abs_le.mp hs)⟩

theorem log_add_one_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y + 1 ≤ 2 * Real.sqrt y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h
  linarith [Real.sqrt_nonneg y]

/-- The mean square over `[X, 2X]` from the short sums over the integer origins
`⌊X⌋ ≤ x < 2⌊X⌋` and the size of the main term. -/
theorem sum_sq_le_of_short {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {H : ℕ} (hH : 1 ≤ H) {X : ℝ}
    (hX : 2 ≤ X) (t S : ℝ)
    (hS : ∑ k ∈ range ⌊X⌋₊, ‖∑ n ∈ Ioc (⌊X⌋₊ + k) (⌊X⌋₊ + k + H), f n‖ ≤ H * S) :
    ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n -
      mrIntegralFactor x H t * mrMean f X t‖ ^ 2 ≤ 2 * S + 4 + 8 * X * ‖mrMean f X t‖ := by
  set N := ⌊X⌋₊ with hN
  set m := mrMean f X t with hm
  have hX0 : 0 < X := by linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hXN : X < N + 1 := Nat.lt_floor_add_one X
  have hm2 : ‖m‖ ≤ 2 := norm_mrMean_le hf (by linarith) t
  set g : ℕ → ℝ := fun x => ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n‖ with hg
  have hg1 : ∀ x, g x ≤ 1 := fun x => norm_shortMean_le hf hH x
  have hg0 : ∀ x, 0 ≤ g x := fun x => norm_nonneg _
  have hpt : ∀ x : ℕ, ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n - mrIntegralFactor x H t * m‖ ^ 2 ≤
      2 * g x + 2 * ‖m‖ ^ 2 := by
    intro x
    have hI : ‖mrIntegralFactor x H t * m‖ ≤ ‖m‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_mrIntegralFactor_le _ hH0 _)
    have h1 := norm_sub_le ((H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n) (mrIntegralFactor x H t * m)
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hI 2
    have ha2 : g x ^ 2 ≤ g x := by nlinarith [hg1 x, hg0 x]
    have hab : (g x + ‖mrIntegralFactor x H t * m‖) ^ 2 ≤
        2 * g x ^ 2 + 2 * ‖mrIntegralFactor x H t * m‖ ^ 2 := by
      nlinarith [sq_nonneg (g x - ‖mrIntegralFactor x H t * m‖)]
    have e : ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n‖ = g x := rfl
    rw [e] at hd2
    linarith
  have hsub : Icc ⌈X⌉₊ ⌊2 * X⌋₊ ⊆ Ico N (N + (N + 2)) := by
    intro x hx
    rw [mem_Icc] at hx
    rw [mem_Ico]
    refine ⟨(Nat.floor_le_ceil X).trans hx.1, lt_of_le_of_lt hx.2 ?_⟩
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  have hsum : ∑ x ∈ Ico N (N + (N + 2)), (2 * g x + 2 * ‖m‖ ^ 2) =
      2 * ((∑ k ∈ range N, g (N + k)) + g (N + N) + g (N + (N + 1))) +
        2 * (N + 2) * ‖m‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, show N + (N + 2) - N = N + 2 by omega,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      Finset.sum_range_succ, Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring
  have hgS : ∑ k ∈ range N, g (N + k) ≤ S := by
    have e : ∑ k ∈ range N, g (N + k) =
        (H : ℝ)⁻¹ * ∑ k ∈ range N, ‖∑ n ∈ Ioc (N + k) (N + k + H), f n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hg, norm_mul, norm_inv, Complex.norm_natCast]
    rw [e, inv_mul_le_iff₀ hH0]
    exact hS
  have hm4 : 2 * ((N : ℝ) + 2) * ‖m‖ ^ 2 ≤ 8 * X * ‖m‖ := by
    have h1 : ‖m‖ ^ 2 ≤ 2 * ‖m‖ := by nlinarith [norm_nonneg m]
    have h2 : (N : ℝ) + 2 ≤ 2 * X := by linarith
    have h3 : 0 ≤ ‖m‖ := norm_nonneg m
    nlinarith
  calc ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n -
        mrIntegralFactor x H t * m‖ ^ 2
      ≤ ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, (2 * g x + 2 * ‖m‖ ^ 2) := Finset.sum_le_sum fun x _ => hpt x
    _ ≤ ∑ x ∈ Ico N (N + (N + 2)), (2 * g x + 2 * ‖m‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by
          have := hg0 x; positivity
    _ = _ := hsum
    _ ≤ 2 * (S + 1 + 1) + 8 * X * ‖m‖ := by
        have := hg1 (N + N); have := hg1 (N + (N + 1)); linarith
    _ = 2 * S + 4 + 8 * X * ‖m‖ := by ring

/-- Matomäki–Radziwiłł–Tao [MRT 2015, Theorem A.1] in the `LambertDigits` form
`halasz_first_original_short_mean`, read on the integer origins `N ≤ x < 2N`: if
`∑_{p≤N}(1 − Re f(p)p^{−iu})/p ≥ M` for `|u| ≤ N`, then
`∑_{N≤x<2N} |∑_{x<n≤x+H} f(n)| ≤ HN·C(log log H/log H + e^{−M/2} + (log N)^{−1/700})`. -/
theorem short_sum_moment : ∃ Cs Hs : ℝ, 0 < Cs ∧ 1 ≤ Hs ∧ ∀ᶠ N : ℕ in atTop,
    ∀ H : ℕ, Hs ≤ H → (H : ℝ) ≤ Real.exp (Real.sqrt (Real.log N)) →
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → CoprimeMultiplicative f → f 1 = 1 →
    ∀ M : ℝ, 0 ≤ M → (∀ u : ℝ, |u| ≤ N → M ≤ mrDistSq (N : ℝ) f u) →
      ∑ k ∈ range N, ‖∑ n ∈ Ioc (N + k) (N + k + H), f n‖ ≤
        H * (N * (Cs * (Real.log (Real.log H) / Real.log H + Real.exp (-M / 2) +
          (Real.log N) ^ (-1 / 700 : ℝ)))) := by
  obtain ⟨Cs, Hs, hCs, hHs, hshort⟩ := halasz_first_original_short_mean
    mrt_weak_hurwitz_growth.prime_sparse mrt_weak_hurwitz_growth.high_prime 500000 le_rfl
  refine ⟨Cs, Hs, hCs, hHs, ?_⟩
  filter_upwards [hshort, eventually_ge_atTop 1] with N hN hN1
  intro H hH hHN f hf hm h1 M hM hd
  have h := hN N le_rfl (Nat.le_self_pow (by norm_num) N) H hH hHN f h1
    (fun m n hm' hn hmn => hm m n hm' hn hmn) (fun n _ => hf n) M hM (fun u hu => by
      have e := squaredDistance_eq_mrDistSq (N : ℝ) f u
      rw [Nat.floor_natCast] at e
      rw [e]
      exact hd u hu)
  rw [integral_window_eq_sum] at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le (by linarith) hH
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- Halász's theorem in the `LambertDigits` form `halasz_general_mean_value`, applied to
`f(n)n^{−it}` at `X` and `2X`: if `∑_{p≤X}(1 − Re f(p)p^{−is})/p > B` for all `|s| ≤ 2X`, then
`|X⁻¹∑_{X<n≤2X} f(n)n^{−it}| ≤ 3C((B + 1)e^{−B} + ε)` for every `|t| ≤ X`. -/
theorem mrMean_halasz : ∃ Ch Xh : ℝ, 0 < Ch ∧ ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    CoprimeMultiplicative f → f 1 = 1 → ∀ X t B ε : ℝ, 2 ≤ X → Xh ≤ (⌊X⌋₊ : ℝ) →
    Real.log (2 * X) ^ 8 ≤ X → |t| ≤ X → 0 ≤ B →
    (∀ s : ℝ, |s| ≤ 2 * X → B < mrDistSq X f s) →
    (∀ N' : ℕ, ⌊X⌋₊ ≤ N' → Real.log (Real.log N') / Real.log N' ≤ ε) → 0 ≤ ε →
      ‖mrMean f X t‖ ≤ 3 * Ch * ((B + 1) * Real.exp (-B) + ε) := by
  obtain ⟨Ch, Xh, hCh, hHal⟩ := halasz_general_mean_value
  refine ⟨Ch, Xh, hCh, ?_⟩
  intro f hf hm h1 X t B ε hX hXh hlog8 ht hB hfar hε hε0
  have hX0 : 0 < X := by linarith
  set F := twistBy f t with hF
  have hFb := norm_twistBy_le hf t
  have hFm := coprimeMultiplicative_twistBy hm t
  have hF1 := twistBy_one h1 t
  set a := (B + 1) * Real.exp (-B) + ε with ha
  have ha0 : 0 ≤ a := by positivity
  have hX1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hbd : ∀ N' : ℕ, ⌊X⌋₊ ≤ N' → (N' : ℝ) ≤ 2 * X →
      ‖∑ n ∈ Icc 1 N', F n‖ ≤ Ch * N' * a := by
    intro N' hN' hN'2
    have hN'1 : (1 : ℝ) ≤ N' := by exact_mod_cast hX1.trans hN'
    have h := hHal N' (hXh.trans (by exact_mod_cast hN')) F hF1
      (fun m n hm' hn hmn => hFm m n hm' hn hmn) (fun n _ => hFb n) B hB (fun s hs => by
        have e := squaredDistance_eq_mrDistSq (N' : ℝ) F s
        rw [Nat.floor_natCast] at e
        rw [e, hF, mrDistSq_twistBy]
        have hs' : |s| ≤ X := by
          have h1 : |s| ≤ Real.log (N' : ℝ) ^ 8 := abs_le.mpr ⟨hs.1, hs.2⟩
          have h2 : Real.log (N' : ℝ) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hN'2
          have h3 := pow_le_pow_left₀ (Real.log_nonneg hN'1) h2 8
          linarith
        have hts : |t + s| ≤ 2 * X := (abs_add_le t s).trans (by linarith)
        have hmono : mrDistSq X f (t + s) ≤ mrDistSq (N' : ℝ) f (t + s) := by
          rw [← mrDistSq_floor X f]
          exact mrDistSq_mono hf _ (by exact_mod_cast hN')
        linarith [hfar (t + s) hts])
    refine h.trans ?_
    have hl := hε N' hN'
    exact mul_le_mul_of_nonneg_left (by rw [ha]; linarith) (by positivity)
  have hfl : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit : ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, F n =
      ∑ n ∈ Icc 1 ⌊2 * X⌋₊, F n - ∑ n ∈ Icc 1 ⌊X⌋₊, F n := by
    rw [Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
      ← Finset.sum_Ioc_consecutive F (Nat.zero_le ⌊X⌋₊) hfl]
    ring
  have hM : mrMean f X t = (X : ℂ)⁻¹ * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, F n := rfl
  have hN2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hN1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
  have h1' := hbd ⌊2 * X⌋₊ hfl hN2
  have h2' := hbd ⌊X⌋₊ le_rfl (by linarith)
  rw [hM, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0, hsplit,
    inv_mul_le_iff₀ hX0]
  calc ‖∑ n ∈ Icc 1 ⌊2 * X⌋₊, F n - ∑ n ∈ Icc 1 ⌊X⌋₊, F n‖
      ≤ ‖∑ n ∈ Icc 1 ⌊2 * X⌋₊, F n‖ + ‖∑ n ∈ Icc 1 ⌊X⌋₊, F n‖ := norm_sub_le _ _
    _ ≤ Ch * ⌊2 * X⌋₊ * a + Ch * ⌊X⌋₊ * a := add_le_add h1' h2'
    _ ≤ Ch * (2 * X) * a + Ch * X * a := by gcongr
    _ = X * (3 * Ch * a) := by ring

end

end GelfondSarnak.Morphic
