import GelfondSarnak.Morphic.MRPretCore
import GelfondSarnak.Morphic.ZeroFreqRepelled

/-!
# The pretentious case of MR Theorem 1.7: from the model difference to the windows

Matomäki–Radziwiłł, arXiv:2007.04290v1, proof of Theorem 1.7 in the pretentious case, the last
step: on `(N, 2N]` write `f = 2b + m n^{iτ}` with `b = (f − m n^{iτ})/2`. For a window
`(x, x + H] ⊆ (N, 2N]`,

`H⁻¹∑_{x<n≤x+H} f(n) − I(x)·μ = 2H⁻¹∑ b(n) + m(H⁻¹∑ n^{iτ} − I(x)) + (m − μ)I(x)`,

where `I(x) = H⁻¹∫_x^{x+H} v^{iτ} dv` and `μ = X⁻¹∑_{X<n≤2X} f(n)n^{−iτ}`. The middle term is
`O(H/N)` (`pret_window_twist`), the last one is small because `m` is close to `μ`
(`pret_mean_close`), and the first one is the short sum of `b`. The windows that leave `(N, 2N]`
are at most `H + 1` (`pret_sum_bound`).

* `pret_dist_double`: the distance at `2N` exceeds the distance at `N` by at most `2`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Finset MeasureTheory GelfondSarnak.MorphicInputs
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- `conj(n^{iτ}) = n^{−iτ}`. -/
theorem pret_conj_twist (τ : ℝ) (n : ℕ) :
    (starRingEnd ℂ) (mrtArchimedeanTwist τ n) =
      Complex.exp (((-(τ * Real.log n)) : ℝ) * Complex.I) := by
  unfold mrtArchimedeanTwist
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `∑_{n≤K} g(n) − ∑_{n≤N} g(n) = ∑_{N<n≤K} g(n)`. -/
theorem pret_phaseMean_diff (g : ℕ → ℂ) {N K : ℕ} (hNK : N ≤ K) :
    halaszPhaseMean g 0 K - halaszPhaseMean g 0 N = ∑ n ∈ Ioc N K, g n := by
  have hIcc : ∀ k, Icc 1 k = Ioc 0 k := fun k => by ext n; simp only [mem_Icc, mem_Ioc]; omega
  have h : ∀ k, halaszPhaseMean g 0 k = ∑ n ∈ Ioc 0 k, g n := fun k => by
    unfold halaszPhaseMean
    rw [hIcc]
    exact Finset.sum_congr rfl fun n _ => by rw [rv_pp_zero, mul_one]
  rw [h, h, ← Finset.sum_Ioc_consecutive g (Nat.zero_le N) hNK]
  ring

/-- `|H⁻¹∑_{x<n≤x+H} n^{iτ} − H⁻¹∫_x^{x+H} v^{iτ} dv| ≤ 2H/x` for `|τ| ≤ 1`. -/
theorem pret_window_twist {x H : ℕ} (hx : 1 ≤ x) (hH : 1 ≤ H) {τ : ℝ} (hτ : |τ| ≤ 1) :
    ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), mrtArchimedeanTwist τ n - mrIntegralFactor x H τ‖ ≤
      2 * H / x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  set c := Complex.exp (((τ * Real.log x : ℝ) : ℂ) * Complex.I) with hc
  have hI := norm_mrIntegralFactor_sub_le hx0 hH0 τ
  have hIc : ‖mrIntegralFactor x H τ - c‖ ≤ H / x := by
    refine hI.trans ?_
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) hτ
  have hterm : ∀ n ∈ Ioc x (x + H), ‖mrtArchimedeanTwist τ n - c‖ ≤ H / x := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hnr : (x : ℝ) < n := by exact_mod_cast hn1
    have hn2r : (n : ℝ) ≤ x + H := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    refine (norm_exp_sub_exp_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hτ).trans ?_
    have h1 : Real.log n - Real.log x = Real.log (n / x) := (Real.log_div hn0.ne' hx0.ne').symm
    have h2 : 0 ≤ Real.log (n / x) := Real.log_nonneg (by rw [le_div_iff₀ hx0]; linarith)
    have h3 : Real.log (n / x) ≤ n / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [h1, abs_of_nonneg h2]
    calc Real.log (n / x) ≤ n / x - 1 := h3
      _ = (n - x) / x := by field_simp
      _ ≤ H / x := div_le_div_of_nonneg_right (by linarith) hx0.le
  have hsum : (H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), mrtArchimedeanTwist τ n - c =
      (H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), (mrtArchimedeanTwist τ n - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, show x + H - x = H by omega,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hH0.ne'), one_mul]
  have hZ : ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), mrtArchimedeanTwist τ n - c‖ ≤ H / x := by
    rw [hsum, norm_mul, norm_inv, Complex.norm_natCast]
    have hb : ‖∑ n ∈ Ioc x (x + H), (mrtArchimedeanTwist τ n - c)‖ ≤ H * (H / x) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ioc x (x + H), ‖mrtArchimedeanTwist τ n - c‖
          ≤ ∑ _n ∈ Ioc x (x + H), (H : ℝ) / x := Finset.sum_le_sum hterm
        _ = H * (H / x) := by
            rw [Finset.sum_const, Nat.card_Ioc, show x + H - x = H by omega, nsmul_eq_mul]
    calc (H : ℝ)⁻¹ * ‖∑ n ∈ Ioc x (x + H), (mrtArchimedeanTwist τ n - c)‖
        ≤ (H : ℝ)⁻¹ * (H * (H / x)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = H / x := by field_simp
  have e : (H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), mrtArchimedeanTwist τ n - mrIntegralFactor x H τ =
      ((H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), mrtArchimedeanTwist τ n - c) -
        (mrIntegralFactor x H τ - c) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have : 2 * (H : ℝ) / x = H / x + H / x := by ring
  linarith

/-- The model coefficient `m` is close to the long mean `μ = X⁻¹∑_{X<n≤2X} f(n)n^{−iτ}` when
`∑_{N<n≤2N} f(n)n^{−iτ}` is close to `Nm` (`N = ⌊X⌋`). -/
theorem pret_mean_close {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {X : ℝ} (hX : 1 ≤ X) (τ : ℝ)
    {m : ℂ} (hm : ‖m‖ ≤ 1) {K : ℝ}
    (hK : ‖halaszPhaseMean (halaszTwistedFunction f τ) 0 (2 * ⌊X⌋₊) -
      halaszPhaseMean (halaszTwistedFunction f τ) 0 ⌊X⌋₊ - (⌊X⌋₊ : ℂ) * m‖ ≤ K) :
    ‖m - mrMean f X τ‖ ≤ (K + 2) / X := by
  set N := ⌊X⌋₊ with hN
  set g := halaszTwistedFunction f τ with hg
  have hX0 : 0 < X := by linarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hXN : X < N + 1 := Nat.lt_floor_add_one X
  have hK2 : 2 * N ≤ ⌊2 * X⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hK2' : ⌊2 * X⌋₊ ≤ 2 * N + 1 := by
    have hlt : ⌊2 * X⌋₊ < N + (N + 2) := by
      rw [Nat.floor_lt (by linarith)]
      push_cast
      linarith
    omega
  have hsum : ∑ n ∈ Ioc N ⌊2 * X⌋₊, f n * Complex.exp (((-(τ * Real.log n)) : ℝ) * Complex.I) =
      halaszPhaseMean g 0 ⌊2 * X⌋₊ - halaszPhaseMean g 0 N := by
    rw [pret_phaseMean_diff g (by omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hg, halaszTwistedFunction, pret_conj_twist]
  have htail : ‖halaszPhaseMean g 0 ⌊2 * X⌋₊ - halaszPhaseMean g 0 (2 * N)‖ ≤ 1 := by
    rw [pret_phaseMean_diff g hK2]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Ioc (2 * N) ⌊2 * X⌋₊, ‖g n‖ ≤ ∑ _n ∈ Ioc (2 * N) ⌊2 * X⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [hg, halaszTwistedFunction, norm_mul, Complex.norm_conj, mrtArchimedeanTwist_norm,
            mul_one]
          exact hf n
      _ = ((⌊2 * X⌋₊ - 2 * N : ℕ) : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast (show ⌊2 * X⌋₊ - 2 * N ≤ 1 by omega)
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have e : m - mrMean f X τ = (X : ℂ)⁻¹ * (((X : ℂ) - N) * m -
      (halaszPhaseMean g 0 (2 * N) - halaszPhaseMean g 0 N - (N : ℂ) * m) -
      (halaszPhaseMean g 0 ⌊2 * X⌋₊ - halaszPhaseMean g 0 (2 * N))) := by
    rw [mrMean, hsum]
    field_simp
    ring
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0, ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ hX0.le
  have h1 : ‖((X : ℂ) - N) * m‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖(X : ℂ) - N‖ ≤ 1 := by
      rw [show (X : ℂ) - N = ((X - N : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    nlinarith [norm_nonneg ((X : ℂ) - N), norm_nonneg m]
  have h2 := norm_sub_le (((X : ℂ) - N) * m)
    (halaszPhaseMean g 0 (2 * N) - halaszPhaseMean g 0 N - (N : ℂ) * m)
  have h3 := norm_sub_le (((X : ℂ) - N) * m -
    (halaszPhaseMean g 0 (2 * N) - halaszPhaseMean g 0 N - (N : ℂ) * m))
    (halaszPhaseMean g 0 ⌊2 * X⌋₊ - halaszPhaseMean g 0 (2 * N))
  linarith

/-- The mean square over `[X, 2X]` from the short sums of `b = 1_{(N,2N]}(f − m n^{iτ})/2` over
the integer origins `N ≤ x < 2N`, the size of `m − μ` and the windows that leave `(N, 2N]`. -/
theorem pret_sum_bound {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {H : ℕ} (hH : 1 ≤ H) {X : ℝ}
    (hX : 2 ≤ X) (hHN : H ≤ ⌊X⌋₊) {τ : ℝ} (hτ : |τ| ≤ 1) {m : ℂ} (hm : ‖m‖ ≤ 1) {S Δ : ℝ}
    (hS : ∑ k ∈ range ⌊X⌋₊, ‖∑ n ∈ Ioc (⌊X⌋₊ + k) (⌊X⌋₊ + k + H),
      pretDiff f (mrtArchimedeanTwist τ) m ⌊X⌋₊ n‖ ≤ H * S)
    (hΔ : ‖m - mrMean f X τ‖ ≤ Δ) :
    ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n -
      mrIntegralFactor x H τ * mrMean f X τ‖ ^ 2 ≤
      12 * S + 24 + (⌊X⌋₊ + 2) * (3 * (2 * H / ⌊X⌋₊) ^ 2 + 9 * Δ) + 9 * (H + 1) := by
  set N := ⌊X⌋₊ with hN
  set μ := mrMean f X τ with hμdef
  set F₀ := mrtArchimedeanTwist τ with hF₀
  set b := pretDiff f F₀ m N with hb
  have hX0 : 0 < X := by linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hXN : X < N + 1 := Nat.lt_floor_add_one X
  have hN1 : 1 ≤ N := hH.trans hHN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hμ : ‖μ‖ ≤ 2 := norm_mrMean_le hf (by linarith) τ
  obtain ⟨_, _, hF₀b⟩ := pret_twist_props τ
  have hbb : ∀ n, ‖b n‖ ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [hb, pretDiff]
    · exact pret_diff_oneBounded (fun n _ => hf n) hF₀b hm N n hpos
  set g : ℕ → ℝ := fun x => ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), b n‖ with hg
  have hg1 : ∀ x, g x ≤ 1 := fun x => norm_shortMean_le hbb hH x
  have hg0 : ∀ x, 0 ≤ g x := fun x => norm_nonneg _
  set w : ℝ := 2 * H / N with hw
  have hw0 : 0 ≤ w := by positivity
  have hΔ3 : ‖m - μ‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans hΔ
  set c : ℝ := 3 * w ^ 2 + 9 * Δ with hc
  have hc0 : 0 ≤ c := by positivity
  -- one window
  have hpt : ∀ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n -
      mrIntegralFactor x H τ * μ‖ ^ 2 ≤ 12 * g x + c + 9 * (if 2 * N < x + H then 1 else 0) := by
    intro x hx
    have hxN : N ≤ x := (Nat.floor_le_ceil X).trans (Finset.mem_Icc.mp hx).1
    have hI1 : ‖mrIntegralFactor x H τ‖ ≤ 1 := norm_mrIntegralFactor_le _ hH0 _
    split_ifs with hbad
    · -- a window that leaves `(N, 2N]`
      have hs : ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n‖ ≤ 1 := norm_shortMean_le hf hH x
      have hIμ : ‖mrIntegralFactor x H τ * μ‖ ≤ 2 := by
        rw [norm_mul]
        nlinarith [norm_nonneg μ, norm_nonneg (mrIntegralFactor x H τ)]
      have h1 : ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n - mrIntegralFactor x H τ * μ‖ ≤ 3 :=
        (norm_sub_le _ _).trans (by linarith)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have := hg0 x
      nlinarith
    · -- a window inside `(N, 2N]`
      push Not at hbad
      have hfx : ∑ n ∈ Ioc x (x + H), f n =
          2 * ∑ n ∈ Ioc x (x + H), b n + m * ∑ n ∈ Ioc x (x + H), F₀ n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn' : n ∈ Ioc N (2 * N) := by
          simp only [Finset.mem_Ioc] at hn ⊢
          omega
        simp only [hb, pretDiff, hn', ↓reduceIte]
        ring
      have e : (H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n - mrIntegralFactor x H τ * μ =
          2 * ((H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), b n) +
          m * ((H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), F₀ n - mrIntegralFactor x H τ) +
          (m - μ) * mrIntegralFactor x H τ := by
        rw [hfx]; ring
      have hZ := pret_window_twist (hN1.trans hxN) hH hτ
      have hZw : ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), F₀ n - mrIntegralFactor x H τ‖ ≤ w := by
        refine hZ.trans ?_
        rw [hw]
        exact div_le_div_of_nonneg_left (by positivity) hN0 (by exact_mod_cast hxN)
      have h1 : ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n - mrIntegralFactor x H τ * μ‖ ≤
          2 * g x + w + ‖m - μ‖ := by
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ ?_)) ?_)
        · exact le_of_eq (by rw [norm_mul, Complex.norm_ofNat])
        · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hZw
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hI1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hgg : g x ^ 2 ≤ g x := by nlinarith [hg1 x, hg0 x]
      have hdd : ‖m - μ‖ ^ 2 ≤ 3 * Δ := by nlinarith [norm_nonneg (m - μ)]
      have h3 : (2 * g x + w + ‖m - μ‖) ^ 2 ≤ 3 * (4 * g x ^ 2 + w ^ 2 + ‖m - μ‖ ^ 2) := by
        nlinarith [sq_nonneg (2 * g x - w), sq_nonneg (2 * g x - ‖m - μ‖),
          sq_nonneg (w - ‖m - μ‖)]
      rw [hc]
      linarith
  -- the sum
  have hsub : Icc ⌈X⌉₊ ⌊2 * X⌋₊ ⊆ Ico N (N + (N + 2)) := by
    intro x hx
    rw [mem_Icc] at hx
    rw [mem_Ico]
    refine ⟨(Nat.floor_le_ceil X).trans hx.1, lt_of_le_of_lt hx.2 ?_⟩
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  have hK2' : ⌊2 * X⌋₊ ≤ 2 * N + 1 := by
    have hlt : ⌊2 * X⌋₊ < N + (N + 2) := by
      rw [Nat.floor_lt (by linarith)]
      push_cast
      linarith
    omega
  have hbadc : ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, (if 2 * N < x + H then (1 : ℝ) else 0) ≤ H + 1 := by
    rw [Finset.sum_boole]
    have hsub2 : (Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun x => 2 * N < x + H) ⊆
        Ioc (2 * N - H) (2 * N + 1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
      omega
    have hc2 := Finset.card_le_card hsub2
    rw [Nat.card_Ioc] at hc2
    have : ((2 * N + 1 - (2 * N - H) : ℕ) : ℝ) = H + 1 := by
      rw [show 2 * N + 1 - (2 * N - H) = H + 1 by omega]
      push_cast; ring
    calc (((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun x => 2 * N < x + H)).card : ℝ)
        ≤ ((2 * N + 1 - (2 * N - H) : ℕ) : ℝ) := by exact_mod_cast hc2
      _ = H + 1 := this
  have hsum : ∑ x ∈ Ico N (N + (N + 2)), (12 * g x + c) =
      12 * ((∑ k ∈ range N, g (N + k)) + g (N + N) + g (N + (N + 1))) + (N + 2) * c := by
    rw [Finset.sum_Ico_eq_sum_range, show N + (N + 2) - N = N + 2 by omega,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      Finset.sum_range_succ, Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring
  have hgS : ∑ k ∈ range N, g (N + k) ≤ S := by
    have e : ∑ k ∈ range N, g (N + k) =
        (H : ℝ)⁻¹ * ∑ k ∈ range N, ‖∑ n ∈ Ioc (N + k) (N + k + H), b n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hg, norm_mul, norm_inv, Complex.norm_natCast]
    rw [e, inv_mul_le_iff₀ hH0]
    exact hS
  calc ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖(H : ℂ)⁻¹ * ∑ n ∈ Ioc x (x + H), f n -
        mrIntegralFactor x H τ * μ‖ ^ 2
      ≤ ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, (12 * g x + c + 9 * (if 2 * N < x + H then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ = ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, (12 * g x + c) +
          9 * ∑ x ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, (if 2 * N < x + H then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ x ∈ Ico N (N + (N + 2)), (12 * g x + c) + 9 * (H + 1) := by
        refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by
          have := hg0 x; positivity) (by linarith)
    _ = _ := by rw [hsum]
    _ ≤ 12 * (S + 1 + 1) + (N + 2) * c + 9 * (H + 1) := by
        have := hg1 (N + N); have := hg1 (N + (N + 1)); nlinarith
    _ = _ := by rw [hc, hw]; ring

/-- The distance at `2N` is at least the distance at `N` and exceeds it by at most `2`. -/
theorem pret_dist_double {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (N : ℕ) :
    squaredDistance f g N ≤ squaredDistance f g (2 * N) ∧
      squaredDistance f g (2 * N) ≤ squaredDistance f g N + 2 := by
  have hsub : primesUpTo N ⊆ primesUpTo (2 * N) := by
    intro p hp
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hterm0 : ∀ p : ℕ, 0 ≤ (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ) := by
    intro p
    apply div_nonneg _ (Nat.cast_nonneg p)
    have h1 : (f p * (starRingEnd ℂ) (g p)).re ≤ ‖f p * (starRingEnd ℂ) (g p)‖ :=
      Complex.re_le_norm _
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [hf p, hg p, norm_nonneg (f p), norm_nonneg (g p)]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hterm0 p, ?_⟩
  unfold squaredDistance
  rw [← Finset.sum_sdiff hsub]
  have hrest : ∑ p ∈ primesUpTo (2 * N) \ primesUpTo N,
      (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ) ≤ 2 := by
    have hsub2 : primesUpTo (2 * N) \ primesUpTo N ⊆ Ioc N (2 * N) := by
      intro p hp
      simp only [primesUpTo, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ioc] at hp ⊢
      constructor
      · by_contra h
        exact hp.2 ⟨by omega, hp.1.2⟩
      · omega
    have hle : ∀ p ∈ primesUpTo (2 * N) \ primesUpTo N,
        (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ) ≤ 2 / (N + 1) := by
      intro p hp
      have hp' := Finset.mem_Ioc.mp (hsub2 hp)
      have hpN : (N : ℝ) + 1 ≤ p := by exact_mod_cast hp'.1
      have h1 : -(f p * (starRingEnd ℂ) (g p)).re ≤ ‖f p * (starRingEnd ℂ) (g p)‖ := by
        have := Complex.abs_re_le_norm (f p * (starRingEnd ℂ) (g p))
        rw [abs_le] at this
        linarith [this.1]
      rw [norm_mul, Complex.norm_conj] at h1
      have h2 : 1 - (f p * (starRingEnd ℂ) (g p)).re ≤ 2 := by
        nlinarith [hf p, hg p, norm_nonneg (f p), norm_nonneg (g p)]
      calc (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ) ≤ 2 / p :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ 2 / (N + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpN
    calc _ ≤ ∑ _p ∈ primesUpTo (2 * N) \ primesUpTo N, (2 : ℝ) / (N + 1) :=
          Finset.sum_le_sum hle
      _ = ((primesUpTo (2 * N) \ primesUpTo N).card : ℝ) * (2 / (N + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 / (N + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_le_card hsub2
          rw [Nat.card_Ioc, show 2 * N - N = N by omega] at this
          exact_mod_cast this
      _ ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith
  linarith

end

end GelfondSarnak.Morphic
