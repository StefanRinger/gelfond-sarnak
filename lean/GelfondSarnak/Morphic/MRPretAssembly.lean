import GelfondSarnak.Morphic.MRPretWindows

/-!
# The pretentious case of MR Theorem 1.7, in the use-site form: proof of `MRPretentiousNear`

Matomäki–Radziwiłł, arXiv:2007.04290v1, Theorem 1.7 with Definition 1.6, in mean square, for the
functions of the paper's proof of Lemma d:short-projected (close to some `n^{is}` with `|s| < 1`,
far from every `n^{is}` with `1 ≤ |s| ≤ 2X`). The statement `MRPretentiousNear` is proved
from `LambertDigits`:

* `pret_short_eventually`: the `LambertDigits` parameters `P = (log H)^{5A}`,
  `Q = H/(log H)^{15}` and its band count `J` (as in `halasz_first_original_short_mean`),
  the short means of the model difference (`pret_short_mean`) and the `LambertDigits` rate
  `mrt_short_mean_quarter_rate`;
* the minimizer `τ` of the distance at `2N` lies in `(−1, 1)` (repulsion and
  `pret_dist_double`);
* `pret_sum_bound`, `pret_mean_close` and `pret_final_arith` give the mean square with the rate
  `(log H)^{−1/2}` (choice `M = log log H`).

Main statement: `mrPretentiousNear_holds : MRPretentiousNear`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset MeasureTheory GelfondSarnak.MorphicInputs
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- MR, proof of Theorem 1.7 (pretentious case), with the `LambertDigits` parameters: the
short means of `1_{(N,2N]}(f − m n^{iτ})/2` and the long mean of `f(n)n^{−iτ}`, with the
`LambertDigits` rate. -/
theorem pret_short_eventually : ∃ C₀ H₀ Cε : ℝ, 0 < C₀ ∧ 1 ≤ H₀ ∧ 0 ≤ Cε ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ H : ℕ, H₀ ≤ H → (H : ℝ) ≤ Real.exp (Real.sqrt (Real.log N)) →
    ∀ F : ℕ → ℂ, F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ τ : ℝ, |τ| ≤ 2 * N →
    (∀ v : ℝ, |v| ≤ 2 * N → squaredDistance F (mrtArchimedeanTwist τ) (2 * N) ≤
      squaredDistance F (mrtArchimedeanTwist v) (2 * N)) →
    squaredDistance F (mrtArchimedeanTwist τ) (2 * N) ≤ Real.log (Real.log (2 * N : ℕ)) / 10 →
    ∀ M : ℝ, ∃ m : ℂ, ∃ r : ℝ, ‖m‖ ≤ 1 ∧ 0 ≤ r ∧
      (∫ x in (N : ℝ)..(2 * N),
          ‖shortExponentialSum (pretDiff F (mrtArchimedeanTwist τ) m N) H 0 x‖) /
          ((N : ℝ) * H) + 2 * r ≤
        C₀ * (Real.log (Real.log H) / Real.log H + Real.exp (-M / 2) +
          (Real.log N) ^ (-1 / 700 : ℝ)) ∧
      ‖halaszPhaseMean (halaszTwistedFunction F τ) 0 (2 * N) -
          halaszPhaseMean (halaszTwistedFunction F τ) 0 N - (N : ℂ) * m‖ ≤
        (r + Cε * (Real.log N) ^ (-3 / 50 : ℝ)) * N + 4 := by
  obtain ⟨c₁, C₂, Cc, Cren, hc₁, hC₂, hCc, hCren, hcore⟩ :=
    pret_short_mean mrt_weak_hurwitz_growth.prime_sparse mrt_weak_hurwitz_growth.high_prime
  obtain ⟨C₀, L₀, H₀, hC₀, hL₀, hH₀, hrate⟩ :=
    mrt_short_mean_quarter_rate 500000 le_rfl c₁ (2 * C₂ + 6 * Cc) hc₁ (by positivity)
  obtain ⟨H₁, hscale⟩ := eventually_atTop.mp
    ((minor_arc_first_band_scale 500000 0 (by norm_num)).and
      (minor_arc_first_band_budget_eventually 500000 le_rfl))
  refine ⟨C₀, max H₀ H₁, 16 * Cren, hC₀, hH₀.trans (le_max_left _ _), by positivity, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcore, mrt_common_final_band_from_budget,
    hlog.eventually (eventually_ge_atTop L₀), eventually_ge_atTop 2]
    with N hcore hband hLN hN2
  intro H hH₀' hHN F hF1 hFm hFb τ hτ hmin hdist M
  have hr := hrate (Real.log N) hLN H ((le_max_left _ _).trans hH₀') M
  obtain ⟨hs, hbudget⟩ := hscale H ((le_max_right _ _).trans hH₀')
  obtain ⟨hH4, hLH, hLL, hP4, _, _, hPQ, hQU, _, hlQ⟩ := hs
  set P := minorArcFirstLower 500000 H with hPdef
  set Q := minorArcFirstUpper H with hQdef
  have hL : 1 ≤ Real.log (N : ℝ) := hL₀.trans hLN
  have hHr : 0 < (H : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hQ0 : 0 < Q := by linarith
  have hQH : Q ≤ (H : ℝ) := hQU.trans
    (div_le_self hHr.le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log H)))
  have hlogH : Real.log (H : ℝ) ≤ Real.sqrt (Real.log N) := by
    have hh := Real.log_le_log hHr hHN
    simpa only [Real.log_exp] using hh
  have hlogQ : Real.log Q ≤ Real.sqrt (Real.log N) :=
    (Real.log_le_log hQ0 hQH).trans hlogH
  have hPN : 2 ≤ Real.log P := by
    rw [hPdef, minor_arc_first_lower_log]
    push_cast
    nlinarith
  have hsqrt : Real.sqrt (Real.log N) ≤ Real.log N := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith, by nlinarith⟩
  have hHN' : H ≤ N := by
    have hh := hHN.trans (Real.exp_le_exp.mpr hsqrt)
    rw [Real.exp_log hN0] at hh
    exact_mod_cast hh
  have hsize : 2 * Q ≤ (N : ℝ) := by
    have hp : (2 : ℝ) ≤ Real.log (H : ℝ) ^ 5 := hLH.trans
      (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Real.log H) (by norm_num : (5 : ℕ) ≠ 0))
    have hh := (le_div_iff₀ (pow_pos (by linarith : 0 < Real.log (H : ℝ)) 5)).mp hQU
    have hn : (H : ℝ) ≤ N := by exact_mod_cast hHN'
    nlinarith
  have hres : 2 ≤ mrtBaseResolution P Q (1 / 100) := by
    have hh := mrt_first_resolution_lower 500000 le_rfl (by linarith) (by linarith)
      (by linarith [hP4, hPQ]) hQH
    have hp : (2 : ℝ) ≤ Real.log (H : ℝ) ^ 100 := hLH.trans
      (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Real.log H) (by norm_num : (100 : ℕ) ≠ 0))
    exact hp.trans hh
  obtain ⟨J, hJ, _, hbands⟩ := hband P Q (by linarith) hlQ hlogQ hbudget
  have hH4' : 4 ≤ H := by exact_mod_cast (show (4 : ℝ) ≤ H by linarith)
  obtain ⟨hL1, hm1, hmain⟩ := hcore P Q (by linarith) hPQ hPN hlQ hbudget hres J hJ hbands H
    hH4' hHN' hsize F hF1 hFm hFb τ hτ hmin hdist
  have hR0 : 0 ≤ Real.log P / Real.log Q := div_nonneg (by linarith) (by linarith)
  refine ⟨pretMean P Q J F τ N, 3 * Cc * (Real.log P / Real.log Q), hm1, by positivity, ?_,
    hmain.trans (le_of_eq (by ring))⟩
  refine le_trans ?_ hr
  refine le_trans (add_le_add_left hL1 _) ?_
  rw [show (2 * C₂ + 6 * Cc) * (Real.log P / Real.log Q) =
    2 * C₂ * (Real.log P / Real.log Q) + 2 * (3 * Cc * (Real.log P / Real.log Q)) by ring,
    ← add_assoc]
  gcongr
  exact le_add_of_nonneg_right (Real.exp_pos _).le

/-- The final arithmetic: the mean square from the short means, the size of `m − μ`, the rate and
the thresholds in `X`. -/
theorem pret_final_arith {Nr X H L1 r ε Δ ρ C₀ δ q η : ℝ} (hN : 2 ≤ Nr) (hNX : Nr ≤ X)
    (hX : 0 < X) (hH : 1 ≤ H) (hr : 0 ≤ r) (hΔ0 : 0 ≤ Δ)
    (hC₀ : 0 ≤ C₀) (hq : 0 ≤ q) (hη : 0 ≤ η)
    (hmain : L1 + 2 * r ≤ C₀ * ρ) (hΔ : Δ ≤ r + ε + 6 / X) (hρ : ρ ≤ 3 * q + δ)
    (hδ : 12 * C₀ * δ ≤ η / 3) (hεη : 18 * ε ≤ η / 3)
    (hXη : 141 + 9 * H + 24 * H ^ 2 ≤ η / 3 * X) :
    12 * (Nr * L1) + 24 + (Nr + 2) * (3 * (2 * H / Nr) ^ 2 + 9 * Δ) + 9 * (H + 1) ≤
      (36 * C₀ * q + η) * X := by
  have hN0 : 0 < Nr := by linarith
  have a1 : (Nr + 2) * (3 * (2 * H / Nr) ^ 2) ≤ 24 * H ^ 2 := by
    have e : (Nr + 2) * (3 * (2 * H / Nr) ^ 2) = 12 * H ^ 2 * ((Nr + 2) / Nr ^ 2) := by
      field_simp
      norm_num
    rw [e]
    have h2 : (Nr + 2) / Nr ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : 0 ≤ 12 * H ^ 2 := by positivity
    nlinarith
  have a2 : (Nr + 2) * (9 * Δ) ≤ 18 * Nr * Δ := by nlinarith
  have hNX1 : Nr / X ≤ 1 := (div_le_one hX).mpr hNX
  have a3 : 18 * Nr * Δ ≤ 18 * Nr * r + 18 * Nr * ε + 108 := by
    have h1 : 18 * Nr * Δ ≤ 18 * Nr * (r + ε + 6 / X) :=
      mul_le_mul_of_nonneg_left hΔ (by positivity)
    have e : 18 * Nr * (r + ε + 6 / X) = 18 * Nr * r + 18 * Nr * ε + 108 * (Nr / X) := by ring
    nlinarith
  have a4 : 12 * (Nr * L1) + 18 * Nr * r ≤ 12 * Nr * (C₀ * ρ) := by
    have h1 := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 12 * Nr)
    nlinarith [mul_nonneg hN0.le hr]
  have a5 : 12 * Nr * (C₀ * ρ) ≤ 36 * C₀ * q * X + η / 3 * X := by
    have h1 : C₀ * ρ ≤ C₀ * (3 * q + δ) := mul_le_mul_of_nonneg_left hρ hC₀
    have h2 : 12 * Nr * (C₀ * ρ) ≤ 12 * Nr * (C₀ * (3 * q + δ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 36 * C₀ * q * Nr ≤ 36 * C₀ * q * X :=
      mul_le_mul_of_nonneg_left hNX (by positivity)
    have h4 : (12 * C₀ * δ) * Nr ≤ η / 3 * X :=
      (mul_le_mul_of_nonneg_right hδ hN0.le).trans (mul_le_mul_of_nonneg_left hNX (by positivity))
    nlinarith
  have a6 : 18 * Nr * ε ≤ η / 3 * X := by
    have := (mul_le_mul_of_nonneg_right hεη hN0.le).trans
      (mul_le_mul_of_nonneg_left hNX (by positivity : (0 : ℝ) ≤ η / 3))
    linarith
  have e : (Nr + 2) * (3 * (2 * H / Nr) ^ 2 + 9 * Δ) =
      (Nr + 2) * (3 * (2 * H / Nr) ^ 2) + (Nr + 2) * (9 * Δ) := by ring
  rw [e]
  nlinarith

/-- MR, arXiv:2007.04290v1, Theorem 1.7 in the pretentious case, in the use-site form
(`MRPretentiousNear`), proved from `LambertDigits`. -/
theorem mrPretentiousNear_holds : MRPretentiousNear := by
  obtain ⟨C₀, H₀, Cε, hC₀, hH₀, hCε, hA⟩ := pret_short_eventually
  refine ⟨36 * C₀, by positivity, max 3 ⌈H₀⌉₊, le_max_left _ _, fun H hH η hη => ?_⟩
  have hH3' : 3 ≤ H := le_of_max_le_left hH
  have hH3 : (3 : ℝ) ≤ H := by exact_mod_cast hH3'
  have hH₀' : H₀ ≤ (H : ℝ) :=
    (Nat.le_ceil H₀).trans (by exact_mod_cast le_of_max_le_right hH)
  have hH0 : (0 : ℝ) < H := by linarith
  have hH1 : 1 ≤ H := by omega
  set L := Real.log H with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hH3)
  have hL0 : 0 < L := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  set Bm := Real.log L with hBm
  have hB0 : 0 ≤ Bm := Real.log_nonneg hL1
  have hBL : Bm + 1 ≤ 2 * Real.sqrt L := log_add_one_le_two_sqrt hL0
  have hsLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have hexpB : Real.exp Bm = L := Real.exp_log hL0
  have hll : Real.log (Real.log H) / Real.log H ≤ 2 * (1 / Real.sqrt L) := by
    rw [← hL, ← hBm, mul_one_div, div_le_div_iff₀ hL0 hsL]
    nlinarith
  have hexpm : Real.exp (-Bm / 2) = 1 / Real.sqrt L := by
    rw [neg_div, Real.exp_neg, Real.exp_half, hexpB, one_div]
  -- the thresholds in `X`
  have hfl : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hNr : Tendsto (fun X : ℝ => ((⌊X⌋₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfl
  have hlogN : Tendsto (fun X : ℝ => Real.log ((⌊X⌋₊ : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNr
  have e1 := hfl.eventually hA
  have e2 : ∀ᶠ X : ℝ in atTop,
      (H : ℝ) ≤ Real.exp (Real.sqrt (Real.log ((⌊X⌋₊ : ℕ) : ℝ))) := by
    filter_upwards [hlogN.eventually_ge_atTop (L ^ 2)] with X hX
    rw [← Real.exp_log hH0]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.le_sqrt hL0.le (le_trans (by positivity) hX)]
    exact hX
  have e3 : ∀ᶠ X : ℝ in atTop,
      12 * C₀ * Real.log ((⌊X⌋₊ : ℕ) : ℝ) ^ (-1 / 700 : ℝ) < η / 3 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 700 by norm_num)).comp
      hlogN).const_mul (12 * C₀)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3))] with X hX
    have e : (-1 / 700 : ℝ) = -(1 / 700) := by norm_num
    rw [e]
    exact hX
  have e4 : ∀ᶠ X : ℝ in atTop,
      18 * (Cε * Real.log ((⌊X⌋₊ : ℕ) : ℝ) ^ (-3 / 50 : ℝ)) < η / 3 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 50 by norm_num)).comp
      hlogN).const_mul (18 * Cε)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3))] with X hX
    have e : (-3 / 50 : ℝ) = -(3 / 50) := by norm_num
    rw [e, ← mul_assoc]
    exact hX
  have e5 : ∀ᶠ X : ℝ in atTop, Real.log (Real.log H) + 2 ≤
      Real.log (Real.log ((2 * ⌊X⌋₊ : ℕ) : ℝ)) / 10 := by
    have h2 : Tendsto (fun X : ℝ => ((2 * ⌊X⌋₊ : ℕ) : ℝ)) atTop atTop := by
      have : Tendsto (fun X : ℝ => 2 * ((⌊X⌋₊ : ℕ) : ℝ)) atTop atTop :=
        hNr.const_mul_atTop (by norm_num)
      refine this.congr fun X => ?_
      push_cast; ring
    have h3 := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h2)).eventually_ge_atTop
      (10 * (Real.log (Real.log H) + 2))
    filter_upwards [h3] with X hX
    simp only [Function.comp] at hX
    linarith
  have e6 : ∀ᶠ X : ℝ in atTop, (H : ℝ) ≤ ((⌊X⌋₊ : ℕ) : ℝ) := hNr.eventually_ge_atTop H
  obtain ⟨X₀n, hX₀n⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and (e5.and
    (e6.and (eventually_ge_atTop (max 2 (3 * (141 + 9 * H + 24 * H ^ 2) / η)))))))))
  refine ⟨Real.log (Real.log H) + 3, max X₀n (max 2 (3 * (141 + 9 * H + 24 * H ^ 2) / η)),
    le_max_of_le_right (le_max_of_le_left (by norm_num)),
    fun X hX f hf hm h1 hrep hpret => ?_⟩
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩ := hX₀n X (le_of_max_le_left hX)
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hS7
  have hXη : 3 * (141 + 9 * H + 24 * H ^ 2) / η ≤ X := (le_max_right _ _).trans hS7
  have hX0 : 0 < X := by linarith
  set N := ⌊X⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hHN : H ≤ N := by exact_mod_cast hS6
  -- `f` in the `LambertDigits` terms
  have hFm : Multiplicative f := fun a b ha hb hab => hm a b ha hb hab
  have hFb : OneBounded f := fun n _ => hf n
  have htw : ∀ v : ℝ, ∀ n, ‖mrtArchimedeanTwist v n‖ ≤ 1 := fun v n =>
    (mrtArchimedeanTwist_norm v n).le
  have hdN : ∀ v : ℝ, squaredDistance f (mrtArchimedeanTwist v) N = mrDistSq X f v :=
    fun v => squaredDistance_eq_mrDistSq X f v
  have hd2N : ∀ v : ℝ, squaredDistance f (mrtArchimedeanTwist v) (2 * N) =
      mrDistSq ((2 * N : ℕ) : ℝ) f v := fun v => by
    have e := squaredDistance_eq_mrDistSq ((2 * N : ℕ) : ℝ) f v
    rw [Nat.floor_natCast] at e
    exact e
  -- the minimizer at `2N`
  obtain ⟨τ, hτ2, hτmin⟩ := exists_mrDistSq_min ((2 * N : ℕ) : ℝ) (by positivity) f
  have hτ' : |τ| ≤ 2 * (N : ℝ) := by push_cast at hτ2; exact hτ2
  have hmin' : ∀ v : ℝ, |v| ≤ 2 * (N : ℝ) → squaredDistance f (mrtArchimedeanTwist τ) (2 * N) ≤
      squaredDistance f (mrtArchimedeanTwist v) (2 * N) := fun v hv => by
    rw [hd2N, hd2N]
    exact hτmin v (by push_cast; exact hv)
  obtain ⟨s₀, hs₀, hs₀d⟩ := hpret
  have hτd : squaredDistance f (mrtArchimedeanTwist τ) (2 * N) ≤ Real.log (Real.log H) + 2 := by
    have h1 := hmin' s₀ (by linarith [abs_nonneg s₀])
    have h2 := (pret_dist_double hf (htw s₀) N).2
    rw [hdN] at h2
    linarith
  have hτ1 : |τ| < 1 := by
    by_contra hlt
    push Not at hlt
    have h1 := hrep τ hlt (by linarith)
    have h2 := (pret_dist_double hf (htw τ) N).1
    rw [hdN] at h2
    linarith
  have hdist : squaredDistance f (mrtArchimedeanTwist τ) (2 * N) ≤
      Real.log (Real.log (2 * N : ℕ)) / 10 := hτd.trans hS5
  -- `LambertDigits`
  obtain ⟨m, r, hm1, hr0, hL1, hmain⟩ := hS1 H hH₀' hS2 f h1 hFm hFb τ hτ' hmin' hdist Bm
  set b := pretDiff f (mrtArchimedeanTwist τ) m N with hb
  set L1 := (∫ x in (N : ℝ)..(2 * N), ‖shortExponentialSum b H 0 x‖) / ((N : ℝ) * H) with hL1def
  have hL10 : 0 ≤ L1 := by
    rw [hL1def, integral_window_eq_sum]
    positivity
  have hS : ∑ k ∈ range N, ‖∑ n ∈ Ioc (N + k) (N + k + H), b n‖ ≤ H * (N * L1) := by
    rw [hL1def, integral_window_eq_sum]
    apply le_of_eq
    field_simp
  set Δ := ((r + Cε * (Real.log N) ^ (-3 / 50 : ℝ)) * N + 4 + 2) / X with hΔdef
  have hΔ := pret_mean_close hf (by linarith) τ hm1 hmain
  have hsum := pret_sum_bound hf hH1 hX2 hHN hτ1.le hm1 hS hΔ
  refine ⟨τ, hτ1, hsum.trans ?_⟩
  have hε0 : 0 ≤ Cε * (Real.log N) ^ (-3 / 50 : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    positivity
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔle : Δ ≤ r + Cε * (Real.log N) ^ (-3 / 50 : ℝ) + 6 / X := by
    rw [hΔdef, add_div, add_div]
    have h1 : (r + Cε * (Real.log N) ^ (-3 / 50 : ℝ)) * N / X ≤
        r + Cε * (Real.log N) ^ (-3 / 50 : ℝ) := by
      rw [div_le_iff₀ hX0]
      exact mul_le_mul_of_nonneg_left hNX (by positivity)
    have h2 : (4 : ℝ) / X + 2 / X = 6 / X := by ring
    linarith
  have hρ : Real.log (Real.log H) / Real.log H + Real.exp (-Bm / 2) +
      (Real.log N) ^ (-1 / 700 : ℝ) ≤ 3 * (1 / Real.sqrt L) + (Real.log N) ^ (-1 / 700 : ℝ) := by
    rw [hexpm]
    linarith
  have hXη' : 141 + 9 * (H : ℝ) + 24 * (H : ℝ) ^ 2 ≤ η / 3 * X := by
    rw [div_le_iff₀ hη] at hXη
    linarith
  have hfin := pret_final_arith (Nr := (N : ℝ)) (H := (H : ℝ)) (by exact_mod_cast hN2) hNX hX0
    (by exact_mod_cast hH1) hr0 hΔ0 hC₀.le (by positivity) hη.le hL1 hΔle hρ hS3.le
    hS4.le hXη'
  refine hfin.trans (le_of_eq ?_)
  rw [hL]
  ring

end

end GelfondSarnak.Morphic
