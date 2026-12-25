import GelfondSarnak.Morphic.MRPretNear
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszOriginalShortMean
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTNoSmallOffCenter

/-!
# The pretentious case of MR Theorem 1.7: the short means of the difference with the model

Matomäki–Radziwiłł, arXiv:2007.04290v1, proof of Theorem 1.7 in the pretentious case, in the form
of `halasz_original_short_mean` of `LambertDigits`. Let `τ` be the minimizer of the distance of
`f` from `n^{iv}`, `|v| ≤ 2N`, at `2N`, and suppose this distance is at most `(log log 2N)/10`.
With `m = N⁻¹∑_{n≤N} B(n)n^{−iτ}` (`B` the typical part of `f`), the function
`b = 1_{(N,2N]}(f − m n^{iτ})/2` has small short means: `(NH)⁻¹∫_N^{2N}|∑_{x<n≤x+H} b(n)| dx` is
bounded by the same expression as in `LambertDigits`, with the non-pretentious term `e^{−M}`
replaced by nothing. The inputs are:

* the energy near `τ` (`pret_near_energy`, from the renormalization and the slow variation);
* the off-center energies of `f` and of `n^{iτ}` (`mrt_no_small_off_center_energy`; `τ` is also
  the minimizer for `n^{iτ}`, at distance `0`);
* the `LambertDigits` partition into bands, the kernel lemma and the energy identity
  (`pret_typical_energy`);
* the density of the atypical integers (`mrt_typical_density`) and the `LambertDigits`
  transfer from the typical part (`halasz_short_mean_transfer`).

Main statement: `pret_short_mean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Finset MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- The typical part of the difference is the difference of the typical parts. -/
theorem pret_typ_diff (P Q : ℝ) (J : ℕ) (F F₀ : ℕ → ℂ) (m : ℂ) (N : ℕ) :
    mrtTypicalCoefficient (Icc 1 J) (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
        (pretDiff F F₀ m N) =
      pretDiff (pretTyp P Q J F) (pretTyp P Q J F₀) m N := by
  funext n
  unfold mrtTypicalCoefficient pretDiff pretTyp mrtTypicalCoefficient
  split_ifs <;> ring

/-- The difference is bounded by `1`. -/
theorem pret_diff_oneBounded {F F₀ : ℕ → ℂ} (hF : OneBounded F) (hF₀ : OneBounded F₀) {m : ℂ}
    (hm : ‖m‖ ≤ 1) (N : ℕ) : OneBounded (pretDiff F F₀ m N) := by
  intro n hn
  unfold pretDiff
  split_ifs
  · rw [norm_div]
    have h2 : ‖F n - m * F₀ n‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [hF n hn, hF₀ n hn, norm_nonneg m, norm_nonneg (F₀ n)]
    norm_num
    linarith
  · simp

/-- The powers of `log N` lost near `τ` are smaller than `log log N/(log N)^{1/100}`. -/
theorem pret_rpow_small {L : ℝ} (hL : 1 ≤ L) (hLL : 1 ≤ Real.log L) :
    (L ^ (-3 / 50 : ℝ)) ^ 2 ≤ Real.log L / L ^ (1 / 100 : ℝ) ∧
    L ^ (1 / 16 : ℝ) * (L ^ (-3 / 50 : ℝ)) ^ 2 ≤ Real.log L / L ^ (1 / 100 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hsq : (L ^ (-3 / 50 : ℝ)) ^ 2 = L ^ (-6 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hbase : L ^ (-(1 / 100) : ℝ) ≤ Real.log L / L ^ (1 / 100 : ℝ) := by
    rw [Real.rpow_neg hL0.le, ← one_div]
    exact div_le_div_of_nonneg_right hLL (by positivity)
  refine ⟨?_, ?_⟩
  · rw [hsq]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)).trans hbase
  · rw [hsq, ← Real.rpow_add hL0]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)).trans hbase

/-- `1/N² ≤ log log N/(log N)^{1/100}`. -/
theorem pret_Nsq {N : ℝ} (hN0 : 0 < N) (hL : 1 ≤ Real.log N) (hLL : 1 ≤ Real.log (Real.log N)) :
    1 / N ^ 2 ≤ Real.log (Real.log N) / (Real.log N) ^ (1 / 100 : ℝ) := by
  have hLN : Real.log N < N := (Real.log_le_sub_one_of_pos hN0).trans_lt (by linarith)
  have h1 : (Real.log N) ^ (1 / 100 : ℝ) ≤ Real.log N :=
    Real.rpow_le_self_of_one_le hL (by norm_num)
  have hN1 : 1 ≤ N := by linarith
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h2 : 1 / N ^ 2 ≤ 1 / (Real.log N) ^ (1 / 100 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact h2.trans (div_le_div_of_nonneg_right hLL (by positivity))

/-- The arithmetic of the losses near `τ`. -/
theorem pret_loss_arith {Cc Cren Coff R lam a u x : ℝ} (hCoff : 0 ≤ Coff) (hlam : 0 ≤ lam)
    (hx2 : x ^ 2 ≤ lam) (ha2 : a ^ 2 ≤ lam) (hua : u * a ^ 2 ≤ lam) :
    (50 * Real.pi * (8 * (Cren * a) + 2 * x + Cc * R) ^ 2 +
        100 * u * (2 * (Cren * a)) ^ 2) / 4 + (Coff * lam + Coff * lam) / 2 ≤
      (75 * Real.pi / 2 * (Cc ^ 2 + 64 * Cren ^ 2 + 4) + 100 * Cren ^ 2 + Coff) * (R ^ 2 + lam) := by
  have hpi := Real.pi_pos
  have h3 : (8 * (Cren * a) + 2 * x + Cc * R) ^ 2 ≤
      3 * (64 * Cren ^ 2 * a ^ 2 + 4 * x ^ 2 + Cc ^ 2 * R ^ 2) := by
    nlinarith [sq_nonneg (8 * (Cren * a) - 2 * x), sq_nonneg (8 * (Cren * a) - Cc * R),
      sq_nonneg (2 * x - Cc * R)]
  have e1 : 64 * Cren ^ 2 * a ^ 2 ≤ 64 * Cren ^ 2 * lam :=
    mul_le_mul_of_nonneg_left ha2 (by positivity)
  have hA : (8 * (Cren * a) + 2 * x + Cc * R) ^ 2 ≤
      3 * (64 * Cren ^ 2 * lam + 4 * lam + Cc ^ 2 * R ^ 2) := by linarith
  have hB : u * (2 * (Cren * a)) ^ 2 ≤ 4 * Cren ^ 2 * lam := by
    have e : u * (2 * (Cren * a)) ^ 2 = 4 * Cren ^ 2 * (u * a ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hua (by positivity)
  have hA' := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 50 * Real.pi)
  have hB' := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 100)
  have e2 : 100 * u * (2 * (Cren * a)) ^ 2 = 100 * (u * (2 * (Cren * a)) ^ 2) := by ring
  have key : (75 * Real.pi / 2 * (Cc ^ 2 + 64 * Cren ^ 2 + 4) + 100 * Cren ^ 2 + Coff) *
      (R ^ 2 + lam) - ((50 * Real.pi * (3 * (64 * Cren ^ 2 * lam + 4 * lam + Cc ^ 2 * R ^ 2)) +
        100 * (4 * Cren ^ 2 * lam)) / 4 + (Coff * lam + Coff * lam) / 2) =
      75 * Real.pi / 2 * (Cc ^ 2 * lam + 64 * Cren ^ 2 * R ^ 2 + 4 * R ^ 2) +
        100 * Cren ^ 2 * R ^ 2 + Coff * R ^ 2 := by ring
  have hpos : 0 ≤ 75 * Real.pi / 2 * (Cc ^ 2 * lam + 64 * Cren ^ 2 * R ^ 2 + 4 * R ^ 2) +
      100 * Cren ^ 2 * R ^ 2 + Coff * R ^ 2 := by positivity
  rw [e2]
  linarith

/-- MR, proof of Theorem 1.7 (pretentious case), in the form of `halasz_original_short_mean`
of `LambertDigits`: the short means of `1_{(N,2N]}(f − m n^{iτ})/2`, the size of the model
coefficient `m`, and the long mean of `f(n)n^{−iτ}` on `(N, 2N]`. -/
theorem pret_short_mean (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ c₁ C₂ Cc Cren : ℝ, 0 ≤ c₁ ∧ 0 < C₂ ∧ 0 < Cc ∧ 0 ≤ Cren ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 100 : ℝ) * Real.log P →
      2 ≤ mrtBaseResolution P Q (1 / 100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N, 2 * N} : Finset ℕ),
        200 * Real.log (Real.log k) + 1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ H : ℕ, 4 ≤ H → H ≤ N → 2 * Q ≤ (N : ℝ) →
      ∀ F : ℕ → ℂ, F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ τ : ℝ, |τ| ≤ 2 * N →
      (∀ v : ℝ, |v| ≤ 2 * N → squaredDistance F (mrtArchimedeanTwist τ) (2 * N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2 * N)) →
      squaredDistance F (mrtArchimedeanTwist τ) (2 * N) ≤
        Real.log (Real.log (2 * N : ℕ)) / 10 →
      (∫ x in (N : ℝ)..(2 * N), ‖shortExponentialSum
          (pretDiff F (mrtArchimedeanTwist τ) (pretMean P Q J F τ N) N) H 0 x‖) /
          ((N : ℝ) * H) ≤
        Real.sqrt ((139968 / (2 * Real.pi)) *
          (12 * (c₁ * ((Real.log P / Real.log Q) ^ 2 +
              Real.log (Real.log N) / (Real.log N) ^ (1 / 100 : ℝ)) +
            33792 * Real.exp 1 * (mrtBaseResolution P Q (1 / 100))⁻¹ + 2 * P⁻¹ +
            1024 * Real.exp 2 * (mrtBaseResolution P Q (1 / 100))⁻¹ * (1 + Q / H)) +
            2048 * Real.exp 1 / (H : ℝ) ^ 2)) + 2 * C₂ * (Real.log P / Real.log Q) ∧
      ‖pretMean P Q J F τ N‖ ≤ 1 ∧
      ‖halaszPhaseMean (halaszTwistedFunction F τ) 0 (2 * N) -
          halaszPhaseMean (halaszTwistedFunction F τ) 0 N - (N : ℂ) * pretMean P Q J F τ N‖ ≤
        (3 * Cc * (Real.log P / Real.log Q) + 16 * (Cren * (Real.log N) ^ (-3 / 50 : ℝ))) * N +
          4 := by
  obtain ⟨Cren, Cc, hCren, hCc, hnear⟩ := pret_near_energy
  obtain ⟨Coff, hCoff, hoff⟩ := mrt_no_small_off_center_energy hprime hhigh
  obtain ⟨C₂, hC₂, hdensity⟩ := mrt_typical_density
  set c₁ : ℝ := 75 * Real.pi / 2 * (Cc ^ 2 + 64 * Cren ^ 2 + 4) + 100 * Cren ^ 2 + Coff with hc₁
  refine ⟨c₁, C₂, Cc, Cren, by positivity, hC₂, hCc, hCren, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnear, hoff, hlog.eventually hdensity, hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop 2] with N hnear hoff hdensity hL hLL hN2
  intro P Q hP hPQ hlP hlQ hbudget hres J hJ hbands H hH4 hHN hsize F hF1 hFm hFb τ hτ hmin hdist
  replace hL : 1 ≤ Real.log (N : ℝ) := hL
  replace hLL : 1 ≤ Real.log (Real.log (N : ℝ)) := hLL
  have hH : 0 < H := by omega
  have hN : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 ≤ Real.log P / Real.log Q := div_nonneg (by linarith) (by linarith)
  have hρ : 0 < mrtBaseResolution P Q (1 / 100) := by linarith
  set V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j) with hV
  have hprimeV : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, p.Prime :=
    fun _ _ _ hp => mrtPrimeBand_prime hp
  have hdis : Set.PairwiseDisjoint (Icc 1 J : Set ℕ) V :=
    halasz_actual_bands_disjoint P Q J hP hPQ (by linarith)
  have hrange : ∀ j ∈ Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q j := by
    intro j _ p hp
    have hh := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact ⟨hh.1.le, hh.2⟩
  obtain ⟨hlo, hmax⟩ := hbands N (by simp)
  set F₀ := mrtArchimedeanTwist τ with hF₀
  obtain ⟨hF₀1, hF₀m, hF₀b⟩ := pret_twist_props τ
  have hmin₀ : ∀ v : ℝ, |v| ≤ 2 * N → squaredDistance F₀ (mrtArchimedeanTwist τ) (2 * N) ≤
      squaredDistance F₀ (mrtArchimedeanTwist v) (2 * N) := by
    intro v _
    rw [hF₀, pret_twist_distance]
    exact squaredDistance_nonneg _ _ _ (fun n => (mrtArchimedeanTwist_norm τ n).le)
      (fun n => (mrtArchimedeanTwist_norm v n).le)
  -- the inputs near and off `τ`
  obtain ⟨hm1, hnearE, hmain⟩ := hnear P Q J hP hPQ hlQ hJ hmax F hF1 hFm hFb τ hdist
  set m := pretMean P Q J F τ N with hmdef
  have hoffF := hoff F hF1 hFm hFb P Q (by linarith) hPQ hlQ hres J hJ hlo
    (hmax J (Finset.mem_Icc.mpr ⟨hJ, le_rfl⟩)) τ hτ hmin
  have hoffA := hoff F₀ hF₀1 hF₀m hF₀b P Q (by linarith) hPQ hlQ hres J hJ hlo
    (hmax J (Finset.mem_Icc.mpr ⟨hJ, le_rfl⟩)) τ hτ hmin₀
  have hpart := fun (G : ℕ → ℂ) (hGm : Multiplicative G) (hGb : OneBounded G) (v : ℝ)
      (hv : 0 < v) => mrt_log_energy_partition_bound V J hprimeV hdis hP0 hQ0 hlP hlQ
    (Real.log_le_log hP0 hPQ) (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num : (1 / 100 : ℝ) ≤ 1 / 12) hbudget hres hrange hN hsize G hGm hGb hv
  set lamN : ℝ := Real.log (Real.log N) / (Real.log N) ^ (1 / 100 : ℝ) with hlamN
  have hlam0 : 0 ≤ lamN := div_nonneg (by linarith) (by positivity)
  have hOff0 : 0 ≤ Coff * Real.log (Real.log N) / (Real.log N) ^ (1 / 100 : ℝ) := by
    have : 0 ≤ Real.log (Real.log N) := by linarith
    positivity
  set ε : ℝ := Cren * (Real.log N) ^ (-3 / 50 : ℝ) with hε
  set Near : ℝ := 50 * Real.pi * (8 * ε + 2 / N + Cc * (Real.log P / Real.log Q)) ^ 2 +
    100 * (Real.log N) ^ (1 / 16 : ℝ) * (2 * ε) ^ 2 with hNear
  have hNear0 : 0 ≤ Near := by positivity
  have henergy := pret_typical_energy (pretTyp P Q J F) (pretTyp P Q J F₀) hm1 hH4 hHN
    (fun n hn => mrtTypicalCoefficient_oneBounded _ _ _ hFb n
      (hN.trans (Finset.mem_Ioc.mp hn).1))
    (fun n hn => mrtTypicalCoefficient_oneBounded _ _ _ hF₀b n
      (hN.trans (Finset.mem_Ioc.mp hn).1))
    _ _ (by positivity) hρ hP0 hQ0.le hNear0 hOff0 hOff0
    (hpart F hFm hFb) (hpart F₀ hF₀m hF₀b) hoffF hoffA hnearE
  -- the atypical integers
  have : NeZero (N + H) := ⟨by omega⟩
  have hscale : (1 / 2 : ℝ) * Real.exp ((Real.log N) ^ (199 / 200 : ℝ)) ≤ (N + H : ℕ) := by
    have hp := Real.rpow_le_self_of_one_le hL (show (199 / 200 : ℝ) ≤ 1 by norm_num)
    have he := Real.exp_le_exp.mpr hp
    rw [Real.exp_log hN0] at he
    have hn : (N : ℝ) ≤ (N + H : ℕ) := by exact_mod_cast (Nat.le_add_right N H)
    linarith [Real.exp_pos ((Real.log N) ^ (199 / 200 : ℝ))]
  have hcut : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp ((Real.log N) ^ (99 / 100 : ℝ)) :=
    mrt_common_density_cutoff hL J hmax
  have heq (n : ℕ) :
      mrtTypical univ (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) n ↔
        mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hdensity P Q J hP hPQ hlQ hcut (N + 1) (N + H) hscale
  change (uniformFiniteLaw (Fin (N + H))).probability
    (fun n => ¬mrtTypical univ
      (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) (N + 1 + n.val)) ≤ _ at hp
  have hp' : (uniformFiniteLaw (Fin (N + H))).probability
      (fun n => ¬mrtTypical (Icc 1 J) V (N + 1 + n.val)) ≤
        C₂ * (Real.log P / Real.log Q) := by
    simpa only [heq, mul_div_assoc] using hp
  -- the transfer from the typical part
  rw [← pret_typ_diff] at henergy
  have hmean := halasz_short_mean_transfer (Icc 1 J) V (pretDiff F F₀ m N)
    (pret_diff_oneBounded hFb hF₀b hm1 N) hH hHN (mul_nonneg hC₂.le hR0) hp' henergy
  refine ⟨?_, hm1, hmain⟩
  apply hmean.trans
  -- the losses near `τ` are `O((log P/log Q)² + log log N/(log N)^{1/100})`
  obtain ⟨hr1, hr2⟩ := pret_rpow_small hL hLL
  have hNsq : (1 / (N : ℝ)) ^ 2 ≤ lamN := by
    rw [div_pow, one_pow]
    exact pret_Nsq hN0 hL hLL
  have hloss := pret_loss_arith (Cc := Cc) (Cren := Cren) (R := Real.log P / Real.log Q)
    hCoff.le hlam0 hNsq hr1 hr2
  have hofflam : Coff * Real.log (Real.log N) / (Real.log N) ^ (1 / 100 : ℝ) = Coff * lamN := by
    rw [hlamN, mul_div_assoc]
  have hNear' : Near = 50 * Real.pi * (8 * (Cren * (Real.log N) ^ (-3 / 50 : ℝ)) +
      2 * (1 / (N : ℝ)) + Cc * (Real.log P / Real.log Q)) ^ 2 +
      100 * (Real.log N) ^ (1 / 16 : ℝ) * (2 * (Cren * (Real.log N) ^ (-3 / 50 : ℝ))) ^ 2 := by
    rw [hNear, hε]; ring
  rw [← hNear', ← hofflam, ← hc₁] at hloss
  rw [show 2 * C₂ * (Real.log P / Real.log Q) = 2 * (C₂ * (Real.log P / Real.log Q)) by ring]
  gcongr

end

end GelfondSarnak.Morphic
