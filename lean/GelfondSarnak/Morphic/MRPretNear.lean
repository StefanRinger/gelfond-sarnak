import GelfondSarnak.Morphic.MRPretKernel
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTNearBandSum
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTNearPrefix
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszNearEnergy

/-!
# The pretentious case of MR Theorem 1.7: the energy near `τ`

Matomäki–Radziwiłł, arXiv:2007.04290v1, proof of Theorem 1.7 in the pretentious case. Let `B` be
the typical part of `f` (`mrtTypicalCoefficient` of `LambertDigits` for its prime bands), `A`
the typical part of the model `n^{iτ}`, and `m = N⁻¹∑_{n≤N} B(n)n^{−iτ}`. If `f` is close to
`n^{iτ}` (distance at most `(log log 2N)/10` at `2N`), then:

* the `LambertDigits` renormalization near `τ` (`mrt_band_near_renormalization`)
  holds for `f` and for `n^{iτ}`; at `u = 1` it gives the slow variation of the means
  (`regVar_of_renorm`): `|∑_{n≤k}B(n)n^{−iτ} − mk| ≤ (8ε + 2/N)k` on `[N, 2N]`;
* the typical part of `n^{iτ}` has density `1 + O(log P/log Q)`
  (`mrt_typical_centered_prefix_density`);
* hence the centre and the renormalization of `B(n)n^{−iτ} − mA(n)n^{−iτ}` are small, and
  `halasz_near_dyadic_energy` of `LambertDigits` bounds the energy of `D_B − mD_A` on
  `|t − τ| ≤ (log N)^{1/16}`;
* the long mean of `f(n)n^{−iτ}` on `(N, 2N]` is `Nm` up to `O((log P/log Q + ε)N)`.

Main statement: `pret_near_energy`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Finset MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- The typical part of `F` for the `LambertDigits` prime bands `[P_j, Q_j]`, `1 ≤ j ≤ J`. -/
def pretTyp (P Q : ℝ) (J : ℕ) (F : ℕ → ℂ) : ℕ → ℂ :=
  mrtTypicalCoefficient (Icc 1 J) (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F

/-- The model coefficient `m = N⁻¹∑_{n≤N} B(n)n^{−iτ}` of the typical part `B` of `F`. -/
def pretMean (P Q : ℝ) (J : ℕ) (F : ℕ → ℂ) (τ : ℝ) (N : ℕ) : ℂ :=
  halaszPhaseMean (halaszTwistedFunction (pretTyp P Q J F) τ) 0 N / N

/-- `n^{iτ}` is multiplicative, takes the value `1` at `1` and is bounded by `1`. -/
theorem pret_twist_props (τ : ℝ) : mrtArchimedeanTwist τ 1 = 1 ∧
    Multiplicative (mrtArchimedeanTwist τ) ∧ OneBounded (mrtArchimedeanTwist τ) := by
  refine ⟨by simp [mrtArchimedeanTwist], fun a b ha hb _ => halasz_twist_mul τ ha hb,
    fun n _ => (mrtArchimedeanTwist_norm τ n).le⟩

/-- `n^{iτ}` has distance `0` from itself. -/
theorem pret_twist_distance (τ : ℝ) (N : ℕ) :
    squaredDistance (mrtArchimedeanTwist τ) (mrtArchimedeanTwist τ) N = 0 := by
  unfold squaredDistance
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mrtArchimedeanTwist_norm]
  simp

/-- `∑_{n≤k} n^{iτ}n^{−iτ} = k`. -/
theorem pret_twist_mean (τ : ℝ) (k : ℕ) :
    halaszPhaseMean (halaszTwistedFunction (mrtArchimedeanTwist τ) τ) 0 k = k := by
  unfold halaszPhaseMean halaszTwistedFunction
  have h : ∀ n ∈ Icc 1 k, mrtArchimedeanTwist τ n * (starRingEnd ℂ) (mrtArchimedeanTwist τ n) *
      halaszPowerPhase 0 n = 1 := by
    intro n _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mrtArchimedeanTwist_norm, rv_pp_zero]
    simp
  rw [Finset.sum_congr rfl h]
  simp

/-- The unweighted means of a function bounded by `1`. -/
theorem pret_phaseMean_zero_le (G : ℕ → ℂ) (hG : ∀ n, 1 ≤ n → ‖G n‖ ≤ 1) (k : ℕ) :
    ‖halaszPhaseMean G 0 k‖ ≤ k := by
  unfold halaszPhaseMean
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Icc 1 k, ‖G n * halaszPowerPhase 0 n‖ ≤ ∑ _n ∈ Icc 1 k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [rv_pp_zero, mul_one]
        exact hG n (Finset.mem_Icc.mp hn).1
    _ = k := by simp

/-- MR, proof of Theorem 1.7 (pretentious case), from `LambertDigits`: the model coefficient, the
energy of `D_B − mD_A` near `τ`, and the long mean of `f(n)n^{−iτ}` on `(N, 2N]`. Here
`ε = C(log N)^{−3/50}` and `U = (log N)^{1/16}`. -/
theorem pret_near_energy : ∃ Cren Cc : ℝ, 0 ≤ Cren ∧ 0 < Cc ∧ ∀ᶠ N : ℕ in atTop,
    ∀ P Q : ℝ, ∀ J : ℕ, 2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ J →
    (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N))) →
    ∀ F : ℕ → ℂ, F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ τ : ℝ, squaredDistance F (mrtArchimedeanTwist τ) (2 * N) ≤
      Real.log (Real.log (2 * N : ℕ)) / 10 →
    ‖pretMean P Q J F τ N‖ ≤ 1 ∧
    (∫ u in -((Real.log N) ^ (1 / 16 : ℝ))..((Real.log N) ^ (1 / 16 : ℝ)),
      ‖mrtDyadicPolynomial (pretTyp P Q J F) N (τ + u) -
        pretMean P Q J F τ N *
          mrtDyadicPolynomial (pretTyp P Q J (mrtArchimedeanTwist τ)) N (τ + u)‖ ^ 2) ≤
      50 * Real.pi * (8 * (Cren * (Real.log N) ^ (-3 / 50 : ℝ)) + 2 / N +
          Cc * (Real.log P / Real.log Q)) ^ 2 +
        100 * (Real.log N) ^ (1 / 16 : ℝ) * (2 * (Cren * (Real.log N) ^ (-3 / 50 : ℝ))) ^ 2 ∧
    ‖halaszPhaseMean (halaszTwistedFunction F τ) 0 (2 * N) -
        halaszPhaseMean (halaszTwistedFunction F τ) 0 N - (N : ℂ) * pretMean P Q J F τ N‖ ≤
      (3 * Cc * (Real.log P / Real.log Q) + 16 * (Cren * (Real.log N) ^ (-3 / 50 : ℝ))) * N +
        4 := by
  obtain ⟨Cc, hCc, hcent⟩ := mrt_typical_centered_prefix_density
  set Cren : ℝ := 36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8 with hCren
  have hK0 : 0 ≤ halaszPrimePowerLogConstant := by
    unfold halaszPrimePowerLogConstant
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    positivity
  have hCren0 : 0 ≤ Cren := by positivity
  refine ⟨Cren, Cc, hCren0, hCc, ?_⟩
  filter_upwards [mrt_band_near_renormalization, hcent, eventually_ge_atTop 3]
    with N hren hcen hN3
  intro P Q J hP hPQ hQ hJ hbands F hF1 hFm hFb τ hdist
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNr]
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  set U : ℝ := (Real.log N) ^ (1 / 16 : ℝ) with hU
  have hU1 : 1 ≤ U := Real.one_le_rpow hL1 (by norm_num)
  set ε : ℝ := Cren * (Real.log N) ^ (-3 / 50 : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  set R : ℝ := Real.log P / Real.log Q with hR
  have hR0 : 0 ≤ R := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  set F₀ := mrtArchimedeanTwist τ with hF₀
  obtain ⟨hF₀1, hF₀m, hF₀b⟩ := pret_twist_props τ
  have hdist₀ : squaredDistance F₀ (mrtArchimedeanTwist τ) (2 * N) ≤
      Real.log (Real.log (2 * N : ℕ)) / 10 := by
    rw [pret_twist_distance]
    have h1 : 1 ≤ Real.log (2 * N : ℕ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (6 : ℝ) ≤ (2 * N : ℕ) := by push_cast; exact_mod_cast (show 6 ≤ 2 * N by omega)
      linarith [Real.exp_one_lt_d9]
    have := Real.log_nonneg h1
    positivity
  set G := halaszTwistedFunction (pretTyp P Q J F) τ with hGdef
  set G₀ := halaszTwistedFunction (pretTyp P Q J F₀) τ with hG₀def
  have hGb : ∀ n, 1 ≤ n → ‖G n‖ ≤ 1 := fun n hn =>
    halasz_twisted_oneBounded _ (mrtTypicalCoefficient_oneBounded _ _ _ hFb) τ n hn
  have hG₀b : ∀ n, 1 ≤ n → ‖G₀ n‖ ≤ 1 := fun n hn =>
    halasz_twisted_oneBounded _ (mrtTypicalCoefficient_oneBounded _ _ _ hF₀b) τ n hn
  have hrenF := hren P Q J hQ hJ hbands F hF1 hFm hFb τ hdist
  have hrenA := hren P Q J hQ hJ hbands F₀ hF₀1 hF₀m hF₀b τ hdist₀
  set m := pretMean P Q J F τ N with hmdef
  have hm : m = halaszPhaseMean G 0 N / N := rfl
  have hm1 : ‖m‖ ≤ 1 := by
    rw [hm, norm_div, Complex.norm_natCast, div_le_one hNr]
    exact pret_phaseMean_zero_le G hGb N
  -- slow variation
  have hRV := regVar_of_renorm G hGb hN1 hε0 (fun k hk => by
    have h := hrenF 1 (by rw [abs_one]; exact hU1) k hk
    convert h using 4 <;> rfl)
  have hRVk : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean G 0 k - m * k‖ ≤ (8 * ε + 2 / N) * k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by
      have := (Finset.mem_Icc.mp hk).1
      exact_mod_cast (show 0 < k by omega)
    have h := hRV k hk
    rw [← hm] at h
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    have e : halaszPhaseMean G 0 k - m * k = (halaszPhaseMean G 0 k / k - m) * k := by
      rw [sub_mul, div_mul_cancel₀ _ hk']
    rw [e, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right h hk0.le
  -- the centre and the renormalization of `G − mG₀`
  set F' : ℕ → ℂ := fun n => G n - m * G₀ n with hF'
  have hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F' 0 k‖ ≤ (8 * ε + 2 / N + Cc * R) * k := by
    intro k hk
    rw [hF', pret_phaseMean_sub]
    have hc := hcen P Q J hP hPQ hQ hbands F₀ hF₀b τ k hk
    rw [pret_twist_mean] at hc
    have e : halaszPhaseMean G 0 k - m * halaszPhaseMean G₀ 0 k =
        (halaszPhaseMean G 0 k - m * k) - m * (halaszPhaseMean G₀ 0 k - k) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2 : ‖m‖ * ‖halaszPhaseMean G₀ 0 k - k‖ ≤ Cc * R * k :=
      (mul_le_of_le_one_left (norm_nonneg _) hm1).trans hc
    have h1 := hRVk k hk
    nlinarith
  have hnear : ∀ u ∈ Set.Icc (-U) U, ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F' u k - (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) *
        halaszPhaseMean F' 0 k‖ ≤ (2 * ε) * k := by
    intro u hu k hk
    have hu' : |u| ≤ U := abs_le.mpr hu
    have h1 : ‖halaszPhaseMean G u k - (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) *
        halaszPhaseMean G 0 k‖ ≤ ε * k := hrenF u hu' k hk
    have h2 : ‖halaszPhaseMean G₀ u k - (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) *
        halaszPhaseMean G₀ 0 k‖ ≤ ε * k := hrenA u hu' k hk
    rw [hF', pret_phaseMean_sub, pret_phaseMean_sub]
    have e : halaszPhaseMean G u k - m * halaszPhaseMean G₀ u k -
        halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I) *
          (halaszPhaseMean G 0 k - m * halaszPhaseMean G₀ 0 k) =
        (halaszPhaseMean G u k - halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I) *
          halaszPhaseMean G 0 k) -
        m * (halaszPhaseMean G₀ u k - halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I) *
          halaszPhaseMean G₀ 0 k) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2' := (mul_le_of_le_one_left (norm_nonneg _) hm1).trans h2
    linarith
  have hA0 : 0 ≤ 8 * ε + 2 / N + Cc * R := by positivity
  have henergy := halasz_near_dyadic_energy F' (show 0 < N by omega) _ _ _ hA0
    (by positivity : 0 ≤ 2 * ε) (by linarith : 0 ≤ U) hcenter hnear
  have hD : ∀ u, mrtDyadicPolynomial F' N u = mrtDyadicPolynomial (pretTyp P Q J F) N (τ + u) -
      m * mrtDyadicPolynomial (pretTyp P Q J F₀) N (τ + u) := by
    intro u
    rw [hF', pret_dyadic_sub, hGdef, hG₀def, halasz_twisted_dyadic, halasz_twisted_dyadic]
  refine ⟨hm1, ?_, ?_⟩
  · have e : (∫ u in -U..U, ‖mrtDyadicPolynomial (pretTyp P Q J F) N (τ + u) -
        m * mrtDyadicPolynomial (pretTyp P Q J F₀) N (τ + u)‖ ^ 2) =
        ∫ u in -U..U, ‖mrtDyadicPolynomial F' N u‖ ^ 2 :=
      intervalIntegral.integral_congr fun u _ => by simp only [hD]
    rw [e]
    exact henergy
  · -- the long mean
    have hN2 : (2 * N) ∈ Icc N (2 * N) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hNN : N ∈ Icc N (2 * N) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hc1 := hcen P Q J hP hPQ hQ hbands F hFb τ (2 * N) hN2
    have hc2 := hcen P Q J hP hPQ hQ hbands F hFb τ N hNN
    have hr := hRVk (2 * N) hN2
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hNr.ne'
    have hGN : halaszPhaseMean G 0 N = m * N := by
      rw [hm, div_mul_cancel₀ _ hN']
    set g := halaszTwistedFunction F τ
    have e : halaszPhaseMean g 0 (2 * N) - halaszPhaseMean g 0 N - (N : ℂ) * m =
        (halaszPhaseMean G 0 (2 * N) - m * ((2 * N : ℕ) : ℂ)) -
          (halaszPhaseMean G 0 (2 * N) - halaszPhaseMean g 0 (2 * N)) +
          (halaszPhaseMean G 0 N - halaszPhaseMean g 0 N) := by
      rw [hGN]
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hr hc1)) hc2) |>.trans (le_of_eq ?_)
    rw [hR]
    push_cast
    field_simp
    ring

end

end GelfondSarnak.Morphic
