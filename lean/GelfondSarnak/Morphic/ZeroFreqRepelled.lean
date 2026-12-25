import GelfondSarnak.Morphic.MRNonPretentious

/-!
# Frequency zero of Lemma d:short-projected with the pretentious case only near `n^{is}`, `|s| < 1`

Paper, proof of Lemma d:short-projected ("First treat frequency zero"). On a band `[X, 2X)`,
`X = c'N_j`, MR Theorem 1.7 is applied to `f_j = a_jb`. By (d:unique-twist) these functions are
eventually far from every `n^{is}` with `1 ≤ |s| ≤ 2X` (distance at least `B` for every fixed
`B`). So the pretentious case of MR Theorem 1.7 is only needed for functions close to some
`n^{is}` with `|s| < 1` and far from all `n^{is}` with `1 ≤ |s| ≤ 2X`: `MRPretentiousNear`. For a
minimizer `T` with `|T| ≥ 1` the proof uses the minimizing property (Halász case,
`TwistMeanSmall`); in the pretentious case `|T| < 1`, and the minimizing property is not needed.

* `MRMeanSquareRepelled`: the mean square of the error for the functions with distance at least `B(H, η)` from
  all `n^{is}`, `1 ≤ |s| ≤ 2X`, and with the minimizing property only when `|t| ≥ 1`;
* `mrMeanSquareRepelled_of_near : MRPretentiousNear → MRMeanSquareRepelled` (the
  non-pretentious case comes from `LambertDigits`);
* `zeroFreqHeightSqrt_of_repelled : MRMeanSquareRepelled → TwistMeanSmall → ZeroFreqHeightSqrt`
  ((d:unique-twist) supplies the distance bound on each band);
* `zeroFreqHeightSqrt_holds_near : MRPretentiousNear → ZeroFreqHeightSqrt`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators

/-- Matomäki–Radziwiłł, arXiv:2007.04290v1, Theorem 1.7 in mean square, only for the functions far from every `n^{is}` with `1 ≤ |s| ≤ 2X` (distance at least `B`, which
may depend on `H` and `η`), and with the minimizing property of `t` only when `|t| ≥ 1`. -/
def MRMeanSquareRepelled : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ H₁ : ℕ, 3 ≤ H₁ ∧ ∀ H : ℕ, H₁ ≤ H → ∀ η : ℝ, 0 < η →
    ∃ B : ℝ, ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      CoprimeMultiplicative f → f 1 = 1 →
      (∀ s : ℝ, 1 ≤ |s| → |s| ≤ 2 * X → B ≤ mrDistSq X f s) →
      ∃ t : ℝ, |t| ≤ X ∧ (1 ≤ |t| → ∀ s : ℝ, |s| ≤ X → mrDistSq X f t ≤ mrDistSq X f s) ∧
        ∑ x ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
            ‖(H : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc x (x + H), f n -
              mrIntegralFactor x H t * mrMean f X t‖ ^ 2 ≤
          (C₁ / Real.sqrt (Real.log H) + η) * X

/-- `MRMeanSquareRepelled` from `MRPretentiousNear`. If some `|s| ≤ 2X` has distance at most
`log log H`, the distance bound with `B ≥ log log H + 1` forces `|s| < 1`, and
`MRPretentiousNear` applies; otherwise the minimizer works, by MRT 2015, Theorem A.1 and Halász
in `LambertDigits` (`short_sum_moment`, `mrMean_halasz`). -/
theorem mrMeanSquareRepelled_of_near (hP : MRPretentiousNear) : MRMeanSquareRepelled := by
  obtain ⟨C₁, hC₁, H₁, hH₁, hP⟩ := hP
  obtain ⟨Cs, Hs, hCs, hHs, hshort⟩ := short_sum_moment
  obtain ⟨Ch, Xh, hCh, hHal⟩ := mrMean_halasz
  refine ⟨C₁ + 6 * Cs + 48 * Ch, by positivity, max H₁ ⌈Hs⌉₊, le_max_of_le_left hH₁,
    fun H hH η hη => ?_⟩
  have hHH₁ : H₁ ≤ H := le_of_max_le_left hH
  have hHs' : Hs ≤ (H : ℝ) := (Nat.le_ceil Hs).trans (by exact_mod_cast le_of_max_le_right hH)
  have hH3 : (3 : ℝ) ≤ H := by exact_mod_cast hH₁.trans hHH₁
  have hH0 : (0 : ℝ) < H := by linarith
  have hH1 : 1 ≤ H := by exact_mod_cast (show (1 : ℝ) ≤ H by linarith)
  set L := Real.log H with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hH3)
  have hL0 : 0 < L := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hsLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  set B := Real.log L with hB
  have hB0 : 0 ≤ B := Real.log_nonneg hL1
  have hBL : B + 1 ≤ 2 * Real.sqrt L := log_add_one_le_two_sqrt hL0
  have hexpB : Real.exp B = L := Real.exp_log hL0
  -- the sizes at `M = log log H`
  have ha : (B + 1) * Real.exp (-B) ≤ 2 / Real.sqrt L := by
    rw [Real.exp_neg, hexpB, ← div_eq_mul_inv, div_le_div_iff₀ hL0 hsL]
    nlinarith
  have hll : Real.log (Real.log H) / Real.log H ≤ 2 / Real.sqrt L := by
    rw [← hL, ← hB, div_le_div_iff₀ hL0 hsL]
    nlinarith
  have hexpm : Real.exp (-B / 2) = 1 / Real.sqrt L := by
    rw [neg_div, Real.exp_neg, Real.exp_half, hexpB, one_div]
  obtain ⟨Bp, X₀p, hX₀p, hPH⟩ := hP H hHH₁ η hη
  -- the thresholds in `X`
  set ε := η / (72 * Ch) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_loglog_div_log.eventually (gt_mem_nhds hε0))
  have hfl : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hNr : Tendsto (fun X : ℝ => ((⌊X⌋₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfl
  have hlogN : Tendsto (fun X : ℝ => Real.log ((⌊X⌋₊ : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNr
  have e2 : ∀ᶠ X : ℝ in atTop,
      (H : ℝ) ≤ Real.exp (Real.sqrt (Real.log ((⌊X⌋₊ : ℕ) : ℝ))) := by
    filter_upwards [hlogN.eventually_ge_atTop (L ^ 2)] with X hX
    rw [← Real.exp_log hH0]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.le_sqrt hL0.le (le_trans (by positivity) hX)]
    exact hX
  have e3 : ∀ᶠ X : ℝ in atTop,
      2 * Cs * Real.log ((⌊X⌋₊ : ℕ) : ℝ) ^ (-1 / 700 : ℝ) < η / 3 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 700 by norm_num)).comp
      hlogN).const_mul (2 * Cs)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3))] with X hX
    have e : (-1 / 700 : ℝ) = -(1 / 700) := by norm_num
    rw [e]
    exact hX
  have e4 : ∀ᶠ X : ℝ in atTop, Xh ≤ ((⌊X⌋₊ : ℕ) : ℝ) := hNr.eventually_ge_atTop Xh
  have e5 : ∀ᶠ X : ℝ in atTop, N₂ ≤ ⌊X⌋₊ := hfl.eventually_ge_atTop N₂
  have e1 := hfl.eventually hshort
  obtain ⟨X₀n, hX₀n⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and (e5.and
    (eventually_log_two_mul_pow_le.and (eventually_ge_atTop (max (max 2 (12 / η)) X₀p))))))))
  refine ⟨max Bp (B + 1), max X₀n (max (max 2 (12 / η)) X₀p),
    le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (by norm_num))),
    fun X hX f hf hm h1 hrep => ?_⟩
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩ := hX₀n X (le_of_max_le_left hX)
  have hX2 : 2 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hS7)
  have hXη : 12 / η ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hS7)
  have hXp : X₀p ≤ X := (le_max_right _ _).trans hS7
  have hX0 : 0 < X := by linarith
  by_cases hpret : ∃ s : ℝ, |s| ≤ 2 * X ∧ mrDistSq X f s ≤ Real.log (Real.log H)
  · -- the pretentious case
    obtain ⟨s, hs2, hsd⟩ := hpret
    have hs1 : |s| < 1 := by
      by_contra hlt
      push Not at hlt
      have := (le_max_right Bp (B + 1)).trans (hrep s hlt hs2)
      linarith
    obtain ⟨t, ht1, hsum⟩ := hPH X hXp f hf hm h1
      (fun s h1 h2 => (le_max_left _ _).trans (hrep s h1 h2)) ⟨s, hs1, hsd⟩
    refine ⟨t, by linarith, fun h => absurd h (not_le.mpr ht1), hsum.trans ?_⟩
    have hc : C₁ / Real.sqrt L ≤ (C₁ + 6 * Cs + 48 * Ch) / Real.sqrt L :=
      div_le_div_of_nonneg_right (by linarith) hsL.le
    exact mul_le_mul_of_nonneg_right (by linarith) hX0.le
  · -- the non-pretentious case: `LambertDigits`
    push Not at hpret
    obtain ⟨t, ht, hmin⟩ := exists_mrDistSq_min X hX0.le f
    refine ⟨t, ht, fun _ => hmin, ?_⟩
    have hNX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0.le
    have hN1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hshortX := hS1 H hHs' hS2 f hf hm h1 B hB0 (fun u hu => by
      rw [mrDistSq_floor]
      exact (hpret u (by linarith)).le)
    have hmX := hHal f hf hm h1 X t B ε hX2 hS4 hS6 ht hB0 hpret
      (fun N' hN' => (hN₂ N' (hS5.trans hN')).le) hε0.le
    refine (sum_sq_le_of_short hf hH1 hX2 t _ hshortX).trans ?_
    set δ := Real.log ((⌊X⌋₊ : ℕ) : ℝ) ^ (-1 / 700 : ℝ) with hδ
    have hδ0 : 0 ≤ δ :=
      Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) _
    have hE : Real.log (Real.log H) / Real.log H + Real.exp (-B / 2) + δ ≤
        3 * (1 / Real.sqrt L) + δ := by
      rw [hexpm]
      have : 2 / Real.sqrt L = 2 * (1 / Real.sqrt L) := by ring
      linarith
    have hE0 : 0 ≤ Real.log (Real.log H) / Real.log H + Real.exp (-B / 2) + δ := by
      have : 0 ≤ Real.log (Real.log H) / Real.log H := div_nonneg hB0 hL0.le
      positivity
    have hm' : ‖mrMean f X t‖ ≤ 3 * Ch * (2 * (1 / Real.sqrt L) + ε) := by
      refine hmX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 2 / Real.sqrt L = 2 * (1 / Real.sqrt L) := by ring
      linarith
    have q0 : 0 ≤ 1 / Real.sqrt L := by positivity
    have k1 : 2 * (((⌊X⌋₊ : ℕ) : ℝ) * (Cs * (Real.log (Real.log H) / Real.log H +
        Real.exp (-B / 2) + δ))) ≤ 2 * (X * (Cs * (3 * (1 / Real.sqrt L) + δ))) := by
      gcongr
    have k2 : 8 * X * ‖mrMean f X t‖ ≤ 8 * X * (3 * Ch * (2 * (1 / Real.sqrt L) + ε)) := by
      gcongr
    have k3 : 24 * Ch * ε = η / 3 := by rw [hε]; field_simp; ring
    have k4 : 2 * Cs * δ * X ≤ η / 3 * X := by
      have := hS3.le
      exact mul_le_mul_of_nonneg_right this hX0.le
    have k5 : 4 ≤ η / 3 * X := by
      rw [div_le_iff₀ hη] at hXη
      linarith
    have k6 : (C₁ + 6 * Cs + 48 * Ch) / Real.sqrt L =
        C₁ * (1 / Real.sqrt L) + 6 * Cs * (1 / Real.sqrt L) + 48 * Ch * (1 / Real.sqrt L) := by
      ring
    have k7 : 0 ≤ C₁ * (1 / Real.sqrt L) * X := by positivity
    rw [k6]
    calc _ ≤ 2 * (X * (Cs * (3 * (1 / Real.sqrt L) + δ))) + 4 +
          8 * X * (3 * Ch * (2 * (1 / Real.sqrt L) + ε)) := add_le_add (add_le_add k1 le_rfl) k2
      _ = 6 * Cs * (1 / Real.sqrt L) * X + 48 * Ch * (1 / Real.sqrt L) * X + 2 * Cs * δ * X +
          4 + (24 * Ch * ε) * X := by ring
      _ ≤ 6 * Cs * (1 / Real.sqrt L) * X + 48 * Ch * (1 / Real.sqrt L) * X + η / 3 * X +
          η / 3 * X + η / 3 * X := by rw [k3]; linarith
      _ ≤ _ := by
        have e : (C₁ * (1 / Real.sqrt L) + 6 * Cs * (1 / Real.sqrt L) +
            48 * Ch * (1 / Real.sqrt L) + η) * X = C₁ * (1 / Real.sqrt L) * X +
            (6 * Cs * (1 / Real.sqrt L) * X + 48 * Ch * (1 / Real.sqrt L) * X + η / 3 * X +
              η / 3 * X + η / 3 * X) := by ring
        rw [e]
        linarith

/-- Paper, Lemma d:short-projected, second assertion ("Matomäki–Radziwiłł's
short-interval theorem gives … Cover `(0,c]` by disjoint dyadic bands and sum their normalized
errors."), with the rate `(log H)^{−1/2}`, from `MRMeanSquareRepelled` and the Halász step
`TwistMeanSmall`. The distance bound for `1 ≤ |s| ≤ 2X` on each band is (d:unique-twist). -/
theorem zeroFreqHeightSqrt_of_repelled (hMR : MRMeanSquareRepelled) (hTw : TwistMeanSmall) :
    ZeroFreqHeightSqrt := by
  obtain ⟨C₁, hC₁, H₁, hH₁, hband⟩ := hMR
  intro N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  have hlogH₁ : 0 ≤ Real.sqrt (Real.log H₁) := Real.sqrt_nonneg _
  refine ⟨4 + 60 * C₁ + 16 * Real.sqrt (Real.log H₁), by linarith, ?_⟩
  intro ψ hψ c' hc' ξ hξ hS P hP θ Q g hQ hg hper H hH
  have := hξ.1
  have hlogH : 0 < Real.sqrt (Real.log H) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < H)))
  have hCpos : 0 ≤ (4 + 60 * C₁ + 16 * Real.sqrt (Real.log H₁)) / Real.sqrt (Real.log H) :=
    div_nonneg (by linarith) hlogH.le
  have hH1 : 1 ≤ H := by omega
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  show ∃ φ : ℝ → ℂ, ((∃ K : NNReal, LipschitzWith K φ) ∧ (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → φ x = 0) ∧ MemLp (fun ω : ModelPt => φ ω.1) 2 ξ ∧
    ∫ ω, ‖zfAvg H Q P θ g modelA ω - φ ω.1‖ ^ 2 ∂ξ ≤
      (4 + 60 * C₁ + 16 * Real.sqrt (Real.log H₁)) / Real.sqrt (Real.log H)
  -- small `H`
  by_cases hHH : H < H₁
  · refine ⟨fun _ => 0, regular_zero, memLp_const 0, ?_⟩
    have hle : ∫ ω, ‖zfAvg H Q P θ g modelA ω - (fun _ : ℝ => (0 : ℂ)) ω.1‖ ^ 2 ∂ξ ≤
        ∫ _ω, (4 : ℝ) ∂ξ :=
      integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (integrable_const _)
        (Eventually.of_forall fun ω => by
          show ‖zfAvg H Q P θ g modelA ω - 0‖ ^ 2 ≤ 4
          rw [sub_zero]
          have h1 := norm_zfAvg_modelA_le (P := P) θ hH1 Q g ω
          have h0 := norm_nonneg (zfAvg H Q P θ g modelA ω)
          nlinarith)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    refine hle.trans ?_
    rw [le_div_iff₀ hlogH]
    have : Real.sqrt (Real.log H) ≤ Real.sqrt (Real.log H₁) :=
      Real.sqrt_le_sqrt (Real.log_le_log hH0 (by exact_mod_cast hHH.le))
    nlinarith
  have hHH₁ : H₁ ≤ H := by omega
  -- `g 1 ∈ {0, 1}`
  have hg1 : g 1 = 0 ∨ g 1 = 1 := by
    have h := hg.2.1 1 1 one_pos one_pos (Nat.coprime_one_left 1)
    rw [mul_one] at h
    have h' : g 1 * (g 1 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  rcases hg1 with hg0 | hg1
  · refine ⟨fun _ => 0, regular_zero, memLp_const 0, ?_⟩
    have hgz : ∀ n, 1 ≤ n → g n = 0 := fun n hn => by
      have := hg.2.1 n 1 (by omega) one_pos (Nat.coprime_one_right n)
      rw [mul_one, hg0, mul_zero] at this
      exact this
    have hr0 : ∀ ω, resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω = 0 := by
      intro ω
      have hres : (fun s : Fin Q => g ((s : ℕ) + Q)) = fun _ => 0 :=
        funext fun s => hgz _ (by omega)
      rw [hres]
      simp only [resFun, interpPoly, interpCoeff, zero_mul, Finset.sum_const_zero, mul_zero]
      exact clampC_of_norm_le (by simp)
    have hz : ∀ ω, zfAvg H Q P θ g modelA ω = 0 := by
      intro ω
      simp only [zfAvg, shortAvg, hr0, zero_mul, mul_zero, Finset.sum_const_zero]
    have hint : ∀ ω : ModelPt,
        ‖zfAvg H Q P θ g modelA ω - (fun _ : ℝ => (0 : ℂ)) ω.1‖ ^ 2 = 0 := fun ω => by
      simp [hz]
    simp only [hint, integral_zero]
    exact hCpos
  -- the main case
  set δ : ℝ := min 1 (C₁ / (4 * Real.sqrt (Real.log H))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hC₁ (by positivity))
  have hδsq : 4 * δ ^ 2 ≤ C₁ / Real.sqrt (Real.log H) := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ C₁ / (4 * Real.sqrt (Real.log H)) := min_le_right _ _
    have e : C₁ / (4 * Real.sqrt (Real.log H)) = C₁ / Real.sqrt (Real.log H) / 4 := by rw [div_div, mul_comm 4]
    rw [e] at h2
    nlinarith
  obtain ⟨B₀, X₀, hX₀, hbandX⟩ := hband H hHH₁ (C₁ / Real.sqrt (Real.log H)) (div_pos hC₁ hlogH)
  obtain ⟨B, X₁, hB⟩ := hTw δ hδ0
  have hgc := isCharLike_mul_cntTwist hg hP θ
  set f : ℕ → ℕ → ℂ := fun j n => aArr (u (ψ j)) (t (ψ j)) n * (g n * cntTwist P θ n)
    with hf
  have hfb : ∀ j n, ‖f j n‖ ≤ 1 := fun j n => by
    rw [hf]
    dsimp only
    rw [norm_mul]
    calc ‖aArr (u (ψ j)) (t (ψ j)) n‖ * ‖g n * cntTwist P θ n‖ ≤ 1 * 1 :=
          mul_le_mul (norm_aArr_le (hu (ψ j)) (t (ψ j)) n) (hgc.1 n) (norm_nonneg _)
            zero_le_one
      _ = 1 := one_mul 1
  have hfm : ∀ j, CoprimeMultiplicative (f j) := fun j m n hm hn hmn => by
    rw [hf]
    dsimp only
    rw [aArr_mul_of_coprime (hmult (ψ j)) (t (ψ j)) hm hn hmn]
    have := hgc.2.1 m n hm hn hmn
    simp only at this
    rw [this]
    ring
  have hcnt1 : cntTwist P θ 1 = 1 := by
    have : ∑ p ∈ P, (if p ∣ 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => if_neg (Nat.Prime.not_dvd_one (hP p hp))
    rw [cntTwist, this]
    simp
  have hf1 : ∀ j, f j 1 = 1 := fun j => by
    rw [hf]
    dsimp only
    rw [hcnt1, hg1, aArr]
    simp [hu1 (ψ j)]
  obtain ⟨X, hXd⟩ : ∃ X : ℕ → ℕ → ℝ, ∀ j m, X j m = grid c' (m + 1) * (N (ψ j) : ℝ) :=
    ⟨_, fun _ _ => rfl⟩
  have hchoice : ∀ j m, ∃ T : ℝ, (X₀ ≤ X j m ∧ ∀ s : ℝ, 1 ≤ |s| → |s| ≤ 2 * X j m →
      B₀ ≤ mrDistSq (X j m) (f j) s) → |T| ≤ X j m ∧
      (1 ≤ |T| → ∀ s : ℝ, |s| ≤ X j m → mrDistSq (X j m) (f j) T ≤ mrDistSq (X j m) (f j) s) ∧
      ∑ x ∈ Finset.Icc ⌈X j m⌉₊ ⌊2 * X j m⌋₊,
        ‖shortMean (f j) H x - mrIntegralFactor x H T * mrMean (f j) (X j m) T‖ ^ 2 ≤
          (C₁ / Real.sqrt (Real.log H) + C₁ / Real.sqrt (Real.log H)) * X j m := by
    intro j m
    by_cases h : X₀ ≤ X j m ∧ ∀ s : ℝ, 1 ≤ |s| → |s| ≤ 2 * X j m →
        B₀ ≤ mrDistSq (X j m) (f j) s
    · obtain ⟨T, h1, h2, h3⟩ := hbandX (X j m) h.1 (f j) (hfb j) (hfm j) (hf1 j) h.2
      exact ⟨T, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hchoice
  obtain ⟨Lv, hLvd⟩ : ∃ Lv : ℕ → ℕ → ℂ, ∀ j m, Lv j m = if 1 ≤ X j m then
      Complex.exp (((T j m * Real.log (N (ψ j) : ℝ) : ℝ) : ℂ) * Complex.I) *
        mrMean (f j) (X j m) (T j m) else 0 := ⟨_, fun _ _ => rfl⟩
  -- a convergent subsequence of the band data
  have hmemK : ∀ j, (fun m => (max (-2) (min 2 (T j m)), Lv j m)) ∈
      Set.univ.pi (fun _ : ℕ => Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : ℂ) 2) := by
    intro j m _
    simp only [Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
    refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
    rw [hLvd]
    split_ifs with h
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_mrMean_le (hfb j) h _
    · rw [norm_zero]; norm_num
  obtain ⟨w, hwK, σ, hσ, hw⟩ :=
    (isCompact_univ_pi fun _ => isCompact_Icc.prod (isCompact_closedBall _ _)).tendsto_subseq
      hmemK
  have hwm : ∀ m, Tendsto (fun j => max (-2) (min 2 (T (σ j) m))) atTop (𝓝 (w m).1) ∧
      Tendsto (fun j => Lv (σ j) m) atTop (𝓝 (w m).2) := fun m => by
    have h := (tendsto_pi_nhds.mp hw) m
    exact ⟨h.fst_nhds, h.snd_nhds⟩
  have hw2 : ∀ m, ‖(w m).2‖ ≤ 2 := fun m => by
    have := (hwK m (Set.mem_univ m)).2
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  -- the approximants on the bands
  obtain ⟨φm, hφm⟩ : ∃ φm : ℕ → ℝ → ℂ, ∀ m x, φm m x = if |(w m).1| < 3 / 2 then
      Complex.exp ((((w m).1 * Real.log (max x (grid c' (m + 1))) : ℝ) : ℂ) * Complex.I) *
        (w m).2 else 0 := ⟨_, fun _ _ => rfl⟩
  have hφc : ∀ m, Continuous (φm m) := by
    intro m
    rw [show φm m = fun x => φm m x from rfl]
    simp_rw [hφm]
    split_ifs
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_id.max continuous_const).log fun x =>
          (lt_of_lt_of_le (grid_pos hc' (m + 1)) (le_max_right _ _)).ne'))).mul
            continuous_const)).mul continuous_const
    · exact continuous_const
  have hφb : ∀ m x, ‖φm m x‖ ≤ 2 := by
    intro m x
    rw [hφm]
    split_ifs
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hw2 m
    · rw [norm_zero]; norm_num
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hlogH) (by norm_num : (3 / 4 : ℝ) < 1)
  have hφcont : Continuous (partFun c' K φm) :=
    continuous_finsetSum _ fun m _ => (Complex.continuous_ofReal.comp (continuous_chiPart c' m)).mul
      (hφc m)
  have hφbd : ∀ x, ‖partFun c' K φm x‖ ≤ 2 * (K + 1) := by
    intro x
    unfold partFun
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range (K + 1), ‖(chiPart c' m x : ℂ) * φm m x‖
        ≤ ∑ m ∈ Finset.range (K + 1), (2 : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (chiPart_nonneg hc' m x)]
          calc chiPart c' m x * ‖φm m x‖ ≤ 1 * 2 :=
                mul_le_mul (chiPart_le_one hc' m x) (hφb m x) (norm_nonneg _) zero_le_one
            _ = 2 := one_mul 2
      _ = 2 * (K + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hφL : ∀ m, ∃ L : NNReal, LipschitzWith L (φm m) := by
    intro m
    by_cases hTm : |(w m).1| < 3 / 2
    · obtain ⟨L, hL⟩ := lipschitz_bandPhase (w m).1 (grid_pos hc' (m + 1)) (w m).2
      refine ⟨L, ?_⟩
      have e : φm m = fun x => Complex.exp ((((w m).1 * Real.log (max x (grid c' (m + 1))) : ℝ) :
          ℂ) * Complex.I) * (w m).2 := funext fun x => by rw [hφm, if_pos hTm]
      rw [e]
      exact hL
    · refine ⟨0, ?_⟩
      have e : φm m = fun _ => 0 := funext fun x => by rw [hφm, if_neg hTm]
      rw [e]
      exact LipschitzWith.const 0
  refine ⟨partFun c' K φm, partFun_regular hc' K hφL hφb, MemLp.of_bound (hφcont.comp continuous_fst).aestronglyMeasurable
    (2 * (K + 1)) (Eventually.of_forall fun ω => hφbd ω.1), ?_⟩
  -- the bands, eventually along the subsequence
  have hNt : Tendsto (fun j => (N (ψ (σ j)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hN.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop))
  have hXt : ∀ m, Tendsto (fun j => X (σ j) m) atTop atTop := fun m => by
    simp_rw [hXd]
    exact hNt.const_mul_atTop (grid_pos hc' (m + 1))
  have hpt : ∀ m, ∀ᶠ j in atTop, max X₀ 2 ≤ X (σ j) m ∧ (∀ s : ℝ, 1 ≤ |s| →
      |s| ≤ 2 * X (σ j) m → B₀ ≤ mrDistSq (X (σ j) m) (f (σ j)) s) ∧
      ∀ n ∈ Finset.Icc ⌈X (σ j) m⌉₊ ⌊2 * X (σ j) m⌋₊,
        ‖mrIntegralFactor n H (T (σ j) m) * mrMean (f (σ j)) (X (σ j) m) (T (σ j) m) -
          φm m ((n : ℝ) / N (ψ (σ j)))‖ ≤ δ := by
    intro m
    have hXev : ∀ᶠ j in atTop, max X₀ 2 ≤ X (σ j) m :=
      (hXt m).eventually (eventually_ge_atTop _)
    have hgm := grid_pos hc' (m + 1)
    have hrep : ∀ᶠ j in atTop, ∀ s : ℝ, 1 ≤ |s| → |s| ≤ 2 * X (σ j) m →
        B₀ ≤ mrDistSq (X (σ j) m) (f (σ j)) s := by
      have hUT0 := hUT.comp hψ (grid c' (m + 1)) hgm (2 * grid c' (m + 1)) (by positivity)
        (fun n => g n * cntTwist P θ n) hgc B₀
      filter_upwards [hσ.tendsto_atTop.eventually hUT0] with j h2
      intro s hs1 hs2
      have hXe := hXd (σ j) m
      have := h2 s hs1 (by
        show |s| ≤ 2 * grid c' (m + 1) * (N (ψ (σ j)) : ℝ)
        rw [hXe] at hs2; linarith)
      rw [hXe]
      exact this
    by_cases hcase : |(w m).1| < 3 / 2
    · -- convergence case
      have hΛ0 : 0 < |Real.log (grid c' (m + 1))| + 1 := by positivity
      have e1 : ∀ᶠ j in atTop, |max (-2) (min 2 (T (σ j) m))| < 3 / 2 :=
        ((continuous_abs.tendsto _).comp (hwm m).1).eventually_lt_const hcase
      have e2 : ∀ᶠ j in atTop, dist (max (-2) (min 2 (T (σ j) m))) (w m).1 <
          δ / (6 * (|Real.log (grid c' (m + 1))| + 1)) :=
        Metric.tendsto_nhds.mp (hwm m).1 _ (by positivity)
      have e3 : ∀ᶠ j in atTop, dist (Lv (σ j) m) (w m).2 < δ / 3 :=
        Metric.tendsto_nhds.mp (hwm m).2 _ (by positivity)
      have e4 : ∀ᶠ j in atTop, 12 * H / δ ≤ X (σ j) m := (hXt m).eventually (eventually_ge_atTop _)
      filter_upwards [hXev, hrep, e1, e2, e3, e4] with j hX hR h1 h2 h3 h4
      refine ⟨hX, hR, fun n hn => ?_⟩
      have hX0 : X₀ ≤ X (σ j) m := (le_max_left _ _).trans hX
      have hX2 : 2 ≤ X (σ j) m := (le_max_right _ _).trans hX
      have hTle : |T (σ j) m| ≤ 2 := abs_le_two_of_clamp2 h1
      have hτeq : max (-2) (min 2 (T (σ j) m)) = T (σ j) m := clamp2_eq hTle
      have hn' := Finset.mem_Icc.mp hn
      have hXn : X (σ j) m ≤ n := Nat.ceil_le.mp hn'.1
      have hn2X : (n : ℝ) ≤ 2 * X (σ j) m := (Nat.le_floor_iff (by linarith)).mp hn'.2
      have hnpos : (0 : ℝ) < n := by linarith
      have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      have hNpos : (0 : ℝ) < N (ψ (σ j)) := by exact_mod_cast hN1 _
      have hXe := hXd (σ j) m
      have hx1 : grid c' (m + 1) ≤ (n : ℝ) / N (ψ (σ j)) := by
        rw [le_div_iff₀ hNpos]; rw [hXe] at hXn; exact hXn
      have hx2 : (n : ℝ) / N (ψ (σ j)) ≤ 2 * grid c' (m + 1) := by
        rw [div_le_iff₀ hNpos]; rw [hXe] at hn2X; linarith
      have happ := approx_conv hn1 hNpos hgm hx1 hx2 hH0 (T (σ j) m) (w m).1
        (norm_mrMean_le (X := X (σ j) m) (hfb (σ j)) (by linarith) (T (σ j) m)) (hw2 m)
      have hφeq : φm m ((n : ℝ) / N (ψ (σ j))) = Complex.exp ((((w m).1 *
          Real.log (max ((n : ℝ) / N (ψ (σ j))) (grid c' (m + 1))) : ℝ) : ℂ) * Complex.I) *
            (w m).2 := by
        rw [hφm, if_pos hcase]
      rw [hφeq]
      refine happ.trans ?_
      have hXpos : 0 < X (σ j) m := by linarith
      have t1 : 2 * (|T (σ j) m| * H / n) ≤ δ / 3 := by
        have hk : 12 * (H : ℝ) ≤ X (σ j) m * δ := (div_le_iff₀ hδ0).mp h4
        have ha1 : |T (σ j) m| * H / n ≤ 2 * H / X (σ j) m := by
          rw [div_le_div_iff₀ hnpos hXpos]
          nlinarith [mul_le_mul_of_nonneg_right hTle (le_of_lt (mul_pos hH0 hXpos)),
            mul_le_mul_of_nonneg_left hXn (by positivity : (0 : ℝ) ≤ 2 * H)]
        have ha2 : 2 * (H : ℝ) / X (σ j) m ≤ δ / 6 := by
          rw [div_le_div_iff₀ hXpos (by norm_num)]; nlinarith
        linarith
      have t2 : ‖Complex.exp (((T (σ j) m * Real.log (N (ψ (σ j)) : ℝ) : ℝ) : ℂ) * Complex.I) *
          mrMean (f (σ j)) (X (σ j) m) (T (σ j) m) - (w m).2‖ < δ / 3 := by
        have hL : Lv (σ j) m = Complex.exp (((T (σ j) m * Real.log (N (ψ (σ j)) : ℝ) : ℝ) : ℂ) *
            Complex.I) * mrMean (f (σ j)) (X (σ j) m) (T (σ j) m) := by
          rw [hLvd, if_pos (by linarith)]
        rw [← hL, ← dist_eq_norm]
        exact h3
      have t3 : 2 * (|T (σ j) m - (w m).1| * (|Real.log (grid c' (m + 1))| + 1)) ≤ δ / 3 := by
        have hd : |T (σ j) m - (w m).1| < δ / (6 * (|Real.log (grid c' (m + 1))| + 1)) := by
          rw [← Real.dist_eq, ← hτeq]; exact h2
        rw [lt_div_iff₀ (by positivity)] at hd
        linarith
      linarith
    · -- Halász case
      push Not at hcase
      have e1 : ∀ᶠ j in atTop, 1 < |max (-2) (min 2 (T (σ j) m))| :=
        ((continuous_abs.tendsto _).comp (hwm m).1).eventually_const_lt (by linarith)
      have hUTm := hUT.comp hψ (grid c' (m + 1)) hgm (2 * grid c' (m + 1)) (by positivity)
        (fun n => g n * cntTwist P θ n) hgc B
      have e2 := hσ.tendsto_atTop.eventually hUTm
      have e3 : ∀ᶠ j in atTop, X₁ ≤ X (σ j) m := (hXt m).eventually (eventually_ge_atTop _)
      filter_upwards [hXev, hrep, e1, e2, e3] with j hX hR h1 h2 h3
      refine ⟨hX, hR, fun n hn => ?_⟩
      have hX0 : X₀ ≤ X (σ j) m := (le_max_left _ _).trans hX
      have hX2 : 2 ≤ X (σ j) m := (le_max_right _ _).trans hX
      have hT1' : 1 ≤ |T (σ j) m| := (h1.trans_le (abs_clamp2_le (T (σ j) m))).le
      obtain ⟨hT1, hT2', -⟩ := hT (σ j) m ⟨hX0, hR⟩
      have hT2 := hT2' hT1'
      have hXe := hXd (σ j) m
      have hsmall := hB (f (σ j)) (hfb _) (hfm _) (hf1 _) (X (σ j) m) (T (σ j) m) h3 hX2 hT1 hT2
        hT1' (fun s hs1 hs2 => by
          have := h2 s hs1 (by
            show |s| ≤ 2 * grid c' (m + 1) * (N (ψ (σ j)) : ℝ)
            rw [hXe] at hs2; linarith)
          rw [hXe]
          exact this)
      have hφeq : φm m ((n : ℝ) / N (ψ (σ j))) = 0 := by
        rw [hφm, if_neg (not_lt.mpr hcase)]
      rw [hφeq, sub_zero, norm_mul]
      calc ‖mrIntegralFactor n H (T (σ j) m)‖ * ‖mrMean (f (σ j)) (X (σ j) m) (T (σ j) m)‖
          ≤ 1 * δ := mul_le_mul (norm_mrIntegralFactor_le _ hH0 _) hsmall.le (norm_nonneg _)
            zero_le_one
        _ = δ := one_mul δ
  have hbandj : ∀ m, ∀ᶠ j in atTop,
      ∑ n ∈ Finset.Icc ⌈grid c' (m + 1) * (N (ψ (σ j)) : ℝ)⌉₊
          ⌊2 * (grid c' (m + 1) * (N (ψ (σ j)) : ℝ))⌋₊,
        ‖shortMean (f (σ j)) H n - φm m (n / N (ψ (σ j)))‖ ^ 2 ≤
          5 * C₁ / Real.sqrt (Real.log H) * (grid c' (m + 1) * (N (ψ (σ j)) : ℝ)) := by
    intro m
    filter_upwards [hpt m] with j hj
    obtain ⟨hX, hR, hpts⟩ := hj
    have hX0 : X₀ ≤ X (σ j) m := (le_max_left _ _).trans hX
    have hX1 : 1 ≤ X (σ j) m := by linarith [le_max_right X₀ 2]
    obtain ⟨-, -, hsum'⟩ := hT (σ j) m ⟨hX0, hR⟩
    have hc := band_sum_combine _ (fun n => shortMean (f (σ j)) H n)
      (fun n => mrIntegralFactor n H (T (σ j) m) * mrMean (f (σ j)) (X (σ j) m) (T (σ j) m))
      (fun n => φm m (n / N (ψ (σ j)))) hsum' hpts (card_Icc_band_le hX1)
    rw [← hXd]
    refine hc.trans ?_
    have hX0' : 0 ≤ X (σ j) m := by linarith
    have := mul_le_mul_of_nonneg_right hδsq hX0'
    have e : 5 * C₁ / Real.sqrt (Real.log H) = 5 * (C₁ / Real.sqrt (Real.log H)) := by ring
    rw [e]
    nlinarith
  -- the empirical means
  have hev : ∀ᶠ j in atTop, ((⌊c' * (N (ψ (σ j)) : ℝ)⌋₊ : ℕ) : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊c' * (N (ψ (σ j)) : ℝ)⌋₊, empPsi c' K φm ((n : ℝ) / N (ψ (σ j)))
        (shortMean (f (σ j)) H n) ≤ (4 + 60 * C₁ + 16 * Real.sqrt (Real.log H₁)) / Real.sqrt (Real.log H) := by
    have hall := (Filter.eventually_all_finset (Finset.range (K + 1))).mpr fun m _ => hbandj m
    have h2 : ∀ᶠ j in atTop, 2 ≤ c' * (N (ψ (σ j)) : ℝ) :=
      (hNt.const_mul_atTop hc').eventually (eventually_ge_atTop 2)
    filter_upwards [hall, h2] with j hj h2j
    have hNpos : (0 : ℝ) < N (ψ (σ j)) := by exact_mod_cast hN1 _
    have hM1 : c' * (N (ψ (σ j)) : ℝ) ≤ 2 * (⌊c' * (N (ψ (σ j)) : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c' * (N (ψ (σ j)) : ℝ)); linarith
    have hM2 : (⌊c' * (N (ψ (σ j)) : ℝ)⌋₊ : ℝ) ≤ c' * (N (ψ (σ j)) : ℝ) :=
      Nat.floor_le (by positivity)
    have hemp := empirical_partition_le hc' hNpos hM1 hM2 K (shortMean (f (σ j)) H)
      (norm_shortMean_le (hfb (σ j)) hH1) φm (div_nonneg (by linarith) hlogH.le)
      (fun m hm => hj m (Finset.mem_range.mpr hm))
    refine hemp.trans ?_
    have e : (4 + 60 * C₁ + 16 * Real.sqrt (Real.log H₁)) / Real.sqrt (Real.log H) =
        4 * (Real.sqrt (Real.log H))⁻¹ + 12 * (5 * C₁ / Real.sqrt (Real.log H)) + 16 * Real.sqrt (Real.log H₁) / Real.sqrt (Real.log H) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ 16 * Real.sqrt (Real.log H₁) / Real.sqrt (Real.log H) := div_nonneg (by linarith) hlogH.le
    linarith
  have hMt : Tendsto (fun j => ⌊c' * (N (ψ j) : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hc'
      (tendsto_natCast_atTop_atTop.comp (hN.comp hψ.tendsto_atTop)))
  exact integral_le_of_empirical (N := fun j => N (ψ j)) (u := fun j => u (ψ j))
    (t := fun j => t (ψ j)) (fun j n => hu (ψ j) n) hc' hξ hMt hS hP θ hQ hg.1 hper hH1 K φm
    hφc hφb hσ hev

/-- `ZeroFreqHeightSqrt` from `MRPretentiousNear` and `LambertDigits`. -/
theorem zeroFreqHeightSqrt_holds_near (hP : MRPretentiousNear) : ZeroFreqHeightSqrt :=
  zeroFreqHeightSqrt_of_repelled (mrMeanSquareRepelled_of_near hP) twistMeanSmall_holds

end

end GelfondSarnak.Morphic
