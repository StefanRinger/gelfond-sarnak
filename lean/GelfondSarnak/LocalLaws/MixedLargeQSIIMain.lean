import GelfondSarnak.LocalLaws.MixedLargeQSIIAtY

/-!
# Case Q, Type II: the sampling statement

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, `cllt:mixed-tests`, proof
of `cllt:jointlarge`, case Q, Type II: `MixedSamplingTypeIIQ`.

For `M, Y > X^b/2`, `X/4 < MY < 2X`, `N = Y^{ζ₂}`: the bad pairs are those that fail the
translation count, the root test (`mixedQII_root_count`) or the averaged slope test
(`mixedQII_slope_pairs`), at most `≪ M² Y^{-ζ₂ ε}` of them; every other pair has local
representations on all intervals with error `e(m₁, m₂) = C₀ Y^{-ζ₂ ε} + 2 G(m₁, m₂)/Y`, and the
grid-bad counts `G` sum to `≪ M² Y^{-ζ₂ ε}` (`mixedQII_gbY`).

Deviation from the paper: the grid-bad points of a pair are counted over all of `[Y, 2Y)` and
averaged over the pairs (with the divisor bound), as in the proof of `c:ostrowski-sampling`,
Type II, instead of per box; the slope test of a pair is averaged over the row-independent
points of `[Y, 2Y)` (Markov over the pairs, `mixedQII_slope_pairs`). Both only move error
terms between the bad set and the summed errors.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, proof of `cllt:jointlarge`, case Q,
Type II. -/
theorem mixedSamplingTypeIIQ_holds : MixedSamplingTypeIIQ := by
  intro P hP hP1 hlead q hq k
  obtain ⟨hζ0, -, hζE, hζ2, -, h3ζ, hgK, hbK, -⟩ := mixedQII_params hP1
  have hb0 := mixedQBexp_pos hP1
  have hb8 := mixedQBexp_le P.natDegree
  have hK2 := mixedQ_K_ge P.natDegree
  obtain ⟨Ctr, N₀tr, hCtr, hTR⟩ := mixedQII_transAll P.natDegree hP1
  obtain ⟨κ, L₀, hκ, hGB⟩ := mixedQ_gb hP1
    (η := mixedQBexp P.natDegree * mixedQZeta2 P.natDegree) (by positivity) (by nlinarith)
  obtain ⟨N₀sm, hSM⟩ := mixedQ_smB hP1
  obtain ⟨N₀mr, hMR⟩ := mixedQ_MR P.natDegree
  obtain ⟨εsl, hεsl, hSLall⟩ := mixedQII_slAll hP1 hlead hq (mixedQCSq P.natDegree hP1 q hq)
  obtain ⟨εfr, hεfr, hFR⟩ := mixedQ_frameOK_cs hP1 hq (ng := 2) (by norm_num) le_rfl
  have hBp := csmp4Bp_pos P
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, -, hRmono⟩ := csmp4_polyR_mono hP1 hBp (csmp4_A_pos hlead)
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  have hκ1 : 0 < min κ 1 := lt_min hκ one_pos
  have hκs := csmp3Kappa_pos hP1
  have hs2 : (0 : ℝ) < (P.natDegree : ℝ) + 2 := by positivity
  have h8ζ : 0 < 8 * mixedQZeta2 P.natDegree := by positivity
  have hlc0 : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hlead
  refine ⟨min (min (1 / 20000) (1 / ((P.natDegree : ℝ) + 2)))
      (min (min εsl εfr) (min (min κ 1 / (8 * mixedQZeta2 P.natDegree))
        (csmp3Kappa P.natDegree / 4))),
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min hεsl hεfr) (lt_min (by positivity) (by positivity))),
    fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨hεa, hεb⟩, ⟨hεsl', hεfr'⟩, hεκ', hεκs⟩ := hεε₁
  have hε1 : ε ≤ 1 / 20000 := hεa.le
  have hεs : ((P.natDegree : ℝ) + 2) * ε ≤ 1 := by
    rw [lt_div_iff₀ hs2] at hεb
    rw [mul_comm]; exact hεb.le
  have h8 : 8 * (mixedQZeta2 P.natDegree * ε) ≤ min κ 1 := by
    rw [lt_div_iff₀ h8ζ] at hεκ'
    have e : 8 * (mixedQZeta2 P.natDegree * ε) = ε * (8 * mixedQZeta2 P.natDegree) := by ring
    rw [e]; exact hεκ'.le
  obtain ⟨Csl, N₀sl, hCsl, hSL⟩ := hSLall ε hε hεsl'
  obtain ⟨N₀fr, hFRN⟩ := hFR ε hε hεfr'
  obtain ⟨N₀rt, hRT⟩ := mixedQII_rootAll P.natDegree hP1 (P.leadingCoeff : ℝ) hlc0 q hq ε hε
    (by linarith) ⌈4 * (mixedQLstar P.natDegree + 1) / ε + 40⌉₊
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound
    (ξ := mixedQBexp P.natDegree * (mixedQZeta2 P.natDegree * ε)) (by positivity)
  obtain ⟨N₁, hN₁, hNev⟩ := mixedQII_Nev hq hε P.natDegree (csmp4Bp P : ℝ)
    ((csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ)) (P.leadingCoeff : ℝ) Ca
    (max (max (max N₀tr N₀sm) (max N₀mr N₀sl)) (max N₀rt N₀fr))
  obtain ⟨Y₁, hY₁, hYev⟩ := mixedQII_Yev (s := P.natDegree) _ hζE h3ζ hb0 (max CR 1) x₀ L₀
  obtain ⟨X₁, hX₁, hXev⟩ := mixedQII_Xev hbK
  -- the thresholds
  have hN₁0 : (0 : ℝ) ≤ N₁ := by linarith
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : ℝ, Y₀ = max Y₁ (N₁ ^ (1 / mixedQZeta2 P.natDegree)) := ⟨_, rfl⟩
  have hY₀1 : 1 ≤ Y₀ := hY₀ ▸ le_trans hY₁ (le_max_left _ _)
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = max X₁ ((2 * Y₀) ^ (1 / mixedQBexp P.natDegree)) :=
    ⟨_, rfl⟩
  have hX₀1 : 1 ≤ X₀ := hX₀ ▸ le_trans hX₁ (le_max_left _ _)
  have hCA1 : 0 ≤ costsCA 1 := by unfold costsCA; positivity
  have hL0 : 0 ≤ mixedQLstar P.natDegree := by linarith [mixedQLstar_ge5 P.natDegree]
  have hCerr : 0 ≤ mixedQIICerr P.natDegree q Ctr Csl CR (mixedQLstar P.natDegree) ε Cdiv := by
    unfold mixedQIICerr
    have : 0 ≤ 384 * ((q : ℝ) ^ 4 + 2) * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 *
      Cdiv := by positivity
    have : 0 ≤ Csl * (q : ℝ) ^ 9 := by positivity
    have : 0 ≤ 2 * CR * 3 ^ P.natDegree := by positivity
    linarith
  refine ⟨mixedQIICerr P.natDegree q Ctr Csl CR (mixedQLstar P.natDegree) ε Cdiv,
    mixedQZeta2 P.natDegree * ε, X₀, hCerr, by positivity, hX₀1,
    fun X hX θ α D hD M Y hM hY hXM hXY hMY1 hMY2 => ?_⟩
  -- the scales
  have hX1 : X₁ ≤ X := le_trans (hX₀ ▸ le_max_left _ _) hX
  have hXY₀ : (2 * Y₀) ^ (1 / mixedQBexp P.natDegree) ≤ X := le_trans (hX₀ ▸ le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hXb : 2 * Y₀ ≤ X ^ mixedQBexp P.natDegree := by
    have h1 := Real.rpow_le_rpow (by positivity) hXY₀ hb0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one] at h1
  have hY₀Y : Y₀ ≤ Y := by linarith
  have hY₁Y : Y₁ ≤ Y := le_trans (hY₀ ▸ le_max_left _ _) hY₀Y
  have hN₁Y : N₁ ≤ (Y : ℝ) ^ mixedQZeta2 P.natDegree :=
    csmp4_le_rpow_of hN₁0 hζ0 (le_trans (hY₀ ▸ le_max_right _ _) hY₀Y)
  have hX2Y : X < (2 * (Y : ℝ)) ^ (1 / mixedQBexp P.natDegree) := by
    have h1 : X ^ mixedQBexp P.natDegree < 2 * Y := by linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (show 0 < 1 / mixedQBexp P.natDegree by
      positivity)
    rwa [← Real.rpow_mul hX0.le, mul_one_div_cancel hb0.ne', Real.rpow_one] at h2
  have hΛ : (M : ℝ) * Y ≤ 2 * (2 * (Y : ℝ)) ^ (1 / mixedQBexp P.natDegree) := by linarith
  have hMK : ((Y : ℝ) ^ mixedQZeta2 P.natDegree) ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤
      M := by
    rw [← Real.rpow_mul hY0.le, hgK]
    have hYX : (Y : ℝ) ≤ 2 * X := by nlinarith
    have h1 : (Y : ℝ) ^ (mixedQBexp P.natDegree / (mixedK 1 (P.natDegree + 1) : ℝ)) ≤
        (2 * X) ^ (mixedQBexp P.natDegree / (mixedK 1 (P.natDegree + 1) : ℝ)) :=
      Real.rpow_le_rpow hY0.le hYX (by positivity)
    have h2 := hXev X hX1
    linarith
  obtain ⟨hsc, hQ2, hBpN, hN100, eCa, eBA, hlcN, hN₀⟩ := hNev _ hN₁Y
  simp only [max_le_iff] at hN₀
  obtain ⟨⟨⟨hNtr, hNsm⟩, hNmr, hNsl⟩, hNrt, hNfr⟩ := hN₀
  obtain ⟨hev, hev2, h96, hx₀Y, hL₀Y⟩ := hYev Y hY₁Y
  exact mixedQII_atY hP hP1 hlead hq k hCtr hTR hGB hSM hMR hCa hRmono hCR0 hCR hε hε1 hεs h8
    hεκs.le hCsl hSL (Nat.le_ceil _) hRT hCdiv M Y hM hY rfl hsc hQ2 hBpN hN100 eCa eBA hlcN
    hNtr hNsm hNmr hNsl hNrt (hFRN _ hNfr) hev hev2 h96 hx₀Y hL₀Y hMK hΛ θ α D hD

end GelfondSarnak.LocalLaws
