import GelfondSarnak.LocalLaws.BlockSampTypeII
import GelfondSarnak.PisotNumeration.COstSFinal

/-!
# Block sampling: the final statement

Paper, Appendix `pisot.tex`, Proposition `c:ostrowski-sampling` for `a ≡ 1` (the golden
rotation), the single position `S = {0}` and the block score `blockScore m F`, with the
prescription expansion of Section `cllt:block-transfer` (`pisot-laws.tex`): "Prescribe the
first and last `m` letters of each piece and expand in their indicators. The number of
prescriptions is bounded independently of `X`."

`blockSampling_holds : BlockSamplingStatement`, without hypotheses. Copy of
`PisotNumeration.COst.costs_sampling` (file `PisotNumeration/COstSFinal.lean`) with the same parameters
(`ζ_1 = costsZeta1 s`, `b = min(1/4, ζ_1/(4000 s))`, `ζ_2 = b ζ_1`, `υ = min(1/10, κ/8)`,
`L_* = max(2s/ζ_1, (s+1)/(b ζ_2)) + 3`, slope bound `1`, arc constant `20`), twist degree one,
and the number of prescriptions `K = 16^{m(M_*+1)}`, `M_* = ⌈L_*/ε⌉ = costlM L_* ε`, which
depends on `m` and `ε` but not on `X`. Type I is `bsamp_typeI`, Type II is `bsamp_typeII`.

## Differences from `costs_sampling`

* The errors are `K + 1` times the errors of the Ostrowski sampling (one weighted translation
  per prescription; a replaced point costs `1 + #prescriptions`); since `K` does not depend on
  `X`, they remain power-small.
* The box representation needs the high words of the values to have length at least `m` and
  `Q > 2^{m+1}`; both hold for `X ≥ X₀(m, ε)` (lower polynomial bound for the values,
  `Q = Y^{ζε}`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic

/-- Paper: Proposition `c:ostrowski-sampling` for `a ≡ 1`, `S = {0}` and the block score, with
the prescription expansion of Section `cllt:block-transfer`. -/
theorem blockSampling_holds : BlockSamplingStatement := by
  intro m F hm P hPI hP1 hlead
  have hζ₁0 := costsZeta1_pos P.natDegree
  have hκs0 := costsKappa_pos hP1
  have hs0 : (0 : ℝ) < P.natDegree := by exact_mod_cast hP1
  set s := P.natDegree with hs_def
  set ζ₁ := costsZeta1 s with hζ₁_def
  set bexp : ℝ := min (1 / 4) (ζ₁ / (4000 * s)) with hbexp
  have hb0 : 0 < bexp := lt_min (by norm_num) (by positivity)
  have hb4 : bexp ≤ 1 / 4 := min_le_left _ _
  have hbζ : 4000 * (s : ℝ) * bexp ≤ ζ₁ := by
    have h := min_le_right (1 / 4 : ℝ) (ζ₁ / (4000 * s))
    rw [← hbexp, le_div_iff₀ (by positivity)] at h
    linarith only [h]
  set ζ₂ : ℝ := bexp * ζ₁ with hζ₂_def
  have hζ₂0 : 0 < ζ₂ := mul_pos hb0 hζ₁0
  set υ : ℝ := min (1 / 10) (costsKappa s / 8) with hυ_def
  have hυ : 0 < υ ∧ υ ≤ 1 / 10 := ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  set Lstar : ℝ := max (2 * s / ζ₁) (((s : ℝ) + 1) / (bexp * ζ₂)) + 3 with hLstar
  have hm1 : 2 * s / ζ₁ ≤ max (2 * s / ζ₁) (((s : ℝ) + 1) / (bexp * ζ₂)) := le_max_left _ _
  have hm2 : ((s : ℝ) + 1) / (bexp * ζ₂) ≤ max (2 * s / ζ₁) (((s : ℝ) + 1) / (bexp * ζ₂)) :=
    le_max_right _ _
  have hL : 2 < Lstar := by
    have : 0 ≤ 2 * s / ζ₁ := by positivity
    rw [hLstar]; linarith only [this, hm1]
  have hLs1 : 2 * (s : ℝ) ≤ Lstar * ζ₁ := by
    have h : 2 * s / ζ₁ ≤ Lstar := by rw [hLstar]; linarith only [hm1]
    rwa [div_le_iff₀ hζ₁0] at h
  have hLs2 : ((s : ℝ) + 1) / bexp ≤ bexp * ζ₁ * Lstar := by
    have h : ((s : ℝ) + 1) / (bexp * ζ₂) ≤ Lstar := by rw [hLstar]; linarith only [hm2]
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hb0]
    have e : bexp * ζ₁ * Lstar * bexp = Lstar * (bexp * ζ₂) := by rw [hζ₂_def]; ring
    rw [e]; exact h
  obtain ⟨ε₁, hε₁, hI⟩ := bsamp_typeI m hm F P hPI hP1 hlead 1 hυ hL hb4 hbζ hLs1
  obtain ⟨ε₂, hε₂, hII⟩ := bsamp_typeII m hm F P hPI hP1 hlead 1 hυ hL hb0 hb4
    (min_le_right _ _) hLs2
  refine ⟨bexp, hb0, hb4, ζ₁, ζ₂, hζ₁0, hζ₂0, υ, Lstar, 1, 20, hυ, hL, min ε₁ ε₂,
    lt_min hε₁ hε₂, fun ε hε hεε => ?_⟩
  obtain ⟨C1, c1, X1, hC1, hc1, hX1, h1⟩ := hI ε hε (lt_of_lt_of_le hεε (min_le_left _ _))
  obtain ⟨C2, c2, X2, hC2, hc2, hX2, h2⟩ := hII ε hε (lt_of_lt_of_le hεε (min_le_right _ _))
  refine ⟨16 ^ (m * (costlM Lstar ε + 1)), max C1 C2, min c1 c2, max X1 X2, lt_min hc1 hc2,
    fun X hX b θ Q₀ hQ₀ => ⟨?_, ?_⟩⟩
  · -- Type I
    intro m₁ hm₁ hm₁X J
    have hXX : X1 ≤ X := le_trans (le_max_left _ _) hX
    have hX1' : 1 ≤ X := le_trans hX1 hXX
    have h := h1 X hXX b θ Q₀ hQ₀ ⟨0, Nat.one_pos⟩ m₁ hm₁ hm₁X J
    refine bsamp_rep_mono h ?_
    have hm₁r : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hmX : (m₁ : ℝ) ≤ X := by
      refine hm₁X.trans ?_
      calc X ^ (2 * bexp) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1' (by linarith only [hb4])
        _ = X := Real.rpow_one X
    have hY1 : 1 ≤ X / m₁ := by rw [le_div_iff₀ hm₁r]; linarith only [hmX]
    have h' := COst.costs_err_mono (Z := 1) hY1 hC1 (le_max_left C1 C2) (min_le_left c1 c2)
      zero_le_one
    simpa only [mul_one] using h'
  · -- Type II
    intro M Y hM hY hXM hXY hMY1 hMY2
    obtain ⟨bad, hbad, e, he0, hesum, hrep⟩ :=
      h2 X (le_trans (le_max_right _ _) hX) b θ Q₀ hQ₀ ⟨0, Nat.one_pos⟩ M Y hM hY hXM hXY hMY1
        hMY2
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hmono := COst.costs_err_mono (Z := (M : ℝ) ^ 2) hY1 hC2 (le_max_right C1 C2)
      (min_le_right c1 c2) (sq_nonneg _)
    exact ⟨bad, hbad.trans hmono, e, he0, hesum.trans hmono, hrep⟩

end GelfondSarnak.LocalLaws
