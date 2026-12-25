import GelfondSarnak.LocalLaws.MixedLargeQSTypeIH
import GelfondSarnak.LocalLaws.MixedLargeQS2

/-!
# Mixed character bounds, case Q, Type I: the statement

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation`, `cllt:mixed-tests` and
the proof of `cllt:jointlarge`, case Q, Type I (`g = 1`, `1 ≤ m₁ ≤ X^{2b}`, `Y = X/m₁`,
`N = Y^{ζ₁}`): every summation interval `J ⊆ [Y, 2Y)` admits the local representation of case Q
with error `C Y^{-c}`.

* `mixedSamplingTypeIQ_holds : MixedSamplingTypeIQ`.

The constants: `C_t` (translation, `mixedQ_transI`), `κ, L₀` (grid count, `mixedQ_gb` at
`η = ζ₁`), the arc threshold (`mixedQ_smB`), the mean threshold (`mixedQ_MR`), the slope
constants (`mixedQ_slI`), the frame (`mixedQ_frameOK_cs`, one group) and the polynomial
constants `C_a, x₀, C_R`; `ε₁ = min(1/20000, 1/(s+2), ε_sl, ε_fr, κ'/(12 ζ₁))`,
`c = min(ζ₁ ε, κ'/2, c')`, `X₀ = Y₀²`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, proof of `cllt:jointlarge`, case Q,
Type I. -/
theorem mixedSamplingTypeIQ_holds : MixedSamplingTypeIQ := by
  intro P hP hP1 hlead q hq k
  have hS := mixedQZSmooth_holds
  have hζ0 := mixedQZeta1_pos P.natDegree
  have hζ2 := mixedQZeta1_le P.natDegree
  obtain ⟨Ctr, N₀tr, hCtr, hTR⟩ := mixedQ_transI P.natDegree hP1
  obtain ⟨κ, L₀, hκ, hGB⟩ := mixedQ_gb hP1 hζ0 (by linarith : mixedQZeta1 P.natDegree ≤ 1)
  obtain ⟨N₀sm, hSM⟩ := mixedQ_smB hP1
  obtain ⟨N₀mr, hMR⟩ := mixedQ_MR P.natDegree
  obtain ⟨εsl, hεsl, hSLall⟩ := mixedQ_slI hP1 hlead hq (mixedQCSq P.natDegree hP1 q hq)
  obtain ⟨εfr, hεfr, hFR⟩ := mixedQ_frameOK_cs hP1 hq (ng := 1) le_rfl (by norm_num)
  have hBp := csmp4Bp_pos P
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp (csmp4_A_pos hlead)
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by norm_num)
  have hs2 : (0 : ℝ) < (P.natDegree : ℝ) + 2 := by positivity
  have h12ζ : 0 < 12 * mixedQZeta1 P.natDegree := by positivity
  refine ⟨min (min (1 / 20000) (1 / ((P.natDegree : ℝ) + 2)))
      (min (min εsl εfr) (min κ (1 / 2) / (12 * mixedQZeta1 P.natDegree))),
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (lt_min hεsl hεfr) (by positivity)),
    fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨hεa, hεb⟩, ⟨hεsl', hεfr'⟩, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 20000 := hεa.le
  have hεs : ((P.natDegree : ℝ) + 2) * ε ≤ 1 := by
    rw [lt_div_iff₀ hs2] at hεb
    rw [mul_comm]; exact hεb.le
  have h12 : 12 * (mixedQZeta1 P.natDegree * ε) ≤ min κ (1 / 2) := by
    rw [lt_div_iff₀ h12ζ] at hεκ
    have e : 12 * (mixedQZeta1 P.natDegree * ε) = ε * (12 * mixedQZeta1 P.natDegree) := by ring
    rw [e]; exact hεκ.le
  obtain ⟨Csl, N₀sl, hSL⟩ := hSLall ε hε hεsl'
  obtain ⟨N₀fr, hFRN⟩ := hFR ε hε hεfr'
  obtain ⟨-, p2, -, p4, p5, -⟩ := mixedQ_typeI_params hP1 hε hε1
  obtain ⟨N₁, hN₁, hNev⟩ := mixedQ_typeI_Nev hq hε P.natDegree (csmp4Bp P)
    (csmp4A P P.natDegree) P.leadingCoeff Ca Csl L₀ (max (max N₀tr N₀sm) (max N₀mr N₀sl))
    ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) (pow_pos (by linarith [mixedQ_K_ge P.natDegree]) 11)
  obtain ⟨Y₁, hY₁, hYev⟩ := mixedQ_typeI_Yev _ _ _ (CR * 2 ^ P.natDegree + 1)
    (8 * (csmp4Bp P : ℝ)) _ _ x₀ p2 p4 p5
  -- the threshold
  have hNb : (0 : ℝ) ≤ max N₁ N₀fr := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : ℝ, Y₀ = max Y₁ ((max N₁ N₀fr) ^ (1 / mixedQZeta1 P.natDegree)) :=
    ⟨_, rfl⟩
  have hY₀1 : 1 ≤ Y₀ := hY₀ ▸ le_trans hY₁ (le_max_left _ _)
  have hL0 : 0 ≤ mixedQLstar P.natDegree := by
    have := mixedQLstar_ge5 P.natDegree; have : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
    linarith
  have hCA1 : 0 ≤ costsCA 1 := by unfold costsCA; positivity
  have hCerr : 0 ≤ mixedQCerrI P.natDegree q Ctr (mixedQLstar P.natDegree) ε (costsCA 1) CR := by
    unfold mixedQCerrI
    have : 0 ≤ 4 * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 * ((q : ℝ) ^ 4 + 2) := by
      positivity
    have : 0 ≤ 2 * CR * 3 ^ P.natDegree := by positivity
    linarith
  refine ⟨mixedQCerrI P.natDegree q Ctr (mixedQLstar P.natDegree) ε (costsCA 1) CR,
    mixedQcerrI P.natDegree ε κ, Y₀ ^ 2, hCerr, mixedQcerrI_pos P.natDegree hε hκ,
    one_le_pow₀ hY₀1, fun X hX θ α D hD m₁ hm₁ hm₁X J => ?_⟩
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
          (mixedQCSq P.natDegree hP1 q hq)) ε (Y ^ mixedQZeta1 P.natDegree) k α Y
        (mixedQGI P q θ α D m₁) Jf
        (mixedQCerrI P.natDegree q Ctr (mixedQLstar P.natDegree) ε (costsCA 1) CR *
          Y ^ (-mixedQcerrI P.natDegree ε κ)) by
    exact key _ rfl J.indices J.orderConnected J.lower J.upper
  intro Y hYdef Jf hJo hJl hJu
  obtain ⟨hXY, hY₀Y, hY1, hYX, hX43, ems⟩ := mixedQ_typeI_XY hP1 hY₀1 hX hm₁ hm₁X hYdef
  have hYN : max N₁ N₀fr ≤ Y ^ mixedQZeta1 P.natDegree :=
    csmp4_le_rpow_of hNb hζ0 (le_trans (le_max_right _ _) (hY₀ ▸ hY₀Y))
  exact mixedQ_typeI_boxY hP hP1 hlead hq k hS hCtr hTR hκ hGB hSM hMR hSL hCa hx₀ hRmono hCR0
    hCR hε hε1 hεs h12 hY1 (hFRN _ (le_trans (le_max_right _ _) hYN))
    (hNev _ (le_trans (le_max_left _ _) hYN))
    (hYev Y (le_trans (le_max_left _ _) (hY₀ ▸ hY₀Y))) m₁ hm₁ hXY hYX hX43 ems θ α D hD Jf
    hJo hJl hJu

end GelfondSarnak.LocalLaws
