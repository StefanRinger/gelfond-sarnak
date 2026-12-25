import GelfondSarnak.SpectralGap.GapFldK
import GelfondSarnak.SpectralGap.GapOvl

/-!
# Combining the limit fields with the overlap lemma

Paper: e:overlap-lemma, e:overlap, e:finite-gap. If the finite gap fails at every length, the
limit fields `H` (unstable side) and `K` (stable side) of the Komlós combinations exist, and the
overlap lemma gives a constant `c > 0` with
`tr(K(M^N z) B_N(z) H(z) B_N(z)^*) = c θ^N` for all `N`, for almost every `z`.

The limit fields are only defined through `limUnder`; to apply the results requiring positivity
at every point, we cut them off to `0` outside the convergence set. The cut-off fields agree with
the limits almost everywhere, at all fibre points and at all image points of almost every point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ}

theorem gapFld_psd_zero : GapMatPSD (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨isHermitian_zero, fun x => by simp⟩

/-- The zero-block limit entries are almost everywhere strongly measurable when all coordinates
of all members are integrable and the coordinates converge almost everywhere. -/
theorem gapFld_aesm_entry {κ : Type} [Fintype κ] {G : ℕ → GapV (GapT d) d κ}
    (hint : ∀ k m, Integrable (gapCoord k (G m)) (letterTorusHaar d))
    (hconv : ∀ᵐ z ∂letterTorusHaar d, GapConv G z) (i j : Fin d) :
    AEStronglyMeasurable (fun w => gapLimC G 0 0 w i j) (letterTorusHaar d) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun m w => (G m).1 0 0 w i j)
    (fun m => ?_) (hconv.mono fun z hz => gap_tendsto_limC hz 0 0 i j)
  have hre : AEStronglyMeasurable (fun w => ((G m).1 0 0 w i j).re) (letterTorusHaar d) :=
    (hint (Sum.inl (0, 0, i, j, true)) m).aestronglyMeasurable
  have him : AEStronglyMeasurable (fun w => ((G m).1 0 0 w i j).im) (letterTorusHaar d) :=
    (hint (Sum.inl (0, 0, i, j, false)) m).aestronglyMeasurable
  have h := (Complex.continuous_ofReal.comp_aestronglyMeasurable hre).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable him).mul_const Complex.I)
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [Complex.re_add_im]

/-- Paper: e:overlap-lemma, e:overlap, e:finite-gap. If the finite gap fails at every length,
the limit fields `H = gapLimC GH 0 0` and `K = gapLimC GK 0 0` of positive kernel families with
the trace and expansion identities exist and have constant overlap along the orbit:
`tr(K(M^N z) B_N(z) H(z) B_N(z)^*) = c θ^N` for all `N`, for almost every `z`, at points where
all the relevant coordinates converge. -/
theorem gap_fields {d : ℕ} (hd : 2 ≤ d) (σ : Substitution (Fin d)) (θ : ℝ)
    (hθP : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ) (hhyp : HyperbolicIncidence σ)
    (hgap : ∀ h : ℕ, θ ^ ((h : ℝ) / 2) ≤
      ∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d) :
    ∃ (GH : ℕ → GapV (GapT d) d (GapU σ)) (GK : ℕ → GapV (GapT d) d (GapS σ)) (c : ℝ), 0 < c ∧
      (∀ m, GH m ∈ gapSetPSD) ∧ (∀ m, GH m ∈ gapSetDelta) ∧
      (∀ m, GH m ∈ gapSetId (gapPtH σ hirr) (gapWtH σ hirr)) ∧
      (∀ m, GK m ∈ gapSetPSD) ∧ (∀ m, GK m ∈ gapSetDelta) ∧
      (∀ m, GK m ∈ gapSetId (gapPtK σ hirr) (gapWtK σ hirr)) ∧
      ∀ᵐ z ∂letterTorusHaar d, GapConv GH z ∧ ∀ N : ℕ,
        GapConv GK ((incidenceTorusAction σ)^[N] z) ∧
        (Matrix.trace (gapLimC GK 0 0 ((incidenceTorusAction σ)^[N] z) *
          additiveFourierProduct σ N z * gapLimC GH 0 0 z *
          (additiveFourierProduct σ N z)ᴴ)).re = c * θ ^ N := by
  classical
  have hθ : 1 < θ := hθP.1
  set μ := letterTorusHaar d
  -- the unstable field
  obtain ⟨GH, hHint, hHP, hHD, hHI, hHconv, hHinv, hHtr, hHov⟩ :=
    gapFld_limit_H σ hirr hd θ hθ hθP hgap
  set H := gapLimC GH 0 0 with hHdef
  set H' : GapT d → Matrix (Fin d) (Fin d) ℂ := fun w => if GapConv GH w then H w else 0
    with hH'def
  have hHH' : ∀ w, GapConv GH w → H' w = H w := fun w hw => by
    show (if GapConv GH w then H w else 0) = H w
    simp [hw]
  have hH'ae : ∀ᵐ w ∂μ, H' w = H w := hHconv.mono hHH'
  have hH'p : ∀ w, GapMatPSD (H' w) := by
    intro w
    by_cases hw : GapConv GH w
    · rw [hHH' w hw]
      exact gapMatPSD_of_kernel (F := fun b b' => gapLimC GH b b' w) (gap_limC_psd hw hHP) 0
    · show GapMatPSD (if GapConv GH w then H w else 0)
      simp only [hw]; exact gapFld_psd_zero
  have hH'm : ∀ i j, AEStronglyMeasurable (fun w => H' w i j) μ := fun i j =>
    (gapFld_aesm_entry hHint hHconv i j).congr (hH'ae.mono fun w hw => by
      dsimp only; rw [hw])
  have hH'tr : Integrable (fun w => (Matrix.trace (H' w)).re) μ :=
    hHtr.congr (hH'ae.mono fun w hw => by dsimp only; rw [hw])
  have hH'ov : ∀ l, Integrable (fun w => Real.sqrt (Matrix.trace (H' w * gapKl σ θ l w)).re) μ ∧
      1 ≤ ∫ w, Real.sqrt (Matrix.trace (H' w * gapKl σ θ l w)).re ∂μ := by
    intro l
    have he : (fun w => Real.sqrt (Matrix.trace (H' w * gapKl σ θ l w)).re) =ᵐ[μ]
        fun w => Real.sqrt (Matrix.trace (H w * gapKl σ θ l w)).re :=
      hH'ae.mono fun w hw => by simp only [hw]
    exact ⟨(hHov l).1.congr he.symm, by rw [integral_congr_ae he]; exact (hHov l).2⟩
  -- the stable field
  obtain ⟨GK, hKint, hKP, hKD, hKI, hKconv, hKinv, hKtr, hKovi, hKov⟩ :=
    gapFld_limit_K σ hirr hd θ hθ hθP H' hH'p hH'm hH'tr hH'ov
  set K := gapLimC GK 0 0 with hKdef
  set K' : GapT d → Matrix (Fin d) (Fin d) ℂ := fun w => if GapConv GK w then K w else 0
    with hK'def
  have hKK' : ∀ w, GapConv GK w → K' w = K w := fun w hw => by
    show (if GapConv GK w then K w else 0) = K w
    simp [hw]
  have hK'ae : ∀ᵐ w ∂μ, K' w = K w := hKconv.mono hKK'
  have hK'p : ∀ w, GapMatPSD (K' w) := by
    intro w
    by_cases hw : GapConv GK w
    · rw [hKK' w hw]
      exact gapMatPSD_of_kernel (F := fun b b' => gapLimC GK b b' w) (gap_limC_psd hw hKP) 0
    · show GapMatPSD (if GapConv GK w then K w else 0)
      simp only [hw]; exact gapFld_psd_zero
  have hK'm : ∀ i j, AEStronglyMeasurable (fun w => K' w i j) μ := fun i j =>
    (gapFld_aesm_entry hKint hKconv i j).congr (hK'ae.mono fun w hw => by
      dsimp only; rw [hw])
  have hK'tr : Integrable (fun w => (Matrix.trace (K' w)).re) μ :=
    hKtr.congr (hK'ae.mono fun w hw => by dsimp only; rw [hw])
  have heov : (fun w => Real.sqrt (Matrix.trace (H' w * K' w)).re) =ᵐ[μ]
      fun w => Real.sqrt (Matrix.trace (H' w * K w)).re :=
    hK'ae.mono fun w hw => by simp only [hw]
  have hovi : Integrable (fun w => Real.sqrt (Matrix.trace (H' w * K' w)).re) μ :=
    hKovi.congr heov.symm
  have hov : 1 ≤ ∫ w, Real.sqrt (Matrix.trace (H' w * K' w)).re ∂μ := by
    rw [integral_congr_ae heov]; exact hKov
  -- invariance of the cut-off fields
  have hA1 := gap_det_pow_ne_zero σ hirr hd 1
  have hfib := gap_ae_fib (gapM σ ^ 1) hA1 (ae_iff.1 hHconv)
  have hH'inv : ∀ᵐ w ∂μ, H' w = θ⁻¹ • gapPn σ hirr hd 1 (fun u =>
      additiveFourierProduct σ 1 u * H' u * (additiveFourierProduct σ 1 u)ᴴ) w := by
    filter_upwards [hHconv, hHinv, hfib] with w hw hinv hk
    rw [hHH' w hw, hinv]
    simp only [gapTrH, gapPn, gapFib]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    have hgood : GapConv GH (gapSec (gapM σ ^ 1) w + k) := by
      have := hk k hk'; simpa using this
    rw [hHH' _ hgood]
  have hcomp : ∀ᵐ z ∂μ, GapConv GK (incidenceTorusAction σ z) := by
    have := gap_ae_comp (gapM σ ^ 1) hA1 hKconv
    refine this.mono fun z hz => ?_
    have e := congrFun (integerTorusHom_gapM_pow σ 1) z
    rw [Function.iterate_one] at e
    rwa [e] at hz
  have hK'inv : ∀ᵐ z ∂μ, K' z = θ⁻¹ • ((additiveFourierProduct σ 1 z)ᴴ *
      K' (incidenceTorusAction σ z) * additiveFourierProduct σ 1 z) := by
    filter_upwards [hKconv, hcomp, hKinv] with z hz hMz hinv
    rw [hKK' z hz, hKK' _ hMz, hinv]
    rfl
  obtain ⟨c, hc0, hc⟩ := gap_overlap_const hd σ hirr hhyp θ hθ H' K' hH'p hK'p hH'm hK'm
    hH'tr hK'tr hH'inv hK'inv hovi hov
  -- convergence along the orbit
  have hall : ∀ᵐ z ∂μ, ∀ N : ℕ, GapConv GK ((incidenceTorusAction σ)^[N] z) := by
    refine ae_all_iff.2 fun N => ?_
    have := gap_ae_comp (gapM σ ^ N) (gap_det_pow_ne_zero σ hirr hd N) hKconv
    refine this.mono fun z hz => ?_
    have e := congrFun (integerTorusHom_gapM_pow σ N) z
    rwa [e] at hz
  refine ⟨GH, GK, c, hc0, hHP, hHD, hHI, hKP, hKD, hKI, ?_⟩
  filter_upwards [hHconv, hall, hc] with z hz hzN hcz
  refine ⟨hz, fun N => ⟨hzN N, ?_⟩⟩
  have := hcz N
  rwa [hKK' _ (hzN N), hHH' z hz] at this

end GelfondSarnak.Spectral
