import GelfondSarnak.SpectralGap.GapAsm1
import GelfondSarnak.SpectralGap.GapGram

/-!
# Gram factors at the base point

Paper: e:gram, e:period-test (proof). At a convergence point `z0 = z* + r y` of the limit
kernel families, the limit fields along the unstable leaf through `z0` (resp. the stable
leaf) are Gram products of entire vector-valued series in the operator variables
`X = α^{-N} ξ(y)` (resp. `T = α^N ξ(y)`), after the affine change of variable
`ζ = r X - r ξ(y)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)

theorem gapOfReal_sub (x y : Fin d → ℝ) : gapOfReal (x - y) = gapOfReal x - gapOfReal y := by
  funext i; simp [gapOfReal]

theorem gapXi_sub (α : GapRoot σ) (x y : Fin d → ℂ) :
    gapXi hirr α (x - y) = gapXi hirr α x - gapXi hirr α y := by simp [gapXi]

theorem gapXi_real_disp (α : GapRoot σ) (r : ℝ) (R y : Fin d → ℝ) :
    gapXi hirr α (gapOfReal (r • R - r • y)) =
      (r : ℂ) * gapXi hirr α (gapOfReal R) - (r : ℂ) * gapXi hirr α (gapOfReal y) := by
  rw [gapOfReal_sub, gapXi_sub, gapOfReal_smul, gapOfReal_smul, gapXi_smul, gapXi_smul]

/-- Weighted traces of a limit kernel are summable. -/
theorem gap_limC_summable {κ : Type} [Fintype κ] {G : ℕ → GapV (GapT d) d κ} {z : GapT d}
    (hz : GapConv G z) (hP : ∀ m, G m ∈ gapSetPSD) (hD : ∀ m, G m ∈ gapSetDelta) (ρ : ℕ) :
    Summable fun b => (ρ : ℝ) ^ gapDeg b * (Matrix.trace (gapLimC G b b z)).re := by
  refine summable_of_sum_le (c := gapLimD G ρ z) (fun b => ?_) fun s =>
    gap_limC_delta hz hP hD ρ s
  rw [gap_trace_re_eq]
  exact mul_nonneg (by positivity) (gap_trace_re_nonneg (gap_limC_psd hz hP) b)

/-- Paper: e:gram. The unstable Gram factors at the base point. -/
theorem gap_gram_H (hhyp : HyperbolicIncidence σ) {GH : ℕ → GapV (GapT d) d (GapU σ)}
    (hP : ∀ m, GH m ∈ gapSetPSD) (hD : ∀ m, GH m ∈ gapSetDelta)
    (hI : ∀ m, GH m ∈ gapSetId (gapPtH σ hirr) (gapWtH σ hirr)) {z0 : GapT d}
    (hz0 : GapConv GH z0) (r : ℝ) (y : Fin d → ℝ) :
    ∃ AH : (GapU σ → ℕ) → Fin d → GapL2 ((GapU σ → ℕ) × Fin d),
      Summable (fun e => ∑ i, ‖AH e i‖) ∧
      ∀ N : ℕ, (∀ α : GapU σ, ‖((α.1 : ℂ) ^ N)⁻¹ * gapXi hirr α.1 (gapOfReal y)‖ ≤ 1) →
        ∀ i i', HasSum (fun ι =>
          (∑' e, gapMono (fun α : GapU σ => ((α.1 : ℂ) ^ N)⁻¹ * gapXi hirr α.1 (gapOfReal y)) e •
            AH e i) ι *
          conj ((∑' e, gapMono (fun α : GapU σ =>
            ((α.1 : ℂ) ^ N)⁻¹ * gapXi hirr α.1 (gapOfReal y)) e • AH e i') ι))
          (gapLimC GH 0 0 (z0 + gapPi (r • gapRn σ hirr N y y - r • y)) i i') := by
  obtain ⟨AH, hsum, hid⟩ := gap_gram (fun b b' => gapLimC GH b b' z0) (gap_limC_psd hz0 hP)
    (gap_limC_summable hz0 hP hD) (fun _ => (r : ℂ))
    (fun α => -(r : ℂ) * gapXi hirr α.1 (gapOfReal y))
  refine ⟨AH, hsum, fun N hX i i' => ?_⟩
  set R := gapRn σ hirr N y y
  have hu : ∀ α : GapRoot σ, ¬ (1 < ‖(α : ℂ)‖) →
      gapXi hirr α (gapOfReal (r • R - r • y)) = 0 := by
    intro α hα
    have hs : ‖(α : ℂ)‖ < 1 := lt_of_le_of_ne (not_lt.1 hα) (hhyp α.1 α.2)
    rw [gapXi_real_disp, gapXi_gapRn, if_pos hs, sub_self]
  set u : GapYU σ hirr := ⟨r • R - r • y, hu⟩
  have hζ : gapZetaU σ hirr u = fun α => (r : ℂ) *
      (((α.1 : ℂ) ^ N)⁻¹ * gapXi hirr α.1 (gapOfReal y)) +
        -(r : ℂ) * gapXi hirr α.1 (gapOfReal y) := by
    funext α
    simp only [gapZetaU, u]
    rw [gapXi_real_disp, gapXi_gapRn, if_neg (not_lt.2 α.2.le)]
    ring
  have hlim := gap_limC_id (gapPtH σ hirr) (gapWtH σ hirr) (gapZetaU σ hirr) (gapWtH_le σ hirr)
    hz0 hP hD hI u i i'
  have h2 := hid _ hX i i'
  convert h2 using 1
  exact hlim.tsum_eq.symm.trans (tsum_congr fun p => by simp only [gapWtH, hζ])

theorem gapPSD_conj {ι : Type*} {k : ι → ι → ℂ} (h : GapPSD k) :
    GapPSD (fun p q => conj (k p q)) := by
  intro s c
  have h0 := h s (fun p => conj (c p))
  have : ∑ i ∈ s, ∑ j ∈ s, conj (c i) * conj (k i j) * c j =
      conj (∑ i ∈ s, ∑ j ∈ s, conj (conj (c i)) * k i j * conj (c j)) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
  rw [this, Complex.conj_eq_iff_im.2 ((Complex.nonneg_iff.1 h0).2.symm)]
  exact h0

/-- Paper: e:gram. The stable Gram factors at the base point. -/
theorem gap_gram_K (hd : 2 ≤ d) {GK : ℕ → GapV (GapT d) d (GapS σ)}
    (hP : ∀ m, GK m ∈ gapSetPSD) (hD : ∀ m, GK m ∈ gapSetDelta)
    (hI : ∀ m, GK m ∈ gapSetId (gapPtK σ hirr) (gapWtK σ hirr)) {z0 : GapT d}
    (hz0 : GapConv GK z0) (r : ℝ) (y : Fin d → ℝ) :
    ∃ DK : (GapS σ → ℕ) → Fin d → GapL2 ((GapS σ → ℕ) × Fin d),
      Summable (fun a => ∑ i, ‖DK a i‖) ∧
      ∀ N : ℕ, (∀ α : GapS σ, ‖(α.1 : ℂ) ^ N * gapXi hirr α.1 (gapOfReal y)‖ ≤ 1) →
        ∀ i i', HasSum (fun ι =>
          conj ((∑' a, gapMono (fun α : GapS σ => (α.1 : ℂ) ^ N * gapXi hirr α.1 (gapOfReal y)) a •
            DK a i) ι) *
          (∑' a, gapMono (fun α : GapS σ =>
            (α.1 : ℂ) ^ N * gapXi hirr α.1 (gapOfReal y)) a • DK a i') ι)
          (gapLimC GK 0 0 (z0 + gapPi (r • (gapRealIncidence σ ^ N *ᵥ gapRn σ hirr N y y) -
            r • y)) i i') := by
  have hPc : GapPSD (fun p q : (GapS σ → ℕ) × Fin d =>
      ((gapLimC GK p.1 q.1 z0).map (starRingEnd ℂ)) p.2 q.2) :=
    gapPSD_conj (k := fun p q : (GapS σ → ℕ) × Fin d => gapLimC GK p.1 q.1 z0 p.2 q.2)
      (gap_limC_psd hz0 hP)
  have hDc : ∀ ρ : ℕ, Summable fun b => (ρ : ℝ) ^ gapDeg b *
      (Matrix.trace ((gapLimC GK b b z0).map (starRingEnd ℂ))).re := by
    intro ρ
    refine (gap_limC_summable hz0 hP hD ρ).congr fun b => ?_
    simp [Matrix.trace, Complex.re_sum]
  obtain ⟨DK, hsum, hid⟩ := gap_gram (fun b b' => (gapLimC GK b b' z0).map (starRingEnd ℂ))
    hPc hDc (fun _ => (r : ℂ)) (fun α => -(r : ℂ) * gapXi hirr α.1 (gapOfReal y))
  refine ⟨DK, hsum, fun N hX i i' => ?_⟩
  set R := gapRealIncidence σ ^ N *ᵥ gapRn σ hirr N y y
  have hR : ∀ α : GapRoot σ, gapXi hirr α (gapOfReal R) =
      if ‖(α : ℂ)‖ < 1 then (α : ℂ) ^ N * gapXi hirr α (gapOfReal y)
      else gapXi hirr α (gapOfReal y) := by
    intro α
    rw [gapXi_incidence_pow, gapXi_gapRn]
    split_ifs
    · rfl
    · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N (gap_root_ne_zero σ hirr hd α)), one_mul]
  have hv : ∀ α : GapRoot σ, ¬ (‖(α : ℂ)‖ < 1) →
      gapXi hirr α (gapOfReal (r • R - r • y)) = 0 := by
    intro α hα
    rw [gapXi_real_disp, hR, if_neg hα, sub_self]
  set v : GapYS σ hirr := ⟨r • R - r • y, hv⟩
  have hζ : gapZetaS σ hirr v = fun α => (r : ℂ) *
      ((α.1 : ℂ) ^ N * gapXi hirr α.1 (gapOfReal y)) +
        -(r : ℂ) * gapXi hirr α.1 (gapOfReal y) := by
    funext α
    simp only [gapZetaS, v]
    rw [gapXi_real_disp, hR, if_pos α.2]
    ring
  have hlim := gap_limC_id (gapPtK σ hirr) (gapWtK σ hirr) (gapZetaS σ hirr) (gapWtK_le σ hirr)
    hz0 hP hD hI v i i'
  have h2 := (hid _ hX i i').map (starRingEnd ℂ) Complex.continuous_conj
  convert h2 using 1
  · funext ι; simp [Function.comp, mul_comm]
  · rw [Complex.conj_tsum]
    exact hlim.tsum_eq.symm.trans (tsum_congr fun p => by
      simp only [gapWtK, hζ, Matrix.map_apply, map_mul, Complex.conj_conj]
      try ring)

end GelfondSarnak.Spectral
