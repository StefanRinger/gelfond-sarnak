import GelfondSarnak.SpectralGap.GapLimH

/-!
# The limit `H` of the unstable family

Paper: e:overlap-lemma, e:invariant. Komlós combinations of the Cesàro means of the kernel
families of `H_n` converge almost everywhere. The zero block `H` of the limit is invariant,
`H = θ⁻¹ P(B H B^*)` almost everywhere, has integrable trace, and satisfies
`∫ √tr(H K_l) ≥ 1` for every `l` when the finite gap fails at every length.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d)

/-- The overlap functional against `K_l`. -/
def gapOvH (θ : ℝ) (l : ℕ) : GapV (GapT d) d (GapU σ) →ₗ[ℝ] (GapT d → ℝ) where
  toFun v w := (Matrix.trace (v.1 0 0 w * gapKl σ θ l w)).re
  map_add' v v' := by funext w; simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c v := by funext w; simp [Matrix.smul_mul, Matrix.trace_smul]

theorem gap_sqrt_le_avg {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ a * b) :
    Real.sqrt x ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem gap_tendsto_trace_mul {X : ℕ → Matrix (Fin d) (Fin d) ℂ} {Y K : Matrix (Fin d) (Fin d) ℂ}
    (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun m => (Matrix.trace (X m * K)).re) atTop (𝓝 (Matrix.trace (Y * K)).re) := by
  have hc : Continuous fun Z : Matrix (Fin d) (Fin d) ℂ => (Matrix.trace (Z * K)).re :=
    Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)
  exact (hc.tendsto Y).comp h

/-- Paper: e:overlap-lemma, e:invariant. The limit kernel family of the unstable side. -/
theorem gap_limit_H (θ : ℝ) (hθ : 1 < θ) (hθP : IsPositivePerronValue σ θ)
    (hgap : ∀ h : ℕ, θ ^ ((h : ℝ) / 2) ≤
      ∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d) :
    ∃ G : ℕ → GapV (GapT d) d (GapU σ),
      (∀ m, G m ∈ gapSetPSD) ∧ (∀ m, G m ∈ gapSetDelta) ∧
      (∀ m, G m ∈ gapSetId (gapPtH σ hirr) (gapWtH σ hirr)) ∧
      (∀ᵐ z ∂letterTorusHaar d, GapConv G z) ∧
      (∀ᵐ w ∂letterTorusHaar d, gapLimC G 0 0 w = gapTrH σ hirr hd θ (gapLimC G 0 0) w) ∧
      Integrable (fun w => (Matrix.trace (gapLimC G 0 0 w)).re) (letterTorusHaar d) ∧
      ∀ l, Integrable (fun w => Real.sqrt (Matrix.trace (gapLimC G 0 0 w * gapKl σ θ l w)).re)
          (letterTorusHaar d) ∧
        1 ≤ ∫ w, Real.sqrt (Matrix.trace (gapLimC G 0 0 w * gapKl σ θ l w)).re
          ∂letterTorusHaar d := by
  obtain ⟨C, hC0, hC⟩ := gap_len_le σ hθP
  have hθ0 : 0 < θ := by linarith
  set μ := letterTorusHaar d
  set E := gapEH σ hirr hd θ
  obtain ⟨G, hG, hconv⟩ := gap_komlos_cesaro (μ := μ) E (gapBndH σ C)
    (gapEH_bnd σ hirr hd θ hθ0 C hC)
  have hP : ∀ m, G m ∈ gapSetPSD := gap_mem_hull_of_cesaro gapSetPSD_convex hG
    (fun n z => gapCH_psd σ hirr hd θ hθ0 n z)
  have hD : ∀ m, G m ∈ gapSetDelta := gap_mem_hull_of_cesaro gapSetDelta_convex hG
    (gapEH_delta σ hirr hd θ hθ0)
  have hI : ∀ m, G m ∈ gapSetId (gapPtH σ hirr) (gapWtH σ hirr) :=
    gap_mem_hull_of_cesaro (gapSetId_convex _ _) hG (gapEH_id σ hirr hd θ)
  have hB : ∀ k m, G m ∈ gapBnd μ (gapCoord k) (gapBndH σ C k) := fun k =>
    gap_mem_hull_of_cesaro (gapBnd_convex _ _) hG fun n => gapEH_bnd σ hirr hd θ hθ0 C hC k n
  set H := gapLimC G 0 0
  have hPm : ∀ m w, GapMatPSD ((G m).1 0 0 w) := fun m w =>
    gapMatPSD_of_kernel (F := fun b b' => (G m).1 b b' w) (hP m w) 0
  -- traces
  set Bt := gapBndH σ C (Sum.inr 0)
  have htr : ∀ m, Integrable (fun w => (Matrix.trace ((G m).1 0 0 w)).re) μ ∧
      ∫ w, (Matrix.trace ((G m).1 0 0 w)).re ∂μ ≤ Bt := by
    intro m
    have he : (fun w => (Matrix.trace ((G m).1 0 0 w)).re) = gapCoord (Sum.inr 0) (G m) := by
      funext w; rw [← gap_delta_zero (hD m) w]; rfl
    rw [he]
    refine ⟨(hB _ m).1, le_trans (integral_mono (hB _ m).1 (hB _ m).1.abs fun w => le_abs_self _)
      (hB _ m).2⟩
  have htr0 : ∀ m w, 0 ≤ (Matrix.trace ((G m).1 0 0 w)).re := fun m w =>
    gap_trace_re_nonneg_of_psd (hPm m w)
  have hBt : 0 ≤ Bt := (integral_nonneg (htr0 0)).trans (htr 0).2
  have htrlim : ∀ᵐ w ∂μ, Tendsto (fun m => (Matrix.trace ((G m).1 0 0 w)).re) atTop
      (𝓝 (Matrix.trace (H w)).re) := hconv.mono fun w hw => by
    have := gap_tendsto_trace_mul (K := 1) (gap_tendsto_limC_mat hw 0 0)
    simpa using this
  have hHtr := gap_integrable_of_limit htr0 (fun m => (htr m).1) htrlim (fun m => (htr m).2)
  -- invariance
  have hN0 : μ {z | ¬ GapConv G z} = 0 := ae_iff.1 hconv
  have hfib := gap_ae_fib (gapM σ ^ 1) (gap_det_pow_ne_zero σ hirr hd 1) hN0
  have hlimE : ∀ᵐ w ∂μ, ∀ i j, Tendsto (fun m => gapLamH σ hirr hd θ (G m) w i j) atTop
      (𝓝 ((H w - gapTrH σ hirr hd θ H w) i j)) := by
    filter_upwards [hconv, hfib] with w hw hk
    have hT : Tendsto (fun m => gapLamH σ hirr hd θ (G m) w) atTop
        (𝓝 (H w - gapTrH σ hirr hd θ H w)) := by
      simp only [gapLamH, LinearMap.coe_mk, AddHom.coe_mk]
      refine (gap_tendsto_limC_mat hw 0 0).sub ?_
      simp only [gapTrH, gapPn, gapFib]
      refine (Tendsto.const_smul (tendsto_finset_sum _ fun k hk' => ?_) _).const_smul _
      have hgood : GapConv G (gapSec (gapM σ ^ 1) w + k) := by
        have := hk k hk'; simpa using this
      exact (tendsto_const_nhds.mul (gap_tendsto_limC_mat hgood 0 0)).mul tendsto_const_nhds
    intro i j
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hT i) j
  have herr := gap_err_limit (gapLamH σ hirr hd θ) hG (by positivity)
    (gapEH_cesaro_err σ hirr hd θ hθ0 C hC) (fun w => H w - gapTrH σ hirr hd θ H w) hlimE
  refine ⟨G, hP, hD, hI, hconv, herr.mono fun w hw => sub_eq_zero.1 hw, hHtr.1, fun l => ?_⟩
  -- overlap
  set φ := gapOvH σ θ l
  have hEov : ∀ n, E n ∈ gapOvSet μ φ := by
    intro n
    obtain ⟨h0, hi, h1⟩ := gapCH_overlap σ hirr hd θ hθ hgap n l
    refine ⟨h0, ?_, hi, h1⟩
    have : φ (E n) = fun w => (θ ^ n)⁻¹ * (θ ^ l)⁻¹ *
        gapPn σ hirr hd n (fun u => gapF2 (additiveFourierProduct σ (n + l) u)) w := by
      funext w
      simp only [φ, gapOvH, LinearMap.coe_mk, AddHom.coe_mk]
      exact gapCH_overlap_trace σ hirr hd θ n l w
    rw [this]
    exact ((stronglyMeasurable_gapFib _ _
      (continuous_gapF2_product σ (n + l)).stronglyMeasurable).const_mul _).aestronglyMeasurable
  have hGov : ∀ m, G m ∈ gapOvSet μ φ := gap_mem_hull_of_cesaro (gapOvSet_convex φ) hG hEov
  set a : GapT d → ℝ := fun w => (Matrix.trace (gapKl σ θ l w)).re
  have ha0 : ∀ w, 0 ≤ a w := fun w => gap_trace_re_nonneg_of_psd (gapMatPSD_gapKl σ θ hθ0 l w)
  have hai : Integrable a μ := gap_integrable_cont (continuous_gapKl_trace σ θ l)
  have hfg : ∀ m w, φ (G m) w ≤ a w * (Matrix.trace ((G m).1 0 0 w)).re := fun m w => by
    rw [mul_comm]
    exact gap_trace_mul_le (hPm m w) (gapMatPSD_gapKl σ θ hθ0 l w)
  have hlimf : ∀ᵐ w ∂μ, Tendsto (fun m => Real.sqrt (φ (G m) w)) atTop
      (𝓝 (Real.sqrt (Matrix.trace (H w * gapKl σ θ l w)).re)) := hconv.mono fun w hw =>
    (Real.continuous_sqrt.tendsto _).comp (gap_tendsto_trace_mul (gap_tendsto_limC_mat hw 0 0))
  have hfB : ∀ m, ∫ w, Real.sqrt (φ (G m) w) ∂μ ≤ (Bt + ∫ w, a w ∂μ) / 2 := by
    intro m
    calc ∫ w, Real.sqrt (φ (G m) w) ∂μ
        ≤ ∫ w, ((Matrix.trace ((G m).1 0 0 w)).re + a w) / 2 ∂μ :=
          integral_mono (hGov m).2.2.1 (((htr m).1.add hai).div_const 2) fun w =>
            gap_sqrt_le_avg (htr0 m w) (ha0 w) (by rw [mul_comm]; exact hfg m w)
      _ = ((∫ w, (Matrix.trace ((G m).1 0 0 w)).re ∂μ) + ∫ w, a w ∂μ) / 2 := by
          rw [integral_div, integral_add (htr m).1 hai]
      _ ≤ _ := by gcongr; exact (htr m).2
  have hgi := gap_integrable_of_limit (fun m w => Real.sqrt_nonneg _) (fun m => (hGov m).2.2.1)
    hlimf hfB
  refine ⟨hgi.1, gap_ui_limit (fun m w => Real.sqrt_nonneg _) (fun m => (hGov m).2.2.1) hgi.1
    hlimf (fun m => (hGov m).2.2.2) ?_⟩
  exact gap_tail_of_product (fun m w => Real.sqrt_nonneg _) (fun m => (hGov m).2.2.1) ha0 hai
    htr0 (fun m => (htr m).1) hBt (fun m => (htr m).2)
    (fun m w => by rw [Real.sq_sqrt ((hGov m).1 w)]; exact hfg m w)

end GelfondSarnak.Spectral
