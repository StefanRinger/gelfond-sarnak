import GelfondSarnak.SpectralGap.GapFldH

/-!
# The limit `K` with integrable coordinates

Paper: e:overlap-lemma, e:invariant. A restatement of `gap_limit_K` that also records the
integrability of all coordinates of the Komlós combinations (needed for the measurability of the
limit field). The proof is that of `gap_limit_K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d)

include hd in

/-- Paper: e:overlap-lemma, e:invariant. The limit kernel family of the stable side
(`gap_limit_K`), additionally recording that every coordinate of every member is integrable. -/
theorem gapFld_limit_K (θ : ℝ) (hθ : 1 < θ) (hθP : IsPositivePerronValue σ θ)
    (Hf : GapT d → Matrix (Fin d) (Fin d) ℂ) (hHp : ∀ w, GapMatPSD (Hf w))
    (hHm : ∀ i j, AEStronglyMeasurable (fun w => Hf w i j) (letterTorusHaar d))
    (hHi : Integrable (fun w => (Matrix.trace (Hf w)).re) (letterTorusHaar d))
    (hov : ∀ l, Integrable (fun w => Real.sqrt (Matrix.trace (Hf w * gapKl σ θ l w)).re)
        (letterTorusHaar d) ∧
      1 ≤ ∫ w, Real.sqrt (Matrix.trace (Hf w * gapKl σ θ l w)).re ∂letterTorusHaar d) :
    ∃ G : ℕ → GapV (GapT d) d (GapS σ),
      (∀ k m, Integrable (gapCoord k (G m)) (letterTorusHaar d)) ∧
      (∀ m, G m ∈ gapSetPSD) ∧ (∀ m, G m ∈ gapSetDelta) ∧
      (∀ m, G m ∈ gapSetId (gapPtK σ hirr) (gapWtK σ hirr)) ∧
      (∀ᵐ z ∂letterTorusHaar d, GapConv G z) ∧
      (∀ᵐ z ∂letterTorusHaar d, gapLimC G 0 0 z = gapTrK σ θ (gapLimC G 0 0) z) ∧
      Integrable (fun w => (Matrix.trace (gapLimC G 0 0 w)).re) (letterTorusHaar d) ∧
      Integrable (fun w => Real.sqrt (Matrix.trace (Hf w * gapLimC G 0 0 w)).re)
        (letterTorusHaar d) ∧
      1 ≤ ∫ w, Real.sqrt (Matrix.trace (Hf w * gapLimC G 0 0 w)).re ∂letterTorusHaar d := by
  obtain ⟨C, hC0, hC⟩ := gap_len_le σ hθP
  have hθ0 : 0 < θ := by linarith
  set μ := letterTorusHaar d
  set E := gapEK σ θ
  obtain ⟨G, hG, hconv⟩ := gap_komlos_cesaro (μ := μ) E (gapBndK σ C)
    (gapEK_bnd σ θ hθ0 C hC)
  have hP : ∀ m, G m ∈ gapSetPSD := gap_mem_hull_of_cesaro gapSetPSD_convex hG
    (fun n z => gapCK_psd σ θ hθ0 n z)
  have hD : ∀ m, G m ∈ gapSetDelta := gap_mem_hull_of_cesaro gapSetDelta_convex hG
    (gapEK_delta σ θ hθ0)
  have hI : ∀ m, G m ∈ gapSetId (gapPtK σ hirr) (gapWtK σ hirr) :=
    gap_mem_hull_of_cesaro (gapSetId_convex _ _) hG (gapEK_id σ hirr θ)
  have hB : ∀ k m, G m ∈ gapBnd μ (gapCoord k) (gapBndK σ C k) := fun k =>
    gap_mem_hull_of_cesaro (gapBnd_convex _ _) hG fun n => gapEK_bnd σ θ hθ0 C hC k n
  set K := gapLimC G 0 0
  have hPm : ∀ m w, GapMatPSD ((G m).1 0 0 w) := fun m w =>
    gapMatPSD_of_kernel (F := fun b b' => (G m).1 b b' w) (hP m w) 0
  -- traces
  set Bt := gapBndK σ C (Sum.inr 0)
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
      (𝓝 (Matrix.trace (K w)).re) := hconv.mono fun w hw => by
    have := gap_tendsto_trace_mul (K := 1) (gap_tendsto_limC_mat hw 0 0)
    simpa using this
  have hKtr := gap_integrable_of_limit htr0 (fun m => (htr m).1) htrlim (fun m => (htr m).2)
  -- invariance
  have hcomp : ∀ᵐ z ∂μ, GapConv G (incidenceTorusAction σ z) := by
    have := gap_ae_comp (gapM σ ^ 1) (gap_det_pow_ne_zero σ hirr hd 1) hconv
    refine this.mono fun z hz => ?_
    have e := congrFun (integerTorusHom_gapM_pow σ 1) z
    rw [Function.iterate_one] at e
    rwa [e] at hz
  have hlimE : ∀ᵐ w ∂μ, ∀ i j, Tendsto (fun m => gapLamK σ θ (G m) w i j) atTop
      (𝓝 ((K w - gapTrK σ θ K w) i j)) := by
    filter_upwards [hconv, hcomp] with w hw hk
    have hT : Tendsto (fun m => gapLamK σ θ (G m) w) atTop (𝓝 (K w - gapTrK σ θ K w)) := by
      simp only [gapLamK, LinearMap.coe_mk, AddHom.coe_mk]
      refine (gap_tendsto_limC_mat hw 0 0).sub ?_
      simp only [gapTrK]
      exact ((tendsto_const_nhds.mul (gap_tendsto_limC_mat hk 0 0)).mul
        tendsto_const_nhds).const_smul _
    intro i j
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hT i) j
  have herr := gap_err_limit (gapLamK σ θ) hG (by positivity)
    (gapEK_cesaro_err σ θ hθ0 C hC) (fun w => K w - gapTrK σ θ K w) hlimE
  refine ⟨G, fun k m => (hB k m).1, hP, hD, hI, hconv, herr.mono fun w hw => sub_eq_zero.1 hw, hKtr.1, ?_⟩
  -- overlap
  set φ := gapOvK σ Hf
  have hEov : ∀ n, E n ∈ gapOvSet μ φ := by
    intro n
    have he : φ (E n) = fun w => (Matrix.trace (Hf w * gapKl σ θ n w)).re := by
      funext w
      simp only [φ, gapOvK, LinearMap.coe_mk, AddHom.coe_mk, E, gapEK]
      rw [gapCK_zero_eq_gapKl]
    show (∀ w, 0 ≤ φ (E n) w) ∧ AEStronglyMeasurable (φ (E n)) μ ∧
      Integrable (fun w => Real.sqrt (φ (E n) w)) μ ∧ 1 ≤ ∫ w, Real.sqrt (φ (E n) w) ∂μ
    rw [he]
    refine ⟨fun w => gap_trace_mul_nonneg (hHp w) (gapMatPSD_gapKl σ θ hθ0 n w), ?_,
      (hov n).1, (hov n).2⟩
    exact gap_aesm_trace_mul hHm fun i j => (by
      have : Continuous fun w => gapKl σ θ n w i j := by
        have := continuous_gapCK_entry σ θ n 0 0 i j
        simpa only [gapCK_zero_eq_gapKl] using this
      exact this.aestronglyMeasurable)
  have hGov : ∀ m, G m ∈ gapOvSet μ φ := gap_mem_hull_of_cesaro (gapOvSet_convex φ) hG hEov
  set a : GapT d → ℝ := fun w => (Matrix.trace (Hf w)).re
  have ha0 : ∀ w, 0 ≤ a w := fun w => gap_trace_re_nonneg_of_psd (hHp w)
  have hfg : ∀ m w, φ (G m) w ≤ a w * (Matrix.trace ((G m).1 0 0 w)).re := fun m w =>
    gap_trace_mul_le (hHp w) (hPm m w)
  have hlimf : ∀ᵐ w ∂μ, Tendsto (fun m => Real.sqrt (φ (G m) w)) atTop
      (𝓝 (Real.sqrt (Matrix.trace (Hf w * K w)).re)) := hconv.mono fun w hw =>
    (Real.continuous_sqrt.tendsto _).comp
      (gap_tendsto_trace_mul_left (gap_tendsto_limC_mat hw 0 0))
  have hfB : ∀ m, ∫ w, Real.sqrt (φ (G m) w) ∂μ ≤ (Bt + ∫ w, a w ∂μ) / 2 := by
    intro m
    calc ∫ w, Real.sqrt (φ (G m) w) ∂μ
        ≤ ∫ w, ((Matrix.trace ((G m).1 0 0 w)).re + a w) / 2 ∂μ :=
          integral_mono (hGov m).2.2.1 (((htr m).1.add hHi).div_const 2) fun w =>
            gap_sqrt_le_avg (htr0 m w) (ha0 w) (by rw [mul_comm]; exact hfg m w)
      _ = ((∫ w, (Matrix.trace ((G m).1 0 0 w)).re ∂μ) + ∫ w, a w ∂μ) / 2 := by
          rw [integral_div, integral_add (htr m).1 hHi]
      _ ≤ _ := by gcongr; exact (htr m).2
  have hgi := gap_integrable_of_limit (fun m w => Real.sqrt_nonneg _) (fun m => (hGov m).2.2.1)
    hlimf hfB
  refine ⟨hgi.1, gap_ui_limit (fun m w => Real.sqrt_nonneg _) (fun m => (hGov m).2.2.1) hgi.1
    hlimf (fun m => (hGov m).2.2.2) ?_⟩
  exact gap_tail_of_product (fun m w => Real.sqrt_nonneg _) (fun m => (hGov m).2.2.1) ha0 hHi
    htr0 (fun m => (htr m).1) hBt (fun m => (htr m).2)
    (fun m w => by rw [Real.sq_sqrt ((hGov m).1 w)]; exact hfg m w)

end GelfondSarnak.Spectral
