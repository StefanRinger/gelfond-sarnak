import GelfondSarnak.Morphic.RationalTransfer

/-!
# The rational projection commutes with restriction to invariant sets

Paper, proof of Theorem `d:weight-spectrum`, "A common model and removal of a moving twist":
"Write `𝓡_c` for projection onto all rational eigenspaces of this entire model. [...] Thus `𝓡_c`
[...] commutes with height restriction", and in the proof of Lemma d:height-projection: "the
strong-limit description of `𝓡` commutes [...] with restriction to an invariant subset of positive
measure".

For an invariant measurable set `E` of positive measure and the normalized restriction
`ν = ξ(E)⁻¹ ξ|_E`, the restriction map `L²(ξ) → L²(ν)` intertwines the rational projections:
`𝓡_ν (F|_E) = (𝓡_ξ F)|_E`. The proof is by the orthogonality characterization: restrictions of
rational eigenvectors are rational eigenvectors, and extensions by zero of rational eigenvectors of
`ν` are rational eigenvectors of `ξ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

variable {Z : Type*} [MeasurableSpace Z] {ξ : Measure Z} {S : Z → Z} {E : Set Z}

/-- The normalized restriction `ξ(E)⁻¹ ξ|_E`. -/
def normRestrict (ξ : Measure Z) (E : Set Z) : Measure Z := (ξ E)⁻¹ • ξ.restrict E

theorem normRestrict_le_smul (ξ : Measure Z) (E : Set Z) :
    normRestrict ξ E ≤ (ξ E)⁻¹ • ξ := by
  refine Measure.le_iff'.mpr fun s => ?_
  simp only [normRestrict, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_apply_le E s)

theorem isProbabilityMeasure_normRestrict [IsFiniteMeasure ξ] (hE : ξ E ≠ 0) :
    IsProbabilityMeasure (normRestrict ξ E) :=
  ⟨by rw [normRestrict, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hE (measure_ne_top _ _)]⟩

theorem restrict_eq_smul_normRestrict [IsFiniteMeasure ξ] (hE : ξ E ≠ 0) :
    ξ.restrict E = ξ E • normRestrict ξ E := by
  rw [normRestrict, smul_smul, ENNReal.mul_inv_cancel hE (measure_ne_top _ _), one_smul]

theorem measurePreserving_normRestrict (hS : MeasurePreserving S ξ ξ) (hEm : MeasurableSet E)
    (hinv : S ⁻¹' E = E) : MeasurePreserving S (normRestrict ξ E) (normRestrict ξ E) := by
  have h1 := hS.restrict_preimage hEm
  rw [hinv] at h1
  refine ⟨hS.measurable, ?_⟩
  rw [normRestrict, Measure.map_smul, h1.map_eq]
  exact hS.measurable.aemeasurable

/-- Extension by zero of an `L²(ν)` function is in `L²(ξ)`. -/
theorem memLp_indicator_of_normRestrict [IsFiniteMeasure ξ] (hE : ξ E ≠ 0)
    (hEm : MeasurableSet E) {w : Z → ℂ} (hw : MemLp w 2 (normRestrict ξ E)) :
    MemLp (E.indicator w) 2 ξ := by
  rw [memLp_indicator_iff_restrict hEm, restrict_eq_smul_normRestrict hE]
  exact hw.smul_measure (measure_ne_top _ _)

/-- Statements almost everywhere for `ν` hold almost everywhere on `E` for `ξ`. -/
theorem ae_of_ae_normRestrict [IsFiniteMeasure ξ] (hE : ξ E ≠ 0) (hEm : MeasurableSet E)
    {P : Z → Prop} (h : ∀ᵐ z ∂(normRestrict ξ E), P z) : ∀ᵐ z ∂ξ, z ∈ E → P z := by
  have hac : ξ.restrict E ≪ normRestrict ξ E := by
    rw [restrict_eq_smul_normRestrict hE]
    exact Measure.smul_absolutelyContinuous
  exact (ae_restrict_iff' hEm).mp (hac.ae_le h)

/-- Extensions by zero of rational eigenvectors of `ν` are rational eigenvectors of `ξ`. -/
theorem extend_mem_rationalEigenvectors [IsFiniteMeasure ξ] (hE : ξ E ≠ 0)
    (hEm : MeasurableSet E) (hinv : S ⁻¹' E = E) (hS : MeasurePreserving S ξ ξ)
    (hSν : MeasurePreserving S (normRestrict ξ E) (normRestrict ξ E))
    {w : Lp ℂ 2 (normRestrict ξ E)} (hw : w ∈ rationalEigenvectors (koopman hSν)) :
    (memLp_indicator_of_normRestrict hE hEm (Lp.memLp w)).toLp (E.indicator w) ∈
      rationalEigenvectors (koopman hS) := by
  obtain ⟨α, hα, hweig⟩ := hw
  refine ⟨α, hα, ?_⟩
  set v := (memLp_indicator_of_normRestrict hE hEm (Lp.memLp w)).toLp (E.indicator w) with hv
  have hwS : ∀ᵐ z ∂(normRestrict ξ E), (w : Z → ℂ) (S z) = fourier (1 : ℤ) α * w z := by
    have h1 := Lp.coeFn_compMeasurePreserving w hSν
    have h2 : (koopman hSν w : Z → ℂ) =ᵐ[normRestrict ξ E] fourier (1 : ℤ) α • (w : Z → ℂ) := by
      rw [hweig]; exact Lp.coeFn_smul _ _
    have h3 : (koopman hSν w : Z → ℂ) = (Lp.compMeasurePreserving S hSν w : Z → ℂ) := rfl
    filter_upwards [h1, h2] with z hz1 hz2
    rw [h3] at hz2
    rw [hz2] at hz1
    simpa using hz1.symm
  have hξ := ae_of_ae_normRestrict hE hEm hwS
  refine Lp.ext ?_
  have hvS : (koopman hS v : Z → ℂ) =ᵐ[ξ] (v : Z → ℂ) ∘ S := Lp.coeFn_compMeasurePreserving v hS
  have hvE : (v : Z → ℂ) =ᵐ[ξ] E.indicator w := MemLp.coeFn_toLp _
  have hvES : (v : Z → ℂ) ∘ S =ᵐ[ξ] E.indicator w ∘ S :=
    hvE.comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hvS, hvES, hvE, Lp.coeFn_smul (fourier (1 : ℤ) α) v, hξ] with z h1 h2 h3 h4 h5
  rw [h1, h2, h4, Pi.smul_apply, h3, Function.comp_apply, smul_eq_mul]
  by_cases hz : z ∈ E
  · have hSz : S z ∈ E := by
      have : z ∈ S ⁻¹' E := by rw [hinv]; exact hz
      exact this
    rw [Set.indicator_of_mem hSz, Set.indicator_of_mem hz]
    exact h5 hz
  · have hSz : S z ∉ E := by
      intro h
      have : z ∈ S ⁻¹' E := h
      rw [hinv] at this
      exact hz this
    rw [Set.indicator_of_notMem hSz, Set.indicator_of_notMem hz, mul_zero]

/-- The inner product of a restriction with an `L²(ν)` vector is a multiple of the inner product
with its extension by zero. -/
theorem inner_lpRestrict_eq [IsFiniteMeasure ξ] (hE : ξ E ≠ 0) (hEm : MeasurableSet E)
    (g : Lp ℂ 2 ξ) (w : Lp ℂ 2 (normRestrict ξ E)) :
    ⟪lpRestrict (ENNReal.inv_ne_top.mpr hE) (normRestrict_le_smul ξ E) g, w⟫_ℂ =
      ((ξ E)⁻¹).toReal •
        ⟪g, (memLp_indicator_of_normRestrict hE hEm (Lp.memLp w)).toLp (E.indicator w)⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1 : ∫ z, ⟪(lpRestrict (ENNReal.inv_ne_top.mpr hE) (normRestrict_le_smul ξ E) g :
      Z → ℂ) z, (w : Z → ℂ) z⟫_ℂ ∂(normRestrict ξ E) =
      ∫ z, conj ((g : Z → ℂ) z) * (w : Z → ℂ) z ∂(normRestrict ξ E) := by
    refine integral_congr_ae ?_
    filter_upwards [lpRestrict_ae (ENNReal.inv_ne_top.mpr hE) (normRestrict_le_smul ξ E) g]
      with z hz
    rw [hz, RCLike.inner_apply, mul_comm]
  have h2 : ∫ z, ⟪(g : Z → ℂ) z, ((memLp_indicator_of_normRestrict hE hEm
      (Lp.memLp w)).toLp (E.indicator w) : Z → ℂ) z⟫_ℂ ∂ξ =
      ∫ z in E, conj ((g : Z → ℂ) z) * (w : Z → ℂ) z ∂ξ := by
    rw [← integral_indicator hEm]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_indicator_of_normRestrict hE hEm (Lp.memLp w))]
      with z hz
    rw [hz, RCLike.inner_apply]
    by_cases hzE : z ∈ E
    · rw [Set.indicator_of_mem hzE, Set.indicator_of_mem hzE, mul_comm]
    · rw [Set.indicator_of_notMem hzE, Set.indicator_of_notMem hzE, zero_mul]
  rw [h1, h2]
  change ∫ z, conj ((g : Z → ℂ) z) * (w : Z → ℂ) z ∂((ξ E)⁻¹ • ξ.restrict E) = _
  rw [integral_smul_measure]

/-- The rational projection commutes with the restriction to an invariant set of positive
measure: `𝓡_ν (F|_E) = (𝓡_ξ F)|_E`. -/
theorem rationalProjection_lpRestrict [IsFiniteMeasure ξ] (hE : ξ E ≠ 0)
    (hEm : MeasurableSet E) (hinv : S ⁻¹' E = E) (hS : MeasurePreserving S ξ ξ)
    (hSν : MeasurePreserving S (normRestrict ξ E) (normRestrict ξ E)) (F : Lp ℂ 2 ξ) :
    rationalProjection (koopman hSν)
        (lpRestrict (ENNReal.inv_ne_top.mpr hE) (normRestrict_le_smul ξ E) F) =
      lpRestrict (ENNReal.inv_ne_top.mpr hE) (normRestrict_le_smul ξ E)
        (rationalProjection (koopman hS) F) := by
  set Φ := lpRestrict (ENNReal.inv_ne_top.mpr hE) (normRestrict_le_smul ξ E) with hΦ
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact lpRestrict_mem_rationalEigenspan _ _ hSν hS
      (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    have hg : F - rationalProjection (koopman hS) F ∈ (rationalEigenspan (koopman hS))ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal F
    rw [← map_sub]
    set x := Φ (F - rationalProjection (koopman hS) F) with hx
    have hsub : rationalEigenspan (koopman hSν) ≤ (ℂ ∙ x)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      refine Submodule.span_le.mpr fun w' hw' => ?_
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [hx, hΦ, inner_lpRestrict_eq hE hEm]
      rw [Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (extend_mem_rationalEigenvectors hE hEm hinv hS hSν hw') |>
          (Submodule.le_topologicalClosure _)) hg, smul_zero]
    have := hsub hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact this

end
end GelfondSarnak.Morphic
