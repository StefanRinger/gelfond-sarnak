import GelfondSarnak.Morphic.SpectralClass
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Two analytic facts for the restoration of the twist (`d:weight-spectrum`)

Paper, proof of Theorem `d:weight-spectrum`, "Restoring the twist":

* "The conditional expectation of `conj(A°) S^h A°` given `x` is zero, because its integrals
  over every initial height interval vanish": `integral_comp_mul_eq_zero_of_Iic` (finite
  measures on `ℝ` are determined by their values on half-lines).
* "If `τ ≠ 0` it is absolutely continuous: the weighted height marginal is absolutely
  continuous, and on `[δ, 1]` the map before reduction has a Lipschitz inverse; null sets
  remain null after countably many integer translates": `map_twist_absolutelyContinuous`
  (images of null sets under differentiable maps are null; preimages of null sets of `ℝ/ℤ`
  are null).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators ComplexConjugate

/-! ### Vanishing conditional expectation -/

theorem integral_comp_mul_eq_zero_of_Iic_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {x : Ω → ℝ} (hx : Measurable x) {g : Ω → ℝ} (hgm : Measurable g)
    (hg : Integrable g μ) (h : ∀ c : ℝ, ∫ ω in x ⁻¹' Set.Iic c, g ω ∂μ = 0)
    {φ : ℝ → ℂ} (hφ : Measurable φ) {M : ℝ} (hφb : ∀ t, ‖φ t‖ ≤ M) :
    ∫ ω, φ (x ω) * (g ω : ℂ) ∂μ = 0 := by
  set gp : Ω → NNReal := fun ω => (g ω).toNNReal with hgpdef
  set gn : Ω → NNReal := fun ω => (-g ω).toNNReal with hgndef
  have hgp : Measurable gp := hgm.real_toNNReal
  have hgn : Measurable gn := hgm.neg.real_toNNReal
  have hlp : ∫⁻ ω, (gp ω : ENNReal) ∂μ ≠ ⊤ := hg.lintegral_lt_top.ne
  have hln : ∫⁻ ω, (gn ω : ENNReal) ∂μ ≠ ⊤ := hg.neg.lintegral_lt_top.ne
  haveI : IsFiniteMeasure (μ.withDensity fun ω => (gp ω : ENNReal)) :=
    isFiniteMeasure_withDensity hlp
  haveI : IsFiniteMeasure (μ.withDensity fun ω => (gn ω : ENNReal)) :=
    isFiniteMeasure_withDensity hln
  have hm : (μ.withDensity fun ω => (gp ω : ENNReal)).map x =
      (μ.withDensity fun ω => (gn ω : ENNReal)).map x := by
    refine Measure.ext_of_Iic _ _ fun c => ?_
    have hs : MeasurableSet (x ⁻¹' Set.Iic c) := hx measurableSet_Iic
    rw [Measure.map_apply hx measurableSet_Iic, Measure.map_apply hx measurableSet_Iic,
      withDensity_apply _ hs, withDensity_apply _ hs]
    have hint := h c
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg.integrableOn, sub_eq_zero]
      at hint
    have h1 : ∫⁻ ω in x ⁻¹' Set.Iic c, (gp ω : ENNReal) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top hlp (lintegral_mono_set (Set.subset_univ _) |>.trans
        (le_of_eq (by rw [Measure.restrict_univ])))
    have h2 : ∫⁻ ω in x ⁻¹' Set.Iic c, (gn ω : ENNReal) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top hln (lintegral_mono_set (Set.subset_univ _) |>.trans
        (le_of_eq (by rw [Measure.restrict_univ])))
    exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hint
  have hint : ∫ t, φ t ∂((μ.withDensity fun ω => (gp ω : ENNReal)).map x) =
      ∫ t, φ t ∂((μ.withDensity fun ω => (gn ω : ENNReal)).map x) := by rw [hm]
  rw [integral_map hx.aemeasurable hφ.aestronglyMeasurable,
    integral_map hx.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hgp, integral_withDensity_eq_integral_smul hgn] at hint
  have hb : ∀ (f : Ω → ℝ), Integrable f μ → Measurable f →
      Integrable (fun ω => φ (x ω) * (f ω : ℂ)) μ := by
    intro f hf hfm
    refine (hf.norm.const_mul M).mono' ((hφ.comp hx).mul
      (Complex.measurable_ofReal.comp hfm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
  have hgp' : Integrable (fun ω => ((gp ω : ℝ))) μ := hg.pos_part
  have hgn' : Integrable (fun ω => ((gn ω : ℝ))) μ := hg.neg.pos_part
  have e : ∀ ω, φ (x ω) * (g ω : ℂ) =
      φ (x ω) * ((gp ω : ℝ) : ℂ) - φ (x ω) * ((gn ω : ℝ) : ℂ) := by
    intro ω
    rw [← mul_sub, ← Complex.ofReal_sub]
    congr 2
    simp only [hgpdef, hgndef, Real.coe_toNNReal']
    exact (max_zero_sub_max_neg_zero_eq_self (g ω)).symm
  simp_rw [e]
  rw [integral_sub (hb _ hgp' hgp.coe_nnreal_real) (hb _ hgn' hgn.coe_nnreal_real), sub_eq_zero]
  have e1 : ∀ ω, gp ω • φ (x ω) = φ (x ω) * ((gp ω : ℝ) : ℂ) := fun ω => by
    rw [NNReal.smul_def, Complex.real_smul, mul_comm]
  have e2 : ∀ ω, gn ω • φ (x ω) = φ (x ω) * ((gn ω : ℝ) : ℂ) := fun ω => by
    rw [NNReal.smul_def, Complex.real_smul, mul_comm]
  simp_rw [e1, e2] at hint
  exact hint

/-- "The conditional expectation [...] given `x` is zero, because its integrals over every
initial height interval vanish": vanishing on all `{x ≤ c}` gives vanishing against every bounded
measurable function of `x`. -/
theorem integral_comp_mul_eq_zero_of_Iic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {x : Ω → ℝ} (hx : Measurable x) {G : Ω → ℂ} (hGm : Measurable G)
    (hG : Integrable G μ) (h : ∀ c : ℝ, ∫ ω in x ⁻¹' Set.Iic c, G ω ∂μ = 0)
    {φ : ℝ → ℂ} (hφ : Measurable φ) {M : ℝ} (hφb : ∀ t, ‖φ t‖ ≤ M) :
    ∫ ω, φ (x ω) * G ω ∂μ = 0 := by
  set gr : Ω → ℝ := fun ω => (G ω).re with hgrdef
  set gi : Ω → ℝ := fun ω => (G ω).im with hgidef
  have hgrm : Measurable gr := Complex.measurable_re.comp hGm
  have hgim : Measurable gi := Complex.measurable_im.comp hGm
  have hgr : Integrable gr μ := hG.re
  have hgi : Integrable gi μ := hG.im
  have hre := integral_comp_mul_eq_zero_of_Iic_real hx hgrm hgr
    (fun c => by
      have e := integral_re (𝕜 := ℂ) (hG.integrableOn (s := x ⁻¹' Set.Iic c))
      simp only [RCLike.re_to_complex] at e
      rw [hgrdef, e, h c, Complex.zero_re]) hφ hφb
  have him := integral_comp_mul_eq_zero_of_Iic_real hx hgim hgi
    (fun c => by
      have e := integral_im (𝕜 := ℂ) (hG.integrableOn (s := x ⁻¹' Set.Iic c))
      simp only [RCLike.im_to_complex] at e
      rw [hgidef, e, h c, Complex.zero_im]) hφ hφb
  have hb : ∀ (f : Ω → ℝ), Integrable f μ → Measurable f →
      Integrable (fun ω => φ (x ω) * (f ω : ℂ)) μ := by
    intro f hf hfm
    refine (hf.norm.const_mul M).mono' ((hφ.comp hx).mul
      (Complex.measurable_ofReal.comp hfm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
  have e : ∀ ω, φ (x ω) * G ω =
      φ (x ω) * (gr ω : ℂ) + Complex.I * (φ (x ω) * (gi ω : ℂ)) := by
    intro ω
    conv_lhs => rw [← Complex.re_add_im (G ω)]
    simp only [hgrdef, hgidef]
    ring
  simp_rw [e]
  rw [integral_add (hb _ hgr hgrm) ((hb _ hgi hgim).const_mul Complex.I),
    integral_const_mul, hre, him, mul_zero, add_zero]

/-! ### Absolute continuity of the twisted image -/

/-- Preimages of null sets under `ℝ → ℝ/ℤ` are null. -/
theorem volume_preimage_coe_eq_zero {E : Set Circle1} (hE : MeasurableSet E)
    (h0 : (volume : Measure Circle1) E = 0) :
    (volume : Measure ℝ) ((fun t : ℝ => (t : Circle1)) ⁻¹' E) = 0 := by
  have hmeas : Measurable (fun t : ℝ => (t : Circle1)) := AddCircle.measurable_mk'
  have hk : ∀ k : ℤ, (volume : Measure ℝ)
      ((fun t : ℝ => (t : Circle1)) ⁻¹' E ∩ Set.Ioc (k : ℝ) (k + 1)) = 0 := by
    intro k
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (k : ℝ)
    have := hmp.measure_preimage hE.nullMeasurableSet
    rw [Measure.restrict_apply (hmeas hE), h0] at this
    exact this
  have hcover : (fun t : ℝ => (t : Circle1)) ⁻¹' E =
      ⋃ k : ℤ, ((fun t : ℝ => (t : Circle1)) ⁻¹' E ∩ Set.Ioc (k : ℝ) (k + 1)) := by
    rw [← Set.inter_iUnion, iUnion_Ioc_intCast, Set.inter_univ]
  rw [hcover]
  exact measure_iUnion_null hk

theorem measurable_twistMap (q τ : ℝ) :
    Measurable fun t : ℝ => ((q + τ / (2 * π * t) : ℝ) : Circle1) :=
  AddCircle.measurable_mk'.comp
    (measurable_const.add (measurable_const.div (measurable_const.mul measurable_id)))

/-- For `τ ≠ 0`, the image of an absolutely continuous measure carried by `t > 0` under
`t ↦ q + τ/(2πt) mod 1` is absolutely continuous. -/
theorem map_twist_absolutelyContinuous {ρ : Measure ℝ} (hρ : ρ ≪ volume)
    (hpos : ρ (Set.Iic 0) = 0) {τ : ℝ} (hτ : τ ≠ 0) (q : ℝ) :
    ρ.map (fun t : ℝ => ((q + τ / (2 * π * t) : ℝ) : Circle1)) ≪
      (volume : Measure Circle1) := by
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
  rw [Measure.map_apply (measurable_twistMap q τ) hE]
  set F := (fun t : ℝ => ((q + τ / (2 * π * t) : ℝ) : Circle1)) ⁻¹' E with hF
  set P := (fun t : ℝ => (t : Circle1)) ⁻¹' E with hP
  have hP0 : (volume : Measure ℝ) P = 0 := volume_preimage_coe_eq_zero hE h0
  set h : ℝ → ℝ := fun s => τ / (2 * π * (s - q)) with hh
  have hdiff : DifferentiableOn ℝ h (P \ {q}) := by
    intro s hs
    have hsq : s - q ≠ 0 := sub_ne_zero.mpr hs.2
    have : 2 * π * (s - q) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hsq
    have hd : DifferentiableAt ℝ (fun s => 2 * π * (s - q)) s := by fun_prop
    exact (DifferentiableAt.div (differentiableAt_const τ) hd this).differentiableWithinAt
  have himg : (volume : Measure ℝ) (h '' (P \ {q})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null Set.sdiff_subset hP0)
  have hsub : F ∩ Set.Ioi 0 ⊆ h '' (P \ {q}) := by
    rintro t ⟨htF, ht⟩
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hne : τ / (2 * π * t) ≠ 0 :=
      div_ne_zero hτ (mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) ht0)
    refine ⟨q + τ / (2 * π * t), ⟨htF, ?_⟩, ?_⟩
    · intro hq
      apply hne
      have : q + τ / (2 * π * t) = q := hq
      linarith
    · simp only [hh, add_sub_cancel_left]
      field_simp
  have h1 : ρ (F ∩ Set.Ioi 0) = 0 := hρ (measure_mono_null hsub himg)
  refine le_antisymm ?_ bot_le
  calc ρ F ≤ ρ (F ∩ Set.Ioi 0) + ρ (Set.Iic 0) := by
        refine (measure_mono fun t ht => ?_).trans (measure_union_le _ _)
        rcases lt_or_ge 0 t with h' | h'
        · exact Or.inl ⟨ht, h'⟩
        · exact Or.inr h'
    _ = 0 := by rw [h1, hpos, add_zero]

/-- The image is in the class `ACRat` for every `τ` when `q` is rational. -/
theorem acRat_map_twist {ρ : Measure ℝ} (hρ : ρ ≪ volume) (hpos : ρ (Set.Iic 0) = 0)
    (τ : ℝ) (q : ℚ) :
    ACRat (ρ.map (fun t : ℝ => (((q : ℝ) + τ / (2 * π * t) : ℝ) : Circle1))) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · intro E hE _ hd
    rw [Measure.map_apply (measurable_twistMap _ 0) hE]
    have : (fun t : ℝ => (((q : ℝ) + 0 / (2 * π * t) : ℝ) : Circle1)) ⁻¹' E = ∅ := by
      ext t
      simp only [zero_div, add_zero, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun hq => Set.disjoint_left.mp hd hq ⟨q, rfl⟩
    rw [this, measure_empty]
  · intro E hE h0 _
    exact map_twist_absolutelyContinuous hρ hpos hτ (q : ℝ) h0

end
end GelfondSarnak.Morphic
