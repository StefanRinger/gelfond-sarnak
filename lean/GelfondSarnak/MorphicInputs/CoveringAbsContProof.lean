import GelfondSarnak.MorphicInputs.SpectralFacts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The covering `t ↦ at` preserves absolute continuity (proof of `CoveringAbsCont`)

Proof of the statement `CoveringAbsCont` (`MorphicInputs/SpectralFacts.lean`).

For a null set `E` of the circle, the saturation `E'` of `E` under the finite torsion group
`{t : at = 0}` is a null set with `f⁻¹(f(E)) = E'` (`f(t) = at`). A measurable section
`s(y) = y/a` (through the fundamental domain `[0, 1)`) gives the measurable set `F = s⁻¹(E')` with
`E ⊆ f⁻¹(F) ⊆ E'`; since `f` preserves Haar measure, `F` is null, so
`σ(E) ≤ σ(f⁻¹ F) = (f_*σ)(F) = 0`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

open MeasureTheory GelfondSarnak.Morphic
open scoped Pointwise

noncomputable section

/-- The torsion of order dividing `a` acts by translations: two points with the same image under
`t ↦ at` differ by a torsion element. -/
theorem nsmul_sub_eq_zero {a : ℕ} {x y : Circle1} (h : a • x = a • y) : a • (x - y) = 0 := by
  rw [nsmul_sub, h, sub_self]

/-- Paper, standard statement `CoveringAbsCont`: if the image of a finite measure under
`t ↦ at` (`a ≥ 1`) is absolutely continuous, so is the measure. -/
theorem coveringAbsCont_holds : CoveringAbsCont := by
  intro a ha σ _ hσ
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  set f : Circle1 → Circle1 := fun t => a • t with hf
  have hfm : Measurable f := (continuous_const_smul (a : ℕ)).measurable
  have hfpres : MeasurePreserving f (volume : Measure Circle1) volume := by
    have h := Measure.measurePreserving_zsmul (volume : Measure Circle1)
      (n := (a : ℤ)) (by exact_mod_cast (show a ≠ 0 by omega))
    have e : (fun g : Circle1 => (a : ℤ) • g) = f := by
      funext g; simp [hf, natCast_zsmul]
    rwa [e] at h
  -- the torsion and the saturation of `E`
  set Tor : Set Circle1 := {u | a • u = 0} with hTor
  have hTorf : Tor.Finite := AddCircle.finite_torsion (1 : ℝ) (by omega)
  set E' : Set Circle1 := ⋃ t ∈ Tor, t +ᵥ E with hE'
  have hE'm : MeasurableSet E' :=
    Set.Finite.measurableSet_biUnion hTorf fun t _ => hE.const_vadd t
  have hE'0 : volume E' = 0 := by
    rw [hE', measure_biUnion_null_iff hTorf.countable]
    intro t _
    rw [measure_vadd]
    exact hE0
  have hTor_sub : ∀ t ∈ Tor, ∀ t' ∈ Tor, t - t' ∈ Tor := by
    intro t ht t' ht'
    simp only [hTor, Set.mem_setOf_eq] at ht ht' ⊢
    rw [nsmul_sub, ht, ht', sub_zero]
  -- the measurable section `y ↦ y/a`
  set s : Circle1 → Circle1 :=
    fun y => (((AddCircle.equivIco (1 : ℝ) 0 y : ℝ) / a : ℝ) : Circle1) with hs
  have hsm : Measurable s := by
    have h1 : Measurable fun y : Circle1 => (AddCircle.equivIco (1 : ℝ) 0 y : ℝ) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
    have h2 : Measurable fun x : ℝ => ((x / a : ℝ) : Circle1) :=
      (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp (measurable_id.div_const _)
    exact h2.comp h1
  have hfs : ∀ y, f (s y) = y := by
    intro y
    simp only [hf, hs]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast
      (show a ≠ 0 by omega)), AddCircle.coe_equivIco]
  have hdiff : ∀ x, s (f x) - x ∈ Tor := by
    intro x
    simp only [hTor, Set.mem_setOf_eq]
    rw [nsmul_sub]
    have := hfs (f x)
    simp only [hf] at this ⊢
    rw [this, sub_self]
  set F : Set Circle1 := s ⁻¹' E' with hF
  have hFm : MeasurableSet F := hsm hE'm
  have hEF : E ⊆ f ⁻¹' F := by
    intro x hx
    simp only [hF, Set.mem_preimage, hE', Set.mem_iUnion]
    refine ⟨s (f x) - x, hdiff x, ?_⟩
    refine ⟨x, hx, ?_⟩
    simp
  have hFE' : f ⁻¹' F ⊆ E' := by
    intro x hx
    simp only [hF, Set.mem_preimage, hE', Set.mem_iUnion] at hx ⊢
    obtain ⟨t, ht, y, hy, hty⟩ := hx
    refine ⟨t - (s (f x) - x), hTor_sub t ht _ (hdiff x), y, hy, ?_⟩
    simp only [vadd_eq_add] at hty ⊢
    rw [← hty]
    abel
  have hF0 : volume F = 0 := by
    rw [← hfpres.measure_preimage hFm.nullMeasurableSet]
    exact measure_mono_null hFE' hE'0
  have hmap := hσ hF0
  rw [Measure.map_apply hfm hFm] at hmap
  exact measure_mono_null hEF hmap

end

end GelfondSarnak.MorphicInputs
