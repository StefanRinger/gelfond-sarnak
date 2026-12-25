import GelfondSarnak.PisotNumeration.CTermEquid
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Haar measure of the parameter torus under integral linear maps

Paper, Lemma `c:ray-tori`, eq. `c:class-torus-law`, and the proof of Lemma `c:table-modes`:
the Haar average over the common torus `(𝕋^{d−1})^s` of a table pulled back along
`t ↦ x + U∑_l a_l t_l` (with some `a_l ≠ 0`) is the Haar average over `𝕋^{d−1}` of the table
along `t ↦ x + Ut`, i.e. the class law `ν_{r,M}`. The map `t ↦ ∑_l a_l t_l` of tori is a
continuous surjective homomorphism, hence preserves the Haar probability measures; the cube
`[0,1)^ι` with Lebesgue measure is identified with the torus `𝕋^ι` with its Haar measure.

* `cfprt_integral_cube`: `∫_{[0,1)^ι} G(t mod 1) dt = ∫_{𝕋^ι} G`;
* `cfprt_haar_affine`: `∫_{[0,1)^{s×ι}} h(∑_l a_l t_l) dt = ∫_{[0,1)^ι} h` for `ℤ^ι`-periodic,
  a.e.-strongly measurable `h` and an integral vector `a ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory Set

variable {ι : Type} [Fintype ι]

/-- The section `𝕋^ι → [0,1)^ι` of the projection `ℝ^ι → 𝕋^ι`. -/
def cfprtSec (y : UnitAddTorus ι) : ι → ℝ :=
  fun i => ((AddCircle.measurableEquivIco (1 : ℝ) 0 (y i) : Ico (0 : ℝ) (0 + 1)) : ℝ)

omit [Fintype ι] in
theorem cfprt_sec_measurable : Measurable (cfprtSec (ι := ι)) :=
  measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

omit [Fintype ι] in
theorem cfprt_sec_proj (t : ι → ℝ) : cfprtSec (ctermProj t) = fun i => Int.fract (t i) := by
  funext i
  simp only [cfprtSec, ctermProj]
  have := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (t i)
  rw [div_one, mul_one] at this
  exact this

theorem cfprt_measurableSet_cube : MeasurableSet (cTermCube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The projection of the cube with Lebesgue measure onto the torus with its Haar measure is
measure preserving. -/
theorem cfprt_proj_mp :
    MeasurePreserving (ctermProj (ι := ι)) (volume.restrict (cTermCube ι)) volume := by
  have h1 : ∀ _i : ι, MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ico (0 : ℝ) 1)) volume := by
    intro _
    have := UnitAddCircle.measurePreserving_mk 0
    rw [zero_add] at this
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have h2 := measurePreserving_pi (fun _ : ι => volume.restrict (Ico (0 : ℝ) 1))
    (fun _ => (volume : Measure UnitAddCircle)) h1
  rw [← Measure.restrict_pi_pi] at h2
  exact h2

/-- The section is measure preserving from the torus to the cube. -/
theorem cfprt_sec_mp :
    MeasurePreserving (cfprtSec (ι := ι)) volume (volume.restrict (cTermCube ι)) := by
  refine ⟨cfprt_sec_measurable, ?_⟩
  have hmp := cfprt_proj_mp (ι := ι)
  rw [← hmp.map_eq, Measure.map_map cfprt_sec_measurable hmp.measurable]
  have hae : (cfprtSec ∘ ctermProj) =ᵐ[volume.restrict (cTermCube ι)] id := by
    refine ae_restrict_of_forall_mem cfprt_measurableSet_cube fun t ht => ?_
    simp only [Function.comp_apply, cfprt_sec_proj, id]
    funext i
    simp only [cTermCube, mem_pi, mem_univ, true_implies] at ht
    exact Int.fract_eq_self.2 (ht i)
  rw [Measure.map_congr hae, Measure.map_id]

/-- `∫_{[0,1)^ι} G(t mod 1) dt = ∫_{𝕋^ι} G`. -/
theorem cfprt_integral_cube (G : UnitAddTorus ι → ℂ) (hG : AEStronglyMeasurable G volume) :
    ∫ t in cTermCube ι, G (ctermProj t) = ∫ y, G y := by
  have hmp := cfprt_proj_mp (ι := ι)
  have hG' : AEStronglyMeasurable G (Measure.map ctermProj (volume.restrict (cTermCube ι))) := by
    rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hG', hmp.map_eq]

omit [Fintype ι] in
/-- The descent `h ∘ sec` of a `ℤ^ι`-periodic function. -/
theorem cfprt_descend_eq (h : (ι → ℝ) → ℂ)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), h (t + fun i => (z i : ℝ)) = h t) (t : ι → ℝ) :
    h (cfprtSec (ctermProj t)) = h t := by
  rw [cfprt_sec_proj]
  have : (fun i => Int.fract (t i)) = t + fun i => ((-⌊t i⌋ : ℤ) : ℝ) := by
    funext i
    simp only [Pi.add_apply, Int.cast_neg, Int.fract]
    ring
  rw [this, hper]

/-! ### The integral linear maps of tori -/

/-- The homomorphism `(t_l)_l ↦ ∑_l a_l t_l` of tori `𝕋^{s×ι} → 𝕋^ι`. -/
def cfprtSumHom {s : ℕ} (A : Fin s → ℤ) : UnitAddTorus (Fin s × ι) →+ UnitAddTorus ι where
  toFun θ := fun p => ∑ l, A l • θ (l, p)
  map_zero' := by funext p; simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem cfprt_sumHom_continuous {s : ℕ} (A : Fin s → ℤ) :
    Continuous (cfprtSumHom (ι := ι) A) := by
  refine continuous_pi fun p => ?_
  change Continuous fun θ : UnitAddTorus (Fin s × ι) => ∑ l, A l • θ (l, p)
  exact continuous_finsetSum _ fun l _ => (continuous_const_smul (A l)).comp (continuous_apply (l, p))

omit [Fintype ι] in
theorem cfprt_sumHom_surjective {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s) (hA : A l₀ ≠ 0) :
    Function.Surjective (cfprtSumHom (ι := ι) A) := by
  intro y
  have hy : ∀ p, ∃ r : ℝ, (r : UnitAddCircle) = y p := fun p => QuotientAddGroup.mk_surjective _
  choose r hr using hy
  refine ⟨fun lp => if lp.1 = l₀ then ((r lp.2 / (A l₀ : ℝ) : ℝ) : UnitAddCircle) else 0, ?_⟩
  funext p
  change ∑ l, A l • (if (l, p).1 = l₀ then ((r p / (A l₀ : ℝ) : ℝ) : UnitAddCircle) else 0) = y p
  rw [Finset.sum_eq_single l₀ (fun l _ hl => by simp [hl]) (by simp)]
  simp only [ite_true]
  rw [← hr p, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  congr 1
  have : (A l₀ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hA
  field_simp

theorem cfprt_sumHom_mp {s : ℕ} (A : Fin s → ℤ) (l₀ : Fin s) (hA : A l₀ ≠ 0) :
    MeasurePreserving (cfprtSumHom (ι := ι) A) volume volume :=
  haveI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  AddMonoidHom.measurePreserving (cfprt_sumHom_continuous A)
    (cfprt_sumHom_surjective A l₀ hA) (by rw [measure_univ, measure_univ])

omit [Fintype ι] in
theorem cfprt_proj_sum {s : ℕ} (A : Fin s → ℤ) (θ : Fin s × ι → ℝ) :
    ctermProj (fun p => ∑ l, (A l : ℝ) * θ (l, p)) = cfprtSumHom A (ctermProj θ) := by
  funext p
  change ((∑ l, (A l : ℝ) * θ (l, p) : ℝ) : UnitAddCircle) = ∑ l, A l • ((θ (l, p) : ℝ) : UnitAddCircle)
  have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun l => (A l : ℝ) * θ (l, p)) Finset.univ
  simp only [QuotientAddGroup.mk'_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]

/-! ### The Haar averages -/

/-- The cube average of a `ℤ^ι`-periodic function is its Haar average on the torus. -/
theorem cfprt_cube_eq_torus (h : (ι → ℝ) → ℂ)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), h (t + fun i => (z i : ℝ)) = h t)
    (hmeas : AEStronglyMeasurable h (volume.restrict (cTermCube ι))) :
    ∫ t in cTermCube ι, h t = ∫ y, h (cfprtSec y) := by
  rw [← cfprt_integral_cube (fun y => h (cfprtSec y))
    (hmeas.comp_measurePreserving cfprt_sec_mp)]
  exact setIntegral_congr_fun cfprt_measurableSet_cube fun t _ =>
    (cfprt_descend_eq h hper t).symm

/-- Paper: c:ray-tori (eq. `c:class-torus-law`) and c:table-modes (proof): the pullback of the
Haar measure of `𝕋^{s×ι}` under `t ↦ ∑_l a_l t_l` (some `a_l ≠ 0`) is the Haar measure of
`𝕋^ι`: `∫_{[0,1)^{s×ι}} h(∑_l a_l t_l) dt = ∫_{[0,1)^ι} h` for `ℤ^ι`-periodic `h`. -/
theorem cfprt_haar_affine {s : ℕ} (h : (ι → ℝ) → ℂ)
    (hper : ∀ (t : ι → ℝ) (z : ι → ℤ), h (t + fun i => (z i : ℝ)) = h t)
    (hmeas : AEStronglyMeasurable h (volume.restrict (cTermCube ι)))
    (A : Fin s → ℤ) (l₀ : Fin s) (hA : A l₀ ≠ 0) :
    ∫ θ in cTermCube (Fin s × ι), h (fun p => ∑ l, (A l : ℝ) * θ (l, p)) =
      ∫ t in cTermCube ι, h t := by
  set H : UnitAddTorus ι → ℂ := fun y => h (cfprtSec y) with hH
  have hHm : AEStronglyMeasurable H volume := hmeas.comp_measurePreserving cfprt_sec_mp
  have hmp := cfprt_sumHom_mp (ι := ι) A l₀ hA
  have hHΨ : AEStronglyMeasurable (fun x => H (cfprtSumHom A x)) volume :=
    hHm.comp_measurePreserving hmp
  rw [cfprt_cube_eq_torus h hper hmeas]
  have e1 : ∫ θ in cTermCube (Fin s × ι), h (fun p => ∑ l, (A l : ℝ) * θ (l, p)) =
      ∫ θ in cTermCube (Fin s × ι), H (cfprtSumHom A (ctermProj θ)) := by
    refine setIntegral_congr_fun cfprt_measurableSet_cube fun θ _ => ?_
    simp only [hH]
    rw [← cfprt_proj_sum, cfprt_descend_eq h hper]
  rw [e1, cfprt_integral_cube _ hHΨ]
  have hH' : AEStronglyMeasurable H (Measure.map (cfprtSumHom (ι := ι) A) volume) := by
    rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hH', hmp.map_eq]

end GelfondSarnak.PisotNumeration
