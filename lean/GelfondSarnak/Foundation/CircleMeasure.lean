module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Half-open arcs and normalized Haar measure

The representation in `CircleArc` includes arcs crossing the origin and the
degenerate lengths zero and one. Their Haar measure equals their length.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace GelfondSarnak

/-- Paper: Section 3, normalized circle measure in the offset hypotheses. -/
def CircleArc.toSet (I : CircleArc) : Set (AddCircle (1 : ℝ)) :=
  {x | ((AddCircle.equivIco (1 : ℝ) I.start x) : ℝ) < I.start + I.length}

theorem CircleArc.coe_mem_toSet_iff (I : CircleArc) (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ∈ I.toSet ↔ I.contains x := by
  change toIcoMod (show (0 : ℝ) < 1 from zero_lt_one) I.start x < I.start + I.length ↔ _
  rw [toIcoMod_eq_add_fract_mul]
  simp only [div_one, mul_one, add_lt_add_iff_left, CircleArc.contains]

theorem CircleArc.measurableSet_toSet (I : CircleArc) : MeasurableSet I.toSet := by
  have hrep : Measurable fun x : AddCircle (1 : ℝ) =>
      ((AddCircle.equivIco (1 : ℝ) I.start x) : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) I.start).measurable
  exact measurableSet_lt hrep measurable_const

theorem CircleArc.preimage_inter_fundamental (I : CircleArc) :
    ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' I.toSet ∩ Ico I.start (I.start + 1) =
      Ico I.start (I.start + I.length) := by
  ext x
  constructor
  · rintro ⟨hx, hxfull⟩
    have hrep := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) hxfull
    change ((AddCircle.equivIco (1 : ℝ) I.start (x : AddCircle (1 : ℝ))) : ℝ) <
      I.start + I.length at hx
    rw [hrep] at hx
    exact ⟨hxfull.1, hx⟩
  · intro hx
    have hxfull : x ∈ Ico I.start (I.start + 1) :=
      ⟨hx.1, hx.2.trans_le (by linarith [I.length_le_one])⟩
    refine ⟨?_, hxfull⟩
    change ((AddCircle.equivIco (1 : ℝ) I.start (x : AddCircle (1 : ℝ))) : ℝ) <
      I.start + I.length
    rw [AddCircle.equivIco_coe_eq hxfull]
    exact hx.2

/-- Paper: Section 3, half-open arcs have Haar measure equal to their length. -/
theorem CircleArc.volume_toSet (I : CircleArc) :
    volume I.toSet = ENNReal.ofReal I.length := by
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ico I.start (I.start + 1))) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    exact UnitAddCircle.measurePreserving_mk I.start
  rw [← hmp.measure_preimage I.measurableSet_toSet.nullMeasurableSet,
    Measure.restrict_apply (I.measurableSet_toSet.preimage hmp.measurable),
    I.preimage_inter_fundamental, Real.volume_Ico]
  congr 1
  ring

/-- Paper: Section 3, Haar measure on the circle has total mass one. -/
theorem circle_volume_univ : volume (Set.univ : Set (AddCircle (1 : ℝ))) = 1 :=
  UnitAddCircle.measure_univ

end GelfondSarnak
