module

public import GelfondSarnak.Foundation.CircleMeasure

@[expose] public section

/-! # Circle arcs with arbitrary endpoint choices

An arc is specified by its length and by the closed real intervals covering
it and its complement. The two inclusions permit every choice of endpoints,
including atoms at either endpoint and the degenerate lengths zero and one.
-/

set_option autoImplicit false

noncomputable section

open Set Metric

namespace GelfondSarnak

/-- A closed interval projected to the circle; the length may be one. -/
def closedArcHull (start length : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Icc start (start + length)

/-- Actual arc sets, with endpoint choices retained in the carrier. -/
structure ArcSet where
  start : ℝ
  length : ℝ
  length_nonneg : 0 ≤ length
  length_le_one : length ≤ 1
  carrier : Set UnitAddCircle
  measurable : MeasurableSet carrier
  subset_hull : carrier ⊆ closedArcHull start length
  complement_subset_hull : carrierᶜ ⊆ closedArcHull (start + length) (1 - length)

/-- Paper: a:fejer. Every lifted arc lies in the corresponding
closed metric ball, including arcs that wrap around the origin. -/
theorem closedArcHull_subset_closedBall (start length : ℝ) :
    closedArcHull start length ⊆ closedBall ((start + length / 2 : ℝ) : UnitAddCircle)
      (length / 2) := by
  rintro x ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub]
  have hnorm : ‖((y - (start + length / 2) : ℝ) : UnitAddCircle)‖ ≤
      |y - (start + length / 2)| := by
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (m := y - (start + length / 2))
        (S := AddSubgroup.zmultiples (1 : ℝ)))
  apply hnorm.trans
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Paper: a:fejer. The foundation's half-open arcs are actual arc
sets with the exact same carrier and length. -/
def CircleArc.asArcSet (I : CircleArc) : ArcSet where
  start := I.start
  length := I.length
  length_nonneg := I.length_nonneg
  length_le_one := I.length_le_one
  carrier := I.toSet
  measurable := I.measurableSet_toSet
  subset_hull := by
    intro x hx
    let y := AddCircle.equivIco (1 : ℝ) I.start x
    refine ⟨y.val, ⟨y.property.1, ?_⟩, ?_⟩
    · exact hx.le
    · exact AddCircle.coe_equivIco
  complement_subset_hull := by
    intro x hx
    let y := AddCircle.equivIco (1 : ℝ) I.start x
    refine ⟨y.val, ⟨?_, ?_⟩, ?_⟩
    · exact le_of_not_gt hx
    · have h := y.property.2
      dsimp [y] at h ⊢
      linarith
    · exact AddCircle.coe_equivIco

end GelfondSarnak
