module

public import GelfondSarnak.Drawing.FiniteLawMeasure

@[expose] public section

/-! Translating actual arc events and passing to independent differences. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
noncomputable section
open Classical

/-- Translation preserves the carrier's original endpoint convention. -/
def ArcSet.translate (I : ArcSet) (t : ℝ) : ArcSet where
  start := I.start + t
  length := I.length
  length_nonneg := I.length_nonneg
  length_le_one := I.length_le_one
  carrier := {x | x - (t : UnitAddCircle) ∈ I.carrier}
  measurable := I.measurable.preimage (measurable_id.sub_const _)
  subset_hull := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := I.subset_hull hx
    refine ⟨y + t, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [AddCircle.coe_add, hxy, sub_add_cancel]
  complement_subset_hull := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := I.complement_subset_hull hx
    refine ⟨y + t, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [AddCircle.coe_add, hxy, sub_add_cancel]

@[simp] theorem ArcSet.translate_length (I : ArcSet) (t : ℝ) : (I.translate t).length = I.length := rfl

/-- A real circle-distance constraint lies in its exact closed lifted arc. -/
theorem circleNorm_sub_mem_closedArcHull (x center radius : ℝ)
    (h : circleNorm (x - center) ≤ radius) :
    (x : UnitAddCircle) ∈ closedArcHull (center - radius) (2 * radius) := by
  have hnorm : |x - center - (round (x - center) : ℝ)| ≤ radius := by
    rwa [circleNorm_eq_abs_sub_round] at h
  have hh := abs_le.mp hnorm
  refine ⟨x - (round (x - center) : ℝ), ⟨by linarith [hh.1], by linarith [hh.2]⟩, ?_⟩
  have hz : (((round (x - center) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨round (x - center), by simp⟩
  rw [AddCircle.coe_sub, hz, sub_zero]

namespace FiniteLaw

/-- Independent finite real expectations may be evaluated in either order. -/
theorem prod_real_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : FiniteLaw ι) (q : FiniteLaw κ) (f : ι × κ → ℝ) :
    (p.prod q).real f = q.real (fun j => p.real (fun i => f (i, j))) := by
  simp only [real, prod, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end FiniteLaw

namespace Drawing

/-- Paper: b:sp-lowerdraw.
An arc bound survives subtraction of any independent sample, by translating
the actual event before averaging over the independent copy. -/
theorem independent_difference_arc_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : FiniteLaw ι) (q : FiniteLaw κ) (x : ι → ℝ) (y : κ → ℝ)
    (length bound : ℝ)
    (hbound : ∀ I : ArcSet, I.length = length →
      p.real (fun i => if (x i : UnitAddCircle) ∈ I.carrier then 1 else 0) ≤ bound)
    (I : ArcSet) (hI : I.length = length) :
    (p.prod q).real (fun ij =>
      if ((x ij.1 - y ij.2 : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) ≤ bound := by
  rw [FiniteLaw.prod_real_swap]
  apply q.real_le_const bound
  intro j
  have h := hbound (I.translate (y j)) hI
  have hevent : (fun i : ι => if ((x i - y j : ℝ) : UnitAddCircle) ∈ I.carrier then (1 : ℝ) else 0) =
      (fun i : ι => if (x i : UnitAddCircle) ∈ (I.translate (y j)).carrier then (1 : ℝ) else 0) := by
    funext i
    change (if ((x i - y j : ℝ) : UnitAddCircle) ∈ I.carrier then (1 : ℝ) else 0) =
      (if (x i : UnitAddCircle) - (y j : UnitAddCircle) ∈ I.carrier then (1 : ℝ) else 0)
    rw [AddCircle.coe_sub]
  rw [hevent]
  exact h

end Drawing
end
end GelfondSarnak
