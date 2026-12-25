module

public import GelfondSarnak.Fourier.ArcDiscrepancy

@[expose] public section

/-! # Exact digit-window boundary events and their Haar size -/

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The window readout is the residue of the full scaled floor. -/
theorem windowReadout_eq_floor_emod {Q : ℕ} (hQ : 0 < Q) (x : ℝ) :
    windowReadout Q x = (⌊(Q : ℝ) * x⌋ % (Q : ℤ)).toNat := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h := floor_mul_fract_div_natCast hQ ((Q : ℝ) * x)
  rw [mul_div_cancel_left₀ x hQr] at h
  exact congrArg Int.toNat h

/-- Circle distance is at most the distance to any specified integer. -/
theorem circleNorm_le_abs_sub_int (x : ℝ) (z : ℤ) : circleNorm x ≤ |x - z| := by
  rw [← circleNorm_sub_int x z]
  exact (QuotientAddGroup.norm_mk_le_norm (m := x - (z : ℝ))
    (S := AddSubgroup.zmultiples (1 : ℝ)))

/-- Crossing a floor cell forces proximity to an integer, with exact endpoints. -/
theorem circleNorm_le_of_floor_ne (x y : ℝ) (h : ⌊x⌋ ≠ ⌊y⌋) :
    circleNorm x ≤ |y - x| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hs : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hlt
    have hx : x < ((⌊x⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast Int.lt_floor_add_one x
    have hy := Int.floor_le y
    apply (circleNorm_le_abs_sub_int x (⌊x⌋ + 1)).trans
    rw [abs_of_nonpos (by linarith : x - ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ 0)]
    linarith [le_abs_self (y - x)]
  · have hs : ((⌊y⌋ + 1 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hgt
    have hy : y < ((⌊y⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast Int.lt_floor_add_one y
    have hx := Int.floor_le x
    apply (circleNorm_le_abs_sub_int x ⌊x⌋).trans
    rw [abs_of_nonneg (by linarith : 0 ≤ x - (⌊x⌋ : ℝ))]
    linarith [neg_le_abs (y - x)]

/-- Paper: lower elimination in b:local-window.
A changed window readout can occur only near the original grid boundary. -/
theorem windowReadout_change_near_integer {Q : ℕ} (hQ : 0 < Q) (x shift : ℝ)
    (hchange : windowReadout Q x ≠ windowReadout Q (x + shift)) :
    circleNorm ((Q : ℝ) * x) ≤ (Q : ℝ) * |shift| := by
  have hfloor : ⌊(Q : ℝ) * x⌋ ≠ ⌊(Q : ℝ) * (x + shift)⌋ := by
    intro h
    apply hchange
    rw [windowReadout_eq_floor_emod hQ, windowReadout_eq_floor_emod hQ, h]
  have h := circleNorm_le_of_floor_ne ((Q : ℝ) * x) ((Q : ℝ) * (x + shift)) hfloor
  rw [show (Q : ℝ) * (x + shift) - (Q : ℝ) * x = (Q : ℝ) * shift by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)] at h
  exact h

/-- Paper: lower elimination in b:local-window.
A scaled circle-distance test identifies an actual point of the original finite grid. -/
theorem exists_near_grid_point {Q : ℕ} (hQ : 0 < Q) (x δ : ℝ)
    (h : circleNorm ((Q : ℝ) * x) ≤ (Q : ℝ) * δ) :
    ∃ a : Fin Q, circleNorm (x - (a.val : ℝ) / Q) ≤ δ := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  let z : ℤ := round ((Q : ℝ) * x)
  have hz : |(Q : ℝ) * x - (z : ℝ)| ≤ (Q : ℝ) * δ := by
    simpa only [circleNorm_eq_abs_sub_round, z] using h
  have habs : |x - (z : ℝ) / Q| ≤ δ := by
    apply (mul_le_mul_iff_right₀ hQr).mp
    calc
      (Q : ℝ) * |x - (z : ℝ) / Q| = |(Q : ℝ) * (x - (z : ℝ) / Q)| := by
        rw [abs_mul, abs_of_pos hQr]
      _ = |(Q : ℝ) * x - z| := by
        congr 1
        field_simp
      _ ≤ (Q : ℝ) * δ := hz
  have hrem : 0 ≤ z % (Q : ℤ) := Int.emod_nonneg _ (by omega)
  have hremQ : z % (Q : ℤ) < Q := Int.emod_lt_of_pos _ hQz
  let a : Fin Q := ⟨(z % (Q : ℤ)).toNat, by omega⟩
  have ha : (a.val : ℤ) = z % (Q : ℤ) := by exact Int.toNat_of_nonneg hrem
  have hdecomp : (z : ℝ) = (z / (Q : ℤ) : ℤ) * (Q : ℝ) + (a.val : ℝ) := by
    have ht := Int.ediv_mul_add_emod z (Q : ℤ)
    rw [← ha] at ht
    exact_mod_cast ht.symm
  have heq : x - (a.val : ℝ) / Q = (x - (z : ℝ) / Q) + (z / (Q : ℤ) : ℤ) := by
    apply (mul_right_cancel₀ hQr.ne')
    field_simp
    linarith
  refine ⟨a, ?_⟩
  rw [heq, circleNorm_add_int]
  apply le_trans _ habs
  exact (QuotientAddGroup.norm_mk_le_norm (m := x - (z : ℝ) / Q)
    (S := AddSubgroup.zmultiples (1 : ℝ)))

/-- The union of closed neighborhoods of all original grid boundaries. -/
def windowBoundary (Q : ℕ) (δ : ℝ) : Set UnitAddCircle :=
  ⋃ a : Fin Q, closedBall (((a.val : ℝ) / Q : ℝ) : UnitAddCircle) δ

/-- Paper: lower elimination in b:local-window. -/
theorem measurable_windowBoundary (Q : ℕ) (δ : ℝ) : MeasurableSet (windowBoundary Q δ) :=
  MeasurableSet.iUnion (fun _ => measurableSet_closedBall)

/-- Paper: lower elimination in b:local-window.
The grid has exactly the required linear boundary cost. -/
theorem volume_windowBoundary_le (Q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (windowBoundary Q δ) ≤ 2 * (Q : ℝ) * δ := by
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    (∑ a : Fin Q, volume.real (closedBall (((a.val : ℝ) / Q : ℝ) : UnitAddCircle) δ)) ≤
        ∑ _a : Fin Q, 2 * δ := Finset.sum_le_sum (fun _ _ => Fourier.volume_real_closedBall_le _ hδ)
    _ = _ := by simp; ring

/-- Paper: lower elimination in b:local-window.
The actual changed readout is covered by the original grid's boundary set. -/
theorem changed_readout_mem_windowBoundary {Q : ℕ} (hQ : 0 < Q) (x shift : ℝ)
    (hchange : windowReadout Q x ≠ windowReadout Q (x + shift)) :
    (x : UnitAddCircle) ∈ windowBoundary Q |shift| := by
  obtain ⟨a, ha⟩ := exists_near_grid_point hQ x |shift|
    (windowReadout_change_near_integer hQ x shift hchange)
  apply Set.mem_iUnion.mpr
  refine ⟨a, ?_⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub, circleNorm] using ha

end GelfondSarnak.Local
