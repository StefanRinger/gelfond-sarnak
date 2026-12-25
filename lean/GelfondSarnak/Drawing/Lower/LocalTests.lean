module

public import GelfondSarnak.Drawing.Lower.Theorem
public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # The original local slope tests imply the exact lower-drawing interfaces -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical Targets Parameters

/-- Paper: b:window-tree. The selected base reads precisely the common radix, without an additional
rounding loss. -/
theorem localBaseRadix_reference {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) :
    localBaseRadix fixed epsilon N fixed.reference.2.1 = localRadix fixed epsilon N := by
  rw [localBaseRadix_eq_repeated, TestGeometry.repeatedRadix_selected (shape.base_ge_two _),
    ← localRadix_eq_selected]

/-- Paper: b:sp-marg. The stronger near-window gap `Q^-40` supplies the exact `Q^-50` lower-drawing
interface. -/
theorem near_lower_nonresonance {Q : ℕ} (hQ : 1 ≤ Q) (v : ℝ)
    (tests : ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (Q : ℝ) ^ 30 →
      ((Q : ℝ) ^ 40)⁻¹ ≤ circleNorm ((k : ℝ) * v)) :
    SlopeNonresonance Q 50 v 30 := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := zero_lt_one.trans_le hQr
  intro k hk hkbound
  have hh := tests k (by exact_mod_cast hk) (by exact_mod_cast hkbound)
  apply le_trans _ hh
  rw [Real.rpow_neg hQpos.le]
  simp only [Real.rpow_ofNat]
  exact inv_anti₀ (pow_pos hQpos 40) (pow_le_pow_right₀ hQr (by decide : 40 ≤ 50))

/-- Paper: b:sp-lowerdraw. Unequal heights within eight places give exactly one of the two allowed
integral-power relations, with no case lost when the discarded height lies above the retained
height. -/
theorem lower_height_power_relation {Q h h₀ : ℕ} (hQ : 0 < Q) (v : ℝ)
    (hne : h ≠ h₀) (hnear : |(h : ℤ) - (h₀ : ℤ)| ≤ 8) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧
      (((v / (Q : ℝ) ^ h : ℝ) : UnitAddCircle) =
          (Q ^ d) • ((v / (Q : ℝ) ^ h₀ : ℝ) : UnitAddCircle) ∨
        ((v / (Q : ℝ) ^ h₀ : ℝ) : UnitAddCircle) =
          (Q ^ d) • ((v / (Q : ℝ) ^ h : ℝ) : UnitAddCircle)) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have habs := abs_le.mp hnear
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨h₀ - h, by omega, by omega, Or.inl ?_⟩
    have hp : (Q : ℝ) ^ h₀ = (Q : ℝ) ^ (h₀ - h) * (Q : ℝ) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have heq : v / (Q : ℝ) ^ h = ((Q ^ (h₀ - h) : ℕ) : ℝ) * (v / (Q : ℝ) ^ h₀) := by
      rw [Nat.cast_pow, hp]
      field_simp
    rw [heq, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  · refine ⟨h - h₀, by omega, by omega, Or.inr ?_⟩
    have hp : (Q : ℝ) ^ h = (Q : ℝ) ^ (h - h₀) * (Q : ℝ) ^ h₀ := by
      rw [← pow_add, Nat.sub_add_cancel hgt.le]
    have heq : v / (Q : ℝ) ^ h₀ = ((Q ^ (h - h₀) : ℕ) : ℝ) * (v / (Q : ℝ) ^ h) := by
      rw [Nat.cast_pow, hp]
      field_simp
    rw [heq, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- Paper: b:sp-marg, b:sp-mix. Outside the same original bad event, the original affine and slope
tests imply the retained nonresonance and every discarded lower-drawing alternative simultaneously.
No conditioning or alteration of the original measure is used. -/
theorem localSlopeTests_to_lowerDraw {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hQ : 1 ≤ localRadix fixed epsilon N) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index →
      ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
        SlopeNonresonance (localRadix fixed epsilon N) 50
          (slopes index x fixed.reference / grid.targetModulus) 30 ∧
        ∀ (label : LocalLabel shape) (height : ℕ),
          1 ≤ height → height ≤ grid.lowerHeight label.2.1 →
          (label ∈ fixed.retained → height ≠ grid.retainedHeight) →
          LowerSlopeAlternative (localRadix fixed epsilon N) 50
            (slopes index x label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
            (slopes index x fixed.reference / grid.targetModulus) := by
  obtain ⟨event, hmass, hgood⟩ := htests
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx
  have hpoint := hgood index hindex x hx
  have hradix := localBaseRadix_reference fixed epsilon N
  have hretained : LocalNear grid fixed.reference grid.retainedHeight := by
    exact ⟨fixed.reference_mem, by simp⟩
  constructor
  · apply near_lower_nonresonance hQ
    intro k hk hkbound
    have hh := (hpoint fixed.reference grid.retainedHeight grid.retainedHeight_pos grid.retainedHeight_le).1
      hretained k hk hkbound
    simpa only [hradix, LocalGrid.targetModulus, Nat.cast_pow, mul_div_assoc] using hh
  · intro label height hheight hheightUpper hdiscard
    by_cases hnear : LocalNear grid label height
    · left
      have hslope := (hform index hindex x).1 label hnear.1
      have hbase := (fixed.retained_group_base label hnear.1).2
      have hlabelRadix : localBaseRadix fixed epsilon N label.2.1 = localRadix fixed epsilon N := by
        rw [hbase, hradix]
      obtain ⟨d, hdpos, hdeight, hrel⟩ := lower_height_power_relation (by omega : 0 < localRadix fixed epsilon N)
        (slopes index x fixed.reference) (hdiscard hnear.1) hnear.2
      refine ⟨d, hdpos, hdeight, ?_, ?_⟩
      · simpa only [hlabelRadix, hslope, LocalGrid.targetModulus, Nat.cast_pow] using hrel
      · apply near_lower_nonresonance hQ
        intro k hk hkbound
        have hh := (hpoint label height hheight hheightUpper).1 hnear k hk hkbound
        simpa only [mul_div_assoc] using hh
    · right
      intro k l hk hkbound hl hlbound
      have hh := (hpoint label height hheight hheightUpper).2 hnear k l
        (by exact_mod_cast hk) (by exact_mod_cast hkbound)
        (by exact_mod_cast hl) (by exact_mod_cast hlbound)
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      simpa only [Real.rpow_ofNat, mul_div_assoc] using hh

end GelfondSarnak.Drawing
