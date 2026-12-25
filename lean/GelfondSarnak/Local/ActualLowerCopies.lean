module

public import GelfondSarnak.Local.AffineInput
public import GelfondSarnak.Drawing.Lower.LocalTests

@[expose] public section

/-! # Original lower-window copies and their proved small polynomial expansions -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Targets Drawing

/-- An actual lower window after upper differencing. Its start remains an original admissible
integer in the same congruence class. -/
structure LowerWindowCopy {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) where
  label : LocalLabel shape
  height : ℕ
  height_pos : 1 ≤ height
  height_le : height ≤ grid.lowerHeight label.2.1
  start : ℤ
  start_bound : |(start : ℝ)| ≤ 2 * N ^ 2
  start_mod : Int.ModEq (datum.returnModulus : ℤ) start (x.val : ℤ)

namespace LowerWindowCopy

variable {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
  {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
  {x : Fin (localOuterLength N)}

/-- The window belongs to the retained height and one of the original retained labels. -/
def IsRetained (copy : LowerWindowCopy grid datum x) : Prop :=
  copy.label ∈ fixed.retained ∧ copy.height = grid.retainedHeight

/-- The retained copies are exactly the ones omitted from the discarded list. -/
def IsDiscarded (copy : LowerWindowCopy grid datum x) : Prop :=
  copy.label ∈ fixed.retained → copy.height ≠ grid.retainedHeight

/-- The actual digit-window modulus of the copy. -/
def modulus (copy : LowerWindowCopy grid datum x) : ℕ :=
  localBaseRadix fixed epsilon N copy.label.2.1 ^ copy.height

/-- The constant affine term is the original polynomial value at the actual start. -/
def offset (copy : LowerWindowCopy grid datum x) : ℝ :=
  (datum.polynomial copy.label).eval (copy.start : ℝ) / copy.modulus

/-- The slope is the original local slope divided by the actual window modulus. -/
def slope (copy : LowerWindowCopy grid datum x) (slopes : LocalLabel shape → ℝ) : ℝ :=
  slopes copy.label / copy.modulus

/-- The original copied factor, before introducing an affine approximation. -/
def actualWindow (copy : LowerWindowCopy grid datum x) (w : ℕ → ℝ) (t : ℤ) : ℂ :=
  digitWindow (shape.base copy.label.2.1) (localBaseRadix fixed epsilon N copy.label.2.1) w
    ((datum.polynomial copy.label).eval ((copy.start : ℝ) + (datum.step : ℝ) * (t : ℝ)) /
      copy.modulus)

/-- Paper: b:sp-lowform. Every actual copy has a positive radix, without an eventual hypothesis. -/
theorem radix_pos (copy : LowerWindowCopy grid datum x) :
    1 ≤ localBaseRadix fixed epsilon N copy.label.2.1 := by
  unfold localBaseRadix
  exact Nat.one_le_pow _ _ (by have := shape.base_ge_two copy.label.2.1; omega)

/-- Paper: b:sp-lowform. The original common modulus is divisible by the modulus of every copied
lower factor. -/
theorem modulus_dvd (copy : LowerWindowCopy grid datum x) : copy.modulus ∣ grid.commonModulus :=
  lower_window_modulus_dvd grid copy.label copy.height_le

/-- Paper: b:sp-lowform. Every retained copy uses the same base and the exact common radix. -/
theorem retained_base_radix (copy : LowerWindowCopy grid datum x) (hcopy : copy.IsRetained) :
    shape.base copy.label.2.1 = shape.base fixed.reference.2.1 ∧
      localBaseRadix fixed epsilon N copy.label.2.1 = localRadix fixed epsilon N := by
  have hbase := (fixed.retained_group_base copy.label hcopy.1).2
  exact ⟨congrArg shape.base hbase, by rw [hbase, localBaseRadix_reference]⟩

/-- Paper: b:sp-lowform. A retained copy uses the literal target modulus `T_*`. -/
theorem retained_modulus (copy : LowerWindowCopy grid datum x) (hcopy : copy.IsRetained) :
    copy.modulus = grid.targetModulus := by
  simp only [modulus, hcopy.2, (copy.retained_base_radix hcopy).2, LocalGrid.targetModulus]

/-- Paper: b:sp-lowform. The original affine test supplies a true polynomial remainder, uniformly
for every digit weight of this copy. -/
theorem exists_remainder {count : ℕ} (data : LocalData shape count)
    (slopes : LocalSlopes shape count N) (hform : LocalAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index)
    (x : Fin (localOuterLength N)) (copy : LowerWindowCopy grid (data.datum index) x) :
    ∃ g : Polynomial ℝ,
      g.natDegree ≤ shape.degree ∧
      (∀ u : ℝ, |u| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        |g.eval u| ≤ 1 / (localRadix fixed epsilon N : ℝ) ^ 10) ∧
      ∀ (w : ℕ → ℝ) (t : ℤ), |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        copy.actualWindow w t = digitWindow (shape.base copy.label.2.1)
          (localBaseRadix fixed epsilon N copy.label.2.1) w
          (copy.offset + copy.slope (slopes index x) * (t : ℝ) + g.eval (t : ℝ)) := by
  simpa only [actualWindow, offset, slope, modulus, Nat.cast_pow] using
    localAffineForm_lower_window grid data slopes hform index hindex x copy.start copy.start_bound
      copy.start_mod copy.label copy.height copy.height_le copy.radix_pos

end LowerWindowCopy

end GelfondSarnak.Local
