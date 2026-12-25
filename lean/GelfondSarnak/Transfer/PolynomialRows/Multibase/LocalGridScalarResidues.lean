module

public import GelfondSarnak.Transfer.PolynomialGrid
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarNonzero

@[expose] public section

/-! Literal lower-grid residues supply the exact integer cancellation
identities and the positive selected scalar numerator denominator. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- The selected original bottom modulus on an actual local grid. -/
def gridScalarBottom {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : ℕ :=
  localBaseRadix fixed epsilon N fixed.reference.2.1 ^ grid.lowerHeight fixed.reference.2.1

/-- The actual target residue on an original local grid. -/
def gridScalarTargetResidue {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : ℕ := gridScalarBottom grid / grid.targetModulus

/-- The original residue is zero in foreign bases and is the literal
bottom-modulus quotient in the selected base. -/
def gridScalarResidue {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (a : Fin shape.baseCount) (h : ℕ) : ℕ :=
  if a = fixed.reference.2.1 then
    gridScalarBottom grid / localBaseRadix fixed epsilon N a ^ h else 0

/-- The retained target modulus divides the selected actual bottom modulus. -/
theorem gridScalar_target_dvd {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : grid.targetModulus ∣ gridScalarBottom grid := by
  unfold LocalGrid.targetModulus gridScalarBottom
  rw [← polynomialGrid_selected_radix fixed epsilon N]
  exact pow_dvd_pow _ grid.retainedHeight_le

/-- The actual target quotient is positive. -/
theorem gridScalarTargetResidue_pos {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (hQ : 1 ≤ localRadix fixed epsilon N) :
    1 ≤ gridScalarTargetResidue grid := by
  have hbase : 0 < localBaseRadix fixed epsilon N fixed.reference.2.1 := by
    rw [polynomialGrid_selected_radix]
    omega
  have hbottom : 0 < gridScalarBottom grid := pow_pos hbase _
  have htarget : 0 < grid.targetModulus := pow_pos (by omega) _
  exact Nat.div_pos (Nat.le_of_dvd hbottom (gridScalar_target_dvd grid)) htarget

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. For each actual
selected-base lower height, integer residue cancellation is exactly the
original rational cancellation before reduction modulo one. -/
theorem gridScalarResidue_cancellation_iff {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hQ : 1 ≤ localRadix fixed epsilon N) (a : Fin shape.baseCount) (h : ℕ)
    (hheight : h ≤ grid.lowerHeight a) (ha : a = fixed.reference.2.1) (k l : ℤ) :
    k * gridScalarResidue grid a h + l * gridScalarTargetResidue grid = 0 ↔
      (k : ℝ) / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
        (l : ℝ) / grid.targetModulus = 0 := by
  subst a
  have hbase : 0 < localBaseRadix fixed epsilon N fixed.reference.2.1 := by
    rw [polynomialGrid_selected_radix]
    omega
  have hbottom : 1 ≤ gridScalarBottom grid := pow_pos hbase _
  have hmodulus : 1 ≤ localBaseRadix fixed epsilon N fixed.reference.2.1 ^ h := pow_pos hbase _
  have htarget : 1 ≤ grid.targetModulus := by
    change 0 < localRadix fixed epsilon N ^ grid.retainedHeight
    exact pow_pos (by omega : 0 < localRadix fixed epsilon N) _
  have hh := same_base_residue_cancellation_iff hbottom hmodulus htarget
    (pow_dvd_pow _ hheight) (gridScalar_target_dvd grid) k l
  simpa only [gridScalarResidue, if_pos rfl, ite_true, gridScalarTargetResidue, Nat.cast_pow] using hh

end
end GelfondSarnak.Transfer.PolynomialRows
