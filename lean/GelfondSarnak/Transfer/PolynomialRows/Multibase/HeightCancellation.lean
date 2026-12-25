module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ActualTestBudgets
public import GelfondSarnak.Geometry.RelationBounds

@[expose] public section

/-! An exact same-base relation with the original mixed frequency range
forces the two heights into the retained eight-step neighbourhood. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. Exact rational
cancellation with both original frequencies bounded by `Q^8` forces the
two same-base heights to differ by at most eight, including both endpoints. -/
theorem same_base_cancellation_height_bound {Q : ℕ} (hQ : 2 ≤ Q)
    (height targetHeight : ℕ) {k l : ℤ} (hl : l ≠ 0)
    (hkBound : |k| ≤ (Q ^ 8 : ℕ)) (hlBound : |l| ≤ (Q ^ 8 : ℕ))
    (hrelation : (k : ℝ) / ((Q ^ height : ℕ) : ℝ) +
      (l : ℝ) / ((Q ^ targetHeight : ℕ) : ℝ) = 0) :
    |(height : ℤ) - (targetHeight : ℤ)| ≤ 8 := by
  have hP : 0 < Q ^ height := pow_pos (by omega) _
  have hT : 0 < Q ^ targetHeight := pow_pos (by omega) _
  have hPne : ((Q ^ height : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hTne : ((Q ^ targetHeight : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hreal : (k : ℝ) * ((Q ^ targetHeight : ℕ) : ℝ) +
      (l : ℝ) * ((Q ^ height : ℕ) : ℝ) = 0 := by
    field_simp [hPne, hTne] at hrelation
    nlinarith [hrelation]
  have hrel : k * ((Q ^ targetHeight : ℕ) : ℤ) + l * ((Q ^ height : ℕ) : ℤ) = 0 := by
    exact_mod_cast hreal
  obtain ⟨hk, hproducts⟩ := mixed_relation_abs_products hP hT hl hrel
  have hkOne : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  have hlOne : 1 ≤ l.natAbs := Int.natAbs_pos.mpr hl
  have hkN : k.natAbs ≤ Q ^ 8 := by
    have hh : (k.natAbs : ℤ) ≤ (Q ^ 8 : ℕ) := by simpa only [Int.natCast_natAbs] using hkBound
    exact_mod_cast hh
  have hlN : l.natAbs ≤ Q ^ 8 := by
    have hh : (l.natAbs : ℤ) ≤ (Q ^ 8 : ℕ) := by simpa only [Int.natCast_natAbs] using hlBound
    exact_mod_cast hh
  have hpowers : Q ^ height ≤ Q ^ (8 + targetHeight) := by
    calc
      _ ≤ l.natAbs * Q ^ height := by simpa only [one_mul] using Nat.mul_le_mul_right (Q ^ height) hlOne
      _ = k.natAbs * Q ^ targetHeight := hproducts.symm
      _ ≤ Q ^ 8 * Q ^ targetHeight := Nat.mul_le_mul_right _ hkN
      _ = _ := (pow_add _ _ _).symm
  have htpowers : Q ^ targetHeight ≤ Q ^ (8 + height) := by
    calc
      _ ≤ k.natAbs * Q ^ targetHeight := by simpa only [one_mul] using Nat.mul_le_mul_right (Q ^ targetHeight) hkOne
      _ = l.natAbs * Q ^ height := hproducts
      _ ≤ Q ^ 8 * Q ^ height := Nat.mul_le_mul_right _ hlN
      _ = _ := (pow_add _ _ _).symm
  have hh : height ≤ 8 + targetHeight := (pow_le_pow_iff_right₀ (by omega : 1 < Q)).mp hpowers
  have ht : targetHeight ≤ 8 + height := (pow_le_pow_iff_right₀ (by omega : 1 < Q)).mp htpowers
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Paper: b:sp-mix, b:mb-slopedifference. A literal far test of the
retained reference cannot have same-base rational cancellation. Thus any
same-group same-base cancellation uses a different original label. -/
theorem singleton_reference_far_noncancellation {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) {Q : ℕ} (hQ : 2 ≤ Q)
    (height : ℕ) (hfar : ¬ LocalNear grid fixed.reference height)
    {k l : ℤ} (hl : l ≠ 0)
    (hkBound : |k| ≤ (Q ^ 8 : ℕ)) (hlBound : |l| ≤ (Q ^ 8 : ℕ)) :
    (k : ℝ) / ((Q ^ height : ℕ) : ℝ) +
      (l : ℝ) / ((Q ^ grid.retainedHeight : ℕ) : ℝ) ≠ 0 := by
  intro hzero
  apply hfar
  refine ⟨?_, same_base_cancellation_height_bound hQ height grid.retainedHeight hl hkBound hlBound hzero⟩
  rw [hretained]
  exact Finset.mem_singleton_self _

end
end GelfondSarnak.Transfer.PolynomialRows
