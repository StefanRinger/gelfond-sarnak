module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.ActualEvent
public import GelfondSarnak.Targets.Local

@[expose] public section

/-! The exact finite lower-test conclusion connects to the local window theorem's
original, unnormalized data mass and its literal LocalSlopeTests type. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Targets

/-- The nonnegative original local event mass is dominated by a probability
law only through its explicit mass factor, without conditioning on success. -/
theorem localEventMass_le_original_law {shape : LocalShape} {count : ℕ}
    (data : LocalData shape count) (N : ℝ) (hZ : 0 < localOuterLength N)
    (law : FiniteLaw (Fin count)) {mass : ℝ}
    (hdom : ∀ i, data.mass i ≤ mass * law.weight i)
    (event : Finset (Fin count × Fin (localOuterLength N))) :
    letI : NeZero (localOuterLength N) := ⟨hZ.ne'⟩
    localEventMass data N event ≤ mass *
      (law.prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if p ∈ event then 1 else 0) := by
  letI : NeZero (localOuterLength N) := ⟨hZ.ne'⟩
  rw [localEventMass, FiniteLaw.prod_real]
  simp only [FiniteLaw.real, FiniteLaw.uniform, Fintype.card_fin, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hnonneg : 0 ≤ (∑ x : Fin (localOuterLength N), if (i, x) ∈ event then (1 : ℝ) else 0) /
      (localOuterLength N : ℝ) := by positivity
  convert mul_le_mul_of_nonneg_right (hdom i) hnonneg using 1 <;> ring

/-- Paper: b:sp-marg, b:sp-mix.
The concrete signed-frequency conclusion is precisely the lower-test
premise of the local window theorem, including its original exceptional data measure. -/
theorem localSlopeTests_of_original_event {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (event : Finset (Fin count × Fin (localOuterLength N)))
    (hmass : localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ))
    (hgood : ∀ i : Fin count, 0 < data.mass i → ∀ x : Fin (localOuterLength N),
      (i, x) ∉ event →
      OriginalLowerTests (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
        (LocalNear grid) (localRadix fixed epsilon N) (slopes i x)
        (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
        fixed.reference grid.targetModulus) :
    LocalSlopeTests grid data slopes := by
  refine ⟨event, hmass, ?_⟩
  intro i hi x hx label height hheight hheightMax
  have h := hgood i hi x hx label height hheight hheightMax
  constructor
  · intro hnear k hk hkMax
    apply h.1 hnear k
    · exact_mod_cast hk
    · exact_mod_cast hkMax
  · intro hfar k l hk hkMax hl hlMax
    apply h.2 hfar k l
    · exact_mod_cast hk
    · exact_mod_cast hkMax
    · exact_mod_cast hl
    · exact_mod_cast hlMax

/-- Paper: b:sp-marg, b:sp-mix, b:mb-slopeleading.
An original probability event estimate transfers to the exact finite data
measure of A with one explicit mass factor. The data mass and all four
near/frequency clauses are retained unchanged. -/
theorem localSlopeTests_of_dominated_event {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hQ : 1 ≤ localRadix fixed epsilon N) (hZ : 0 < localOuterLength N)
    (law : FiniteLaw (Fin count)) {mass errorConstant : ℝ} (hmass : 0 ≤ mass)
    (hdom : ∀ i, data.mass i ≤ mass * law.weight i)
    (hconstant : mass * errorConstant ≤ fixed.badBound)
    (event : Finset (Fin count × Fin (localOuterLength N)))
    (hevent : letI : NeZero (localOuterLength N) := ⟨hZ.ne'⟩
      (law.prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if p ∈ event then 1 else 0) ≤ errorConstant / (localRadix fixed epsilon N : ℝ))
    (hgood : ∀ i : Fin count, 0 < data.mass i → ∀ x : Fin (localOuterLength N),
      (i, x) ∉ event →
      OriginalLowerTests (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
        (LocalNear grid) (localRadix fixed epsilon N) (slopes i x)
        (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
        fixed.reference grid.targetModulus) :
    LocalSlopeTests grid data slopes := by
  letI : NeZero (localOuterLength N) := ⟨hZ.ne'⟩
  apply localSlopeTests_of_original_event grid data slopes event ?_ hgood
  calc
    _ ≤ mass * (law.prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if p ∈ event then 1 else 0) := localEventMass_le_original_law data N hZ law hdom event
    _ ≤ mass * (errorConstant / (localRadix fixed epsilon N : ℝ)) :=
      mul_le_mul_of_nonneg_left hevent hmass
    _ = (mass * errorConstant) / (localRadix fixed epsilon N : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hconstant (Nat.cast_nonneg _)

end
end GelfondSarnak.Transfer.PolynomialRows
