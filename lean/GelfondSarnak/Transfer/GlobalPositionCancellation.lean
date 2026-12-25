module

public import GelfondSarnak.Transfer.GlobalShape
public import GelfondSarnak.Transfer.PolynomialGrid
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.HeightCancellation
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarFamily

@[expose] public section

/-! # The original injective positions remain distinct in the cancellation branch -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Paper: b:sp-pol, b:mb-slopedifference. Within the same original group and base, an injective
original position map identifies the full local label. -/
theorem localLabel_eq_of_group_base_position_eq {shape : LocalShape}
    (position : (a : Fin shape.baseCount) → Fin (shape.positionCount a) → ℕ)
    (hinjective : ∀ a, Function.Injective (position a))
    (first second : LocalLabel shape) (hgroup : first.1 = second.1)
    (hbase : first.2.1 = second.2.1)
    (hposition : position first.2.1 first.2.2 = position second.2.1 second.2.2) :
    first = second := by
  rcases first with ⟨g, ⟨a,j⟩⟩
  rcases second with ⟨h, ⟨b,k⟩⟩
  dsimp only at hgroup hbase hposition
  cases hgroup
  cases hbase
  have hj := hinjective a hposition
  cases hj
  rfl

/-- Paper: b:mb-slopedifference. Distinct original labels in the same group and base have different
natural positions. -/
theorem localLabel_position_ne_of_ne {shape : LocalShape}
    (position : (a : Fin shape.baseCount) → Fin (shape.positionCount a) → ℕ)
    (hinjective : ∀ a, Function.Injective (position a))
    (first second : LocalLabel shape) (hgroup : first.1 = second.1)
    (hbase : first.2.1 = second.2.1) (hne : first ≠ second) :
    position first.2.1 first.2.2 ≠ position second.2.1 second.2.2 := by
  intro hposition
  exact hne (localLabel_eq_of_group_base_position_eq position hinjective first second hgroup hbase hposition)

/-- Paper: b:mb-slopedifference. Casting the original positions to the real slope polynomials
preserves their actual difference. -/
theorem localLabel_real_position_ne_of_ne {shape : LocalShape}
    (position : (a : Fin shape.baseCount) → Fin (shape.positionCount a) → ℕ)
    (hinjective : ∀ a, Function.Injective (position a))
    (first second : LocalLabel shape) (hgroup : first.1 = second.1)
    (hbase : first.2.1 = second.2.1) (hne : first ≠ second) :
    (position first.2.1 first.2.2 : ℝ) ≠ (position second.2.1 second.2.2 : ℝ) := by
  exact_mod_cast localLabel_position_ne_of_ne position hinjective first second hgroup hbase hne

/-- Paper: b:sp-marg, b:sp-mix, b:mb-slopedifference. A valid original rational cancellation never
uses the reference label itself: the marginal frequency is nonzero, while a mixed reference
cancellation would force a near height. -/
theorem original_cancel_label_ne_reference {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference})
    (hQ : 2 ≤ localRadix fixed epsilon N) (H : ℕ)
    (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid))
    (hcancel : (i.val.frequency : ℝ) /
        (localBaseRadix fixed epsilon N i.val.label.2.1 : ℝ) ^ i.val.height +
      (i.val.targetFrequency : ℝ) / (grid.targetModulus : ℝ) = 0) :
    i.val.label ≠ fixed.reference := by
  intro hlabel
  have hrelation : (i.val.frequency : ℝ) /
      (((localRadix fixed epsilon N) ^ i.val.height : ℕ) : ℝ) +
      (i.val.targetFrequency : ℝ) /
      (((localRadix fixed epsilon N) ^ grid.retainedHeight : ℕ) : ℝ) = 0 := by
    simpa only [hlabel, polynomialGrid_selected_radix, LocalGrid.targetModulus, Nat.cast_pow] using hcancel
  obtain ⟨_, _, hfrequency, hcase⟩ := lowerTestFamily_original_cases
    (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid) i
  rcases hcase with hmarginal | hmixed
  · rw [hmarginal.2.1, Int.cast_zero, zero_div, add_zero] at hrelation
    have hfrequencyReal : (i.val.frequency : ℝ) ≠ 0 := by exact_mod_cast hfrequency
    have hpower : ((((localRadix fixed epsilon N) ^ i.val.height : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (pow_pos (by omega : 0 < localRadix fixed epsilon N) i.val.height).ne'
    exact (div_ne_zero hfrequencyReal hpower) hrelation
  · have hfar : ¬ LocalNear grid fixed.reference i.val.height := by simpa only [hlabel] using hmixed.1
    exact singleton_reference_far_noncancellation grid hretained hQ i.val.height hfar
      hmixed.2.1 hmixed.2.2.1 hmixed.2.2.2 hrelation

/-- Paper: b:mb-slopedifference. For the actual two-group global index shape, same-base static
cancellation has genuinely distinct original integer positions. The reference group and the far-test
exclusion are derived from the literal local data. -/
theorem global_staticCancellation_positions_ne (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference})
    (hQ : 2 ≤ localRadix fixed epsilon N) (H : ℕ)
    (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : LocalLabel (globalLocalShape data degree 2 hdegree (Or.inr rfl)) => grid.lowerHeight label.2.1)
      (LocalNear grid))
    (hbase : i.val.label.2.1 = fixed.reference.2.1)
    (hcancel : staticSlopeCancellation (fun label => decide (label.1 = (1 : Fin 2)))
      (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
      (grid.targetModulus : ℝ) i.val) :
    (positions i.val.label.2.1 i.val.label.2.2 : ℤ) ≠
      (positions fixed.reference.2.1 fixed.reference.2.2 : ℤ) := by
  have href : fixed.reference.1 = (1 : Fin 2) := by
    apply Fin.ext
    have hh := fixed.reference_last_group
    change fixed.reference.1.val + 1 = 2 at hh
    change fixed.reference.1.val = 1
    omega
  have hgroupOne : i.val.label.1 = (1 : Fin 2) := by
    simpa only [decide_eq_true_eq] using hcancel.1
  have hgroup : i.val.label.1 = fixed.reference.1 := hgroupOne.trans href.symm
  have hlabel := original_cancel_label_ne_reference grid hretained hQ H i hcancel.2
  exact_mod_cast localLabel_position_ne_of_ne positions hinjective i.val.label fixed.reference
    hgroup hbase hlabel

/-- Paper: b:mb-slopedifference. The actual integer position difference in the original scalar
numerator is nonzero in the same-base cancellation case. -/
theorem global_staticCancellation_positionDifference_ne (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference})
    (hQ : 2 ≤ localRadix fixed epsilon N) (H : ℕ)
    (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : LocalLabel (globalLocalShape data degree 2 hdegree (Or.inr rfl)) => grid.lowerHeight label.2.1)
      (LocalNear grid))
    (hbase : i.val.label.2.1 = fixed.reference.2.1)
    (hcancel : staticSlopeCancellation (fun label => decide (label.1 = (1 : Fin 2)))
      (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
      (grid.targetModulus : ℝ) i.val) :
    (positions i.val.label.2.1 i.val.label.2.2 : ℤ) -
      (positions fixed.reference.2.1 fixed.reference.2.2 : ℤ) ≠ 0 :=
  sub_ne_zero.mpr (global_staticCancellation_positions_ne data degree hdegree positions hinjective
    grid hretained hQ H i hbase hcancel)

end GelfondSarnak.Transfer
