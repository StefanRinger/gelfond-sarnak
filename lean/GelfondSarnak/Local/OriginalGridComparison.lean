module

public import GelfondSarnak.Local.LowerOriginalBudgets

@[expose] public section

/-! # The literal original radix comparisons for upper elimination -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local
open Parameters Targets TestGeometry Filter

/-- Paper: b:sp-iteration. The second original radix floor loses
at most one factor of its own original base, as an exact integer inequality. -/
theorem localBaseRadix_original_comparison {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localRadix fixed epsilon N ≤ shape.base a * localBaseRadix fixed epsilon N a := by
  have hQ : 1 ≤ localRadix fixed epsilon N := by
    unfold localRadix
    exact one_le_pow₀ (by have := shape.base_ge_two fixed.reference.2.1; omega)
  have hh := (radix_power_bounds (shape.base_ge_two a) hQ).1
  have hbase : (0 : ℝ) < shape.base a := by exact_mod_cast (by have := shape.base_ge_two a; omega : 0 < shape.base a)
  have hh' := (div_le_iff₀ hbase).1 hh
  have heq : shape.base a ^ radixExponent (shape.base a) (localRadix fixed epsilon N) =
      localBaseRadix fixed epsilon N a := by
    rw [localBaseRadix_eq_repeated, localRadix_eq_selected]
    rfl
  rw [heq] at hh'
  exact_mod_cast (show (localRadix fixed epsilon N : ℝ) ≤
    (shape.base a : ℝ) * localBaseRadix fixed epsilon N a by simpa only [mul_comm] using hh')

/-- Paper: b:sp-iteration. One original scale threshold pays the
minimal affine support count in every original base simultaneously. -/
theorem eventually_original_grid_sizes {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ a,
      4 ≤ localBaseRadix fixed (localEpsilon fixed) N a ∧
      localBaseRadix fixed (localEpsilon fixed) N a ≤ localRadix fixed (localEpsilon fixed) N ∧
      localRadix fixed (localEpsilon fixed) N ≤ shape.base a * localBaseRadix fixed (localEpsilon fixed) N a ∧
      2 + shape.base a ≤ localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventual_local_radix_bounds fixed, eventually_localRadix_ge fixed (2 + localBaseCap shape)] with N hradix hQ
  intro a
  exact ⟨(hradix.2 a).2.2, localBaseRadix_le_selected fixed _ _ a,
    localBaseRadix_original_comparison fixed _ _ a,
    (Nat.add_le_add_left (localBaseCap_ge shape a) 2).trans hQ⟩

end GelfondSarnak.Local
