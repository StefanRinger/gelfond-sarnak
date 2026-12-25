module

public import GelfondSarnak.Local.WindowCounts

@[expose] public section

/-! # The original radices and interval lengths pay every lower budget -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter TestGeometry

/-- A fixed comparison constant for all original bases. -/
def localBaseCap (shape : LocalShape) : ℕ := max 1 (Finset.univ.sup shape.base)

theorem localBaseCap_ge_one (shape : LocalShape) : 1 ≤ localBaseCap shape := le_max_left _ _

theorem localBaseCap_ge (shape : LocalShape) (a : Fin shape.baseCount) :
    shape.base a ≤ localBaseCap shape :=
  (Finset.le_sup (f := shape.base) (Finset.mem_univ a)).trans (le_max_right _ _)

/-- Paper: b:local-window. The literal second floor compares every
original grid to the selected grid by its fixed original base. -/
theorem localBaseRadix_comparison {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    (localRadix fixed epsilon N : ℝ) ≤
      (localBaseCap shape : ℝ) * (localBaseRadix fixed epsilon N a : ℝ) := by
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
  have hcap : (shape.base a : ℝ) ≤ localBaseCap shape := by exact_mod_cast localBaseCap_ge shape a
  apply hh'.trans
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (localBaseRadix fixed epsilon N a))

/-- Paper: b:local-window. Any fixed structural integer threshold is
eventually below the original selected radix. -/
theorem eventually_localRadix_ge {shape : LocalShape} (fixed : LocalFixed shape) (bound : ℕ) :
    ∀ᶠ N : ℝ in atTop, bound ≤ localRadix fixed (localEpsilon fixed) N := by
  have hpow : 0 < localEpsilon fixed / 2 := div_pos (localEpsilon_pos fixed) (by norm_num)
  filter_upwards [eventual_local_radix_bounds fixed, eventually_constant_le_rpow hpow (bound : ℝ)] with N hradix hb
  have hh := hb.trans (hradix.2 fixed.reference.2.1).1
  exact (by exact_mod_cast hh : bound ≤ localBaseRadix fixed (localEpsilon fixed) N fixed.reference.2.1).trans
    (localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)

/-- Paper: lower elimination in b:local-window. The concrete choice
W=Q^100 fits the unchanged inner length Q^300, including neutral padding. -/
theorem lower_standard_lengths {Q A : ℕ} (hQ : 1 ≤ Q) (hA : A + 2 ≤ Q) :
    (Q : ℝ) ^ (100 : ℝ) ≤ ((Q ^ 100 : ℕ) : ℝ) ∧
      Q ^ 6 * Q ^ 100 ≤ Q ^ 300 ∧ (A + 2) * Q ^ 100 ≤ Q ^ 300 := by
  constructor
  · norm_cast
  constructor
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hQ (by omega)
  · calc
      (A + 2) * Q ^ 100 ≤ Q * Q ^ 100 := Nat.mul_le_mul_right _ hA
      _ = Q ^ 101 := by rw [pow_succ Q 100]; exact Nat.mul_comm _ _
      _ ≤ Q ^ 300 := Nat.pow_le_pow_right hQ (by omega)

/-- Paper: lower elimination in b:local-window. All lower interval
budgets hold simultaneously for every copy count below the fixed cap. -/
theorem eventually_original_lower_lengths {shape : LocalShape} (fixed : LocalFixed shape) (A : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      let Q := localRadix fixed (localEpsilon fixed) N
      (Q : ℝ) ^ (100 : ℝ) ≤ ((Q ^ 100 : ℕ) : ℝ) ∧
        Q ^ 6 * Q ^ 100 ≤ localInnerLength fixed (localEpsilon fixed) N ∧
        ∀ a ≤ A, (a + 2) * Q ^ 100 ≤ localInnerLength fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_localRadix_ge fixed (A + 2)] with N hQ
  have hh := lower_standard_lengths (by omega : 1 ≤ localRadix fixed (localEpsilon fixed) N) hQ
  exact ⟨hh.1, hh.2.1, fun a ha => (Nat.mul_le_mul_right _ (by omega : a + 2 ≤ A + 2)).trans hh.2.2⟩

end GelfondSarnak.Local
