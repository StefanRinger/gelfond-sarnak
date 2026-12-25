module

public import GelfondSarnak.Local.OriginalUpperModel
public import GelfondSarnak.Local.UpperFutureIntervals
public import GelfondSarnak.Local.CubeInputScales

@[expose] public section

/-! # All numerical margins of the literal original upper model -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Filter TestGeometry

/-- The maximum of the original fixed finite direction schedule. -/
def originalUpperDirectionCap {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  (Finset.range (leafCount fixed)).sup (originalUpperDirections fixed)

/-- Paper: b:sp-iteration. Every actual stage is bounded before scale, weights and data are
supplied. -/
theorem originalUpperDirections_le_cap {shape : LocalShape} (fixed : LocalFixed shape)
    {n : ℕ} (hn : n < leafCount fixed) : originalUpperDirections fixed n ≤ originalUpperDirectionCap fixed :=
  Finset.le_sup (Finset.mem_range.2 hn)

/-- Paper: b:sp-iteration. Every actual original drawing interval fits all its complete cube faces
and the required stability margin. -/
theorem eventually_original_upper_intervals {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ n, n < leafCount fixed →
      (originalUpperDirections fixed n + 1) * originalUpperDrawLength fixed N n ≤ actualUpperLeafLength fixed N n ∧
      localRadix fixed (localEpsilon fixed) N ^ 6 * originalUpperDrawLength fixed N n ≤ actualUpperLeafLength fixed N n := by
  filter_upwards [eventually_actual_leaf_cube_budget fixed (originalUpperDirectionCap fixed)] with N hbudget
  intro n hn
  let e : Fin (leafCount fixed) := ⟨n,hn⟩
  let i := originalLeafNodeIndex fixed e
  have hi : (parameterTree fixed).processed.length < i.val + 1 := by dsimp [i,originalLeafNodeIndex]; omega
  have hh := hbudget i hi (originalUpperDirections fixed n) (originalUpperDirections_le_cap fixed hn)
  simpa only [i, e, originalLeafNodeIndex, originalNodeDrawLength, originalNodeInputLength,
    if_neg (by omega : ¬ (parameterTree fixed).processed.length + n + 1 ≤ (parameterTree fixed).processed.length),
    Nat.add_sub_cancel_left, originalUpperDrawLength] using hh

/-- Paper: b:sp-iteration. The second radix floor loses at most its own original base factor. -/
theorem original_radix_comparison {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (a : Fin shape.baseCount) :
    localRadix fixed epsilon N ≤ shape.base a * localBaseRadix fixed epsilon N a := by
  have hQ : 1 ≤ selectedRadix (shape.base fixed.reference.2.1) N epsilon :=
    one_le_pow₀ (by have := shape.base_ge_two fixed.reference.2.1; omega)
  have hh := (radix_power_bounds (shape.base_ge_two a) hQ).1
  have hqa : (0 : ℝ) < shape.base a := by exact_mod_cast (show 0 < shape.base a by have := shape.base_ge_two a; omega)
  have hmul := (div_le_iff₀ hqa).1 hh
  rw [localRadix_eq_selected, localBaseRadix_eq_repeated]
  unfold repeatedRadix
  exact_mod_cast (show (selectedRadix (shape.base fixed.reference.2.1) N epsilon : ℝ) ≤
    (shape.base a : ℝ) * ((shape.base a ^ radixExponent (shape.base a)
      (selectedRadix (shape.base fixed.reference.2.1) N epsilon) : ℕ) : ℝ) by nlinarith)

/-- Paper: b:sp-upperdraw, b:sp-iteration. At one original threshold the common radix dominates
every actual derivative monomial count and every original base constant. -/
theorem eventually_original_upper_size {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ a : Fin shape.baseCount,
      2 * (leafCount fixed + 1 + shape.degree) ^ shape.degree + shape.base a ≤
        localRadix fixed (localEpsilon fixed) N := by
  let C : ℕ := 2 * (leafCount fixed + 1 + shape.degree) ^ shape.degree + Finset.univ.sup shape.base
  have hlarge := eventually_constant_le_rpow (power := localEpsilon fixed / 2)
    (div_pos (localEpsilon_pos fixed) (by norm_num)) (C : ℝ)
  filter_upwards [hlarge, eventual_local_radix_bounds fixed] with N hlarge hradix
  have hQlower : N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) :=
    (hradix.2 fixed.reference.2.1).1.trans
      (by exact_mod_cast localBaseRadix_le_selected fixed _ _ fixed.reference.2.1)
  have hCQ : C ≤ localRadix fixed (localEpsilon fixed) N := by exact_mod_cast hlarge.trans hQlower
  intro a
  exact (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ a)) _).trans hCQ

/-- Paper: b:sp-upperdraw, b:sp-iteration. The true remaining interval radius is the next leaf
radius, independently of all earlier uniform variables. -/
theorem originalUpperModel_future {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (n : ℕ) (hn : n < leafCount fixed)
    (u : Probability.History (originalUpperModel fixed hs grid weights datum x hQ).UniformPool n)
    (j : Fin (leafCount fixed + 1))
    (hactive : (((originalUpperModel fixed hs grid weights datum x hQ).state n u).fix
      ((originalUpperModel fixed hs grid weights datum x hQ).current n) 0).coefficient j ≠ 0) :
    ((originalUpperModel fixed hs grid weights datum x hQ).length j : ℝ) ≤
      (originalUpperModel fixed hs grid weights datum x hQ).futureRadius n := by
  apply upper_future_interval_bound shape.degree_pos (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega)
    (originalUpperCurrent fixed) (fun i hi => by rw [originalUpperCurrent_eq fixed i hi]; rfl)
    (fun n (y : UpperUniformPool (originalUpperPoolLength fixed N)) => ((y (originalUpperCurrent fixed n)).val : ℤ))
    (originalUpperState fixed hs grid datum x) (originalUpperPoolLength fixed N) ?_ ?_ n hn u j hactive
  · simp only [originalUpperPoolLength, Fin.cases_zero, localInnerLength, leafExponent_terminal]
  · intro e
    rfl

end GelfondSarnak.Local
