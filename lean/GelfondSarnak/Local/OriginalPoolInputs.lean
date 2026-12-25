module

public import GelfondSarnak.Local.OriginalWindowOwners
public import GelfondSarnak.Local.OriginalSample
public import GelfondSarnak.Parameters.InputCausality

@[expose] public section

/-! # The upper uniform pool contains exactly t and the original leaves -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

abbrev OriginalUpperPoolIndex {shape : LocalShape} (fixed : LocalFixed shape) := Fin (leafCount fixed + 1)

/-- Index zero is the untouched inner variable; subsequent indices are the original leaves. -/
def originalUpperPoolLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :
    OriginalUpperPoolIndex fixed → ℕ :=
  Fin.cases (localInnerLength fixed (localEpsilon fixed) N) (fun e => actualUpperLeafLength fixed N e.val)

/-- Paper: b:window-tree. Creation order splits exactly into processed internal nodes and final
leaves. -/
theorem original_tree_length_split {shape : LocalShape} (fixed : LocalFixed shape) :
    (parameterTree fixed).created.length = (parameterTree fixed).processed.length + leafCount fixed := by
  have hh := congrArg List.length (parameterTree_queue_partition fixed)
  simpa only [List.length_append, List.length_map, leafCount] using hh.symm

/-- Replace only original leaf coordinates by the pool, retaining root
and every internal coordinate from the original sample. -/
def originalPoolInput {shape : LocalShape} (fixed : LocalFixed shape) (x : ℕ → ℤ)
    (z : OriginalUpperPoolIndex fixed → ℤ) (j : ℕ) : ℤ :=
  if h : (parameterTree fixed).processed.length < j ∧ j ≤ (parameterTree fixed).created.length then
    z ⟨j - (parameterTree fixed).processed.length, by
      have hh := original_tree_length_split fixed
      omega⟩
  else x j

/-- Paper: b:sp-formal, b:sp-iteration. The root and internal inputs do not depend on the
upper pool. -/
theorem originalPoolInput_internal {shape : LocalShape} (fixed : LocalFixed shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) {j : ℕ}
    (hj : j ≤ (parameterTree fixed).processed.length) : originalPoolInput fixed x z j = x j := by
  simp only [originalPoolInput, dif_neg (by omega : ¬ ((parameterTree fixed).processed.length < j ∧ j ≤ (parameterTree fixed).created.length))]

/-- Paper: b:sp-formal, b:sp-iteration. Every original leaf reads its own exact pool coordinate. -/
theorem originalPoolInput_leaf {shape : LocalShape} (fixed : LocalFixed shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) (e : Fin (leafCount fixed)) :
    originalPoolInput fixed x z ((parameterTree fixed).processed.length + e.val + 1) = z e.succ := by
  have hlen := original_tree_length_split fixed
  rw [originalPoolInput, dif_pos (by have := e.isLt; omega)]
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

/-- Paper: b:sp-step, b:sp-iteration. The entire actual step recursion
is independent of the supplied t and leaf pool, at every prefix length. -/
theorem actualTreeSteps_pool {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) (length : ℕ) :
    actualTreeSteps fixed hs grid datum (originalPoolInput fixed x z) length =
      actualTreeSteps fixed hs grid datum x length :=
  actualTreeSteps_internal_input_congr fixed hs grid datum _ _ length
    (fun j hj => originalPoolInput_internal fixed x z hj.le)

/-- Paper: b:sp-step, b:sp-iteration. Every actual incoming multiplier
is also unchanged by the entire original upper pool. -/
theorem actualTreeMultiplier_pool {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) (i : Fin (parameterTree fixed).created.length) :
    actualTreeMultiplier fixed hs grid datum (originalPoolInput fixed x z) i =
      actualTreeMultiplier fixed hs grid datum x i :=
  actualTreeMultiplier_internal_input_congr fixed hs grid datum _ _ i
    (fun j hj => originalPoolInput_internal fixed x z hj.le)

/-- Paper: b:sp-aff, b:sp-iteration. Original internal bounds together
with the enlarged original leaf boxes imply the full original tree box. -/
theorem originalPoolInput_bounds {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (x : ℕ → ℤ) (hx : OriginalTreeInputBounds fixed N x)
    (z : OriginalUpperPoolIndex fixed → ℤ)
    (hz : ∀ e : Fin (leafCount fixed), |(z e.succ : ℝ)| ≤ 2 * (actualUpperLeafLength fixed N e.val : ℝ)) :
    OriginalTreeInputBounds fixed N (originalPoolInput fixed x z) := by
  refine ⟨?_, ?_⟩
  · rw [originalPoolInput_internal fixed x z (Nat.zero_le _)]
    exact hx.1
  · intro i
    by_cases hi : i.val + 1 ≤ (parameterTree fixed).processed.length
    · rw [originalPoolInput_internal fixed x z hi]
      exact hx.2 i
    · have hlen := original_tree_length_split fixed
      let e : Fin (leafCount fixed) := ⟨i.val - (parameterTree fixed).processed.length, by have := i.isLt; omega⟩
      have hid : i.val + 1 = (parameterTree fixed).processed.length + e.val + 1 := by dsimp [e]; omega
      rw [hid, originalPoolInput_leaf]
      have hh := hz e
      simpa only [originalNodeInputLength, if_neg hi, if_neg (by omega : ¬ (parameterTree fixed).processed.length + e.val + 1 ≤ (parameterTree fixed).processed.length), e] using hh

/-- Paper: b:sp-iteration. Every original finite pool sample
satisfies those enlarged leaf bounds without any additional hypothesis. -/
theorem originalUpperPool_leaf_bounds {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : (j : OriginalUpperPoolIndex fixed) → Fin (originalUpperPoolLength fixed N j)) (e : Fin (leafCount fixed)) :
    |((v e.succ).val : ℝ)| ≤
      2 * (actualUpperLeafLength fixed N e.val : ℝ) := by
  have hh := (v e.succ).isLt.le
  change (v e.succ).val ≤ actualUpperLeafLength fixed N e.val at hh
  have hhR : ((v e.succ).val : ℝ) ≤ actualUpperLeafLength fixed N e.val := by exact_mod_cast hh
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hY : (0 : ℝ) ≤ actualUpperLeafLength fixed N e.val := Nat.cast_nonneg _
  linarith

/-- Paper: b:sp-iteration. The original upper pool is nonempty at every scale. -/
theorem originalUpperPoolLength_pos {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (j : OriginalUpperPoolIndex fixed) : 0 < originalUpperPoolLength fixed N j := by
  refine Fin.cases ?_ (fun e => ?_) j
  · unfold originalUpperPoolLength localInnerLength
    simp only [Fin.cases_zero]
    unfold localRadix
    exact pow_pos (pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _) _
  · change 0 < actualUpperLeafLength fixed N e.val
    unfold actualUpperLeafLength localRadix
    exact pow_pos (pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _) _

end GelfondSarnak.Local
