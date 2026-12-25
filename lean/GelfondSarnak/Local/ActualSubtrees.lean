module

public import GelfondSarnak.Local.SubtreeFrontier
public import GelfondSarnak.Local.TreeFormalReturns

@[expose] public section

/-! # Exact subtree values for the original selected parameter tree -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The original integer translation, using the final selected steps and
the unchanged root coefficient one. -/
def actualTreeTranslation {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) : ℤ :=
  x 0 + ∑ i : Fin (parameterTree fixed).created.length,
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) * x (i.val + 1)

/-- The actual selected multiplier and original integer input at every node. -/
def actualSubtreeValue {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) : ℤ :=
  subtreeValue (fun j => (treeNode fixed j).parent)
    (fun j => (actualTreeMultiplier fixed hs grid datum x j : ℤ)) (fun j => x (j.val + 1)) i

/-- The original integer argument with precisely one subtree displacement removed. -/
def actualSubtreeOrigin {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) : ℤ :=
  actualTreeTranslation fixed hs grid datum x -
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
      actualSubtreeValue fixed hs grid datum x i

/-- Positive creation identifiers recover actual subtree values; other
identifiers have value zero. This total form can be read by stored lists. -/
def actualSubtreeAt {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (j : ℕ) : ℤ :=
  if h : 1 ≤ j ∧ j ≤ (parameterTree fixed).created.length then
    actualSubtreeValue fixed hs grid datum x ⟨j - 1, by omega⟩ else 0

/-- Exact agreement between finite node indices and positive creation identifiers. -/
theorem actualSubtreeAt_creation {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) :
    actualSubtreeAt fixed hs grid datum x (i.val + 1) = actualSubtreeValue fixed hs grid datum x i := by
  rw [actualSubtreeAt, dif_pos (show 1 ≤ i.val + 1 ∧ i.val + 1 ≤ (parameterTree fixed).created.length by omega)]
  rfl

/-- Paper: b:sp-subs, b:sp-aff. The exact integer recurrence is
instantiated with the original selected steps and original tree parents. -/
theorem actualSubtreeValue_eq {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) :
    actualSubtreeValue fixed hs grid datum x i = x (i.val + 1) +
      ∑ j : Fin (parameterTree fixed).created.length, if (treeNode fixed j).parent = i.val + 1 then
        (actualTreeMultiplier fixed hs grid datum x j : ℤ) * actualSubtreeValue fixed hs grid datum x j else 0 :=
  subtreeValue_eq _ (treeCausalPlan fixed hs).parent_le _ _ i

/-- Paper: b:sp-subs, b:sp-aff. The actual original translation equals
every processed prefix and its remaining subtree frontier exactly. -/
theorem actualTreeTranslation_frontier {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (k : ℕ) :
    actualTreeTranslation fixed hs grid datum x =
      (x 0 + ∑ i : Fin (parameterTree fixed).created.length, if i.val < k then
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) * x (i.val + 1) else 0) +
      ∑ i : Fin (parameterTree fixed).created.length, if k ≤ i.val ∧ (treeNode fixed i).parent ≤ k then
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
          actualSubtreeValue fixed hs grid datum x i else 0 := by
  apply subtree_frontier_translation (x 0) _ (treeCausalPlan fixed hs).parent_le
    _ (fun j => (actualTreeMultiplier fixed hs grid datum x j : ℤ)) _
  intro i j hj
  change (treeNode fixed j).parent = i.val + 1 at hj
  have h := actualTreeSteps_final_parent_child fixed hs grid datum x j
  rw [hj] at h
  exact_mod_cast h

/-- Paper: b:sp-aff. Every actual child origin has precisely the
parent shift by its original input and sibling subtrees. -/
theorem actualSubtreeOrigin_child {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (u v : Fin (parameterTree fixed).created.length) (hv : (treeNode fixed v).parent = u.val + 1) :
    actualSubtreeOrigin fixed hs grid datum x v = actualSubtreeOrigin fixed hs grid datum x u +
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (u.val + 1) : ℤ) *
        (x (u.val + 1) + ∑ j ∈ Finset.univ.erase v, if (treeNode fixed j).parent = u.val + 1 then
          (actualTreeMultiplier fixed hs grid datum x j : ℤ) * actualSubtreeValue fixed hs grid datum x j else 0) := by
  apply subtreeOrigin_child _ _ _ (treeCausalPlan fixed hs).parent_le _ _ u v hv
  have h := actualTreeSteps_final_parent_child fixed hs grid datum x v
  rw [hv] at h
  exact_mod_cast h

end GelfondSarnak.Local
