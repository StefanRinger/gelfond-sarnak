module

public import GelfondSarnak.Local.OriginalPoolState
public import GelfondSarnak.Local.UpperPool

@[expose] public section

/-! # Exact exchange of original leaf coordinates with the upper uniform pool -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- A leaf's original coordinate in the root-and-created-node sample. -/
def originalLeafInputIndex {shape : LocalShape} (fixed : LocalFixed shape)
    (e : Fin (leafCount fixed)) : OriginalInputIndex fixed := (originalLeafNodeIndex fixed e).succ

/-- Paper: b:sp-iteration. A leaf has precisely the same original
interval in the full tree sample and in the upper pool. -/
theorem original_leaf_input_length {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (e : Fin (leafCount fixed)) :
    originalInputLength fixed N (originalLeafInputIndex fixed e) =
      originalUpperPoolLength fixed N e.succ := by
  rw [originalLeafInputIndex, originalInputLength_succ]
  have hnot : ¬ (originalLeafNodeIndex fixed e).val + 1 ≤ (parameterTree fixed).processed.length := by
    simp only [originalLeafNodeIndex]
    omega
  rw [originalNodeInputLength, if_neg hnot]
  simp only [originalLeafNodeIndex, Nat.add_sub_cancel_left, originalUpperPoolLength, Fin.cases_succ]

/-- The unique leaf index corresponding to an original coordinate after the internal prefix. -/
def originalLeafForInput {shape : LocalShape} (fixed : LocalFixed shape)
    (k : OriginalInputIndex fixed) (h : (parameterTree fixed).processed.length < k.val) :
    Fin (leafCount fixed) :=
  ⟨k.val - (parameterTree fixed).processed.length - 1, by
    have hk := k.isLt
    have hlen := original_tree_length_split fixed
    omega⟩

/-- Paper: b:sp-iteration. Recovering a leaf from its original
coordinate is exact, with the original creation numbering. -/
theorem originalLeafInputIndex_recover {shape : LocalShape} (fixed : LocalFixed shape)
    (k : OriginalInputIndex fixed) (h : (parameterTree fixed).processed.length < k.val) :
    originalLeafInputIndex fixed (originalLeafForInput fixed k h) = k := by
  apply Fin.ext
  simp only [originalLeafInputIndex, originalLeafNodeIndex, originalLeafForInput, Fin.val_succ]
  omega

/-- Replace every leaf by the corresponding original upper-pool value. -/
def originalReplaceLeaves {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N)
    (z : UpperUniformPool (originalUpperPoolLength fixed N)) : OriginalTreeSample fixed N := fun k =>
  if h : (parameterTree fixed).processed.length < k.val then
    ⟨(z (originalLeafForInput fixed k h).succ).val, by
      have heq := original_leaf_input_length fixed N (originalLeafForInput fixed k h)
      rw [originalLeafInputIndex_recover] at heq
      rw [heq]
      exact (z (originalLeafForInput fixed k h).succ).isLt⟩
  else v k

/-- Paper: b:sp-iteration. Exchanging leaves preserves every
original root and internal input exactly. -/
theorem originalReplaceLeaves_internal {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (z : UpperUniformPool (originalUpperPoolLength fixed N))
    (k : OriginalInputIndex fixed) (hk : k.val ≤ (parameterTree fixed).processed.length) :
    originalReplaceLeaves fixed N v z k = v k := by
  simp only [originalReplaceLeaves, dif_neg (not_lt.mpr hk)]

/-- Paper: b:sp-iteration. Each replaced leaf reads its actual
original upper-pool coordinate without a shift or renormalization. -/
theorem originalReplaceLeaves_leaf {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (z : UpperUniformPool (originalUpperPoolLength fixed N))
    (e : Fin (leafCount fixed)) :
    (originalReplaceLeaves fixed N v z (originalLeafInputIndex fixed e)).val = (z e.succ).val := by
  have h : (parameterTree fixed).processed.length < (originalLeafInputIndex fixed e).val := by
    simp only [originalLeafInputIndex, originalLeafNodeIndex, Fin.val_succ]
    omega
  have he : originalLeafForInput fixed (originalLeafInputIndex fixed e) h = e := by
    apply Fin.ext
    simp only [originalLeafForInput, originalLeafInputIndex, originalLeafNodeIndex, Fin.val_succ]
    omega
  simp only [originalReplaceLeaves, dif_pos h]
  exact congrArg (fun e : Fin (leafCount fixed) => (z e.succ).val) he

/-- Put the original leaf inputs into the corresponding upper-pool
coordinates, retaining the pool's independent inner variable. -/
def originalReadLeaves {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N)
    (z : UpperUniformPool (originalUpperPoolLength fixed N)) :
    UpperUniformPool (originalUpperPoolLength fixed N) :=
  Fin.cases (z 0) (fun e => ⟨(v (originalLeafInputIndex fixed e)).val, by
    rw [← original_leaf_input_length]
    exact (v (originalLeafInputIndex fixed e)).isLt⟩)

/-- Exchange the two independent copies of every original leaf coordinate. -/
def originalLeafExchange {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (p : OriginalTreeSample fixed N × UpperUniformPool (originalUpperPoolLength fixed N)) :=
  (originalReplaceLeaves fixed N p.1 p.2, originalReadLeaves fixed N p.1 p.2)

/-- Paper: b:sp-iteration. The complete leaf exchange is an
involution on the exact original finite samples. -/
theorem originalLeafExchange_involutive {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :
    Function.Involutive (originalLeafExchange fixed N) := by
  intro p
  apply Prod.ext
  · funext k
    apply Fin.ext
    by_cases hk : k.val ≤ (parameterTree fixed).processed.length
    · simp only [originalLeafExchange, originalReplaceLeaves_internal fixed N _ _ k hk]
    · have hlt : (parameterTree fixed).processed.length < k.val := by omega
      let e := originalLeafForInput fixed k hlt
      have heq : originalLeafInputIndex fixed e = k := originalLeafInputIndex_recover fixed k hlt
      rw [← heq]
      change (originalReplaceLeaves fixed N _ _ (originalLeafInputIndex fixed e)).val = _
      rw [originalReplaceLeaves_leaf]
      simp only [originalLeafExchange, originalReadLeaves, Fin.cases_succ]
  · funext j
    refine Fin.cases ?_ (fun e => ?_) j
    · rfl
    · apply Fin.ext
      change (originalReplaceLeaves fixed N p.1 p.2 (originalLeafInputIndex fixed e)).val = _
      exact originalReplaceLeaves_leaf fixed N p.1 p.2 e

/-- The exact finite equivalence implementing all original leaf exchanges. -/
def originalLeafExchangeEquiv {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :
    (OriginalTreeSample fixed N × UpperUniformPool (originalUpperPoolLength fixed N)) ≃
      (OriginalTreeSample fixed N × UpperUniformPool (originalUpperPoolLength fixed N)) :=
  (originalLeafExchange_involutive fixed N).toPerm

end GelfondSarnak.Local
