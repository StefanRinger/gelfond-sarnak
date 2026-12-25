module

public import GelfondSarnak.Transfer.PolynomialMergedPositions
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Exact dependent enumeration of the actual merged phase

The dependent finite labels enumerate precisely the original class-position
image. The structural global data use the actual cardinalities, and every
digit weight is the original weight of its actual fiber. It asserts no analytic
estimate for the enumerated configurations.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:mb-class. The actual dependent labels after merging. -/
abbrev MergedEnumerationLabel (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount) (positions : GlobalPosition data) :=
  Σ c : Fin classCount, Fin (mergedClassPositionCount data classOf positions c)

/-- Paper: b:mb-class. Each new label is exactly one actual key,
and the inverse enumerates the key's genuine class-position membership. -/
def mergedEnumerationEquiv (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount) (positions : GlobalPosition data) :
    MergedEnumerationLabel data classOf positions ≃
      ↥(originalMergeKeys data classOf positions) where
  toFun := fun label => ⟨(label.1, mergedClassPosition data classOf positions label.1 label.2),
    (mem_mergedClassPositions_iff_key data classOf positions label.1 _).mp
      (mergedClassPosition_mem data classOf positions label.1 label.2)⟩
  invFun := fun key => ⟨key.val.1,
    (mergedClassPositionEnumeration data classOf positions key.val.1).symm
      ⟨key.val.2, (mem_mergedClassPositions_iff_key data classOf positions _ _).mpr key.property⟩⟩
  left_inv := by
    rintro ⟨c, j⟩
    dsimp only
    exact congrArg (Sigma.mk c)
      ((mergedClassPositionEnumeration data classOf positions c).symm_apply_apply j)
  right_inv := by
    rintro ⟨⟨c, n⟩, hkey⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val
        ((mergedClassPositionEnumeration data classOf positions c).apply_symm_apply
          ⟨n, (mem_mergedClassPositions_iff_key data classOf positions c n).mpr hkey⟩)

/-- Paper: b:mb-class. The equivalence reads the actual class and position. -/
theorem mergedEnumerationEquiv_val (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount) (positions : GlobalPosition data)
    (label : MergedEnumerationLabel data classOf positions) :
    (mergedEnumerationEquiv data classOf positions label).val =
      (label.1, mergedClassPosition data classOf positions label.1 label.2) := rfl

/-- Paper: b:mb-class, b:mb-blockidentity. Every product on the
actual key image is exactly the product over the dependent enumeration. -/
theorem prod_mergedEnumeration {M : Type*} [CommMonoid M]
    (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount) (positions : GlobalPosition data)
    (value : Fin classCount × ℕ → M) :
    (∏ label : MergedEnumerationLabel data classOf positions,
      value (label.1, mergedClassPosition data classOf positions label.1 label.2)) =
      ∏ key ∈ originalMergeKeys data classOf positions, value key := by
  calc
    _ = ∏ key : ↥(originalMergeKeys data classOf positions), value key.val :=
      Fintype.prod_equiv (mergedEnumerationEquiv data classOf positions) _ _ (by intro label; rfl)
    _ = _ := Finset.prod_coe_sort (originalMergeKeys data classOf positions) value

/-- Paper: b:mb-class, b:digital-estimate. Universal conditions on the
actual keys, including the common zero-extension guard, reindex exactly. -/
theorem mergedEnumeration_predicate_iff (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount) (positions : GlobalPosition data)
    (predicate : Fin classCount × ℕ → Prop) :
    (∀ key ∈ originalMergeKeys data classOf positions, predicate key) ↔
      ∀ label : MergedEnumerationLabel data classOf positions,
        predicate (label.1, mergedClassPosition data classOf positions label.1 label.2) := by
  let E := mergedEnumerationEquiv data classOf positions
  constructor
  · intro h label
    exact h (E label).val (E label).property
  · intro h key hkey
    let label := E.symm ⟨key, hkey⟩
    have heq : (label.1, mergedClassPosition data classOf positions label.1 label.2) = key :=
      congrArg Subtype.val (E.apply_symm_apply ⟨key, hkey⟩)
    rw [← heq]
    exact h label

/-- Paper: b:mb-class, b:digital-estimate. The merged structural data
have the prescribed fixed distinct class bases and the true position counts. -/
def mergedGlobalData (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) : GlobalData where
  bases := classBases
  positionCount := mergedClassPositionCount data classOf positions
  positionCount_pos := fun c =>
    Finset.card_pos.mpr (mergedClassPositions_nonempty data classOf hclass positions c)
  twistDegree := data.twistDegree
  twistDegree_pos := data.twistDegree_pos

/-- Paper: b:mb-class. The merged global positions are the exact
finite enumeration; no position is inserted to make a count positive. -/
def mergedGlobalPositions (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) :
    GlobalPosition (mergedGlobalData data classBases classOf hclass positions) :=
  mergedClassPosition data classOf positions

/-- Paper: b:mb-class, b:digital-estimate. The original scale-dependent
position cap gives the identical admissible cap after exact enumeration. -/
theorem mergedGlobalPositions_admissible (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    {N : ℕ} {epsilon : ℝ} (hpositions : GlobalPosition.admissible data positions N epsilon) :
    GlobalPosition.admissible (mergedGlobalData data classBases classOf hclass positions)
      (mergedGlobalPositions data classBases classOf hclass positions) N epsilon := by
  constructor
  · intro c
    exact mergedClassPosition_injective data classOf positions c
  · intro c j
    exact mergedClassPosition_bound data classOf positions hpositions.2 c j

/-- Paper: b:mb-class, b:mb-blockidentity. Each new label keeps
the entire original digit weight of its actual class-position fiber. -/
def mergedGlobalDigitWeight (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data)
    (c : Fin (mergedGlobalData data classBases classOf hclass positions).bases.count)
    (j : Fin ((mergedGlobalData data classBases classOf hclass positions).positionCount c)) : ℕ → ℝ :=
  mergedOriginalWeight data classOf positions frequency
    (c, mergedGlobalPositions data classBases classOf hclass positions c j)

/-- Paper: b:mb-blockidentity. Every enumerated weight keeps its zero convention. -/
theorem mergedGlobalDigitWeight_zero (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (c : Fin classBases.count)
    (j : Fin (mergedClassPositionCount data classOf positions c)) :
    mergedGlobalDigitWeight data classBases classOf hclass positions frequency c j 0 = 0 :=
  mergedOriginalWeight_zero data classOf positions frequency _

/-- Paper: b:digital-estimate, b:mb-blockidentity. The enumerated phase
is the same twist times the actual digit-weight product, with one common guard. -/
def mergedGlobalDigitPhase (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (input : ℝ → ℝ) (twist : Polynomial ℝ) (n : ℕ) : ℂ :=
  let merged := mergedGlobalData data classBases classOf hclass positions
  let position := mergedGlobalPositions data classBases classOf hclass positions
  if ∀ label : OriginalMergeLabel merged, nonnegativeArgument input (n + position label.1 label.2) then
    e (twist.eval (n : ℝ)) *
      ∏ label : OriginalMergeLabel merged,
        digitCharacter (merged.bases.base label.1)
          (mergedGlobalDigitWeight data classBases classOf hclass positions frequency label.1 label.2)
          (Int.floor (input ((n + position label.1 label.2 : ℕ) : ℝ))).toNat
  else 0

/-- Paper: b:mb-class, b:mb-blockidentity. Exact key enumeration
changes neither the merged product nor its common zero extension. -/
theorem mergedOriginalPhase_eq_mergedGlobalDigitPhase (data : GlobalData)
    (classBases : DistinctBases) (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (input : ℝ → ℝ) (twist : Polynomial ℝ) (n : ℕ) :
    mergedOriginalPhase data classOf classBases.base input positions frequency twist n =
      mergedGlobalDigitPhase data classBases classOf hclass positions frequency input twist n := by
  have hguard := mergedEnumeration_predicate_iff data classOf positions
    (fun key => nonnegativeArgument input (n + key.2))
  by_cases hgood : ∀ key ∈ originalMergeKeys data classOf positions,
      nonnegativeArgument input (n + key.2)
  · rw [mergedOriginalPhase, mergedGlobalDigitPhase, if_pos hgood,
      if_pos (show ∀ label : OriginalMergeLabel (mergedGlobalData data classBases classOf hclass positions),
        nonnegativeArgument input
          (n + mergedGlobalPositions data classBases classOf hclass positions label.1 label.2) from
        hguard.mp hgood)]
    congr 1
    exact (prod_mergedEnumeration data classOf positions (fun key =>
      digitCharacter (classBases.base key.1) (mergedOriginalWeight data classOf positions frequency key)
        (Int.floor (input ((n + key.2 : ℕ) : ℝ))).toNat)).symm
  · rw [mergedOriginalPhase, mergedGlobalDigitPhase, if_neg hgood,
      if_neg (show ¬ ∀ label : OriginalMergeLabel (mergedGlobalData data classBases classOf hclass positions),
        nonnegativeArgument input
          (n + mergedGlobalPositions data classBases classOf hclass positions label.1 label.2) from
        fun h => hgood (hguard.mpr h))]

/-- Paper: b:mb-class, b:mb-blockidentity, b:digital-estimate. The original
scalar phase equals the actual enumerated digit-weight phase on its true
global data. Only common-radix identities are assumed, with no analytic input. -/
theorem globalPhase_eq_mergedGlobalDigitPhase (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (blockLength : Fin data.bases.count → ℕ)
    (hblock : ∀ a, 1 ≤ blockLength a)
    (hradix : ∀ a, classBases.base (classOf a) = data.bases.base a ^ blockLength a)
    (input : ℝ → ℝ) (twist : Polynomial ℝ) (n : ℕ) :
    globalPhase data input positions frequency twist n =
      mergedGlobalDigitPhase data classBases classOf hclass positions frequency input twist n := by
  exact (globalPhase_eq_mergedOriginalPhase data classOf classBases.base blockLength hblock hradix
    input positions frequency twist n).trans
      (mergedOriginalPhase_eq_mergedGlobalDigitPhase data classBases classOf hclass
        positions frequency input twist n)

end GelfondSarnak.Transfer
