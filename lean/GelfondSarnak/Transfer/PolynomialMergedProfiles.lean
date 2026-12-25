module

public import GelfondSarnak.Transfer.PolynomialMergedEnumeration

@[expose] public section

/-! # Fixed finite structural profiles for the actual merged configurations

The profile family depends only on the original structural data and the
number of fixed class bases. The original positions select a member of this
family. At that member the profile data are definitionally the actual merged
data. The finite family of profile/reference labels is likewise fixed before
the positions, while each selected reference is an existing actual key.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. A finite
profile family fixed before the original positions are chosen. -/
abbrev MergedProfileFamily (data : GlobalData) (classCount : ℕ) :=
  ↥(mergedCountProfiles data classCount)

/-- Paper: b:mb-class. Each count in an allowed profile is positive. -/
theorem mergedProfileFamily_positive (data : GlobalData) (classCount : ℕ)
    (profile : MergedProfileFamily data classCount) (c : Fin classCount) :
    1 ≤ (profile.val c).val :=
  (Finset.mem_filter.mp profile.property).2 c

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. The profile
family has a bound depending only on the original structural data. -/
theorem mergedProfileFamily_card_le (data : GlobalData) (classCount : ℕ) :
    Fintype.card (MergedProfileFamily data classCount) ≤
      (Fintype.card (OriginalMergeLabel data) + 1) ^ classCount := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : MergedProfileFamily data classCount →
      (Fin classCount → Fin (Fintype.card (OriginalMergeLabel data) + 1)))
    Subtype.val_injective
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

/-- Paper: b:mb-class, b:digital-estimate. Structural data attached to
a profile, with the fixed class bases and the original twist degree. -/
def mergedProfileGlobalData (data : GlobalData) (classBases : DistinctBases)
    (profile : MergedProfileFamily data classBases.count) : GlobalData where
  bases := classBases
  positionCount := fun c => (profile.val c).val
  positionCount_pos := mergedProfileFamily_positive data classBases.count profile
  twistDegree := data.twistDegree
  twistDegree_pos := data.twistDegree_pos

/-- Paper: b:mb-class. Actual original positions select a positive
member of the fixed finite family; there are no added positions. -/
def actualMergedProfile (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) :
    MergedProfileFamily data classCount :=
  ⟨mergedCountProfile data classOf positions,
    mergedCountProfile_mem data classOf hclass positions⟩

/-- Paper: b:mb-class. The selected profile records exactly the
actual cardinality of every class-position set. -/
theorem actualMergedProfile_count (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (c : Fin classCount) :
    ((actualMergedProfile data classOf hclass positions).val c).val =
      mergedClassPositionCount data classOf positions c := rfl

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. At the actual
profile, the fixed-family structural data are exactly the merged data. -/
theorem mergedProfileGlobalData_actual (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) :
    mergedProfileGlobalData data classBases (actualMergedProfile data classOf hclass positions) =
      mergedGlobalData data classBases classOf hclass positions := rfl

/-- Paper: b:mb-class. The label count of each profile is its
sum of classwise position counts. -/
theorem mergedProfileGlobalData_label_card (data : GlobalData) (classBases : DistinctBases)
    (profile : MergedProfileFamily data classBases.count) :
    Fintype.card (OriginalMergeLabel (mergedProfileGlobalData data classBases profile)) =
      ∑ c : Fin classBases.count, (profile.val c).val := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rfl

/-- Paper: b:mb-class. At the actual profile, the label count
is exactly the cardinality of the actual original key image. -/
theorem actualMergedProfile_label_card (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) :
    Fintype.card (OriginalMergeLabel (mergedProfileGlobalData data classBases
      (actualMergedProfile data classOf hclass positions))) =
      (originalMergeKeys data classOf positions).card := by
  rw [Fintype.card_sigma, ← Fintype.card_coe,
    ← Fintype.card_congr (mergedEnumerationEquiv data classOf positions), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rfl

/-- Paper: b:mb-class. The actual merged label count never
exceeds the original label count. -/
theorem actualMergedProfile_label_card_le (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) :
    Fintype.card (OriginalMergeLabel (mergedProfileGlobalData data classBases
      (actualMergedProfile data classOf hclass positions))) ≤
      Fintype.card (OriginalMergeLabel data) := by
  rw [actualMergedProfile_label_card]
  exact originalMergeKeys_card_le data classOf positions

/-- Paper: b:glob-coefficient-uniformity, b:digital-estimate. Both
the profile and an existing reference label vary in one fixed finite family. -/
abbrev MergedProfileReference (data : GlobalData) (classBases : DistinctBases) :=
  Σ profile : MergedProfileFamily data classBases.count,
    OriginalMergeLabel (mergedProfileGlobalData data classBases profile)

/-- Paper: b:glob-coefficient-uniformity. The full fixed family
of profiles and reference labels has the exact finite cardinality below. -/
theorem mergedProfileReference_card (data : GlobalData) (classBases : DistinctBases) :
    Fintype.card (MergedProfileReference data classBases) =
      ∑ profile : MergedProfileFamily data classBases.count,
        ∑ c : Fin classBases.count, (profile.val c).val := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro profile _
  exact mergedProfileGlobalData_label_card data classBases profile

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. An actual
key selects its genuine reference label in the fixed profile family. -/
def actualMergedProfileReference (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (key : ↥(originalMergeKeys data classOf positions)) :
    MergedProfileReference data classBases :=
  ⟨actualMergedProfile data classOf hclass positions,
    (mergedEnumerationEquiv data classOf positions).symm key⟩

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. The selected
profile/reference label still reads exactly the given actual key. -/
theorem actualMergedProfileReference_key (data : GlobalData) (classBases : DistinctBases)
    (classOf : Fin data.bases.count → Fin classBases.count)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data)
    (key : ↥(originalMergeKeys data classOf positions)) :
    let reference := actualMergedProfileReference data classBases classOf hclass positions key
    (reference.2.1, mergedClassPosition data classOf positions reference.2.1 reference.2.2) =
      key.val := by
  exact congrArg Subtype.val
    ((mergedEnumerationEquiv data classOf positions).apply_symm_apply key)

end GelfondSarnak.Transfer
