module

public import GelfondSarnak.Transfer.PolynomialMergedPhase
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Exact enumeration of the actual class-position sets

The position set in one class is the image of its original labels. Its
enumeration is injective and introduces no additional position. The finite
set of possible cardinality profiles is fixed before the original positions. The analytic estimate
for the enumerated configurations is not an input to, or a conclusion of, this file.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:mb-class. Exactly the positions occurring in one class. -/
def mergedClassPositions {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) : Finset ℕ :=
  (Finset.univ.filter (fun label : OriginalMergeLabel data => classOf label.1 = c)).image
    (fun label => positions label.1 label.2)

/-- Paper: b:mb-class. Membership retains an actual original witness. -/
theorem mem_mergedClassPositions_iff {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) (n : ℕ) :
    n ∈ mergedClassPositions data classOf positions c ↔
      ∃ label : OriginalMergeLabel data, classOf label.1 = c ∧
        positions label.1 label.2 = n := by
  constructor
  · intro hn
    obtain ⟨label, hlabel, hposition⟩ := Finset.mem_image.mp hn
    exact ⟨label, (Finset.mem_filter.mp hlabel).2, hposition⟩
  · rintro ⟨label, hclass, hposition⟩
    exact Finset.mem_image.mpr
      ⟨label, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclass⟩, hposition⟩

/-- Paper: b:mb-class. The classwise sets are the fibers of the
already verified actual class-position image. -/
theorem mem_mergedClassPositions_iff_key {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) (n : ℕ) :
    n ∈ mergedClassPositions data classOf positions c ↔
      (c, n) ∈ originalMergeKeys data classOf positions := by
  rw [mem_mergedClassPositions_iff, mem_originalMergeKeys_iff]
  constructor
  · rintro ⟨label, hclass, hposition⟩
    exact ⟨label, Prod.ext hclass hposition⟩
  · rintro ⟨label, hkey⟩
    exact ⟨label, congrArg Prod.fst hkey, congrArg Prod.snd hkey⟩

/-- Paper: b:mb-class. Every represented class has a positive
actual position count, without adding a dummy position. -/
theorem mergedClassPositions_nonempty {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (hclass : Function.Surjective classOf)
    (positions : GlobalPosition data) (c : Class) :
    (mergedClassPositions data classOf positions c).Nonempty := by
  obtain ⟨a, ha⟩ := hclass c
  let j : Fin (data.positionCount a) := ⟨0, by have := data.positionCount_pos a; omega⟩
  refine ⟨positions a j, (mem_mergedClassPositions_iff data classOf positions c _).mpr ?_⟩
  exact ⟨⟨a, j⟩, ha, rfl⟩

/-- Paper: b:mb-class. All actual counts lie in one fixed finite
range depending only on the original numbers of positions. -/
theorem mergedClassPositions_card_le {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) :
    (mergedClassPositions data classOf positions c).card ≤
      Fintype.card (OriginalMergeLabel data) := by
  exact (Finset.card_image_le).trans
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ))

/-- Paper: b:mb-class. The true cardinality is used as the new
dependent finite index size. -/
def mergedClassPositionCount {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) : ℕ :=
  (mergedClassPositions data classOf positions c).card

/-- Paper: b:mb-class. The canonical finite enumeration preserves
the actual position set exactly. -/
def mergedClassPositionEnumeration {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) :
    Fin (mergedClassPositionCount data classOf positions c) ≃
      ↥(mergedClassPositions data classOf positions c) :=
  (mergedClassPositions data classOf positions c).equivFin.symm

/-- Paper: b:mb-class. The enumerated natural position. -/
def mergedClassPosition {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) (j : Fin (mergedClassPositionCount data classOf positions c)) : ℕ :=
  (mergedClassPositionEnumeration data classOf positions c j).val

/-- Paper: b:mb-class. Every enumerated position has an original witness. -/
theorem mergedClassPosition_mem {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) (j : Fin (mergedClassPositionCount data classOf positions c)) :
    mergedClassPosition data classOf positions c j ∈
      mergedClassPositions data classOf positions c :=
  (mergedClassPositionEnumeration data classOf positions c j).property

/-- Paper: b:mb-class. Distinct new labels have distinct actual positions. -/
theorem mergedClassPosition_injective {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) : Function.Injective (mergedClassPosition data classOf positions c) := by
  intro i j hij
  apply (mergedClassPositionEnumeration data classOf positions c).injective
  exact Subtype.ext hij

/-- Paper: b:mb-class. No position from the original class is lost. -/
theorem mergedClassPosition_surjective {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (c : Class) (n : ℕ) (hn : n ∈ mergedClassPositions data classOf positions c) :
    ∃ j, mergedClassPosition data classOf positions c j = n := by
  refine ⟨(mergedClassPositionEnumeration data classOf positions c).symm ⟨n, hn⟩, ?_⟩
  simp only [mergedClassPosition, Equiv.apply_symm_apply]

/-- Paper: b:mb-class, b:digital-estimate. Enumeration preserves the exact
original position bound, including a scale-dependent bound. -/
theorem mergedClassPosition_bound {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    {bound : ℝ} (hbound : ∀ a j, (positions a j : ℝ) ≤ bound)
    (c : Class) (j : Fin (mergedClassPositionCount data classOf positions c)) :
    (mergedClassPosition data classOf positions c j : ℝ) ≤ bound := by
  obtain ⟨label, _, hposition⟩ :=
    (mem_mergedClassPositions_iff data classOf positions c _).mp
      (mergedClassPosition_mem data classOf positions c j)
  rw [← hposition]
  exact hbound label.1 label.2

/-- Paper: b:mb-class, b:sp-trans. The common zero extension is
unchanged by enumerating the actual classwise position sets. -/
theorem mergedClassPosition_nonnegative_iff {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (input : ℝ → ℝ) (n : ℕ) :
    (∀ a j, nonnegativeArgument input (n + positions a j)) ↔
      ∀ c j, nonnegativeArgument input
        (n + mergedClassPosition data classOf positions c j) := by
  constructor
  · intro h c j
    obtain ⟨label, _, hposition⟩ :=
      (mem_mergedClassPositions_iff data classOf positions c _).mp
        (mergedClassPosition_mem data classOf positions c j)
    rw [← hposition]
    exact h label.1 label.2
  · intro h a j
    have hmem : positions a j ∈ mergedClassPositions data classOf positions (classOf a) :=
      (mem_mergedClassPositions_iff data classOf positions _ _).mpr ⟨⟨a, j⟩, rfl, rfl⟩
    obtain ⟨k, hk⟩ := mergedClassPosition_surjective data classOf positions _ _ hmem
    simpa only [hk] using h (classOf a) k

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. This finite
profile family is chosen before any concrete original position map. -/
def mergedCountProfiles (data : GlobalData) (classCount : ℕ) :
    Finset (Fin classCount → Fin (Fintype.card (OriginalMergeLabel data) + 1)) :=
  Finset.univ.filter (fun profile => ∀ c, 1 ≤ (profile c).val)

/-- Paper: b:mb-class. The original positions select one actual
profile from the fixed finite cardinality range. -/
def mergedCountProfile (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount) (positions : GlobalPosition data) :
    Fin classCount → Fin (Fintype.card (OriginalMergeLabel data) + 1) :=
  fun c => ⟨mergedClassPositionCount data classOf positions c,
    Nat.lt_succ_of_le (mergedClassPositions_card_le data classOf positions c)⟩

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. Every actual
profile belongs to the fixed finite family; there are no zero-count classes. -/
theorem mergedCountProfile_mem (data : GlobalData) {classCount : ℕ}
    (classOf : Fin data.bases.count → Fin classCount)
    (hclass : Function.Surjective classOf) (positions : GlobalPosition data) :
    mergedCountProfile data classOf positions ∈ mergedCountProfiles data classCount := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro c
  exact Finset.card_pos.mpr (mergedClassPositions_nonempty data classOf hclass positions c)

end GelfondSarnak.Transfer
