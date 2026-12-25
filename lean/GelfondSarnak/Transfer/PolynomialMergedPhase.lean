module

public import GelfondSarnak.Transfer.GlobalPhaseIdentity
public import GelfondSarnak.Foundation.CombinedWeights

@[expose] public section

/-! # Exact phase regrouping on the actual class-position image

The finite image contains exactly the original class-position pairs. Every fiber uses its original
frequencies and bases. Colliding positions are merged without introducing a new argument or changing
the common nonnegativity guard. Only the arithmetic common-radix identities are inputs.

The enumeration of this image as the base-dependent finite labels of a fixed `GlobalData` is
a separate construction.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Targets

/-- An original base-position label, before any class regrouping. -/
abbrev OriginalMergeLabel (data : GlobalData) :=
  Σ a : Fin data.bases.count, Fin (data.positionCount a)

/-- The actual dependence-class and original-position reader. -/
def originalMergeKey {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (label : OriginalMergeLabel data) : Class × ℕ :=
  (classOf label.1, positions label.1 label.2)

/-- The actual finite image; it contains no padding positions. -/
def originalMergeKeys {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data) :
    Finset (Class × ℕ) :=
  Finset.univ.image (originalMergeKey data classOf positions)

/-- Exactly the original labels sharing one class and one original position. -/
def originalMergeFiber {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (key : Class × ℕ) : Finset (OriginalMergeLabel data) :=
  Finset.univ.filter (fun label => originalMergeKey data classOf positions label = key)

/-- Paper: b:mb-class. Every original label reaches the actual image. -/
theorem originalMergeKey_mem {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (label : OriginalMergeLabel data) :
    originalMergeKey data classOf positions label ∈ originalMergeKeys data classOf positions :=
  Finset.mem_image.mpr ⟨label, Finset.mem_univ _, rfl⟩

/-- Paper: b:mb-class. Every merged key has an original witness. -/
theorem mem_originalMergeKeys_iff {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (key : Class × ℕ) :
    key ∈ originalMergeKeys data classOf positions ↔
      ∃ label : OriginalMergeLabel data, originalMergeKey data classOf positions label = key := by
  simp only [originalMergeKeys, Finset.mem_image, Finset.mem_univ, true_and]

/-- Paper: b:mb-class. Regrouping creates no new original positions. -/
theorem originalMergeKeys_position_bound {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    {bound : ℝ} (hbound : ∀ a j, (positions a j : ℝ) ≤ bound)
    (key : Class × ℕ) (hkey : key ∈ originalMergeKeys data classOf positions) :
    (key.2 : ℝ) ≤ bound := by
  obtain ⟨label, rfl⟩ := (mem_originalMergeKeys_iff data classOf positions key).mp hkey
  exact hbound label.1 label.2

/-- Paper: b:mb-class. The image has no more labels than the original family. -/
theorem originalMergeKeys_card_le {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data) :
    (originalMergeKeys data classOf positions).card ≤ Fintype.card (OriginalMergeLabel data) := by
  simpa only [originalMergeKeys, Finset.card_univ] using
    (Finset.card_image_le (s := (Finset.univ : Finset (OriginalMergeLabel data)))
      (f := originalMergeKey data classOf positions))

/-- Paper: b:mb-class, b:sp-trans. The common zero-extension guard
is exactly the original guard, including colliding class-position labels. -/
theorem originalMergeKeys_nonnegative_iff {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (input : ℝ → ℝ) (n : ℕ) :
    (∀ a j, nonnegativeArgument input (n + positions a j)) ↔
      ∀ key ∈ originalMergeKeys data classOf positions,
        nonnegativeArgument input (n + key.2) := by
  constructor
  · intro h key hkey
    obtain ⟨label, rfl⟩ := (mem_originalMergeKeys_iff data classOf positions key).mp hkey
    exact h label.1 label.2
  · intro h a j
    exact h (originalMergeKey data classOf positions ⟨a, j⟩)
      (originalMergeKey_mem data classOf positions ⟨a, j⟩)

/-- The genuine digit weight of one original class-position fiber. -/
def mergedOriginalWeight {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (key : Class × ℕ) (digit : ℕ) : ℝ :=
  ∑ label ∈ originalMergeFiber data classOf positions key,
    frequency label.1 label.2 * (digitSum (data.bases.base label.1) digit : ℝ)

/-- Paper: b:mb-class. Every actual merged weight is normalized at zero. -/
theorem mergedOriginalWeight_zero {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (key : Class × ℕ) :
    mergedOriginalWeight data classOf positions frequency key 0 = 0 := by
  simp only [mergedOriginalWeight, digitSum_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero]

/-- The original frequencies in one actual class-position fiber, grouped
by their original exponent. Missing exponents contribute the empty sum. -/
def mergedOriginalFrequency {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (exponent : Fin data.bases.count → ℕ)
    (key : Class × ℕ) (k : ℕ) : ℝ :=
  ∑ label ∈ originalMergeFiber data classOf positions key with exponent label.1 = k,
    frequency label.1 label.2

/-- Paper: b:mb-class, b:mb-blockidentity. The genuine fiber weight
is literally the combinedWeight, with frequencies obtained by
summing its original exponent fibers. No injectivity of positions is
needed for this exact algebraic identity. -/
theorem mergedOriginalWeight_eq_combinedWeight {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (root period : Class → ℕ)
    (exponent : Fin data.bases.count → ℕ)
    (hbase : ∀ a, data.bases.base a = root (classOf a) ^ exponent a)
    (hdivisor : ∀ a, exponent a ∈ (period (classOf a)).divisors)
    (key : Class × ℕ) (digit : ℕ) :
    mergedOriginalWeight data classOf positions frequency key digit =
      combinedWeight (root key.1) (period key.1)
        (mergedOriginalFrequency data classOf positions frequency exponent key) digit := by
  unfold mergedOriginalWeight combinedWeight
  calc
    _ = ∑ k ∈ (period key.1).divisors,
        ∑ label ∈ originalMergeFiber data classOf positions key with exponent label.1 = k,
          frequency label.1 label.2 * (digitSum (data.bases.base label.1) digit : ℝ) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro label hlabel
      have hkey := (Finset.mem_filter.mp hlabel).2
      have hclass : classOf label.1 = key.1 := congrArg Prod.fst hkey
      simpa only [hclass] using hdivisor label.1
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mergedOriginalFrequency, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro label hlabel
      have hfiber := (Finset.mem_filter.mp hlabel).1
      have hexponent := (Finset.mem_filter.mp hlabel).2
      have hkey := (Finset.mem_filter.mp hfiber).2
      have hclass : classOf label.1 = key.1 := congrArg Prod.fst hkey
      rw [hbase label.1, hclass, hexponent]

/-- Paper: b:mb-blockidentity. The original common-radix powers
give the exact weighted digit sum on each actual position fiber. -/
theorem weightedDigitSum_mergedOriginalWeight {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (radix : Class → ℕ)
    (blockLength : Fin data.bases.count → ℕ)
    (hblock : ∀ a, 1 ≤ blockLength a)
    (hradix : ∀ a, radix (classOf a) = data.bases.base a ^ blockLength a)
    (key : Class × ℕ) (n : ℕ) :
    weightedDigitSum (radix key.1) (mergedOriginalWeight data classOf positions frequency key) n =
      ∑ label ∈ originalMergeFiber data classOf positions key,
        frequency label.1 label.2 * (digitSum (data.bases.base label.1) n : ℝ) := by
  unfold mergedOriginalWeight
  rw [weightedDigitSum_sum]
  apply Finset.sum_congr rfl
  intro label hlabel
  have hkey := (Finset.mem_filter.mp hlabel).2
  have hclass : classOf label.1 = key.1 := congrArg Prod.fst hkey
  rw [weightedDigitSum_mul, ← hclass, hradix label.1,
    ← digitSum_group_blocks (data.bases.base_ge_two label.1) (hblock label.1)]

/-- Paper: b:mb-blockidentity. The actual merged character is
the product of all original scalar characters in its exact fiber. -/
theorem mergedOriginalWeight_character {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (positions : GlobalPosition data)
    (frequency : GlobalFrequency data) (radix : Class → ℕ)
    (blockLength : Fin data.bases.count → ℕ)
    (hblock : ∀ a, 1 ≤ blockLength a)
    (hradix : ∀ a, radix (classOf a) = data.bases.base a ^ blockLength a)
    (key : Class × ℕ) (n : ℕ) :
    digitCharacter (radix key.1) (mergedOriginalWeight data classOf positions frequency key) n =
      ∏ label ∈ originalMergeFiber data classOf positions key,
        e (frequency label.1 label.2 * (digitSum (data.bases.base label.1) n : ℝ)) := by
  rw [digitCharacter, weightedDigitSum_mergedOriginalWeight data classOf positions frequency
    radix blockLength hblock hradix, e_sum]

/-- The original phase written on the actual class-position image. -/
def mergedOriginalPhase {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (radix : Class → ℕ)
    (input : ℝ → ℝ) (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (n : ℕ) : ℂ :=
  if ∀ key ∈ originalMergeKeys data classOf positions,
      nonnegativeArgument input (n + key.2) then
    e (twist.eval (n : ℝ)) *
      ∏ key ∈ originalMergeKeys data classOf positions,
        digitCharacter (radix key.1) (mergedOriginalWeight data classOf positions frequency key)
          (Int.floor (input ((n + key.2 : ℕ) : ℝ))).toNat
  else 0

/-- Paper: b:mb-class, b:mb-blockidentity, b:digital-estimate. The
literal global phase is exactly the merged digit-weight phase on its
actual finite class-position image, with the original common zero
extension. -/
theorem globalPhase_eq_mergedOriginalPhase {Class : Type*} (data : GlobalData)
    (classOf : Fin data.bases.count → Class) (radix : Class → ℕ)
    (blockLength : Fin data.bases.count → ℕ)
    (hblock : ∀ a, 1 ≤ blockLength a)
    (hradix : ∀ a, radix (classOf a) = data.bases.base a ^ blockLength a)
    (input : ℝ → ℝ) (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (n : ℕ) :
    globalPhase data input positions frequency twist n =
      mergedOriginalPhase data classOf radix input positions frequency twist n := by
  rw [globalPhase_eq_digitProduct, mergedOriginalPhase]
  have hguard := originalMergeKeys_nonnegative_iff data classOf positions input n
  by_cases hgood : ∀ a j, nonnegativeArgument input (n + positions a j)
  · rw [if_pos hgood, if_pos (hguard.mp hgood)]
    congr 1
    let value : OriginalMergeLabel data → ℂ := fun label =>
      digitCharacter (data.bases.base label.1)
        (fun digit => frequency label.1 label.2 * (digit : ℝ))
        (Int.floor (input ((n + positions label.1 label.2 : ℕ) : ℝ))).toNat
    calc
      (∏ label : OriginalMergeLabel data, value label) =
          ∏ key ∈ originalMergeKeys data classOf positions,
            ∏ label ∈ originalMergeFiber data classOf positions key, value label := by
        symm
        exact Finset.prod_fiberwise_of_maps_to
          (fun label _ => originalMergeKey_mem data classOf positions label) value
      _ = _ := by
        apply Finset.prod_congr rfl
        intro key _
        rw [mergedOriginalWeight_character data classOf positions frequency radix blockLength hblock hradix]
        apply Finset.prod_congr rfl
        intro label hlabel
        have hkey := (Finset.mem_filter.mp hlabel).2
        have hposition : positions label.1 label.2 = key.2 := congrArg Prod.snd hkey
        simp only [value, digitCharacter, weightedDigitSum_scalar, hposition]
  · rw [if_neg hgood, if_neg (fun h => hgood (hguard.mpr h))]

end GelfondSarnak.Transfer
