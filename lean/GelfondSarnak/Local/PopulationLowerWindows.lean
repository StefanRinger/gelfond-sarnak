module

public import GelfondSarnak.Local.OriginalLowerPopulation
public import GelfondSarnak.Local.CubeLowerData
public import GelfondSarnak.Local.SignedWeights

@[expose] public section

/-! # Exact lower-copy metadata and signed weights from the original finite population -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets
open scoped BigOperators

variable {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
  (grid : LocalGrid fixed (localEpsilon fixed) N)

/-- The actual retained copy-window pairs retain their exact original label, height and leaf
displacement. -/
def retainedPopulationWindows (shifts : κ → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy)) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → CubeLowerWindow grid := fun p =>
  let pair := retainedPopulationEnum κ grid p
  { label := pair.2.val.1
    height := pair.2.val.2
    height_pos := by
      have hh := (Finset.mem_filter.1 pair.2.property).1
      simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc] at hh
      exact hh.1
    height_le := by
      have hh := (Finset.mem_filter.1 pair.2.property).1
      have h := hh
      simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc] at h
      exact h.2
    shift := shifts pair.1
    admissible := hadmissible pair.1 }

/-- The actual discarded copy-window pairs retain every original window outside the single retained
population. -/
def discardedPopulationWindows (shifts : κ → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy)) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → CubeLowerWindow grid := fun p =>
  let pair := discardedPopulationEnum κ grid p
  { label := pair.2.val.1
    height := pair.2.val.2
    height_pos := by
      have hh := (Finset.mem_filter.1 pair.2.property).1
      simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc] at hh
      exact hh.1
    height_le := by
      have hh := (Finset.mem_filter.1 pair.2.property).1
      simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc] at hh
      exact hh.2
    shift := shifts pair.1
    admissible := hadmissible pair.1 }

/-- Every retained weight includes its original group sign and every actual cube conjugation. -/
def retainedPopulationWeights (copies : κ → UpperCopy) (weights : LocalWeights shape) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → ℕ → ℝ := fun p =>
  let pair := retainedPopulationEnum κ grid p
  signedDigitWeight ((copies pair.1).parity + pair.2.val.1.1.val)
    (weights pair.2.val.1.2.1 pair.2.val.1.2.2)

/-- Every discarded weight includes the same exact original signs as its corresponding copied
factor. -/
def discardedPopulationWeights (copies : κ → UpperCopy) (weights : LocalWeights shape) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → ℕ → ℝ := fun p =>
  let pair := discardedPopulationEnum κ grid p
  signedDigitWeight ((copies pair.1).parity + pair.2.val.1.1.val)
    (weights pair.2.val.1.2.1 pair.2.val.1.2.2)

/-- Paper: b:sp-lowform. Every enumerated retained pair is exactly an original retained label at the
original retained height. -/
theorem retainedPopulationWindows_isRetained (shifts : κ → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (p : Fin (Fintype.card (OriginalRetainedPopulation κ grid))) :
    (retainedPopulationWindows grid shifts hadmissible p).IsRetained :=
  (Finset.mem_filter.1 (retainedPopulationEnum κ grid p).2.property).2

/-- Paper: b:sp-lowform. Every other original lower pair is in the discarded population, without
losing or duplicating a factor. -/
theorem discardedPopulationWindows_isDiscarded (shifts : κ → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (p : Fin (Fintype.card (OriginalDiscardedPopulation κ grid))) :
    (discardedPopulationWindows grid shifts hadmissible p).IsDiscarded := by
  have h := (Finset.mem_filter.1 (discardedPopulationEnum κ grid p).2.property).2
  exact fun hlabel hheight => h ⟨hlabel, hheight⟩

/-- Paper: b:sp-lowform. The distinguished original zero copy enumerates exactly the genuine
reference window. -/
theorem retainedPopulationWindows_reference (shifts : κ → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (zeroCopy : κ) (hzero : shifts zeroCopy = fun _ => 0) :
    retainedPopulationWindows grid shifts hadmissible (referencePopulationIndex grid zeroCopy) =
      CubeLowerWindow.reference grid := by
  simp only [retainedPopulationWindows, retainedPopulationEnum_reference, hzero, CubeLowerWindow.reference]

/-- Paper: b:mb-defect, b:sp-lowform. At the exact original reference index, every group and cube
sign preserves the original reference carry defect. -/
theorem retainedPopulationWeights_reference_defect (copies : κ → UpperCopy)
    (weights : LocalWeights shape) (zeroCopy : κ) :
    carryDefect (shape.base fixed.reference.2.1)
      (retainedPopulationWeights grid copies weights (referencePopulationIndex grid zeroCopy)) =
        carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2) := by
  unfold retainedPopulationWeights
  rw [retainedPopulationEnum_reference]
  exact carryDefect_signedDigitWeight _ _ _

/-- Paper: def:digit-weights, b:sp-lowform. Every actual retained copy has a normalized zero digit
whenever the original weights do. -/
theorem retainedPopulationWeights_zero (copies : κ → UpperCopy) (weights : LocalWeights shape)
    (hw : ∀ a j, weights a j 0 = 0)
    (p : Fin (Fintype.card (OriginalRetainedPopulation κ grid))) :
    retainedPopulationWeights grid copies weights p 0 = 0 :=
  signedDigitWeight_at_zero _ _ (hw _ _)

/-- Paper: def:digit-weights, b:sp-lowform. Every actual discarded copy has the same exact
zero-digit normalization. -/
theorem discardedPopulationWeights_zero (copies : κ → UpperCopy) (weights : LocalWeights shape)
    (hw : ∀ a j, weights a j 0 = 0)
    (p : Fin (Fintype.card (OriginalDiscardedPopulation κ grid))) :
    discardedPopulationWeights grid copies weights p 0 = 0 :=
  signedDigitWeight_at_zero _ _ (hw _ _)

end GelfondSarnak.Local
