import GelfondSarnak.Local.OriginalLowerPopulation
import GelfondSarnak.Local.SignedWeights
import GelfondSarnak.Local.AffineEpsilonBudgets

/-! # Exact copied weights and population caps at the supplied epsilon

The original retained and discarded enumerations remain unchanged. Their
weights contain both the original group sign and the actual copy parity.
All structural bounds use the height cap for the supplied epsilon.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

variable {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
  {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)

/-- Every retained original weight with its actual group and copy signs. -/
def retainedPopulationWeightsAtEpsilon (copies : κ → UpperCopy)
    (weights : LocalWeights shape) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → ℕ → ℝ := fun p =>
  let pair := retainedPopulationEnum κ grid p
  signedDigitWeight ((copies pair.1).parity + pair.2.val.1.1.val)
    (weights pair.2.val.1.2.1 pair.2.val.1.2.2)

/-- Every discarded original weight with the same actual signed-copy rule. -/
def discardedPopulationWeightsAtEpsilon (copies : κ → UpperCopy)
    (weights : LocalWeights shape) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → ℕ → ℝ := fun p =>
  let pair := discardedPopulationEnum κ grid p
  signedDigitWeight ((copies pair.1).parity + pair.2.val.1.1.val)
    (weights pair.2.val.1.2.1 pair.2.val.1.2.2)

/-- Paper: b:mb-defect, b:sp-lowform. The genuine reference
coordinate preserves its original carry defect under every copy and
group sign, for the actual supplied epsilon. -/
theorem retainedPopulationWeightsAtEpsilon_reference_defect (copies : κ → UpperCopy)
    (weights : LocalWeights shape) (zeroCopy : κ) :
    carryDefect (shape.base fixed.reference.2.1)
      (retainedPopulationWeightsAtEpsilon grid copies weights
        (referencePopulationIndex grid zeroCopy)) =
      carryDefect (shape.base fixed.reference.2.1)
        (weights fixed.reference.2.1 fixed.reference.2.2) := by
  unfold retainedPopulationWeightsAtEpsilon
  rw [retainedPopulationEnum_reference]
  exact carryDefect_signedDigitWeight _ _ _

/-- Paper: def:digit-weights, b:sp-lowform. Every retained
signed copy keeps the actual zero-digit normalization. -/
theorem retainedPopulationWeightsAtEpsilon_zero (copies : κ → UpperCopy)
    (weights : LocalWeights shape) (hw : ∀ a j, weights a j 0 = 0)
    (p : Fin (Fintype.card (OriginalRetainedPopulation κ grid))) :
    retainedPopulationWeightsAtEpsilon grid copies weights p 0 = 0 :=
  signedDigitWeight_at_zero _ _ (hw _ _)

/-- Paper: def:digit-weights, b:sp-lowform. Every discarded
signed copy keeps the same actual zero-digit normalization. -/
theorem discardedPopulationWeightsAtEpsilon_zero (copies : κ → UpperCopy)
    (weights : LocalWeights shape) (hw : ∀ a j, weights a j 0 = 0)
    (p : Fin (Fintype.card (OriginalDiscardedPopulation κ grid))) :
    discardedPopulationWeightsAtEpsilon grid copies weights p 0 = 0 :=
  signedDigitWeight_at_zero _ _ (hw _ _)

/-- Paper: lower elimination in b:local-window. Both actual
copied populations have the newly computed epsilon-dependent cap, before
the digit weights, original data and drawing variables are selected. -/
theorem original_lower_population_cards_le_atEpsilon
    (hheight : ∀ a, grid.lowerHeight a ≤ localHeightCapAtEpsilon fixed epsilon) :
    Fintype.card (OriginalRetainedPopulation κ grid) ≤
        Fintype.card κ * localWindowCapAtEpsilon fixed epsilon ∧
      Fintype.card (OriginalDiscardedPopulation κ grid) ≤
        Fintype.card κ * localWindowCapAtEpsilon fixed epsilon := by
  have hlower : (originalLowerWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon :=
    originalLowerWindows_card_le_atEpsilon grid hheight
  constructor
  · change Fintype.card (κ × {j // j ∈ originalRetainedWindows grid}) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans hlower)
  · change Fintype.card (κ × {j // j ∈ originalDiscardedWindows grid}) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans hlower)

end GelfondSarnak.Local
