module

public import GelfondSarnak.Local.ActualLowerData

@[expose] public section

/-! # The original good event constructs valid data for every actual lower frontier -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Targets Drawing

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix, b:local-window. The original affine and slope
hypotheses construct valid lower data outside the same original bad event, simultaneously for
arbitrary finite retained and discarded frontiers. Remainders and all offsets are chosen before
every digit weight, and the original copied norm is exactly the proved lower quantity. -/
theorem localTests_actual_lowerData {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hQ : 1 ≤ localRadix fixed epsilon N) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index →
      ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (a r : ℕ) (referenceStart : ℤ)
        (retained : Fin r → LowerWindowCopy grid (data.datum index) x)
        (discarded : Fin a → LowerWindowCopy grid (data.datum index) x),
        (∀ j, (retained j).IsRetained) → (∀ j, (discarded j).IsDiscarded) →
        ∃ (retainedRemainder : Fin r → Polynomial ℝ) (discardedRemainder : Fin a → Polynomial ℝ),
          let actual := copiedLowerDatum (slopes index x) referenceStart retained discarded retainedRemainder discardedRemainder
          actual.Valid (localRadix fixed epsilon N) (localInnerLength fixed epsilon N) shape.degree ∧
          ∀ (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ),
            ‖intervalMean 0 (localInnerLength fixed epsilon N) (copiedLowerProduct retained discarded w weight)‖ =
              lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed epsilon N)
                (localInnerLength fixed epsilon N) w
                (fun j => shape.base (discarded j).label.2.1)
                (fun j => localBaseRadix fixed epsilon N (discarded j).label.2.1) weight actual := by
  obtain ⟨event, hmass, hgood⟩ := localSlopeTests_to_lowerDraw grid data slopes hform htests hQ
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx a r referenceStart retained discarded hretained hdiscarded
  have ht := hgood index hindex x hx
  apply exists_actual_lowerDatum grid data slopes hform index hindex x referenceStart retained discarded hretained ht.1
  intro j
  have hh := ht.2 (discarded j).label (discarded j).height (discarded j).height_pos
    (discarded j).height_le (hdiscarded j)
  simpa only [LowerWindowCopy.slope, LowerWindowCopy.modulus, Nat.cast_pow] using hh

end GelfondSarnak.Local
