module

public import GelfondSarnak.Transfer.PolynomialAuxiliaryDegree
public import GelfondSarnak.Transfer.PolynomialRows.ConstraintBounds

@[expose] public section

/-! # Explicit row budgets before the polynomial and original positions

The auxiliary degree is selected from the fixed multibase geometry. The
budget dominates the sum of all assigned original orders, not merely the
number of row labels. The terminal scale is then chosen from that exact
budget before the window length and local epsilon are selected.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets TestGeometry Parameters PolynomialRows

/-- A fixed original-row budget that pays the full assigned order sum. -/
def polynomialOriginalRowBudget (shape : LocalShape) (cutoff : ℕ) : ℕ :=
  cutoff + 10 + cutoff *
    (Fintype.card (LocalLabel shape) * (cutoff - 1) + shape.groups)

/-- Paper: b:sp-rows, b:sp-avoid. The explicit structural
budget pays both the row-selection reserve and every assigned original
order, independently of the polynomial, positions and multipliers. -/
theorem polynomialOriginalRowBudget_bounds (shape : LocalShape)
    {cutoff : ℕ} (hcutoff : 2 ≤ cutoff) :
    cutoff + 10 ≤ polynomialOriginalRowBudget shape cutoff ∧
      (∑ a : OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff,
        originalOrder cutoff a) ≤ polynomialOriginalRowBudget shape cutoff := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  apply (originalOrder_sum_le (Position := LocalLabel shape)
    (Group := Fin shape.groups) hcutoff).trans
  simp only [Fintype.card_fin, polynomialOriginalRowBudget]
  omega

/-- The original terminal scale, capped by one before any later choices. -/
def polynomialRowTerminal (shape : LocalShape) (cutoff : ℕ) : ℝ :=
  min 1 (rowTau cutoff
    (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) /
      (10000 * polynomialOriginalRowBudget shape cutoff *
        rowHeightExponent cutoff (polynomialOriginalRowBudget shape cutoff)))

/-- Paper: b:sp-rows, b:mb-parameters. The terminal scale is
positive and satisfies the exact final-stage cap required by the original
selection theorem. It is chosen before the polynomial and its coefficients. -/
theorem polynomialRowTerminal_bounds (shape : LocalShape) {cutoff : ℕ}
    (hcutoff : 2 ≤ cutoff) :
    0 < polynomialRowTerminal shape cutoff ∧
      polynomialRowTerminal shape cutoff ≤ 1 ∧
      polynomialRowTerminal shape cutoff ≤
        rowTau cutoff (Fintype.card
          (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) /
          (10000 * polynomialOriginalRowBudget shape cutoff *
            rowHeightExponent cutoff (polynomialOriginalRowBudget shape cutoff)) := by
  have hB : 0 < polynomialOriginalRowBudget shape cutoff :=
    lt_of_lt_of_le (by omega) (polynomialOriginalRowBudget_bounds shape hcutoff).1
  have hK : 0 < rowHeightExponent cutoff (polynomialOriginalRowBudget shape cutoff) :=
    Nat.zero_lt_one.trans_le (rowHeightExponent_one _ _)
  have hT := rowTau_pos (by omega : 1 ≤ cutoff)
    (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
  unfold polynomialRowTerminal
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩

/-- Paper: b:mb-parameters, b:sp-rows, b:sp-avoid. There is
one concrete auxiliary degree, full row budget and positive terminal
scale for the actual multibase geometry. The original polynomial degree is kept
separate from the auxiliary row degree throughout. -/
theorem exists_polynomial_row_parameters (shape : LocalShape)
    (star : Fin shape.baseCount) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) :
    ∃ (cutoff B : ℕ) (terminal : ℝ),
      shape.degree ≤ cutoff ∧
      modulusConstant shape.baseCount shape.degree ≤ (weightC cutoff : ℝ) ∧
      rowOmega cutoff ≤ testOmega shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ∧
      cutoff + 10 ≤ B ∧
      (∑ a : OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff,
        originalOrder cutoff a) ≤ B ∧
      0 < terminal ∧ terminal ≤ 1 ∧
      terminal ≤ rowTau cutoff
        (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) /
        (10000 * B * rowHeightExponent cutoff B) := by
  let omega := testOmega shape.degree
    (primeProportion (shape.base star) p) (baseSeparation shape.base star)
  let cutoff := polynomialAuxiliaryDegree shape.degree
    (modulusConstant shape.baseCount shape.degree) omega
  have hgeometry := polynomial_multibase_auxiliary_degree shape star hs hindep hp hpdvd
  change shape.degree ≤ cutoff ∧ 1 ≤ cutoff ∧
    modulusConstant shape.baseCount shape.degree ≤ (weightC cutoff : ℝ) ∧
    rowOmega cutoff ≤ omega at hgeometry
  have hcutoff : 2 ≤ cutoff := hs.trans hgeometry.1
  obtain ⟨hB, hcount⟩ := polynomialOriginalRowBudget_bounds shape hcutoff
  obtain ⟨ht, htone, htbound⟩ := polynomialRowTerminal_bounds shape hcutoff
  exact ⟨cutoff, polynomialOriginalRowBudget shape cutoff,
    polynomialRowTerminal shape cutoff, hgeometry.1, hgeometry.2.2.1,
    hgeometry.2.2.2, hB, hcount, ht, htone, htbound⟩

end GelfondSarnak.Transfer
