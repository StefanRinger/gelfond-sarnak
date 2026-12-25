module

public import GelfondSarnak.Targets.AffineHyperplaneElimination
public import GelfondSarnak.Targets.AffineSignPatternSplit

@[expose] public section

/-! # A proved polynomial bound for actual ternary affine sign patterns

The proof removes one original row at a time. Nonconstant last forms
use the explicit actual pivot-hyperplane parametrization; constant last
forms add no pattern. The nested inductions are on the true coordinate
and row cardinalities. Every attained zero face is retained throughout.
No hyperplane-arrangement counting statement is an input.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

universe u v

namespace GelfondSarnak.Targets

/-- The actual last row and every remaining original row form the
original index type, with no new row or repeated form. -/
def affineRestOptionEquiv {Row : Type*} (last : Row) :
    Option (AffineHyperplaneRest last) ≃ Row where
  toFun := fun index => match index with
    | none => last
    | some row => row.val
  invFun := fun row => if hrow : row = last then none else some ⟨row, hrow⟩
  left_inv := by
    intro index
    cases index with
    | none =>
        dsimp
        split_ifs with h
        · rfl
        · exact absurd rfl h
    | some row =>
        dsimp
        split_ifs with h
        · exact absurd h row.property
        · rfl
  right_inv := by
    intro row
    dsimp
    split_ifs with hrow
    · exact hrow.symm
    · rfl

/-- Paper: b:cons-few-words.
Relabeling the actual original rows preserves exactly the number of
realized ternary sign patterns. -/
theorem affineSignPatterns_card_reindex {ι Row Other : Type*}
    [Fintype ι] [Fintype Row] [Fintype Other]
    (equiv : Other ≃ Row) (forms : Row → RealAffineForm ι) :
    (affineSignPatterns (fun row : Other => forms (equiv row))).card =
      (affineSignPatterns forms).card := by
  apply Finset.card_bij (fun pattern _ => fun row : Row => pattern (equiv.symm row))
  · intro pattern hpattern
    obtain ⟨x, hx⟩ := (mem_affineSignPatterns _ pattern).mp hpattern
    apply (mem_affineSignPatterns forms _).mpr
    refine ⟨x, ?_⟩
    intro row
    simpa only [equiv.apply_symm_apply] using hx (equiv.symm row)
  · intro first _hfirst second _hsecond heq
    funext row
    have h := congrFun heq (equiv row)
    simpa only [equiv.symm_apply_apply] using h
  · intro pattern hpattern
    obtain ⟨x, hx⟩ := (mem_affineSignPatterns forms pattern).mp hpattern
    refine ⟨(fun row : Other => pattern (equiv row)),
      (mem_affineSignPatterns _ _).mpr ⟨x, ?_⟩, ?_⟩
    · intro row
      exact hx (equiv row)
    · funext row
      exact congrArg pattern (equiv.apply_symm_apply row)

/-- Paper: b:cons-few-words.
The prefix patterns on an actual nonconstant zero hyperplane are exactly
the patterns of its explicitly eliminated original forms in the actual
remaining coordinate space. -/
theorem affineSignPatternsOnZero_eq_eliminated {ι Row : Type*}
    [Fintype ι] [Fintype Row] (forms : Row → RealAffineForm ι)
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (hpivot : hyperplane.coefficient pivot ≠ 0) :
    affineSignPatternsOnZero forms hyperplane =
      affineSignPatterns (fun row => hyperplane.eliminateCoordinate pivot (forms row)) := by
  ext pattern
  rw [mem_affineSignPatternsOnZero, mem_affineSignPatterns]
  constructor
  · rintro ⟨x, hzero, hx⟩
    refine ⟨affineHyperplaneRestrict pivot x, ?_⟩
    intro row
    rw [RealAffineForm.eval_eliminateCoordinate,
      RealAffineForm.hyperplanePoint_restrict hyperplane pivot hpivot x hzero]
    exact hx row
  · rintro ⟨y, hy⟩
    refine ⟨hyperplane.hyperplanePoint pivot y,
      RealAffineForm.eval_hyperplanePoint hyperplane pivot hpivot y, ?_⟩
    intro row
    simpa only [RealAffineForm.eval_eliminateCoordinate] using hy row

/-- Paper: b:cons-few-words.
The genuine deletion/contraction recurrence fits the polynomial bound
after one coordinate and one original row are accounted for. -/
theorem affineSignPattern_successor_budget (base dimension : ℕ) :
    base ^ (dimension + 1) + 2 * base ^ dimension ≤ (base + 2) ^ (dimension + 1) := by
  calc
    _ = (base + 2) * base ^ dimension := by rw [pow_succ]; ring
    _ ≤ (base + 2) * (base + 2) ^ dimension :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.zero_le base) (by omega) dimension) (Nat.zero_le _)
    _ = _ := by rw [pow_succ]; ring

private theorem affineSignPatterns_card_le_by_dimension (dimension : ℕ) :
    ∀ (ι : Type u) [Fintype ι], Fintype.card ι = dimension →
      ∀ (Row : Type v) [Fintype Row] (forms : Row → RealAffineForm ι),
        (affineSignPatterns forms).card ≤
          (2 * Fintype.card Row + 1) ^ Fintype.card ι := by
  induction dimension using Nat.strong_induction_on with
  | h dimension ihDimension =>
      intro ι instI hdimension
      have rowBound : ∀ rowCount : ℕ, ∀ (Row : Type v) [Fintype Row],
          Fintype.card Row = rowCount → ∀ forms : Row → RealAffineForm ι,
            (affineSignPatterns forms).card ≤
              (2 * Fintype.card Row + 1) ^ Fintype.card ι := by
        intro rowCount
        induction rowCount using Nat.strong_induction_on with
        | h rowCount ihRows =>
            intro Row instRow hrowCount forms
            by_cases hnonempty : Nonempty Row
            · obtain ⟨lastRow⟩ := hnonempty
              let pre : AffineHyperplaneRest lastRow → RealAffineForm ι :=
                fun row => forms row.val
              let last := forms lastRow
              let equiv := affineRestOptionEquiv lastRow
              have hforms : (fun row => forms (equiv row)) = affineAppendForms pre last := by
                funext row
                cases row <;> rfl
              have hcard : (affineSignPatterns forms).card =
                  (affineSignPatterns (affineAppendForms pre last)).card := by
                have h := affineSignPatterns_card_reindex equiv forms
                rw [hforms] at h
                exact h.symm
              have hrowSmall : Fintype.card (AffineHyperplaneRest lastRow) < rowCount := by
                simpa only [← hrowCount] using affineHyperplaneRest_card_lt lastRow
              have hprefix := ihRows (Fintype.card (AffineHyperplaneRest lastRow)) hrowSmall
                (AffineHyperplaneRest lastRow) rfl pre
              have hrowCard := affineHyperplaneRest_card_add_one lastRow
              by_cases hconstant : ∀ index : ι, last.coefficient index = 0
              · have hconstantEval (x : ι → ℝ) : last.eval x = last.constant := by
                  unfold RealAffineForm.eval
                  simp only [hconstant, zero_mul, Finset.sum_const_zero, add_zero]
                rw [hcard, affineSignPatterns_append_card_of_constant pre last hconstantEval]
                apply hprefix.trans
                exact pow_le_pow_left₀ (by positivity) (by omega) _
              · push_neg at hconstant
                obtain ⟨pivot, hpivot⟩ := hconstant
                have hdimensionSmall : Fintype.card (AffineHyperplaneRest pivot) < dimension := by
                  simpa only [← hdimension] using affineHyperplaneRest_card_lt pivot
                have hzero := ihDimension (Fintype.card (AffineHyperplaneRest pivot)) hdimensionSmall
                  (AffineHyperplaneRest pivot) rfl (AffineHyperplaneRest lastRow)
                  (fun row => last.eliminateCoordinate pivot (pre row))
                rw [← affineSignPatternsOnZero_eq_eliminated pre last pivot hpivot] at hzero
                have hcoordinateCard := affineHyperplaneRest_card_add_one pivot
                calc
                  (affineSignPatterns forms).card =
                      (affineSignPatterns (affineAppendForms pre last)).card := hcard
                  _ ≤ (affineSignPatterns pre).card +
                      2 * (affineSignPatternsOnZero pre last).card :=
                    affineSignPatterns_append_card_le pre last
                  _ ≤ (2 * Fintype.card (AffineHyperplaneRest lastRow) + 1) ^ Fintype.card ι +
                      2 * (2 * Fintype.card (AffineHyperplaneRest lastRow) + 1) ^
                        Fintype.card (AffineHyperplaneRest pivot) :=
                    Nat.add_le_add hprefix (Nat.mul_le_mul_left 2 hzero)
                  _ = (2 * Fintype.card (AffineHyperplaneRest lastRow) + 1) ^
                        (Fintype.card (AffineHyperplaneRest pivot) + 1) +
                      2 * (2 * Fintype.card (AffineHyperplaneRest lastRow) + 1) ^
                        Fintype.card (AffineHyperplaneRest pivot) := by rw [hcoordinateCard]
                  _ ≤ ((2 * Fintype.card (AffineHyperplaneRest lastRow) + 1) + 2) ^
                        (Fintype.card (AffineHyperplaneRest pivot) + 1) :=
                    affineSignPattern_successor_budget _ _
                  _ = (2 * Fintype.card Row + 1) ^ Fintype.card ι := by
                    rw [hcoordinateCard]
                    congr 1
                    omega
            · have hone : (affineSignPatterns forms).card ≤ 1 := by
                apply Finset.card_le_one.mpr
                intro first _hfirst second _hsecond
                funext row
                exact False.elim (hnonempty ⟨row⟩)
              have hpositive : 0 < (2 * Fintype.card Row + 1) ^ Fintype.card ι :=
                pow_pos (by omega) _
              exact hone.trans (by omega)
      intro Row instRow forms
      exact rowBound (Fintype.card Row) Row rfl forms

/-- Paper: b:cons-few-words.
Every actual family of real affine forms has at most (2*rows+1)^dimension
realized ternary sign patterns, including every exact zero face and all
degenerate or constant forms. -/
theorem affineSignPatterns_card_le {ι : Type u} {Row : Type v}
    [Fintype ι] [Fintype Row] (forms : Row → RealAffineForm ι) :
    (affineSignPatterns forms).card ≤
      (2 * Fintype.card Row + 1) ^ Fintype.card ι :=
  affineSignPatterns_card_le_by_dimension (Fintype.card ι) ι rfl Row forms

end GelfondSarnak.Targets
