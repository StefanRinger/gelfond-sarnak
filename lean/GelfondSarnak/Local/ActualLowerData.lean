module

public import GelfondSarnak.Local.ActualLowerCopies

@[expose] public section

/-! # The complete lower affine datum constructed from actual copied windows -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Targets Drawing
open scoped BigOperators

/-- The actual offsets and slopes, with polynomial remainders supplied by the original affine test.
The common origin can be any original reference start. -/
def copiedLowerDatum {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} {a r : ℕ}
    (slopes : LocalLabel shape → ℝ) (referenceStart : ℤ)
    (retained : Fin r → LowerWindowCopy grid datum x)
    (discarded : Fin a → LowerWindowCopy grid datum x)
    (retainedRemainder : Fin r → Polynomial ℝ) (discardedRemainder : Fin a → Polynomial ℝ) :
    LowerAffineDatum a r where
  retainedOffsets j := ((datum.polynomial (retained j).label).eval ((retained j).start : ℝ) -
    (datum.polynomial fixed.reference).eval (referenceStart : ℝ)) / grid.targetModulus
  retainedOrigin := (datum.polynomial fixed.reference).eval (referenceStart : ℝ) / grid.targetModulus
  retainedSlope := slopes fixed.reference / grid.targetModulus
  retainedResidual j t := (retainedRemainder j).eval (t : ℝ)
  discardedOffsets j := (discarded j).offset
  discardedSlopes j := (discarded j).slope slopes
  discardedResidual := discardedRemainder

/-- The exact original copied product, allowing arbitrary independently signed digit weights on
every copy. -/
def copiedLowerProduct {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} {a r : ℕ}
    (retained : Fin r → LowerWindowCopy grid datum x)
    (discarded : Fin a → LowerWindowCopy grid datum x)
    (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ) (t : ℤ) : ℂ :=
  (∏ j, (retained j).actualWindow (w j) t) * ∏ j, (discarded j).actualWindow (weight j) t

/-- Paper: b:sp-lowform. All retained copies have the same normalized slope under the original
affine test. -/
theorem retained_copy_slope {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} (copy : LowerWindowCopy grid datum x)
    (hcopy : copy.IsRetained) (slopes : LocalLabel shape → ℝ)
    (hsame : ∀ label ∈ fixed.retained, slopes label = slopes fixed.reference) :
    copy.slope slopes = slopes fixed.reference / grid.targetModulus := by
  simp only [LowerWindowCopy.slope, copy.retained_modulus hcopy, hsame copy.label hcopy.1]

/-- Paper: b:sp-lowform. The common origin plus a retained offset is exactly the original copied
constant term. -/
theorem copiedLowerDatum_origin_offset {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} {a r : ℕ}
    (slopes : LocalLabel shape → ℝ) (referenceStart : ℤ)
    (retained : Fin r → LowerWindowCopy grid datum x)
    (discarded : Fin a → LowerWindowCopy grid datum x)
    (retainedRemainder : Fin r → Polynomial ℝ) (discardedRemainder : Fin a → Polynomial ℝ)
    (j : Fin r) (hj : (retained j).IsRetained) :
    (copiedLowerDatum slopes referenceStart retained discarded retainedRemainder discardedRemainder).retainedOrigin +
      (copiedLowerDatum slopes referenceStart retained discarded retainedRemainder discardedRemainder).retainedOffsets j =
        (retained j).offset := by
  dsimp only [copiedLowerDatum, LowerWindowCopy.offset]
  rw [(retained j).retained_modulus hj]
  ring

/-- Paper: b:sp-lowform. The original reference copy has offset exactly zero. -/
theorem copiedLowerDatum_reference_offset {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} {a r : ℕ}
    (slopes : LocalLabel shape → ℝ) (referenceStart : ℤ)
    (retained : Fin r → LowerWindowCopy grid datum x)
    (discarded : Fin a → LowerWindowCopy grid datum x)
    (retainedRemainder : Fin r → Polynomial ℝ) (discardedRemainder : Fin a → Polynomial ℝ)
    (j : Fin r) (hlabel : (retained j).label = fixed.reference)
    (hstart : (retained j).start = referenceStart) :
    (copiedLowerDatum slopes referenceStart retained discarded retainedRemainder discardedRemainder).retainedOffsets j = 0 := by
  simp only [copiedLowerDatum, hlabel, hstart, sub_self, zero_div]

/-- Paper: b:sp-lowform, lower elimination in b:local-window. The original affine test and the
original lower slope interfaces construct a valid lower datum for all actual copies. Its finite
product is exactly the original copied product for every collection of digit weights. -/
theorem exists_actual_lowerDatum {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count a r : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index) (x : Fin (localOuterLength N))
    (referenceStart : ℤ) (retained : Fin r → LowerWindowCopy grid (data.datum index) x)
    (discarded : Fin a → LowerWindowCopy grid (data.datum index) x)
    (hretained : ∀ j, (retained j).IsRetained)
    (hretainedTest : SlopeNonresonance (localRadix fixed epsilon N) 50
      (slopes index x fixed.reference / grid.targetModulus) 30)
    (hdiscardedTest : ∀ j, LowerSlopeAlternative (localRadix fixed epsilon N) 50
      ((discarded j).slope (slopes index x)) (slopes index x fixed.reference / grid.targetModulus)) :
    ∃ (retainedRemainder : Fin r → Polynomial ℝ) (discardedRemainder : Fin a → Polynomial ℝ),
      let actual := copiedLowerDatum (slopes index x) referenceStart retained discarded retainedRemainder discardedRemainder
      actual.Valid (localRadix fixed epsilon N) (localInnerLength fixed epsilon N) shape.degree ∧
      ∀ (w : Fin r → ℕ → ℝ) (weight : Fin a → ℕ → ℝ),
        ‖intervalMean 0 (localInnerLength fixed epsilon N) (copiedLowerProduct retained discarded w weight)‖ =
          lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed epsilon N)
            (localInnerLength fixed epsilon N) w
            (fun j => shape.base (discarded j).label.2.1)
            (fun j => localBaseRadix fixed epsilon N (discarded j).label.2.1) weight actual := by
  choose rg hrgdeg hrgsmall hrgeq using fun j =>
    (retained j).exists_remainder data slopes hform index hindex x
  choose dg hdgdeg hdgsmall hdgeq using fun j =>
    (discarded j).exists_remainder data slopes hform index hindex x
  refine ⟨rg, dg, ?_, ?_⟩
  · exact ⟨fun j t ht => hrgsmall j (t : ℝ) ht, hdgdeg, hdgsmall, hretainedTest, hdiscardedTest⟩
  · intro w weight
    let actual := copiedLowerDatum (slopes index x) referenceStart retained discarded rg dg
    have heq (t : ℤ) (ht : |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ)) :
        copiedLowerProduct retained discarded w weight t =
          (∏ j, digitWindow (shape.base fixed.reference.2.1) (localRadix fixed epsilon N) (w j)
            (actual.retainedOrigin + actual.retainedSlope * (t : ℝ) + actual.retainedOffsets j + actual.retainedResidual j t)) *
          ∏ j, digitWindow (shape.base (discarded j).label.2.1)
            (localBaseRadix fixed epsilon N (discarded j).label.2.1) (weight j)
            ((Stability.perturbedAffine (actual.discardedOffsets j) (actual.discardedSlopes j)
              (actual.discardedResidual j)).eval (t : ℝ)) := by
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro j hj
        rw [hrgeq j (w j) t ht, ((retained j).retained_base_radix (hretained j)).1,
          ((retained j).retained_base_radix (hretained j)).2,
          retained_copy_slope (retained j) (hretained j) (slopes index x) (hform index hindex x).1]
        congr 1
        have ho := copiedLowerDatum_origin_offset (slopes index x) referenceStart retained discarded rg dg j (hretained j)
        dsimp only [actual, copiedLowerDatum] at ho ⊢
        linarith
      · apply Finset.prod_congr rfl
        intro j hj
        rw [hdgeq j (weight j) t ht]
        simp only [actual, copiedLowerDatum, Stability.perturbedAffine, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold lowerAffineQuantity intervalMean intervalSum
    congr 2
    apply Finset.sum_congr rfl
    intro n hn
    have hnlt := Finset.mem_range.mp hn
    apply heq
    simp only [zero_add, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (show n ≤ 3 * localInnerLength fixed epsilon N by omega)

end GelfondSarnak.Local
