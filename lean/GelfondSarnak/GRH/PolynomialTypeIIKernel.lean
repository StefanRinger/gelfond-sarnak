import GelfondSarnak.GRH.PolynomialTypeIIShifts

/-!
# The actual mixed kernel behind the two Type-II displacement sums

The four corners are identified with one genuine multiplicative difference
in each variable. Their phase and every original cutoff are explicit.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.GRH

noncomputable section
open Classical

/-- One actual multiplicative row difference followed by a column difference. -/
def mixedKernelDifference (kernel : ℤ → ℤ → ℂ)
    (rowShift columnShift row column : ℤ) : ℂ :=
  multiplicativeDifference (fun n =>
    multiplicativeDifference (fun m => kernel m n) rowShift row) columnShift column

/-- Paper: a:classical-typeII-second. The actual mixed difference is
exactly the four-corner product, in the conjugation order from expansion. -/
theorem mixedKernelDifference_eq_rectangle (kernel : ℤ → ℤ → ℂ)
    (rowShift columnShift row column : ℤ) :
    mixedKernelDifference kernel rowShift columnShift row column =
      kernel row column * conj (kernel (row + rowShift) column) *
        conj (kernel row (column + columnShift)) *
          kernel (row + rowShift) (column + columnShift) := by
  simp only [mixedKernelDifference, multiplicativeDifference, map_mul, starRingEnd_apply,
    star_star]
  ring

/-- Paper: a:classical-prime-minor-leading. Actual row and column
multiplicative differences commute, including kernels with retained cutoffs. -/
theorem mixedKernelDifference_commute (kernel : ℤ → ℤ → ℂ)
    (rowShift columnShift row column : ℤ) :
    mixedKernelDifference kernel rowShift columnShift row column =
      mixedKernelDifference (fun n m => kernel m n) columnShift rowShift column row := by
  rw [mixedKernelDifference_eq_rectangle, mixedKernelDifference_eq_rectangle]
  ring

/-- Paper: a:classical-typeII-second. The actual rectangle sum is the
exact sum of mixed kernels over signed displacements and original overlaps. -/
theorem sum_kernel_rectangles_eq_shift_differences
    (rows columns rowShifts columnShifts : Finset ℤ)
    (hrows : ∀ first ∈ rows, ∀ second ∈ rows, second - first ∈ rowShifts)
    (hcolumns : ∀ first ∈ columns, ∀ second ∈ columns, second - first ∈ columnShifts)
    (kernel : ℤ → ℤ → ℂ) :
    (∑ first ∈ rows, ∑ second ∈ rows, ∑ left ∈ columns, ∑ right ∈ columns,
      kernel first left * conj (kernel second left) * conj (kernel first right) *
        kernel second right) =
      ∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
        ∑ row ∈ shiftedOverlap rows rowShift, ∑ column ∈ shiftedOverlap columns columnShift,
          mixedKernelDifference kernel rowShift columnShift row column := by
  rw [sum_rectangles_eq_sum_shifts rows columns rowShifts columnShifts hrows hcolumns]
  simp only [mixedKernelDifference_eq_rectangle]

/-- All four actual support conditions of a single mixed rectangle. -/
def rectangleCondition (condition : ℤ → ℤ → Prop)
    (rowShift columnShift row column : ℤ) : Prop :=
  condition row column ∧ condition (row + rowShift) column ∧
    condition row (column + columnShift) ∧
      condition (row + rowShift) (column + columnShift)

/-- Paper: a:classical-typeII-second. The actual mixed cutoff is the
intersection of all four original corner restrictions, with no supports
added or discarded during Cauchy-Schwarz. -/
theorem mixedKernelDifference_cutoff (condition : ℤ → ℤ → Prop) [DecidableRel condition]
    (phase : ℤ → ℤ → ℂ) (rowShift columnShift row column : ℤ) :
    mixedKernelDifference (fun m n => if condition m n then phase m n else 0)
        rowShift columnShift row column =
      if rectangleCondition condition rowShift columnShift row column
      then mixedKernelDifference phase rowShift columnShift row column else 0 := by
  rw [mixedKernelDifference_eq_rectangle, mixedKernelDifference_eq_rectangle]
  by_cases hfirst : condition row column <;>
    by_cases hsecond : condition (row + rowShift) column <;>
      by_cases hthird : condition row (column + columnShift) <;>
        by_cases hfourth : condition (row + rowShift) (column + columnShift) <;>
          simp only [rectangleCondition, hfirst, hsecond, hthird, hfourth, and_self,
            false_and, and_false, ite_true, ite_false, map_zero, zero_mul, mul_zero]

/-- Paper: a:classical-typeII-second. The mixed character has exactly
the two-variable additive difference of its original real phase. -/
theorem mixedKernelDifference_exponential (phase : ℤ → ℤ → ℝ)
    (rowShift columnShift row column : ℤ) :
    mixedKernelDifference (fun m n => e (phase m n)) rowShift columnShift row column =
      e (phase row column - phase (row + rowShift) column -
        phase row (column + columnShift) + phase (row + rowShift) (column + columnShift)) := by
  rw [mixedKernelDifference_eq_rectangle, ← e_neg, ← e_neg, ← e_add, ← e_add, ← e_add]
  congr 1

/-- Paper: a:classical-typeII-second. The original product kernel
has the exact mixed polynomial phase and all four actual corner cutoffs. -/
theorem mixed_productBoxCutoff_phase (rows columns products : Set ℤ)
    (polynomial : Polynomial ℝ) (rowShift columnShift row column : ℤ) :
    mixedKernelDifference
        (productBoxCutoff rows columns products
          (fun m n => e (polynomial.eval ((m : ℝ) * (n : ℝ)))))
        rowShift columnShift row column =
      if rectangleCondition
          (fun m n => m ∈ rows ∧ n ∈ columns ∧ m * n ∈ products)
          rowShift columnShift row column
      then e (polynomial.eval ((row : ℝ) * (column : ℝ)) -
        polynomial.eval (((row + rowShift : ℤ) : ℝ) * (column : ℝ)) -
        polynomial.eval ((row : ℝ) * ((column + columnShift : ℤ) : ℝ)) +
        polynomial.eval (((row + rowShift : ℤ) : ℝ) * ((column + columnShift : ℤ) : ℝ)))
      else 0 := by
  have h := mixedKernelDifference_cutoff
    (fun m n => m ∈ rows ∧ n ∈ columns ∧ m * n ∈ products)
    (fun m n => e (polynomial.eval ((m : ℝ) * (n : ℝ)))) rowShift columnShift row column
  rw [mixedKernelDifference_exponential] at h
  have hkernel : productBoxCutoff rows columns products
      (fun m n => e (polynomial.eval ((m : ℝ) * (n : ℝ)))) =
      fun m n => if m ∈ rows ∧ n ∈ columns ∧ m * n ∈ products
        then e (polynomial.eval ((m : ℝ) * (n : ℝ))) else 0 := by
    funext m n
    rfl
  rw [hkernel]
  exact h

end
end GelfondSarnak.GRH
