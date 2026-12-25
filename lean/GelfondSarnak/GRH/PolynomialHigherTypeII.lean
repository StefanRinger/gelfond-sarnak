import GelfondSarnak.GRH.PolynomialTypeIIOptimization
import GelfondSarnak.GRH.PolynomialMinorParameters

/-!
# The complete higher polynomial Type-II estimate

The full signed kernel is returned to the original natural-number boxes.
The product interval, every coefficient and the original column squared
norm are preserved. The zero-energy and smallest-box cases are included.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Classical
open scoped BigOperators

/-- The actual natural product interval, embedded in the integers for
the full signed finite-difference calculation. -/
def integerProductInterval {scale : ℝ} (interval : Arithmetic.SummationInterval scale) : Set ℤ :=
  {point | 0 ≤ point ∧ point.toNat ∈ interval.indices}

/-- Paper: a:classical-prime-minor-leading. The natural product
interval remains an actual interval after embedding in the integers. -/
theorem integerProductInterval_ordConnected {scale : ℝ}
    (interval : Arithmetic.SummationInterval scale) :
    Set.OrdConnected (integerProductInterval interval) := by
  refine ⟨fun first hfirst last hlast middle hmiddle => ?_⟩
  rcases hmiddle with ⟨hfirstMiddle, hmiddleLast⟩
  refine ⟨hfirst.1.trans hfirstMiddle, ?_⟩
  apply interval.orderConnected.out hfirst.2 hlast.2
  exact ⟨by omega, by omega⟩

/-- Paper: a:classical-prime-minor-leading. No natural product
is added or removed by the integer embedding. -/
theorem mem_integerProductInterval_nat {scale : ℝ}
    (interval : Arithmetic.SummationInterval scale) (point : ℕ) :
    (point : ℤ) ∈ integerProductInterval interval ↔ point ∈ interval.indices := by
  simp only [integerProductInterval, Set.mem_setOf_eq, Int.natCast_nonneg,
    Int.toNat_natCast, true_and]

/-- Paper: a:classical-prime-minor-leading. The original natural
and integer dyadic factor boxes have identical membership. -/
theorem integer_natural_box_mem (length point : ℕ) :
    (point : ℤ) ∈ Finset.Ico (length : ℤ) ((length : ℤ) + (length : ℤ)) ↔
      point ∈ Finset.Ico length (2 * length) := by
  simp only [Finset.mem_Ico]
  omega

/-- Paper: a:classical-prime-minor-leading. On the original
natural factor boxes, the signed kernel is exactly the original product
cutoff and polynomial phase. -/
theorem signedProductKernel_on_natural_box {scale : ℝ}
    (interval : Arithmetic.SummationInterval scale) (polynomial : Polynomial ℝ)
    (rowLength columnLength : ℕ) (hrow : 0 < rowLength) (hcolumn : 0 < columnLength)
    (row column : ℕ) (hrowMem : row ∈ Finset.Ico rowLength (2 * rowLength))
    (hcolumnMem : column ∈ Finset.Ico columnLength (2 * columnLength)) :
    signedProductKernel (higherTypeIIContext rowLength columnLength hrow hcolumn)
        (integerProductInterval interval) polynomial (row : ℤ) (column : ℤ) =
      if row * column ∈ interval.indices then e (polynomial.eval ((row * column : ℕ) : ℝ)) else 0 := by
  have hr : (row : ℤ) ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).rows :=
    (integer_natural_box_mem rowLength row).mpr hrowMem
  have hc : (column : ℤ) ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).columns :=
    (integer_natural_box_mem columnLength column).mpr hcolumnMem
  have hp : (row : ℤ) * (column : ℤ) ∈ integerProductInterval interval ↔
      row * column ∈ interval.indices := by
    rw [← Nat.cast_mul, mem_integerProductInterval_nat]
  unfold signedProductKernel productBoxCutoff
  simp only [Finset.mem_coe, hr, hc, true_and, hp, Int.cast_natCast, Nat.cast_mul]

/-- Paper: a:classical-prime-minor-leading. The complete original
natural weighted bilinear sum equals the signed-kernel sum on integer
boxes, before any norm or estimate is taken. -/
theorem higher_typeII_original_sum_eq {scale : ℝ}
    (interval : Arithmetic.SummationInterval scale) (polynomial : Polynomial ℝ)
    (rowLength columnLength : ℕ) (hrow : 0 < rowLength) (hcolumn : 0 < columnLength)
    (rowWeight columnWeight : ℕ → ℂ) :
    let context := higherTypeIIContext rowLength columnLength hrow hcolumn
    (∑ row ∈ context.rows, ∑ column ∈ context.columns,
      rowWeight row.toNat * columnWeight column.toNat *
        signedProductKernel context (integerProductInterval interval) polynomial row column) =
      Arithmetic.typeIISum (fun n => e (polynomial.eval (n : ℝ))) interval
        rowLength columnLength rowWeight columnWeight := by
  change (∑ row ∈ Finset.Ico (rowLength : ℤ) ((rowLength : ℤ) + (rowLength : ℤ)),
    ∑ column ∈ Finset.Ico (columnLength : ℤ) ((columnLength : ℤ) + (columnLength : ℤ)),
      _) = _
  rw [sum_integer_natural_box]
  unfold Arithmetic.typeIISum
  apply Finset.sum_congr rfl
  intro row hrowMem
  rw [sum_integer_natural_box]
  apply Finset.sum_congr rfl
  intro column hcolumnMem
  rw [signedProductKernel_on_natural_box interval polynomial rowLength columnLength
    hrow hcolumn row column hrowMem hcolumnMem]
  simp only [Int.toNat_natCast]

/-- Paper: a:classical-typeII-second. The integer embedding keeps
the original natural column squared norm exactly. -/
theorem higher_typeII_original_energy_eq (rowLength columnLength : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) (columnWeight : ℕ → ℂ) :
    (∑ column ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).columns,
      ‖columnWeight column.toNat‖ ^ 2) =
      ∑ column ∈ Finset.Ico columnLength (2 * columnLength), ‖columnWeight column‖ ^ 2 := by
  change (∑ column ∈ Finset.Ico (columnLength : ℤ)
    ((columnLength : ℤ) + (columnLength : ℤ)), _) = _
  rw [sum_integer_natural_box]
  simp only [Int.toNat_natCast]

/-- Paper: a:classical-prime-minor-leading. The only positive
integer factor box with divisor range less than two is the original
single-point box in both variables. -/
theorem higher_typeII_small_range (degree rowLength columnLength : ℕ)
    (hdegree : 2 ≤ degree) (hrow : 1 ≤ rowLength) (hcolumn : 1 ≤ columnLength)
    (hsmall : ¬ 2 ≤ rowLength ^ degree * columnLength ^ (degree - 1)) :
    rowLength = 1 ∧ columnLength = 1 := by
  have hr : rowLength ≤ rowLength ^ degree := by
    simpa only [pow_one] using pow_le_pow_right' hrow (show 1 ≤ degree by omega)
  have hc : columnLength ≤ columnLength ^ (degree - 1) := by
    simpa only [pow_one] using pow_le_pow_right' hcolumn (show 1 ≤ degree - 1 by omega)
  have hrangeRow : rowLength ≤ rowLength ^ degree * columnLength ^ (degree - 1) :=
    hr.trans (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hcolumn))
  have hrangeColumn : columnLength ≤ rowLength ^ degree * columnLength ^ (degree - 1) :=
    hc.trans (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ hrow))
  omega

/-- Paper: a:classical-prime-minor-leading. The complete higher minor-arc Type-II estimate has the
original arbitrary column coefficient square norm, every original subinterval and the full original
box range. GRH is not used. -/
theorem higher_minor_typeII (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree) :
    Arithmetic.TypeIIEstimate scale (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) (higherTypeIINormConstant degree ^ 2)
      (fun n => e (polynomial.eval (n : ℝ))) := by
  have hscalePositive : 0 < scale := by linarith
  obtain ⟨approximation, hdenominatorLower, hdenominatorUpper, happroximation⟩ :=
    higher_minor_exists_approximation degree hscalePositive (by linarith) minor
  have hdenominator : 2 ≤ approximation.den := by
    have h : (2 : ℝ) ≤ approximation.den := by linarith
    exact_mod_cast h
  have hconstant : 0 ≤ higherTypeIINormConstant degree :=
    zero_le_one.trans (higherTypeIINormConstant_ge_one degree)
  have herror := higherMinorError_nonneg degree hscale (by linarith : 1 ≤ cutoff)
  intro interval M Y hM hY hMCutoff hYCutoff hproductLower hproductUpper a b ha
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hconstant]
  by_cases hzero : ∀ n ∈ Finset.Ico Y (2 * Y), b n = 0
  · have hsum : Arithmetic.typeIISum (fun n => e (polynomial.eval (n : ℝ))) interval M Y a b = 0 := by
      unfold Arithmetic.typeIISum
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.sum_eq_zero
      intro n hn
      rw [hzero n hn, mul_zero, zero_mul]
    rw [hsum, norm_zero]
    positivity
  have henergy : 0 < ∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2 := by
    push_neg at hzero
    obtain ⟨n, hn, hb⟩ := hzero
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨n, hn, sq_pos_of_pos (norm_pos_iff.mpr hb)⟩
  by_cases hrange : 2 ≤ M ^ degree * Y ^ (degree - 1)
  · have hrowInt : ∀ row ∈ (higherTypeIIContext M Y (by omega) (by omega)).rows,
        ‖a row.toNat‖ ≤ 1 := by
      intro row hrow
      have hb := Finset.mem_Ico.mp hrow
      apply ha row.toNat
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have henergyInt : 0 < ∑ column ∈ (higherTypeIIContext M Y (by omega) (by omega)).columns,
        ‖b column.toNat‖ ^ 2 := by
      rw [higher_typeII_original_energy_eq]
      exact henergy
    have h := higher_typeII_actual_norm_bound M Y degree hM hY hdegree hrange
      scale cutoff hscale (by linarith) approximation hdenominator hdenominatorLower.le
      hdenominatorUpper hMCutoff.le hYCutoff.le hproductLower.le hproductUpper.le
      (integerProductInterval interval) (integerProductInterval_ordConnected interval)
      polynomial hpolynomial happroximation (fun row => a row.toNat) (fun column => b column.toNat)
      hrowInt henergyInt
    dsimp only at h
    rw [higher_typeII_original_sum_eq, higher_typeII_original_energy_eq] at h
    exact h
  · obtain ⟨rfl, rfl⟩ := higher_typeII_small_range degree M Y hdegree hM hY hrange
    have hone : 1 ∉ interval.indices := by
      intro h
      have hlow := interval.lower 1 h
      norm_num at hlow
      linarith
    have hsum : Arithmetic.typeIISum (fun n => e (polynomial.eval (n : ℝ))) interval 1 1 a b = 0 := by
      norm_num [Arithmetic.typeIISum, hone]
    rw [hsum, norm_zero]
    positivity

end

end GelfondSarnak.GRH
