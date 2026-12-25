import GelfondSarnak.GRH.PolynomialTypeIIKernel
import GelfondSarnak.GRH.PolynomialTypeIIRectangles

/-!
# The fully normalized first two Type-II differences

The arbitrary arithmetic column coefficients appear only through their
original squared norm. The remaining shift correlations use the actual
kernel, both original overlap sets and all original cutoffs. The signed
shift averaging is not replaced by a probability measure.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.GRH

noncomputable section

/-- The actual unnormalized mixed correlation at two signed displacements. -/
def shiftedKernelCorrelation (rows columns : Finset ℤ) (kernel : ℤ → ℤ → ℂ)
    (rowShift columnShift : ℤ) : ℂ :=
  ∑ row ∈ shiftedOverlap rows rowShift, ∑ column ∈ shiftedOverlap columns columnShift,
    mixedKernelDifference kernel rowShift columnShift row column

/-- The paper's correlation normalization uses the two original box sizes. -/
def normalizedShiftCorrelation (rows columns : Finset ℤ) (kernel : ℤ → ℤ → ℂ)
    (rowShift columnShift : ℤ) : ℂ :=
  ((rows.card : ℂ) * (columns.card : ℂ))⁻¹ *
    shiftedKernelCorrelation rows columns kernel rowShift columnShift

/-- Paper: a:classical-typeII-second. The original rectangle energy
is exactly the real part of the full signed mixed-correlation sum. -/
theorem rectangleEnergy_eq_shiftCorrelations
    (rows columns rowShifts columnShifts : Finset ℤ)
    (hrows : ∀ first ∈ rows, ∀ second ∈ rows, second - first ∈ rowShifts)
    (hcolumns : ∀ first ∈ columns, ∀ second ∈ columns, second - first ∈ columnShifts)
    (kernel : ℤ → ℤ → ℂ) :
    (∑ first ∈ rows, ∑ second ∈ rows,
      ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2) =
      (∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
        shiftedKernelCorrelation rows columns kernel rowShift columnShift).re := by
  rw [rectangleEnergy_eq_fourCorners,
    sum_kernel_rectangles_eq_shift_differences rows columns rowShifts columnShifts hrows hcolumns]
  <;> rfl

/-- Paper: a:classical-typeII-second. The fourth moment of the original
weighted bilinear sum is bounded by the actual mixed correlations. All
arithmetic row weights have disappeared; the column squared norm remains. -/
theorem bilinear_fourth_le_shiftCorrelations
    (rows columns rowShifts columnShifts : Finset ℤ)
    (hrows : ∀ first ∈ rows, ∀ second ∈ rows, second - first ∈ rowShifts)
    (hcolumns : ∀ first ∈ columns, ∀ second ∈ columns, second - first ∈ columnShifts)
    (kernel : ℤ → ℤ → ℂ) (rowWeight columnWeight : ℤ → ℂ)
    (hrow : ∀ row ∈ rows, ‖rowWeight row‖ ≤ 1) :
    ‖∑ row ∈ rows, ∑ column ∈ columns,
        rowWeight row * columnWeight column * kernel row column‖ ^ 4 ≤
      (∑ column ∈ columns, ‖columnWeight column‖ ^ 2) ^ 2 * (rows.card : ℝ) ^ 2 *
        ∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
          ‖shiftedKernelCorrelation rows columns kernel rowShift columnShift‖ := by
  have hfourth := bilinear_fourth_moment_le_rectangles rows columns kernel rowWeight columnWeight hrow
  rw [rectangleEnergy_eq_shiftCorrelations rows columns rowShifts columnShifts hrows hcolumns] at hfourth
  have hcorrelation :
      (∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
        shiftedKernelCorrelation rows columns kernel rowShift columnShift).re ≤
      ∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
        ‖shiftedKernelCorrelation rows columns kernel rowShift columnShift‖ := by
    apply (Complex.re_le_norm _).trans
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro rowShift _
    exact norm_sum_le _ _
  exact hfourth.trans (mul_le_mul_of_nonneg_left hcorrelation (by positivity))

/-- Paper: a:classical-typeII-second. The normalized correlation has
exactly the stated real norm scaling, including zero cardinals. -/
theorem norm_normalizedShiftCorrelation (rows columns : Finset ℤ)
    (kernel : ℤ → ℤ → ℂ) (rowShift columnShift : ℤ) :
    ‖normalizedShiftCorrelation rows columns kernel rowShift columnShift‖ =
      ((rows.card : ℝ) * (columns.card : ℝ))⁻¹ *
        ‖shiftedKernelCorrelation rows columns kernel rowShift columnShift‖ := by
  simp only [normalizedShiftCorrelation, norm_mul, norm_inv, Complex.norm_natCast]

/-- Paper: a:classical-typeII-second. Both shift sums preserve the
exact normalization by the two original box lengths. -/
theorem sum_norm_normalizedShiftCorrelation (rows columns rowShifts columnShifts : Finset ℤ)
    (kernel : ℤ → ℤ → ℂ) :
    (∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
      ‖normalizedShiftCorrelation rows columns kernel rowShift columnShift‖) =
      ((rows.card : ℝ) * (columns.card : ℝ))⁻¹ *
        ∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
          ‖shiftedKernelCorrelation rows columns kernel rowShift columnShift‖ := by
  simp only [norm_normalizedShiftCorrelation, Finset.mul_sum]

/-- Paper: a:classical-typeII-second. The paper's normalized fourth
moment follows exactly from the actual first two Cauchy-Schwarz steps:
`H^4 <= (M*Y)^-1 sum |C_(u,v)|`. The nonzero column-energy premise is
precisely the case in which the paper defines this normalization. -/
theorem normalized_bilinear_fourth_le_shiftCorrelations
    (rows columns rowShifts columnShifts : Finset ℤ)
    (hrows : ∀ first ∈ rows, ∀ second ∈ rows, second - first ∈ rowShifts)
    (hcolumns : ∀ first ∈ columns, ∀ second ∈ columns, second - first ∈ columnShifts)
    (hrowSize : 0 < rows.card) (hcolumnSize : 0 < columns.card)
    (kernel : ℤ → ℤ → ℂ) (rowWeight columnWeight : ℤ → ℂ)
    (hrow : ∀ row ∈ rows, ‖rowWeight row‖ ≤ 1)
    (hcolumnEnergy : 0 < ∑ column ∈ columns, ‖columnWeight column‖ ^ 2) :
    (‖∑ row ∈ rows, ∑ column ∈ columns,
          rowWeight row * columnWeight column * kernel row column‖ /
        ((rows.card : ℝ) * Real.sqrt (columns.card : ℝ) *
          Real.sqrt (∑ column ∈ columns, ‖columnWeight column‖ ^ 2))) ^ 4 ≤
      ((rows.card : ℝ) * (columns.card : ℝ))⁻¹ *
        ∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
          ‖normalizedShiftCorrelation rows columns kernel rowShift columnShift‖ := by
  have hrowReal : (0 : ℝ) < rows.card := by exact_mod_cast hrowSize
  have hcolumnReal : (0 : ℝ) < columns.card := by exact_mod_cast hcolumnSize
  let energy : ℝ := ∑ column ∈ columns, ‖columnWeight column‖ ^ 2
  let denominator : ℝ := (rows.card : ℝ) * Real.sqrt (columns.card : ℝ) * Real.sqrt energy
  have hdenominator : 0 < denominator := by
    dsimp [denominator]
    exact mul_pos (mul_pos hrowReal (Real.sqrt_pos.mpr hcolumnReal))
      (Real.sqrt_pos.mpr hcolumnEnergy)
  have hfourthPower : denominator ^ 4 =
      (rows.card : ℝ) ^ 4 * (columns.card : ℝ) ^ 2 * energy ^ 2 := by
    calc
      _ = (rows.card : ℝ) ^ 4 * (Real.sqrt (columns.card : ℝ) ^ 2) ^ 2 *
          (Real.sqrt energy ^ 2) ^ 2 := by dsimp [denominator]; ring
      _ = _ := by rw [Real.sq_sqrt hcolumnReal.le, Real.sq_sqrt hcolumnEnergy.le]
  change (_ / denominator) ^ 4 ≤ _
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hdenominator 4)).mpr
  rw [sum_norm_normalizedShiftCorrelation, hfourthPower]
  have hidentity (mass : ℝ) :
      (((rows.card : ℝ) * (columns.card : ℝ))⁻¹ *
        (((rows.card : ℝ) * (columns.card : ℝ))⁻¹ * mass)) *
          ((rows.card : ℝ) ^ 4 * (columns.card : ℝ) ^ 2 * energy ^ 2) =
        energy ^ 2 * (rows.card : ℝ) ^ 2 * mass := by
    field_simp [hrowReal.ne', hcolumnReal.ne']
    <;> ring
  rw [hidentity]
  exact bilinear_fourth_le_shiftCorrelations rows columns rowShifts columnShifts
    hrows hcolumns kernel rowWeight columnWeight hrow

end
end GelfondSarnak.GRH
