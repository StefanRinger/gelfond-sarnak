import GelfondSarnak.GRH.PolynomialTypeIIInitial

/-!
# Full signed-shift iteration on the original rectangle

Every displacement is averaged with the reciprocal of its original box
length. These averages have mass at most two, and are not probability
averages. The complete finite autocorrelation identity has no endpoint
error. The support of every subsequent kernel is the original support.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Classical
open scoped BigOperators ComplexConjugate

/-- The coordinate in which one complete signed difference is taken. -/
inductive SignedDifferenceAxis
  | row
  | column
  deriving DecidableEq

/-- Original finite boxes, their complete displacement sets, and the
actual normalization bounds used in the signed iteration. -/
structure SignedDifferenceContext where
  rows : Finset ℤ
  columns : Finset ℤ
  rowShifts : Finset ℤ
  columnShifts : Finset ℤ
  rowPositive : 0 < rows.card
  columnPositive : 0 < columns.card
  rowPairs : ∀ first ∈ rows, ∀ second ∈ rows, second - first ∈ rowShifts
  columnPairs : ∀ first ∈ columns, ∀ second ∈ columns, second - first ∈ columnShifts
  rowMass : rowShifts.card ≤ 2 * rows.card
  columnMass : columnShifts.card ≤ 2 * columns.card

/-- The original normalization associated with one coordinate. -/
def SignedDifferenceContext.width (context : SignedDifferenceContext) :
    SignedDifferenceAxis → ℕ
  | .row => context.rows.card
  | .column => context.columns.card

/-- The complete original displacements associated with one coordinate. -/
def SignedDifferenceContext.shifts (context : SignedDifferenceContext) :
    SignedDifferenceAxis → Finset ℤ
  | .row => context.rowShifts
  | .column => context.columnShifts

/-- A kernel is extended by zero outside the original two boxes. -/
def SignedDifferenceContext.Supported (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) : Prop :=
  ∀ row column, row ∉ context.rows ∨ column ∉ context.columns → kernel row column = 0

/-- The complex mean retains both original box lengths. -/
def signedRectangleMean (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) : ℂ :=
  ((context.rows.card : ℂ) * (context.columns.card : ℂ))⁻¹ *
    ∑ row ∈ context.rows, ∑ column ∈ context.columns, kernel row column

/-- One actual multiplicative difference, without any changed cutoff. -/
def signedAxisDifference (axis : SignedDifferenceAxis) (shift : ℤ)
    (kernel : ℤ → ℤ → ℂ) : ℤ → ℤ → ℂ :=
  match axis with
  | .row => fun row column => kernel row column * conj (kernel (row + shift) column)
  | .column => fun row column => kernel row column * conj (kernel row (column + shift))

/-- The finite displacement average uses its original width, not the
number of surviving displacements. -/
def signedAxisAverage (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (value : ℤ → ℝ) : ℝ :=
  (∑ shift ∈ context.shifts axis, value shift) / (context.width axis : ℝ)

/-- Paper: a:classical-prime-minor-leading. Both original widths are
strictly positive. -/
theorem SignedDifferenceContext.width_pos (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) : 0 < context.width axis := by
  cases axis
  · exact context.rowPositive
  · exact context.columnPositive

/-- Paper: a:classical-prime-minor-leading. The displacement mass
bound is proved separately for the two original coordinates. -/
theorem SignedDifferenceContext.shifts_card_le (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) :
    (context.shifts axis).card ≤ 2 * context.width axis := by
  cases axis
  · exact context.rowMass
  · exact context.columnMass

/-- Paper: a:classical-prime-minor-leading. A new difference preserves
the original zero extension; no arithmetic coefficient support is added. -/
theorem signedAxisDifference_supported (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (shift : ℤ) (kernel : ℤ → ℤ → ℂ)
    (hsupport : context.Supported kernel) :
    context.Supported (signedAxisDifference axis shift kernel) := by
  intro row column houtside
  cases axis <;> simp only [signedAxisDifference, hsupport row column houtside, zero_mul]

/-- Paper: a:classical-typeII-second. The original complex
normalization has exactly the corresponding real norm factor. -/
theorem norm_signedRectangleMean (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) :
    ‖signedRectangleMean context kernel‖ =
      ((context.rows.card : ℝ) * (context.columns.card : ℝ))⁻¹ *
        ‖∑ row ∈ context.rows, ∑ column ∈ context.columns, kernel row column‖ := by
  simp only [signedRectangleMean, norm_mul, norm_inv, Complex.norm_natCast]

/-- Paper: a:classical-prime-minor-leading. One original displacement
average is positive on nonnegative functions. -/
theorem signedAxisAverage_nonneg (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (value : ℤ → ℝ)
    (hvalue : ∀ shift, 0 ≤ value shift) :
    0 ≤ signedAxisAverage context axis value := by
  exact div_nonneg (Finset.sum_nonneg (fun shift _ => hvalue shift)) (Nat.cast_nonneg _)

/-- Paper: a:classical-prime-minor-leading. Pointwise bounds are
integrated against the unchanged original displacement measure. -/
theorem signedAxisAverage_mono (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (first second : ℤ → ℝ)
    (hbound : ∀ shift, first shift ≤ second shift) :
    signedAxisAverage context axis first ≤ signedAxisAverage context axis second := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun shift _ => hbound shift))
    (Nat.cast_nonneg _)

/-- Paper: a:classical-prime-minor-leading. Constants can be taken
outside the original displacement average. -/
theorem signedAxisAverage_mul (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (constant : ℝ) (value : ℤ → ℝ) :
    signedAxisAverage context axis (fun shift => constant * value shift) =
      constant * signedAxisAverage context axis value := by
  unfold signedAxisAverage
  rw [← Finset.mul_sum]
  ring

/-- Paper: a:classical-prime-minor-leading. Cauchy--Schwarz for the
actual displacement average costs its mass, which is at most two. -/
theorem signedAxisAverage_sq_le (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (value : ℤ → ℝ) :
    signedAxisAverage context axis value ^ 2 ≤
      2 * signedAxisAverage context axis (fun shift => value shift ^ 2) := by
  have hwidth : (0 : ℝ) < context.width axis := by
    exact_mod_cast context.width_pos axis
  have hmass : ((context.shifts axis).card : ℝ) ≤ 2 * (context.width axis : ℝ) := by
    exact_mod_cast context.shifts_card_le axis
  have hcs : (∑ shift ∈ context.shifts axis, value shift) ^ 2 ≤
      ((context.shifts axis).card : ℝ) *
        ∑ shift ∈ context.shifts axis, value shift ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (context.shifts axis) (fun _ => (1 : ℝ)) value
  have hsum : 0 ≤ ∑ shift ∈ context.shifts axis, value shift ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold signedAxisAverage
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hwidth)).mpr
  calc
    _ ≤ ((context.shifts axis).card : ℝ) *
        ∑ shift ∈ context.shifts axis, value shift ^ 2 := hcs
    _ ≤ (2 * (context.width axis : ℝ)) *
        ∑ shift ∈ context.shifts axis, value shift ^ 2 :=
      mul_le_mul_of_nonneg_right hmass hsum
    _ = _ := by field_simp [hwidth.ne'] <;> ring

/-- Paper: a:classical-prime-minor-leading. The exact finite pair
expansion of one complex square, before grouping by displacement. -/
theorem norm_sum_sq_eq_pair_real {ι : Type*} (indices : Finset ι) (value : ι → ℂ) :
    ‖∑ index ∈ indices, value index‖ ^ 2 =
      (∑ first ∈ indices, ∑ second ∈ indices, value first * conj (value second)).re := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    simpa [Complex.mul_re, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq z).symm
  rw [hnorm]
  congr 1
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Paper: a:classical-prime-minor-leading. A zero-extended row
kernel has the complete finite autocorrelation identity on its original
box. All translated endpoint restrictions remain literal zeros. -/
theorem row_difference_energy_identity (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel) :
    (∑ column ∈ context.columns, ‖∑ row ∈ context.rows, kernel row column‖ ^ 2) =
      (∑ shift ∈ context.rowShifts,
        ∑ row ∈ context.rows, ∑ column ∈ context.columns,
          signedAxisDifference .row shift kernel row column).re := by
  have hoverlap (shift column : ℤ) :
      (∑ row ∈ shiftedOverlap context.rows shift,
        kernel row column * conj (kernel (row + shift) column)) =
        ∑ row ∈ context.rows,
          kernel row column * conj (kernel (row + shift) column) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro row hrow hnot
    have hshift : row + shift ∉ context.rows := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨hrow, h⟩)
    rw [hsupport (row + shift) column (Or.inl hshift), map_zero, mul_zero]
  simp_rw [norm_sum_sq_eq_pair_real]
  rw [← Complex.re_sum]
  congr 1
  calc
    _ = ∑ column ∈ context.columns,
        ∑ shift ∈ context.rowShifts, ∑ row ∈ shiftedOverlap context.rows shift,
          kernel row column * conj (kernel (row + shift) column) := by
      apply Finset.sum_congr rfl
      intro column _
      exact sum_pairs_eq_sum_shifts context.rows context.rowShifts context.rowPairs
        (fun first second => kernel first column * conj (kernel second column))
    _ = ∑ column ∈ context.columns,
        ∑ shift ∈ context.rowShifts, ∑ row ∈ context.rows,
          kernel row column * conj (kernel (row + shift) column) := by
      simp_rw [hoverlap]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro shift _
      exact Finset.sum_comm

/-- Paper: a:classical-prime-minor-leading. One full row-difference
step has the original `1/M` normalization and no endpoint error. -/
theorem signedRectangleMean_row_sq_le (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel) :
    ‖signedRectangleMean context kernel‖ ^ 2 ≤
      signedAxisAverage context .row (fun shift =>
        ‖signedRectangleMean context (signedAxisDifference .row shift kernel)‖) := by
  have hr : (0 : ℝ) < context.rows.card := by exact_mod_cast context.rowPositive
  have hc : (0 : ℝ) < context.columns.card := by exact_mod_cast context.columnPositive
  have hnorm :
      ‖∑ row ∈ context.rows, ∑ column ∈ context.columns, kernel row column‖ ≤
        ∑ column ∈ context.columns, ‖∑ row ∈ context.rows, kernel row column‖ := by
    rw [Finset.sum_comm]
    exact norm_sum_le _ _
  have hcs : (∑ column ∈ context.columns, ‖∑ row ∈ context.rows, kernel row column‖) ^ 2 ≤
      (context.columns.card : ℝ) *
        ∑ column ∈ context.columns, ‖∑ row ∈ context.rows, kernel row column‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq context.columns (fun _ => (1 : ℝ))
        (fun column => ‖∑ row ∈ context.rows, kernel row column‖)
  have henergy :
      (∑ column ∈ context.columns, ‖∑ row ∈ context.rows, kernel row column‖ ^ 2) ≤
        ∑ shift ∈ context.rowShifts,
          ‖∑ row ∈ context.rows, ∑ column ∈ context.columns,
            signedAxisDifference .row shift kernel row column‖ := by
    rw [row_difference_energy_identity context kernel hsupport]
    exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
  have hraw := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left henergy hc.le))
  rw [norm_signedRectangleMean, mul_pow]
  unfold signedAxisAverage
  simp only [SignedDifferenceContext.width, SignedDifferenceContext.shifts,
    norm_signedRectangleMean]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (((context.rows.card : ℝ) * (context.columns.card : ℝ))⁻¹) ^ 2 *
        ((context.columns.card : ℝ) *
          ∑ shift ∈ context.rowShifts,
            ‖∑ row ∈ context.rows, ∑ column ∈ context.columns,
              signedAxisDifference .row shift kernel row column‖) :=
      mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
    _ = _ := by field_simp [hr.ne', hc.ne'] <;> ring

/-- The same original rectangle with its two coordinate names interchanged. -/
def SignedDifferenceContext.transpose (context : SignedDifferenceContext) :
    SignedDifferenceContext where
  rows := context.columns
  columns := context.rows
  rowShifts := context.columnShifts
  columnShifts := context.rowShifts
  rowPositive := context.columnPositive
  columnPositive := context.rowPositive
  rowPairs := context.columnPairs
  columnPairs := context.rowPairs
  rowMass := context.columnMass
  columnMass := context.rowMass

/-- Paper: a:classical-prime-minor-leading. Transposing the original
rectangle changes neither its complex mean nor its normalization. -/
theorem signedRectangleMean_transpose (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) :
    signedRectangleMean context.transpose (fun column row => kernel row column) =
      signedRectangleMean context kernel := by
  unfold signedRectangleMean SignedDifferenceContext.transpose
  rw [mul_comm (context.columns.card : ℂ), Finset.sum_comm]

/-- Paper: a:classical-prime-minor-leading. Either coordinate admits
the exact full signed-shift step with its own original normalization. -/
theorem signedRectangleMean_sq_le (context : SignedDifferenceContext)
    (axis : SignedDifferenceAxis) (kernel : ℤ → ℤ → ℂ)
    (hsupport : context.Supported kernel) :
    ‖signedRectangleMean context kernel‖ ^ 2 ≤
      signedAxisAverage context axis (fun shift =>
        ‖signedRectangleMean context (signedAxisDifference axis shift kernel)‖) := by
  cases axis with
  | row => exact signedRectangleMean_row_sq_le context kernel hsupport
  | column =>
      have htranspose : context.transpose.Supported (fun column row => kernel row column) := by
        intro column row houtside
        exact hsupport row column houtside.symm
      have h := signedRectangleMean_row_sq_le context.transpose
        (fun column row => kernel row column) htranspose
      rw [signedRectangleMean_transpose] at h
      have heq (shift : ℤ) :
          signedRectangleMean context.transpose
            (signedAxisDifference .row shift (fun column row => kernel row column)) =
            signedRectangleMean context (signedAxisDifference .column shift kernel) := by
        exact signedRectangleMean_transpose context (signedAxisDifference .column shift kernel)
      simp_rw [heq] at h
      exact h

/-- A complete displacement history. The first list coordinate is the
most recently taken difference. -/
def SignedDifferenceHistory : List SignedDifferenceAxis → Type
  | [] => PUnit
  | _axis :: previous => SignedDifferenceHistory previous × ℤ

/-- The actual cube obtained from a full displacement history. -/
def signedHistoryKernel : (axes : List SignedDifferenceAxis) →
    SignedDifferenceHistory axes → (ℤ → ℤ → ℂ) → ℤ → ℤ → ℂ
  | [], _, kernel => kernel
  | axis :: previous, history, kernel =>
      signedAxisDifference axis history.2 (signedHistoryKernel previous history.1 kernel)

/-- Iterated original displacement averages. Earlier displacements keep
their original mass when another coordinate is added. -/
def signedHistoryAverage (context : SignedDifferenceContext) :
    (axes : List SignedDifferenceAxis) → (SignedDifferenceHistory axes → ℝ) → ℝ
  | [], value => value PUnit.unit
  | axis :: previous, value =>
      signedHistoryAverage context previous (fun history =>
        signedAxisAverage context axis (fun shift => value (history, shift)))

/-- Paper: a:classical-prime-minor-leading. Every actual mixed cube
is still zero outside the two original boxes. -/
theorem signedHistoryKernel_supported (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (history : SignedDifferenceHistory axes)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel) :
    context.Supported (signedHistoryKernel axes history kernel) := by
  induction axes with
  | nil => exact hsupport
  | cons axis previous ih =>
      exact signedAxisDifference_supported context axis history.2 _ (ih history.1)

/-- Paper: a:classical-prime-minor-leading. The original full
displacement history average is positive. -/
theorem signedHistoryAverage_nonneg (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (value : SignedDifferenceHistory axes → ℝ)
    (hvalue : ∀ history, 0 ≤ value history) :
    0 ≤ signedHistoryAverage context axes value := by
  induction axes with
  | nil => exact hvalue PUnit.unit
  | cons axis previous ih =>
      exact ih _ (fun history => signedAxisAverage_nonneg context axis _
        (fun shift => hvalue (history, shift)))

/-- Paper: a:classical-prime-minor-leading. Bounds for individual
histories are averaged without any conditioning on successful shifts. -/
theorem signedHistoryAverage_mono (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (first second : SignedDifferenceHistory axes → ℝ)
    (hbound : ∀ history, first history ≤ second history) :
    signedHistoryAverage context axes first ≤ signedHistoryAverage context axes second := by
  induction axes with
  | nil => exact hbound PUnit.unit
  | cons axis previous ih =>
      exact ih _ _ (fun history => signedAxisAverage_mono context axis _ _
        (fun shift => hbound (history, shift)))

/-- Paper: a:classical-prime-minor-leading. A constant is extracted
once from the whole original displacement history average. -/
theorem signedHistoryAverage_mul (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (constant : ℝ)
    (value : SignedDifferenceHistory axes → ℝ) :
    signedHistoryAverage context axes (fun history => constant * value history) =
      constant * signedHistoryAverage context axes value := by
  induction axes with
  | nil => rfl
  | cons axis previous ih =>
      simp only [signedHistoryAverage, signedAxisAverage_mul, ih]

/-- Paper: a:classical-prime-minor-leading. Cauchy--Schwarz over
all old displacements costs at most `2^length`, the actual mass bound.
It is not the probability Jensen inequality with constant one. -/
theorem signedHistoryAverage_sq_le (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (value : SignedDifferenceHistory axes → ℝ) :
    signedHistoryAverage context axes value ^ 2 ≤
      (2 : ℝ) ^ axes.length *
        signedHistoryAverage context axes (fun history => value history ^ 2) := by
  induction axes with
  | nil => simp only [signedHistoryAverage, List.length_nil, pow_zero, one_mul, le_refl]
  | cons axis previous ih =>
      have h := ih (fun history => signedAxisAverage context axis
        (fun shift => value (history, shift)))
      have hnext := signedHistoryAverage_mono context previous _ _ (fun history =>
        signedAxisAverage_sq_le context axis (fun shift => value (history, shift)))
      rw [signedHistoryAverage_mul] at hnext
      change signedHistoryAverage context previous _ ^ 2 ≤ _
      calc
        _ ≤ (2 : ℝ) ^ previous.length *
            signedHistoryAverage context previous (fun history =>
              signedAxisAverage context axis (fun shift => value (history, shift)) ^ 2) := h
        _ ≤ (2 : ℝ) ^ previous.length *
            (2 * signedHistoryAverage context previous (fun history =>
              signedAxisAverage context axis (fun shift => value (history, shift) ^ 2))) :=
          mul_le_mul_of_nonneg_left hnext (by positivity)
        _ = _ := by simp only [List.length_cons, pow_succ, signedHistoryAverage]; ring

/-- The explicitly retained loss from repeated Cauchy--Schwarz over
old full signed displacement boxes. -/
def signedIterationConstant : ℕ → ℝ
  | 0 => 1
  | count + 1 => signedIterationConstant count ^ 2 * (2 : ℝ) ^ count

/-- Paper: a:classical-prime-minor-leading. The finite iteration
constant depends only on the number of differences and is positive. -/
theorem signedIterationConstant_pos (count : ℕ) : 0 < signedIterationConstant count := by
  induction count with
  | zero => norm_num [signedIterationConstant]
  | succ count ih => exact mul_pos (sq_pos_of_pos ih) (by positivity)

/-- Paper: a:classical-prime-minor-leading. A further difference
squares the old bound and pays precisely the old full displacement mass.
The original kernel and all its actual cutoffs are retained. -/
theorem signed_history_bound_extend (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (axis : SignedDifferenceAxis)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel)
    (value constant : ℝ) (hvalue : 0 ≤ value) (hconstant : 0 ≤ constant)
    (hprevious : value ≤ constant * signedHistoryAverage context axes
      (fun history => ‖signedRectangleMean context (signedHistoryKernel axes history kernel)‖)) :
    value ^ 2 ≤ (constant ^ 2 * (2 : ℝ) ^ axes.length) *
      signedHistoryAverage context (axis :: axes) (fun history =>
        ‖signedRectangleMean context (signedHistoryKernel (axis :: axes) history kernel)‖) := by
  have hsq := pow_le_pow_left₀ hvalue hprevious 2
  rw [mul_pow] at hsq
  have hcs := signedHistoryAverage_sq_le context axes
    (fun history => ‖signedRectangleMean context (signedHistoryKernel axes history kernel)‖)
  have hstep := signedHistoryAverage_mono context axes _ _ (fun history =>
    signedRectangleMean_sq_le context axis (signedHistoryKernel axes history kernel)
      (signedHistoryKernel_supported context axes history kernel hsupport))
  calc
    _ ≤ constant ^ 2 *
        signedHistoryAverage context axes (fun history =>
          ‖signedRectangleMean context (signedHistoryKernel axes history kernel)‖) ^ 2 := hsq
    _ ≤ constant ^ 2 * ((2 : ℝ) ^ axes.length *
        signedHistoryAverage context axes (fun history =>
          ‖signedRectangleMean context (signedHistoryKernel axes history kernel)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ constant ^ 2 * ((2 : ℝ) ^ axes.length *
        signedHistoryAverage context axes (fun history =>
          signedAxisAverage context axis (fun shift =>
            ‖signedRectangleMean context
              (signedAxisDifference axis shift (signedHistoryKernel axes history kernel))‖))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hstep (by positivity)) (sq_nonneg _)
    _ = _ := by
      simp only [signedHistoryAverage, signedHistoryKernel]
      ring

/-- Paper: a:classical-prime-minor-leading. Full finite signed
differencing in any prescribed coordinate order. The exact `2^length`
power is bounded by the actual iterated cube average with an explicit
degree-only constant and no additive endpoint error. -/
theorem signed_rectangle_iteration (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (kernel : ℤ → ℤ → ℂ)
    (hsupport : context.Supported kernel) :
    ‖signedRectangleMean context kernel‖ ^ (2 ^ axes.length) ≤
      signedIterationConstant axes.length *
        signedHistoryAverage context axes (fun history =>
          ‖signedRectangleMean context (signedHistoryKernel axes history kernel)‖) := by
  induction axes with
  | nil => simp only [List.length_nil, pow_zero, pow_one, signedIterationConstant,
      signedHistoryAverage, signedHistoryKernel, one_mul, le_refl]
  | cons axis previous ih =>
      have h := signed_history_bound_extend context previous axis kernel hsupport
        (‖signedRectangleMean context kernel‖ ^ (2 ^ previous.length))
        (signedIterationConstant previous.length) (by positivity)
        (signedIterationConstant_pos _).le ih
      simpa only [List.length_cons, signedIterationConstant, Nat.pow_succ, pow_mul] using h

end

end GelfondSarnak.GRH
