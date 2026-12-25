import GelfondSarnak.GRH.PolynomialSignedIteration

/-!
# Complete mixed Type-II norm iteration

The initial fourth-power estimate removes the bounded row coefficients
and retains the original squared norm of the arbitrary column weights.
Every subsequent difference is applied to this same zero-extended kernel.
The displacement measure is the complete signed measure at each stage.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Classical
open scoped BigOperators ComplexConjugate

/-- Paper: a:classical-typeII-second. The original overlap correlation
is equal to the full-box correlation of the zero-extended kernel. -/
theorem shiftedKernelCorrelation_eq_full_box (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel)
    (rowShift columnShift : ℤ) :
    shiftedKernelCorrelation context.rows context.columns kernel rowShift columnShift =
      ∑ row ∈ context.rows, ∑ column ∈ context.columns,
        mixedKernelDifference kernel rowShift columnShift row column := by
  have hcolumn (row : ℤ) :
      (∑ column ∈ shiftedOverlap context.columns columnShift,
        mixedKernelDifference kernel rowShift columnShift row column) =
        ∑ column ∈ context.columns,
          mixedKernelDifference kernel rowShift columnShift row column := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro column hcolumn hnot
    have hshift : column + columnShift ∉ context.columns := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨hcolumn, h⟩)
    rw [mixedKernelDifference_eq_rectangle,
      hsupport row (column + columnShift) (Or.inr hshift)]
    simp only [map_zero, mul_zero, zero_mul]
  unfold shiftedKernelCorrelation
  simp_rw [hcolumn]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro row hrow hnot
  have hshift : row + rowShift ∉ context.rows := by
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hrow, h⟩)
  apply Finset.sum_eq_zero
  intro column _
  rw [mixedKernelDifference_eq_rectangle,
    hsupport (row + rowShift) column (Or.inl hshift)]
  simp only [map_zero, mul_zero, zero_mul]

/-- Paper: a:classical-typeII-second. The normalized original
correlation is precisely the rectangular mean of the actual mixed kernel. -/
theorem normalizedShiftCorrelation_eq_signedRectangleMean
    (context : SignedDifferenceContext) (kernel : ℤ → ℤ → ℂ)
    (hsupport : context.Supported kernel) (rowShift columnShift : ℤ) :
    normalizedShiftCorrelation context.rows context.columns kernel rowShift columnShift =
      signedRectangleMean context (mixedKernelDifference kernel rowShift columnShift) := by
  unfold normalizedShiftCorrelation signedRectangleMean
  rw [shiftedKernelCorrelation_eq_full_box context kernel hsupport]

/-- Paper: a:classical-typeII-second. The two-coordinate history
uses the original four-corner kernel, with the original conjugation order. -/
theorem signedHistoryKernel_pair (kernel : ℤ → ℤ → ℂ) (rowShift columnShift : ℤ) :
    signedHistoryKernel [.column, .row] ((PUnit.unit, rowShift), columnShift) kernel =
      mixedKernelDifference kernel rowShift columnShift := by
  funext row column
  rfl

/-- Paper: a:classical-typeII-second. The first two signed averages
have exactly the product normalization `1/(M*Y)`. -/
theorem signedHistoryAverage_pair (context : SignedDifferenceContext)
    (value : ℤ → ℤ → ℝ) :
    signedHistoryAverage context [.column, .row]
        (fun history => value history.1.2 history.2) =
      ((context.rows.card : ℝ) * (context.columns.card : ℝ))⁻¹ *
        ∑ rowShift ∈ context.rowShifts, ∑ columnShift ∈ context.columnShifts,
          value rowShift columnShift := by
  have hr : (0 : ℝ) < context.rows.card := by exact_mod_cast context.rowPositive
  have hc : (0 : ℝ) < context.columns.card := by exact_mod_cast context.columnPositive
  simp only [signedHistoryAverage, signedAxisAverage, SignedDifferenceContext.width,
    SignedDifferenceContext.shifts]
  rw [← Finset.sum_div]
  field_simp [hr.ne', hc.ne'] <;> ring

/-- The original normalization retains the arbitrary column weights
only through their true squared norm. -/
def signedBilinearNorm (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (rowWeight columnWeight : ℤ → ℂ) : ℝ :=
  ‖∑ row ∈ context.rows, ∑ column ∈ context.columns,
      rowWeight row * columnWeight column * kernel row column‖ /
    ((context.rows.card : ℝ) * Real.sqrt (context.columns.card : ℝ) *
      Real.sqrt (∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2))

/-- Paper: a:classical-typeII-second. The normalized bilinear
quantity is nonnegative, including the zero-energy case. -/
theorem signedBilinearNorm_nonneg (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (rowWeight columnWeight : ℤ → ℂ) :
    0 ≤ signedBilinearNorm context kernel rowWeight columnWeight := by
  unfold signedBilinearNorm
  positivity

/-- Paper: a:classical-typeII-second. The proved first two
Cauchy--Schwarz steps enter the complete signed-history iteration.
No coefficient support is inserted into the later geometric sums. -/
theorem signed_bilinear_fourth_le_history (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel)
    (rowWeight columnWeight : ℤ → ℂ)
    (hrow : ∀ row ∈ context.rows, ‖rowWeight row‖ ≤ 1)
    (henergy : 0 < ∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2) :
    signedBilinearNorm context kernel rowWeight columnWeight ^ 4 ≤
      signedHistoryAverage context [.column, .row] (fun history =>
        ‖signedRectangleMean context
          (signedHistoryKernel [.column, .row] history kernel)‖) := by
  have h := normalized_bilinear_fourth_le_shiftCorrelations
    context.rows context.columns context.rowShifts context.columnShifts
    context.rowPairs context.columnPairs context.rowPositive context.columnPositive
    kernel rowWeight columnWeight hrow henergy
  simp_rw [normalizedShiftCorrelation_eq_signedRectangleMean context kernel hsupport] at h
  exact h.trans_eq (signedHistoryAverage_pair context
    (fun rowShift columnShift =>
      ‖signedRectangleMean context (mixedKernelDifference kernel rowShift columnShift)‖)).symm

/-- The explicit constant for extending an already established
history bound. The seed histories have their own original mass. -/
def signedExtensionConstant (seedCount : ℕ) : ℕ → ℝ
  | 0 => 1
  | count + 1 => signedExtensionConstant seedCount count ^ 2 *
      (2 : ℝ) ^ (count + seedCount)

/-- Paper: a:classical-prime-minor-leading. Extending the full
signed history introduces a positive constant depending on its length. -/
theorem signedExtensionConstant_pos (seedCount count : ℕ) :
    0 < signedExtensionConstant seedCount count := by
  induction count with
  | zero => norm_num [signedExtensionConstant]
  | succ count ih => exact mul_pos (sq_pos_of_pos ih) (by positivity)

/-- Paper: a:classical-prime-minor-leading. An arbitrary already
proved history bound can be extended in any prescribed sequence of
coordinates. The original signed measures are retained at every step. -/
theorem signed_history_iteration_from (context : SignedDifferenceContext)
    (initial extensions : List SignedDifferenceAxis)
    (kernel : ℤ → ℤ → ℂ) (hsupport : context.Supported kernel)
    (value : ℝ) (hvalue : 0 ≤ value)
    (hinitial : value ≤ signedHistoryAverage context initial (fun history =>
      ‖signedRectangleMean context (signedHistoryKernel initial history kernel)‖)) :
    value ^ (2 ^ extensions.length) ≤
      signedExtensionConstant initial.length extensions.length *
        signedHistoryAverage context (extensions ++ initial) (fun history =>
          ‖signedRectangleMean context
            (signedHistoryKernel (extensions ++ initial) history kernel)‖) := by
  induction extensions with
  | nil =>
      simpa only [List.length_nil, pow_zero, pow_one, signedExtensionConstant,
        one_mul, List.nil_append] using hinitial
  | cons axis previous ih =>
      have h := signed_history_bound_extend context (previous ++ initial) axis kernel hsupport
        (value ^ (2 ^ previous.length))
        (signedExtensionConstant initial.length previous.length) (by positivity)
        (signedExtensionConstant_pos _ _).le ih
      simpa only [List.length_cons, List.length_append, List.cons_append,
        signedExtensionConstant, Nat.pow_succ, pow_mul] using h

/-- Paper: a:classical-prime-minor-leading. The complete higher
Type-II norm iteration starts at the true weighted bilinear sum and its
original column energy. Every further signed difference is actually
taken on the original zero-extended kernel. -/
theorem normalized_bilinear_signed_iteration (context : SignedDifferenceContext)
    (extensions : List SignedDifferenceAxis) (kernel : ℤ → ℤ → ℂ)
    (hsupport : context.Supported kernel) (rowWeight columnWeight : ℤ → ℂ)
    (hrow : ∀ row ∈ context.rows, ‖rowWeight row‖ ≤ 1)
    (henergy : 0 < ∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2) :
    signedBilinearNorm context kernel rowWeight columnWeight ^ (2 ^ (extensions.length + 2)) ≤
      signedExtensionConstant 2 extensions.length *
        signedHistoryAverage context (extensions ++ [.column, .row]) (fun history =>
          ‖signedRectangleMean context
            (signedHistoryKernel (extensions ++ [.column, .row]) history kernel)‖) := by
  have h := signed_history_iteration_from context [.column, .row] extensions kernel hsupport
    (signedBilinearNorm context kernel rowWeight columnWeight ^ 4) (by positivity)
    (signed_bilinear_fourth_le_history context kernel hsupport rowWeight columnWeight hrow henergy)
  have hexponent : 4 * 2 ^ extensions.length = 2 ^ (extensions.length + 2) := by
    rw [Nat.pow_add]
    norm_num
    omega
  rw [← pow_mul, hexponent] at h
  simpa only [List.length_cons, List.length_nil] using h

/-- A concrete difference schedule with the required total of `s` row
and `s-1` column differences, following the original two weighted steps. -/
def higherTypeIIExtensions (degree : ℕ) : List SignedDifferenceAxis :=
  List.replicate (degree - 2) .column ++ List.replicate (degree - 1) .row

/-- Paper: a:classical-prime-minor-leading. The concrete continuation
uses exactly the additional `2s-3` differences needed by the paper. -/
theorem higherTypeIIExtensions_length (degree : ℕ) (hdegree : 2 ≤ degree) :
    (higherTypeIIExtensions degree).length = 2 * degree - 3 := by
  simp only [higherTypeIIExtensions, List.length_append, List.length_replicate]
  omega

/-- Paper: a:classical-prime-minor-leading. The actual higher
Type-II iteration reaches the printed power `2^(2s-1)`, retaining the
original coefficient square norm and every original cutoff. -/
theorem higher_typeII_signed_iteration (context : SignedDifferenceContext)
    (degree : ℕ) (hdegree : 2 ≤ degree) (kernel : ℤ → ℤ → ℂ)
    (hsupport : context.Supported kernel) (rowWeight columnWeight : ℤ → ℂ)
    (hrow : ∀ row ∈ context.rows, ‖rowWeight row‖ ≤ 1)
    (henergy : 0 < ∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2) :
    signedBilinearNorm context kernel rowWeight columnWeight ^ (2 ^ (2 * degree - 1)) ≤
      signedExtensionConstant 2 (2 * degree - 3) *
        signedHistoryAverage context (higherTypeIIExtensions degree ++ [.column, .row])
          (fun history => ‖signedRectangleMean context
            (signedHistoryKernel (higherTypeIIExtensions degree ++ [.column, .row])
              history kernel)‖) := by
  have h := normalized_bilinear_signed_iteration context (higherTypeIIExtensions degree)
    kernel hsupport rowWeight columnWeight hrow henergy
  rw [higherTypeIIExtensions_length degree hdegree] at h
  simpa only [show 2 * degree - 3 + 2 = 2 * degree - 1 by omega] using h

end

end GelfondSarnak.GRH
