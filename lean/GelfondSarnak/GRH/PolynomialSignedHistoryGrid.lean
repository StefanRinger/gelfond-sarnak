import GelfondSarnak.GRH.PolynomialSignedTypeII
import GelfondSarnak.GRH.PolynomialSignedMass

/-!
# The exact signed measure behind the mixed norm iteration

Recursive displacement histories are explicitly identified with the
finite signed box whose positive product fibers were counted previously.
The correspondence preserves every original reciprocal-width factor.
No independent-pair draw distribution is substituted for this measure.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Classical
open scoped BigOperators


/-- Paper: a:classical-typeII-second. An integer interval has exactly
its original natural length. -/
theorem signed_interval_card (start : ℤ) (length : ℕ) :
    (Finset.Ico start (start + (length : ℤ))).card = length := by
  rw [Int.card_Ico]
  simp

/-- The actual two original intervals and both of their complete signed
displacement sets form a signed-differencing context. -/
def signedIntervalContext (rowStart columnStart : ℤ) (rowLength columnLength : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) : SignedDifferenceContext where
  rows := Finset.Ico rowStart (rowStart + (rowLength : ℤ))
  columns := Finset.Ico columnStart (columnStart + (columnLength : ℤ))
  rowShifts := Finset.Ioo (-(rowLength : ℤ)) (rowLength : ℤ)
  columnShifts := Finset.Ioo (-(columnLength : ℤ)) (columnLength : ℤ)
  rowPositive := by simpa only [signed_interval_card] using hrow
  columnPositive := by simpa only [signed_interval_card] using hcolumn
  rowPairs := fun _ hfirst _ hsecond =>
    interval_difference_mem_shift_box rowStart rowLength hfirst hsecond
  columnPairs := fun _ hfirst _ hsecond =>
    interval_difference_mem_shift_box columnStart columnLength hfirst hsecond
  rowMass := by simpa only [signed_interval_card] using signed_shift_box_card_le rowLength
  columnMass := by simpa only [signed_interval_card] using signed_shift_box_card_le columnLength

/-- Paper: a:classical-prime-minor-leading. For actual intervals the
displacement set is exactly the full signed box at the original width. -/
theorem signedIntervalContext_full_shifts (rowStart columnStart : ℤ)
    (rowLength columnLength : ℕ) (hrow : 0 < rowLength) (hcolumn : 0 < columnLength)
    (axis : SignedDifferenceAxis) :
    let context := signedIntervalContext rowStart columnStart rowLength columnLength hrow hcolumn
    context.shifts axis = Finset.Ioo (-(context.width axis : ℤ)) (context.width axis : ℤ) := by
  cases axis <;>
    simp only [signedIntervalContext, SignedDifferenceContext.shifts,
      SignedDifferenceContext.width, signed_interval_card]

/-- The actual finite set of all displacement histories, before any
kernel values are supplied. -/
def signedHistoryFinset (context : SignedDifferenceContext) :
    (axes : List SignedDifferenceAxis) → Finset (SignedDifferenceHistory axes)
  | [] => {PUnit.unit}
  | axis :: previous => (signedHistoryFinset context previous).product (context.shifts axis)

/-- The product of the original box widths occurring in the history. -/
def signedHistoryWidthProduct (context : SignedDifferenceContext) :
    List SignedDifferenceAxis → ℕ
  | [] => 1
  | axis :: previous => context.width axis * signedHistoryWidthProduct context previous

/-- The original axes in the exact coordinate order of the history. -/
def signedHistoryAxes : (axes : List SignedDifferenceAxis) → Fin axes.length → SignedDifferenceAxis
  | [] => Fin.elim0
  | axis :: previous => Fin.cons axis (signedHistoryAxes previous)

/-- The actual signed increments in their original coordinate order. -/
def signedHistoryVector : (axes : List SignedDifferenceAxis) →
    SignedDifferenceHistory axes → Fin axes.length → ℤ
  | [], _ => Fin.elim0
  | _axis :: previous, history => Fin.cons history.2 (signedHistoryVector previous history.1)

/-- Explicit reconstruction of a complete displacement history. -/
def signedVectorHistory : (axes : List SignedDifferenceAxis) →
    (Fin axes.length → ℤ) → SignedDifferenceHistory axes
  | [], _ => PUnit.unit
  | _axis :: previous, vector =>
      (signedVectorHistory previous (fun i => vector i.succ), vector 0)

/-- The original width of each vector coordinate. -/
def signedHistoryWidths (context : SignedDifferenceContext) (axes : List SignedDifferenceAxis) :
    Fin axes.length → ℕ := fun i => context.width (signedHistoryAxes axes i)

/-- Paper: a:classical-product-grid. Recording every actual signed
increment loses no history information. -/
theorem signedVectorHistory_left_inverse (axes : List SignedDifferenceAxis)
    (history : SignedDifferenceHistory axes) :
    signedVectorHistory axes (signedHistoryVector axes history) = history := by
  induction axes with
  | nil => cases history; rfl
  | cons axis previous ih =>
      rcases history with ⟨old, shift⟩
      simp only [signedVectorHistory, signedHistoryVector, Fin.cons_zero, Fin.cons_succ, ih]
      rfl

/-- Paper: a:classical-product-grid. Every signed vector gives
exactly the recorded vector after explicit history reconstruction. -/
theorem signedVectorHistory_right_inverse (axes : List SignedDifferenceAxis)
    (vector : Fin axes.length → ℤ) :
    signedHistoryVector axes (signedVectorHistory axes vector) = vector := by
  induction axes with
  | nil => funext i; exact Fin.elim0 i
  | cons axis previous ih =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact congrFun (ih (fun j => vector j.succ)) j

/-- Paper: a:classical-product-grid. The history-to-vector map is
injective, so no artificial multiplicity enters the product fibers. -/
theorem signedHistoryVector_injective (axes : List SignedDifferenceAxis) :
    Function.Injective (signedHistoryVector axes) := by
  intro first second heq
  have h := congrArg (signedVectorHistory axes) heq
  simpa only [signedVectorHistory_left_inverse] using h

/-- Paper: a:classical-product-grid. Membership in the original
history box means membership of every recorded increment in its own
unchanged displacement set. -/
theorem mem_signedHistoryFinset (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (history : SignedDifferenceHistory axes) :
    history ∈ signedHistoryFinset context axes ↔
      ∀ i : Fin axes.length,
        signedHistoryVector axes history i ∈ context.shifts (signedHistoryAxes axes i) := by
  induction axes with
  | nil =>
      cases history
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        exact Finset.mem_singleton_self PUnit.unit
  | cons axis previous ih =>
      rcases history with ⟨old, shift⟩
      change (old, shift) ∈ ((signedHistoryFinset context previous).product
          (context.shifts axis) : Finset (SignedDifferenceHistory previous × ℤ)) ↔
        ∀ i : Fin (previous.length + 1),
          (Fin.cons shift (signedHistoryVector previous old) : Fin (previous.length + 1) → ℤ) i ∈
            context.shifts
              ((Fin.cons axis (signedHistoryAxes previous) :
                Fin (previous.length + 1) → SignedDifferenceAxis) i)
      simp only [Finset.product_eq_sprod, Finset.mem_product, ih, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact and_comm

/-- Paper: a:classical-product-grid. The full normalization product
is positive for every prescribed list of coordinates. -/
theorem signedHistoryWidthProduct_pos (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) :
    0 < signedHistoryWidthProduct context axes := by
  induction axes with
  | nil => norm_num [signedHistoryWidthProduct]
  | cons axis previous ih => exact Nat.mul_pos (context.width_pos axis) ih

/-- Paper: a:classical-product-grid. The recursive history
normalization is exactly the original product of its coordinate widths. -/
theorem signedHistoryWidthProduct_eq_prod (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) :
    signedHistoryWidthProduct context axes = ∏ i : Fin axes.length, signedHistoryWidths context axes i := by
  induction axes with
  | nil => simp only [signedHistoryWidthProduct, signedHistoryWidths, List.length_nil, Fin.prod_univ_zero]
  | cons axis previous ih =>
      simp only [signedHistoryWidthProduct, signedHistoryWidths, signedHistoryAxes,
        List.length_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at ih ⊢
      rw [ih]

/-- Paper: a:classical-product-grid. Iterated original displacement
averaging is precisely the sum over all actual histories divided by the
product of the original widths. -/
theorem signedHistoryAverage_eq_sum (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (value : SignedDifferenceHistory axes → ℝ) :
    signedHistoryAverage context axes value =
      (∑ history ∈ signedHistoryFinset context axes, value history) /
        (signedHistoryWidthProduct context axes : ℝ) := by
  induction axes with
  | nil =>
      change PUnit → ℝ at value
      change value PUnit.unit =
        (∑ history ∈ ({PUnit.unit} : Finset PUnit), value history) / ((1 : ℕ) : ℝ)
      simp only [Finset.sum_singleton, Nat.cast_one, div_one]
  | cons axis previous ih =>
      change (SignedDifferenceHistory previous × ℤ) → ℝ at value
      change signedHistoryAverage context previous (fun history =>
          signedAxisAverage context axis (fun shift => value (history, shift))) =
        (∑ history ∈ ((signedHistoryFinset context previous).product
          (context.shifts axis) : Finset (SignedDifferenceHistory previous × ℤ)), value history) /
          ((context.width axis * signedHistoryWidthProduct context previous : ℕ) : ℝ)
      rw [ih, Finset.product_eq_sprod, Finset.sum_product, Nat.cast_mul]
      simp only [signedAxisAverage]
      rw [← Finset.sum_div, div_div]

/-- Paper: a:classical-product-grid. The full signed-history measure
is identified exactly with the previously counted signed product box.
This is a bijection of the original data, not a change to independent draws. -/
theorem signedHistoryAverage_eq_signed_grid (context : SignedDifferenceContext)
    (hfull : ∀ axis, context.shifts axis =
      Finset.Ioo (-(context.width axis : ℤ)) (context.width axis : ℤ))
    (axes : List SignedDifferenceAxis) (value : (Fin axes.length → ℤ) → ℝ) :
    signedHistoryAverage context axes (fun history => value (signedHistoryVector axes history)) =
      (∑ vector ∈ signedIncrementBox (signedHistoryWidths context axes), value vector) /
        ((∏ i : Fin axes.length, signedHistoryWidths context axes i : ℕ) : ℝ) := by
  rw [signedHistoryAverage_eq_sum, signedHistoryWidthProduct_eq_prod]
  congr 1
  apply Finset.sum_bij (fun history _ => signedHistoryVector axes history)
  · intro history hhistory
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := (mem_signedHistoryFinset context axes history).mp hhistory i
    simpa only [hfull, signedHistoryWidths] using h
  · intro first _ second _ heq
    exact signedHistoryVector_injective axes heq
  · intro vector hvector
    refine ⟨signedVectorHistory axes vector, ?_, signedVectorHistory_right_inverse axes vector⟩
    apply (mem_signedHistoryFinset context axes _).mpr
    intro i
    rw [signedVectorHistory_right_inverse]
    have h := Fintype.mem_piFinset.mp hvector i
    simpa only [hfull, signedHistoryWidths] using h
  · intro history _
    rfl

/-- Paper: a:classical-product-grid. The exact signed iteration
measure now receives the proved zero-fiber and positive-product bounds.
Every reciprocal coordinate width and every zero displacement is retained. -/
theorem signed_history_kernel_sum_normalized (context : SignedDifferenceContext)
    (hfull : ∀ axis, context.shifts axis =
      Finset.Ioo (-(context.width axis : ℤ)) (context.width axis : ℤ))
    (axes : List SignedDifferenceAxis) (height alpha : ℝ) (hheight : 0 ≤ height) :
    signedHistoryAverage context axes (fun history =>
      linearMinorKernel height
        (alpha * ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ))) ≤
      (2 : ℝ) ^ (axes.length - 1) * height *
        (∑ i : Fin axes.length, (signedHistoryWidths context axes i : ℝ)⁻¹) +
      (2 : ℝ) ^ axes.length *
        ((∑ product ∈ Finset.Icc 1 (∏ i : Fin axes.length, signedHistoryWidths context axes i),
          (Arithmetic.divisorCount axes.length product : ℝ) *
            linearMinorKernel height (alpha * (product : ℝ))) /
          ((∏ i : Fin axes.length, signedHistoryWidths context axes i : ℕ) : ℝ)) := by
  rw [signedHistoryAverage_eq_signed_grid context hfull axes
    (fun vector => linearMinorKernel height (alpha * ∏ i : Fin axes.length, ((vector i).natAbs : ℝ)))]
  exact signed_grid_kernel_sum_normalized (signedHistoryWidths context axes)
    (fun i => context.width_pos _) height alpha hheight

end

end GelfondSarnak.GRH
