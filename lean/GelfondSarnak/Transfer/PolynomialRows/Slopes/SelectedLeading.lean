module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.ActualTests
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.Cancellation

@[expose] public section

/-! The leading degree for each actual lower test is selected from the
original polynomial and multiplier data. Exact same-group cancellation
selects degree `s - 2`; every other test uses degree `s - 1`. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual local slope polynomial, with the original multiplier,
position, origin, clearing factor and step scale. -/
def originalSlopePolynomial {Label : Type*} (P : ℝ[X])
    (multiplier position : Label → ℝ) (center b D u : ℝ) (label : Label) : ℝ[X] :=
  C (b * D * u) * inputSlopePolynomial P (multiplier label) (position label) center

/-- The exact cancellation case keeps the original multiplier equality
and the exact rational frequency relation, before reduction modulo one. -/
def lowerSlopeCancellation {Label : Type*} {H Q : ℕ}
    (multiplier : Label → ℝ) (modulus : Label → ℕ → ℝ)
    (reference : Label) (target : ℝ) (i : LowerTestIndex Label H Q) : Prop :=
  multiplier i.label = multiplier reference ∧
    (i.frequency : ℝ) / modulus i.label i.height + (i.targetFrequency : ℝ) / target = 0

/-- The selected degree of a genuine lower test. -/
def selectedSlopeOrder {Label : Type*} {H Q : ℕ} (degree : ℕ)
    (multiplier : Label → ℝ) (modulus : Label → ℕ → ℝ)
    (reference : Label) (target : ℝ) (i : LowerTestIndex Label H Q) : ℕ :=
  if lowerSlopeCancellation multiplier modulus reference target i then degree - 2 else degree - 1

/-- The selected actual leading coefficient before multiplication by the
original row variable. Both branches retain every original parameter. -/
def selectedSlopeBeta {Label : Type*} {H Q : ℕ} (degree : ℕ)
    (leading : ℝ) (multiplier position : Label → ℝ) (b D : ℝ)
    (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ)
    (i : LowerTestIndex Label H Q) : ℝ :=
  if lowerSlopeCancellation multiplier modulus reference target i then
    multibaseDifferenceLeading degree leading (multiplier reference)
      (position i.label) (position reference) b D target i.targetFrequency
  else
    multibaseSlopeLeading degree leading (multiplier i.label) (multiplier reference)
      b D (modulus i.label i.height) target i.frequency i.targetFrequency

/-- The original slope is the actual derivative of the transformed
input polynomial at the original translated point. -/
theorem originalSlopePolynomial_eval {Label : Type*} (P : ℝ[X])
    (multiplier position : Label → ℝ) (center b D u x : ℝ) (label : Label) :
    (originalSlopePolynomial P multiplier position center b D u label).eval x =
      b * D * u * (scaledInputPolynomial P (multiplier label) (position label)).derivative.eval
        (center + x) := by
  simp only [originalSlopePolynomial, eval_mul, eval_C, inputSlopePolynomial_eval]

/-- The actual finite lower-test polynomial is the genuine multibase
mixed derivative polynomial, with exactly the same origin and scales. -/
theorem lowerTestPolynomial_originalSlope {Label : Type*} {H Q : ℕ}
    (P : ℝ[X]) (multiplier position : Label → ℝ) (center b D u : ℝ)
    (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ)
    (i : LowerTestIndex Label H Q) :
    lowerTestPolynomial (originalSlopePolynomial P multiplier position center b D u)
      modulus reference target i =
      multibaseSlopePolynomial P (multiplier i.label) (position i.label)
        (multiplier reference) (position reference) center b u D
        (modulus i.label i.height) target i.frequency i.targetFrequency := by
  simp only [lowerTestPolynomial, originalSlopePolynomial, multibaseSlopePolynomial]
  rw [show b * u * D = b * D * u by ring]
  ring

/-- Both genuine branches have degree strictly below the input degree. -/
theorem selectedSlopeOrder_lt {Label : Type*} {H Q degree : ℕ} (hdegree : 2 ≤ degree)
    (multiplier : Label → ℝ) (modulus : Label → ℕ → ℝ)
    (reference : Label) (target : ℝ) (i : LowerTestIndex Label H Q) :
    selectedSlopeOrder degree multiplier modulus reference target i < degree := by
  unfold selectedSlopeOrder
  split_ifs <;> omega

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The chosen degree
actually bounds each original finite lower-test polynomial. -/
theorem original_lowerTest_selected_degree {Label : Type*} {H Q degree : ℕ}
    (P : ℝ[X]) (hdegree : 2 ≤ degree) (hP : P.natDegree ≤ degree)
    (multiplier position : Label → ℝ) (center b D u : ℝ)
    (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ)
    (i : LowerTestIndex Label H Q) :
    (lowerTestPolynomial (originalSlopePolynomial P multiplier position center b D u)
      modulus reference target i).natDegree ≤
        selectedSlopeOrder degree multiplier modulus reference target i := by
  rw [lowerTestPolynomial_originalSlope]
  unfold selectedSlopeOrder
  split_ifs with hc
  · have hm := hc.1
    rw [hm]
    exact multibaseSlopePolynomial_cancelled_degree P hdegree hP
      (multiplier reference) (position i.label) (position reference) center b u D
      (modulus i.label i.height) target i.frequency i.targetFrequency hc.2
  · exact multibaseSlopePolynomial_degree hP _ _ _ _ _ _ _ _ _ _ _ _

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The selected
coefficient of each actual original test is exactly `beta * u`, including
the constant selected degree for quadratic same-group cancellation. -/
theorem original_lowerTest_selected_coefficient {Label : Type*} {H Q degree : ℕ}
    (P : ℝ[X]) (hdegree : 2 ≤ degree) (hP : P.natDegree ≤ degree)
    (multiplier position : Label → ℝ) (center b D u : ℝ)
    (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ)
    (i : LowerTestIndex Label H Q) :
    (lowerTestPolynomial (originalSlopePolynomial P multiplier position center b D u)
      modulus reference target i).coeff
        (selectedSlopeOrder degree multiplier modulus reference target i) =
      selectedSlopeBeta degree (P.coeff degree) multiplier position b D modulus reference target i * u := by
  rw [lowerTestPolynomial_originalSlope]
  unfold selectedSlopeOrder selectedSlopeBeta
  split_ifs with hc
  · have hm := hc.1
    rw [hm, multibaseSlopePolynomial_cancelled_next P hdegree hP
      (multiplier reference) (position i.label) (position reference) center b u D
      (modulus i.label i.height) target i.frequency i.targetFrequency hc.2]
    ring
  · rw [multibaseSlopePolynomial_top (by omega) hP]
    ring

end
end GelfondSarnak.Transfer.PolynomialRows
