module

public import GelfondSarnak.Parameters.TreeCausalPlan
public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # The literal formal coefficients in the actual finite tree -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets
open scoped BigOperators

/-- The root translation has coefficient one; every other translation uses its already constructed
step. -/
def translationStep (steps : ℕ → ℕ) (j : ℕ) : ℕ := if j = 0 then 1 else steps j

/-- The fixed part of the polynomial reads only the stored earlier processing prefix. -/
def recordFixedShift {shape : LocalShape} (r : ProcessingRecord shape) (steps : ℕ → ℕ)
    (x : ℕ → ℤ) : ℝ :=
  (r.earlier.map (fun j => (translationStep steps j : ℝ) * (x j : ℝ))).sum

/-- The formal variables are the outer translation `T'` followed by all previously pending nodes. -/
def recordVariableSteps {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (steps : ℕ → ℕ) (j : Fin (1 + r.pendingOther.length)) : ℝ :=
  if hj : j.val = 0 then datum.step
  else steps (r.pendingOther.get ⟨j.val - 1, by have := j.isLt; omega⟩)

/-- The original real polynomial attached to one position at an internal node. -/
def recordPolynomial {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (label : Fin (shape.positionCount r.node.base)) : Polynomial ℝ :=
  datum.polynomial (r.node.group, ⟨r.node.base, label⟩)

/-- The exact formal divided derivative in `b:sp-formal`, before division by a child modulus. -/
def recordFormalPolynomial {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (steps : ℕ → ℕ) (x : ℕ → ℤ)
    (label : Fin (shape.positionCount r.node.base)) : MvPolynomial (Fin (1 + r.pendingOther.length)) ℝ :=
  formalDerivativePolynomial (recordPolynomial datum r label) r.node.order (steps r.node.creation)
    (recordFixedShift r steps x) (recordVariableSteps datum r steps)

/-- Paper: `b:sp-formal`, the literal parent polynomial has exactly the required degree budget. -/
theorem recordFormalPolynomial_degree {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (steps : ℕ → ℕ) (x : ℕ → ℤ)
    (label : Fin (shape.positionCount r.node.base)) :
    (recordFormalPolynomial datum r steps x label).totalDegree ≤ shape.degree - r.node.order := by
  exact formalDerivativePolynomial_degree _ (datum.exactDegree _).le _ _ _ _

/-- The largest modulus of the child's literal rounded height band. -/
def treeChildModulus {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (u : BandNode shape) : ℝ :=
  (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ^ nodeUpperHeight grid u

/-- The exact numbered coefficient callback. Its root branch is the original leading coefficient,
and its nonroot branch is the complete padded list of literal formal coefficients. -/
def treeCausalCoefficients {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) : CausalCoefficients (treeCausalPlan fixed hs) := by
  intro i steps j
  let u := treeNode fixed i
  by_cases hp : u.parent = 0
  · exact (datum.returnModulus : ℝ) ^ shape.degree * datum.leading u.group / treeChildModulus grid u
  · let r := parentRecord fixed u (List.get_mem _ _) hp
    have hr : r ∈ (parameterTree fixed).processed := (parentRecord_spec fixed u (List.get_mem _ _) hp).1
    have hcount : (treeCausalPlan fixed hs).coefficients i = r.coefficients := by
      simp only [treeCausalPlan, treeParentCoefficients, u, dif_neg hp, r]
    let index : Fin r.coefficients := ⟨j.val, by rw [← hcount]; exact j.isLt⟩
    exact formalCoefficientList (parameterTree_processed_orders fixed hs r hr).2.le
      (recordFormalPolynomial datum r steps x) index / treeChildModulus grid u

/-- Paper: `b:sp-formal`, the root coefficient is unchanged by all previous choices and all
translation variables. -/
theorem treeCausalCoefficients_root {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length)
    (steps : ℕ → ℕ) (hp : (treeNode fixed i).parent = 0)
    (j : Fin ((treeCausalPlan fixed hs).coefficients i)) :
    treeCausalCoefficients fixed hs grid datum x i steps j =
      (datum.returnModulus : ℝ) ^ shape.degree * datum.leading (treeNode fixed i).group /
        treeChildModulus grid (treeNode fixed i) := by
  simp only [treeCausalCoefficients, dif_pos hp]

end GelfondSarnak.Parameters
