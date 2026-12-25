module

public import GelfondSarnak.Local.OffsetPolynomial
public import GelfondSarnak.Drawing.Upper.TreeDiscrepancy
public import GelfondSarnak.Drawing.Upper.AffineRoot
public import GelfondSarnak.Parameters.ActualTreeSteps

@[expose] public section

/-! # The exact original retained offsets inherit the proved upper-draw image bounds -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Polynomial Targets Parameters Drawing Filter

/-- Paper: original offset marginals in b:local-window. The exact original offset polynomial has
fourth-power discrepancy under each untouched upper law, uniformly in the fixed partner, all
siblings and every reference value. -/
theorem eventually_actual_retained_offset_discrepancy {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape),
      LocalRootTests grid datum → ∀ x : ℕ → ℤ,
      ∀ e : Fin (parameterTree fixed).pending.length,
      ∀ m : ℕ, m ≤ (leafCount fixed + shape.degree + 5) ^ shape.degree →
      ∀ law : FiniteLaw (Fin ((localRadix fixed (localEpsilon fixed) N) ^
          (2 * leafDifferenceExponent shape.degree (leafCount fixed) e.val))),
        (∀ f, ‖law.complex f‖ ≤
          (upperRadius (localRadix fixed (localEpsilon fixed) N)
            ((localRadix fixed (localEpsilon fixed) N : ℝ) ^
              leafExponent shape.degree (leafCount fixed) (e.val + 1)) (shape.degree - 1) ^ m)⁻¹ * linearPeak f) →
      ∀ label : LocalLabel shape, label ∈ fixed.retained →
      ∀ start referenceValue : ℝ, ∀ arc : ArcSet,
        |law.real (fun p => if
          ((((datum.polynomial label).eval (start +
            (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
              ((parameterTree fixed).pending.get e).creation : ℝ) * (p.val : ℝ)) - referenceValue) /
              grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
          3 * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(4 : ℝ)) := by
  filter_upwards [eventually_actual_upper_leaf_discrepancy fixed hs] with N hdiscrep
  intro grid datum hroot x e m hm law hdom label hlabel start referenceValue arc
  let D := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
    ((parameterTree fixed).pending.get e).creation
  have hh := hdiscrep grid datum hroot x e m hm law hdom
    (offsetPolynomial (datum.polynomial label) start D referenceValue grid.targetModulus)
    ((offsetPolynomial_natDegree_le _ _ _ _ _).trans_eq (datum.exactDegree label))
    (retained_offsetPolynomial_coeff fixed datum label hlabel ..) arc
  simpa only [offsetPolynomial_eval, D] using hh

/-- Paper: original offset marginals in b:local-window. In degree one, the same actual upper law
equidistributes every original retained offset, selected only after the law. -/
theorem local_affine_retained_offset_draw {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ)
    (hlo : grid.lowerHeight a < height) (hhi : height ≤ localUpperHeight fixed epsilon N a)
    (e : ℕ) :
    ∃ law : FiniteLaw (Fin ((localRadix fixed epsilon N) ^
        (2 * leafDifferenceExponent shape.degree (leafCount fixed) e))),
      (∀ p p', 0 < law.weight p → 0 < law.weight p' →
        circleNorm (((p.val : ℝ) - p'.val) *
          (datum.leading group / (localBaseRadix fixed epsilon N a : ℝ) ^ height)) ≤
            2 / (localRadix fixed epsilon N : ℝ) ^ 2) ∧
      (∀ f, ‖law.complex f‖ ≤ (localRadix fixed epsilon N : ℝ) ^ 2 * linearPeak f) ∧
      (∀ label : LocalLabel shape, label ∈ fixed.retained →
        ∀ start referenceValue : ℝ, ∀ arc : ArcSet,
        |law.real (fun p => if
          ((((datum.polynomial label).eval (start + (p.val : ℝ)) - referenceValue) / grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
          5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ))) := by
  obtain ⟨law, hsupport, hdom, hdisc⟩ := local_affine_upper_draw grid datum hs hroot hQ group a height hlo hhi e
  refine ⟨law, hsupport, hdom, ?_⟩
  intro label hlabel start referenceValue arc
  have heq (p : Fin ((localRadix fixed epsilon N) ^ (2 * leafDifferenceExponent shape.degree (leafCount fixed) e))) :
      ((datum.polynomial label).eval (start + (p.val : ℝ)) - referenceValue) / grid.targetModulus =
        (p.val : ℝ) * (datum.leading fixed.reference.1 / grid.targetModulus) +
          ((datum.polynomial label).eval start - referenceValue) / grid.targetModulus := by
    simpa only [offsetPolynomial_eval, one_mul] using
      affine_offsetPolynomial_eval fixed datum hs label hlabel start referenceValue grid.targetModulus (p.val : ℝ)
  simpa only [heq] using hdisc
    (((datum.polynomial label).eval start - referenceValue) / grid.targetModulus) arc

end GelfondSarnak.Local
