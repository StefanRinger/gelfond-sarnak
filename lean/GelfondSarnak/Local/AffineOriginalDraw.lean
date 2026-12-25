module

public import GelfondSarnak.Local.OffsetPairs

@[expose] public section

/-! # The prescribed affine stage uses exactly `B₁ = Q^200` -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Probability

/-- The paper's separate affine-stage drawing space, without nonlinear leaf exponents. -/
abbrev AffineOriginalDrawSample {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) :=
  Fin (localRadix fixed epsilon N ^ 200)

/-- Paper: b:sp-upperdraw, b:sp-inherit. The original affine root hypotheses select a true law on
exactly `Q^200` values, with cancellation support, Fourier domination and all original
retained-offset discrepancies simultaneously. -/
theorem local_affine_original_draw {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ)
    (hlo : grid.lowerHeight a < height) (hhi : height ≤ localUpperHeight fixed epsilon N a) :
    ∃ law : FiniteLaw (AffineOriginalDrawSample fixed epsilon N),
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
  obtain ⟨law, hsupport, hdom, hdisc⟩ := affine_upper_draw (B := localRadix fixed epsilon N ^ 200)
    hQ (by simp only [Nat.cast_pow, le_refl])
    (datum.leading group / (localBaseRadix fixed epsilon N a : ℝ) ^ height)
    (datum.leading fixed.reference.1 / grid.targetModulus)
    (local_affine_upper_tests grid datum hs hroot group a height hlo hhi)
  refine ⟨law, hsupport, hdom, ?_⟩
  intro label hlabel start referenceValue arc
  have heq (p : AffineOriginalDrawSample fixed epsilon N) :
      ((datum.polynomial label).eval (start + (p.val : ℝ)) - referenceValue) / grid.targetModulus =
        (p.val : ℝ) * (datum.leading fixed.reference.1 / grid.targetModulus) +
          ((datum.polynomial label).eval start - referenceValue) / grid.targetModulus := by
    simpa only [offsetPolynomial_eval, one_mul] using
      affine_offsetPolynomial_eval fixed datum hs label hlabel start referenceValue grid.targetModulus (p.val : ℝ)
  simpa only [heq] using hdisc
    (((datum.polynomial label).eval start - referenceValue) / grid.targetModulus) arc

/-- Paper: original offset marginals in b:local-window. The exact affine `Q^200` law retains its
original one-offset bound through every adaptive future and every nonempty cube pattern. -/
theorem local_affine_original_history_draw {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ)
    (hlo : grid.lowerHeight a < height) (hhi : height ≤ localUpperHeight fixed epsilon N a) :
    ∃ law : FiniteLaw (AffineOriginalDrawSample fixed epsilon N),
      (∀ p p', 0 < law.weight p → 0 < law.weight p' →
        circleNorm (((p.val : ℝ) - p'.val) *
          (datum.leading group / (localBaseRadix fixed epsilon N a : ℝ) ^ height)) ≤
            2 / (localRadix fixed epsilon N : ℝ) ^ 2) ∧
      (∀ f, ‖law.complex f‖ ≤ (localRadix fixed epsilon N : ℝ) ^ 2 * linearPeak f) ∧
      ∀ (κ υ : Type) [Fintype κ] [DecidableEq κ] [Fintype υ],
      ∀ (mask : Finset κ), mask.Nonempty →
      ∀ (n tail : ℕ) (uniforms : ℕ → FiniteLaw υ)
        (kernel : CausalDrawingKernel
          (κ → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N) υ),
        (∀ d u, kernel n d u = FiniteLaw.independent (fun _ : κ => law.prod law)) →
      ∀ (start referenceValue :
        History (κ → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N) n →
          History υ ((n + 1) + tail) → ℝ),
      ∀ label : LocalLabel shape, label ∈ fixed.retained → ∀ arc : ArcSet,
      (causalJointLaw uniforms kernel ((n + 1) + tail)).real
        (fun h =>
          let active := historyPrefix (n + 1) tail h.1
          if ((((datum.polynomial label).eval (start active.1 h.2 + cubePairShift mask active.2) - referenceValue active.1 h.2) /
              grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) ≤
          arc.length + 5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ)) := by
  obtain ⟨law, hsupport, hdom, hdisc⟩ :=
    local_affine_original_draw grid datum hs hroot hQ group a height hlo hhi
  refine ⟨law, hsupport, hdom, ?_⟩
  intro κ υ _ _ _ mask hmask n tail uniforms kernel hkernel start referenceValue label hlabel arc
  apply causalJointLaw_last_active_bound uniforms kernel n tail
    (fun active u => if ((((datum.polynomial label).eval (start active.1 u + cubePairShift mask active.2) -
      referenceValue active.1 u) / grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0)
    (arc.length + 5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ)))
  intro u d
  rw [hkernel]
  obtain ⟨j, hj⟩ := hmask
  have hh := independent_pair_offset_bound (fun _ : κ => law) mask j hj (datum.polynomial label)
    (start d u) 1 (referenceValue d u) grid.targetModulus arc
    (arc.length + 5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ))) (fun base => by
      have hd := hdisc label hlabel base (referenceValue d u) arc
      have hb := (abs_le.mp hd).2
      simp only [one_mul]
      linarith)
  simpa only [one_mul] using hh

end GelfondSarnak.Local
