module

public import GelfondSarnak.Local.OffsetDiscrepancy
public import GelfondSarnak.Probability.CoordinateFubini

@[expose] public section

/-! # The last active cube coordinate uses its untouched original drawing law -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Polynomial Targets Parameters Drawing Filter
open scoped BigOperators

/-- The actual cube displacement at one stage, before averaging any independent difference pair. -/
def cubePairShift {κ : Type*} [Fintype κ] {B : ℕ}
    (mask : Finset κ) (draws : κ → Fin B × Fin B) : ℝ :=
  ∑ i ∈ mask, (((draws i).1.val : ℝ) - (draws i).2.val)

/-- Paper: original offset marginals in b:local-window. Fixing every partner and sibling leaves the
selected first draw with its exact coefficient one. -/
theorem cubePairShift_update {κ : Type*} [Fintype κ] [DecidableEq κ] {B : ℕ}
    (mask : Finset κ) (j : κ) (hj : j ∈ mask) (draws : κ → Fin B × Fin B) (p y : Fin B) :
    cubePairShift mask (Function.update draws j (p, y)) =
      cubePairShift (mask.erase j) draws - (y.val : ℝ) + (p.val : ℝ) := by
  unfold cubePairShift
  rw [← Finset.sum_erase_add mask _ hj, Function.update_self]
  have heq : (∑ i ∈ mask.erase j,
      (((Function.update draws j (p, y) i).1.val : ℝ) - (Function.update draws j (p, y) i).2.val)) =
      ∑ i ∈ mask.erase j, (((draws i).1.val : ℝ) - (draws i).2.val) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [heq]
  ring

/-- Paper: original offset marginals in b:local-window. A uniform bound for the untouched first draw
passes to the original independent cube-pair law; all partners and siblings are fixed first. -/
theorem independent_pair_offset_bound {κ : Type*} [Fintype κ] [DecidableEq κ] {B : ℕ}
    (laws : κ → FiniteLaw (Fin B)) (mask : Finset κ) (j : κ) (hj : j ∈ mask)
    (P : ℝ[X]) (start step referenceValue modulus : ℝ) (arc : ArcSet) (bound : ℝ)
    (hsingle : ∀ base : ℝ,
      (laws j).real (fun p => if
        ((((P.eval (base + step * (p.val : ℝ)) - referenceValue) / modulus : ℝ) : UnitAddCircle)) ∈ arc.carrier then 1 else 0) ≤ bound) :
    (FiniteLaw.independent (fun i => (laws i).prod (laws i))).real
      (fun draws => if
        ((((P.eval (start + step * cubePairShift mask draws) - referenceValue) / modulus : ℝ) : UnitAddCircle)) ∈ arc.carrier then 1 else 0) ≤ bound := by
  apply FiniteLaw.independent_pair_first_bound laws j _ bound
  intro draws y
  have heq (p : Fin B) :
      start + step * cubePairShift mask (Function.update draws j (p, y)) =
        (start + step * (cubePairShift (mask.erase j) draws - (y.val : ℝ))) + step * (p.val : ℝ) := by
    rw [cubePairShift_update mask j hj draws p y]
    ring
  simpa only [heq] using hsingle (start + step * (cubePairShift (mask.erase j) draws - (y.val : ℝ)))

/-- Paper: original offset marginals in b:local-window. Every nonzero cube pattern has the required
original one-offset mass bound at its active stage, from the original root tests and actual leaf
steps. No partner, sibling or later drawing law is conditioned upon. -/
theorem eventually_actual_retained_pair_mass {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape),
      LocalRootTests grid datum → ∀ x : ℕ → ℤ,
      ∀ e : Fin (parameterTree fixed).pending.length,
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      ∀ (mask : Finset κ), mask.Nonempty →
      ∀ m : κ → ℕ, (∀ j, m j ≤ (leafCount fixed + shape.degree + 5) ^ shape.degree) →
      ∀ laws : κ → FiniteLaw (Fin ((localRadix fixed (localEpsilon fixed) N) ^
          (2 * leafDifferenceExponent shape.degree (leafCount fixed) e.val))),
        (∀ j f, ‖(laws j).complex f‖ ≤
          (upperRadius (localRadix fixed (localEpsilon fixed) N)
            ((localRadix fixed (localEpsilon fixed) N : ℝ) ^
              leafExponent shape.degree (leafCount fixed) (e.val + 1)) (shape.degree - 1) ^ m j)⁻¹ * linearPeak f) →
      ∀ label : LocalLabel shape, label ∈ fixed.retained →
      ∀ start referenceValue : ℝ, ∀ arc : ArcSet,
      (FiniteLaw.independent (fun j => (laws j).prod (laws j))).real
        (fun draws => if
          ((((datum.polynomial label).eval (start +
            (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
              ((parameterTree fixed).pending.get e).creation : ℝ) * cubePairShift mask draws) - referenceValue) /
              grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) ≤
          arc.length + 3 * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(4 : ℝ)) := by
  filter_upwards [eventually_actual_retained_offset_discrepancy fixed hs] with N hdiscrep
  intro grid datum hroot x e κ _ _ mask hmask m hm laws hdom label hlabel start referenceValue arc
  obtain ⟨j, hj⟩ := hmask
  apply independent_pair_offset_bound laws mask j hj
  intro base
  have hh := hdiscrep grid datum hroot x e (m j) (hm j) (laws j) (hdom j)
    label hlabel base referenceValue arc
  have hupper := (abs_le.mp hh).2
  linarith

end GelfondSarnak.Local
