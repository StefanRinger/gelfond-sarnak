module

public import GelfondSarnak.Drawing.Upper.Inheritance

@[expose] public section

/-! # Upper image discrepancy from the original root tests and the actual tree -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Polynomial Filter Classical Targets Parameters

/-- Paper: b:sp-inherit. The original root tests give fourth-power discrepancy for every actual
upper leaf law. The common threshold precedes all admissible monomial counts, all leaves, all
prefixes, all weights and all lower coefficients. -/
theorem eventually_actual_upper_leaf_discrepancy {shape : LocalShape} (fixed : LocalFixed shape)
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
      ∀ P : ℝ[X], P.natDegree ≤ shape.degree →
        P.coeff shape.degree = datum.leading fixed.reference.1 *
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
            ((parameterTree fixed).pending.get e).creation : ℝ) ^ shape.degree / grid.targetModulus →
      ∀ arc : ArcSet,
        |law.real (fun p => if ((P.eval (p.val : ℝ) : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
          3 * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(4 : ℝ)) := by
  have hall := Filter.eventually_all.mpr (fun e : Fin (parameterTree fixed).pending.length =>
    Filter.eventually_all.mpr (fun m : Fin ((leafCount fixed + shape.degree + 5) ^ shape.degree + 1) =>
      eventual_upper_leaf_discrepancy hs (leafCount fixed) e.val (Nat.le_of_lt_succ m.isLt)))
  filter_upwards [(tendsto_localRadix fixed).eventually hall,
    eventually_actualTree_leaf_inheritance fixed hs, eventual_local_radix_bounds fixed,
    eventually_gt_atTop (1 : ℝ)] with N hdiscrep hinherit hradix hN
  intro grid datum hroot x e m hm law hdom P hP hcoeff arc
  apply hdiscrep e ⟨m, Nat.lt_succ_of_le hm⟩ law hdom P hP _ arc
  intro k hk hkbound
  rw [hcoeff]
  apply inherited_radix_nonresonance hN _
    (leafDifferenceExponent shape.degree (leafCount fixed) e.val)
    (hinherit grid datum hroot x e) k hk hkbound
  have hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N :=
    (hradix.2 fixed.reference.2.1).2.2.trans
      (localBaseRadix_le_selected fixed _ _ fixed.reference.2.1)
  exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega)

end GelfondSarnak.Drawing
