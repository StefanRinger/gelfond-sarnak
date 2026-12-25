import GelfondSarnak.Local.AffineEpsilonUpper

/-! # A uniform actual affine upper estimate at smaller epsilon

Every radix, original interval and finite population budget is paid at
one threshold. The actual direction count and error coefficient are
chosen using the supplied epsilon before any original data or weights.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-iteration, b:local-window. The complete original
affine upper estimate holds at every fixed smaller positive epsilon.
The actual Q^200 laws, original windows and both original intervals are
retained. All numerical and cardinality budgets are discharged before
the digit weights, datum and frequency are supplied. -/
theorem eventually_affine_upper_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape)
      (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
      (hQ : 4 ≤ localRadix fixed epsilon N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := affineDirectionsAtEpsilon fixed epsilon
    let family := affineOriginalFamily grid datum hs hroot hQ a (originalUpperFallback grid) hfallback
    letI : Nonempty (Fin (localOuterLength N)) :=
      ⟨⟨0, affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    ‖localInnerMean fixed epsilon N weights datum‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
        (FiniteLaw.uniform (Fin (localOuterLength N))).real
          (fun x => affinePairTerminalAtEpsilon fixed grid weights datum pairs (x.val : ℤ))) +
      affineUpperErrorAtEpsilon fixed epsilon a / localRadix fixed epsilon N := by
  filter_upwards [eventually_original_grid_sizes_atEpsilon fixed hepsilon,
    eventually_local_height_cap_atEpsilon fixed hepsilon,
    eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller,
    eventually_affine_cube_budget_atEpsilon fixed hs hepsilon hsmaller
      (affineDirectionsAtEpsilon fixed epsilon)] with N hgrid hheight hstrict hbudget
  intro hN grid weights datum hroot hQ hfallback
  have hcount := originalUpperWindows_card_le_atEpsilon grid (fun b => (hheight grid b).2)
  have htwist := (affineDirectionsAtEpsilon_bounds fixed epsilon).2
  have hcap := (affineDirectionsAtEpsilon_bounds fixed epsilon).1
  exact affine_upper_family_atEpsilon fixed hs hN grid weights datum hroot hQ
    (fun b => (hstrict grid b).le) (fun b => (hgrid b).2.2.2) (fun b => (hgrid b).1)
    (a := affineDirectionsAtEpsilon fixed epsilon) (by omega) htwist (hcount.trans hcap) hcount
    (hbudget _ le_rfl).1 (hbudget _ le_rfl).2 (originalUpperFallback grid) hfallback

end GelfondSarnak.Local
