module

public import GelfondSarnak.Parameters.TreeCoefficients

@[expose] public section

/-! # The complete analytic selection on the literal parameter tree -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter

/-- The literal step recursion uses the given root modulus and the full formal coefficient callback.
-/
def actualTreeSteps {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (length : ℕ) : ℕ → ℕ :=
  causalSteps (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1) grid.targetModulus
    (treeCausalCoefficients fixed hs grid datum x) datum.returnModulus length

/-- Paper: `b:sp-root`, `b:sp-step`, every root choice of the actual finite tree uses a supplied
root test at an allowed original height. -/
theorem actualTree_root_tests {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (hN : 1 < N)
    (hradix : ∀ a, (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) ≤ N ^ localEpsilon fixed ∧
      2 ≤ localBaseRadix fixed (localEpsilon fixed) N a)
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (hroot : LocalRootTests grid datum) (x : ℕ → ℤ) :
    CausalRootTests (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1) grid.targetModulus
      (treeCausalCoefficients fixed hs grid datum x) datum.returnModulus := by
  intro i hp
  have hp' : (treeNode fixed i).parent = 0 := hp
  unfold causalRootCoefficient
  rw [treeCausalCoefficients_root fixed hs grid datum x i _ hp']
  have hheight := nodeUpperHeight_root_range hs grid (u := treeNode fixed i) (List.get_mem _ _)
    hN (hradix (treeNode fixed i).base).2 (hradix (treeNode fixed i).base).1
  have hh := mixedRootNonresonance_of_localRootTests hs grid datum hroot
    (treeNode fixed i).group (treeNode fixed i).base (nodeUpperHeight grid (treeNode fixed i))
    hheight.1 hheight.2
  simpa only [treeChildModulus, mul_comm (datum.leading fixed.reference.1)] using hh

/-- Paper: `b:sp-step`, `b:sp-inherit`, the original mixed root hypothesis suffices for every
inherited condition throughout the actual tree. -/
theorem eventually_actualTree_inheritance {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ) (length : ℕ),
      length ≤ (parameterTree fixed).created.length →
      CausalPrefixValid (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1) grid.targetModulus
        (actualTreeSteps fixed hs grid datum x length) length := by
  filter_upwards [eventually_causalPrefixValid fixed hs (treeCausalPlan fixed hs),
    eventual_local_radix_bounds fixed, eventually_gt_atTop (1 : ℝ)] with N hchoice hradix hN
  intro grid datum hroot x length hlength
  exact hchoice _ _ _ _ (actualTree_root_tests fixed hs hN
    (fun a => ⟨(hradix.2 a).2.1, by have := (hradix.2 a).2.2; omega⟩)
    grid datum hroot x) length hlength

/-- The actual selected multiplier at one child reads the exact prefix preceding that child. -/
def actualTreeMultiplier {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) : ℕ :=
  causalMultiplier (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1) grid.targetModulus
    (treeCausalCoefficients fixed hs grid datum x) (actualTreeSteps fixed hs grid datum x i.val) i

/-- Paper: `b:sp-step`, all exact formal coefficient tests, positive multiplier bounds and strong
child inheritance hold simultaneously for the actual finite construction. -/
theorem eventually_actualTree_step_spec {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length),
      AdmissibleStep N (treeNodeScale fixed (treeNode fixed i).parent) (treeNodeScale fixed (i.val + 1))
        (nodeGamma fixed.kappa (treeNodeScale fixed (treeNode fixed i).parent)
          (treeParentCoefficients fixed i) (treeParentOrder fixed i))
        (treeParentOrder fixed i) shape.degree
        (treeCausalCoefficients fixed hs grid datum x i (actualTreeSteps fixed hs grid datum x i.val))
        (fun _ : Fin 1 => causalTopCoefficient (treeCausalPlan fixed hs) (datum.leading fixed.reference.1)
          grid.targetModulus (actualTreeSteps fixed hs grid datum x i.val) i)
        (actualTreeMultiplier fixed hs grid datum x i) := by
  filter_upwards [eventually_causalMultiplier_spec fixed hs (treeCausalPlan fixed hs),
    eventually_actualTree_inheritance fixed hs, eventual_local_radix_bounds fixed,
    eventually_gt_atTop (1 : ℝ)] with N hchoice hinherit hradix hN
  intro grid datum hroot x i
  apply hchoice _ _ _ _ i
  unfold CausalInputValid
  split_ifs with hp
  · have hh := actualTree_root_tests fixed hs hN
      (fun a => ⟨(hradix.2 a).2.1, by have := (hradix.2 a).2.2; omega⟩) grid datum hroot x i hp
    simpa only [causalTopCoefficient, hp, actualTreeSteps, causalSteps_root] using hh
  · exact hinherit grid datum hroot x i.val i.isLt.le
      ((treeCausalPlan fixed hs).parent i) (by omega) ((treeCausalPlan fixed hs).parent_le i)

end GelfondSarnak.Parameters
