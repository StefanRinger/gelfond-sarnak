module

public import GelfondSarnak.Parameters.PrefixConsistency
public import GelfondSarnak.Parameters.DiscreteCoverage

@[expose] public section

/-! # Returns and inheritance for the final steps, including the actual leaf exponents -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter

/-- Paper: `b:sp-step`, the final child step is the exact step present at selection time times its
selected multiplier. -/
theorem actualTreeSteps_final_child {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) :
    actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) =
      actualTreeSteps fixed hs grid datum x i.val (treeNode fixed i).parent *
        actualTreeMultiplier fixed hs grid datum x i := by
  rw [actualTreeSteps, causalSteps_stable (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1)
    grid.targetModulus (treeCausalCoefficients fixed hs grid datum x) datum.returnModulus
    (Nat.succ_le_of_lt i.isLt) le_rfl]
  exact causalSteps_child (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1) grid.targetModulus
    (treeCausalCoefficients fixed hs grid datum x) datum.returnModulus i

/-- Paper: `b:sp-step`, every final formal coefficient satisfies exactly the return bound used at
the child's construction. -/
theorem eventually_actualTree_final_returns {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length),
      1 ≤ actualTreeMultiplier fixed hs grid datum x i ∧
      (actualTreeMultiplier fixed hs grid datum x i : ℝ) ≤ N ^ treeNodeScale fixed (treeNode fixed i).parent ∧
      ∀ j, circleNorm
        (treeCausalCoefficients fixed hs grid datum x i
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length) j *
            (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ treeParentOrder fixed i) ≤
        N ^ (-nodeGamma fixed.kappa (treeNodeScale fixed (treeNode fixed i).parent)
          (treeParentCoefficients fixed i) (treeParentOrder fixed i)) := by
  filter_upwards [eventually_actualTree_step_spec fixed hs] with N hchoice
  intro grid datum hroot x i
  have hh := hchoice grid datum hroot x i
  refine ⟨hh.1, hh.2.1, ?_⟩
  rw [← treeCausalCoefficients_prefix_eq_final fixed hs grid datum x i]
  exact hh.2.2.1

/-- Paper: `b:sp-inherit`, the strong selected tests hold for every final child step and retain the
factor-two leaf safety margin. -/
theorem eventually_actualTree_final_strong {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length) (h : ℤ),
      1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (treeNodeScale fixed (i.val + 1) / 10) →
      N ^ (-treeNodeScale fixed (i.val + 1) / 4) ≤ circleNorm ((h : ℝ) *
        (datum.leading fixed.reference.1 *
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℝ) ^
            shape.degree / grid.targetModulus)) := by
  filter_upwards [eventually_actualTree_step_spec fixed hs] with N hchoice
  intro grid datum hroot x i h hpos hbound
  have hh := (hchoice grid datum hroot x i).2.2.2 0 h hpos hbound
  rw [actualTreeSteps_final_child fixed hs grid datum x i]
  simp only [Nat.cast_mul, mul_pow]
  convert hh using 1
  congr 1
  dsimp only [causalTopCoefficient, treeCausalPlan]
  ring

/-- Paper: `b:window-tree`, the indexed scale of an actual leaf is its precise deterministic
factor-two upper exponent. -/
theorem treeNodeScale_leaf {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).pending.length) :
    treeNodeScale fixed ((parameterTree fixed).pending.get i).creation =
      2 * localEpsilon fixed * leafDifferenceExponent shape.degree (leafCount fixed) i.val := by
  rw [parameterTree_leaf_creation_at]
  simp only [treeNodeScale, dif_neg (by omega : 1 + (parameterTree fixed).processed.length + i.val ≠ 0),
    dif_neg (by omega : ¬ 1 + (parameterTree fixed).processed.length + i.val ≤ (parameterTree fixed).processed.length)]
  rw [show 1 + (parameterTree fixed).processed.length + i.val - (parameterTree fixed).processed.length - 1 = i.val by omega]

/-- Paper: `b:sp-inherit`, every actual leaf satisfies the paper's inherited tests at `log_N B_e`,
including the exact floor choice of the common radix. -/
theorem eventually_actualTree_leaf_inheritance {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (e : Fin (parameterTree fixed).pending.length),
      ParentNonresonance N
        (Real.logb N ((localRadix fixed (localEpsilon fixed) N : ℝ) ^
          (2 * leafDifferenceExponent shape.degree (leafCount fixed) e.val)))
        (fun _ : Fin 1 => datum.leading fixed.reference.1 *
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
            ((parameterTree fixed).pending.get e).creation : ℝ) ^ shape.degree / grid.targetModulus) := by
  filter_upwards [eventually_actualTree_final_strong fixed hs, eventual_local_radix_bounds fixed,
    eventually_gt_atTop (1 : ℝ)] with N hstrong hradix hN
  intro grid datum hroot x e
  let u := (parameterTree fixed).pending.get e
  have hu : u ∈ (parameterTree fixed).created := parameterTree_leaf_created fixed u (List.get_mem _ _)
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hu
  have hid : i.val + 1 = u.creation := (treeNode_creation fixed i).symm.trans (congrArg BandNode.creation hi)
  have hQlower : N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) :=
    (hradix.2 fixed.reference.2.1).1.trans (by exact_mod_cast localBaseRadix_le_selected fixed _ _ fixed.reference.2.1)
  have hQpos : (0 : ℝ) < localRadix fixed (localEpsilon fixed) N :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _).trans_le hQlower
  apply leaf_inheritance_from_strong_tests hN hQpos hQlower hradix.1
  intro g h hpos hbound
  have hscale : treeNodeScale fixed (i.val + 1) =
      2 * localEpsilon fixed * leafDifferenceExponent shape.degree (leafCount fixed) e.val := by
    rw [hid]
    exact treeNodeScale_leaf fixed e
  have hh := hstrong grid datum hroot x i h hpos (by simpa only [hscale] using hbound)
  simpa only [hid, u, treeNodeScale_leaf] using hh

end GelfondSarnak.Parameters
