module

public import GelfondSarnak.Parameters.PrefixConsistency
public import GelfondSarnak.Parameters.RecordFrontier

@[expose] public section

/-! # Exact independence of the coordinate currently being averaged -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: b:window-tree. Creation order also orders the parents: children of an earlier processed
node are created first. -/
theorem parameterTree_parent_monotone {shape : LocalShape} (fixed : LocalFixed shape)
    {u v : BandNode shape} (hu : u ∈ (parameterTree fixed).created)
    (hv : v ∈ (parameterTree fixed).created) (hcreation : u.creation ≤ v.creation) :
    u.parent ≤ v.parent := by
  by_contra h
  have hp : u.parent ≠ 0 := by omega
  let r := parentRecord fixed u hu hp
  have hr := parentRecord_spec fixed u hu hp
  have hf := parameterTree_record_frontier fixed hr.1
  have hu' := hf.2.2.2 u hu
  have hv' := hf.2.2.2 v hv
  have hrp : u.parent = r.node.creation := hr.2.1
  have hvc : v.creation ≤ r.node.creation + r.pendingOther.length :=
    hv'.1 (by omega)
  have huc : u.creation ≤ r.node.creation + r.pendingOther.length := hcreation.trans hvc
  have hup := hu'.2 huc
  omega

/-- Paper: b:window-tree. The indexed parent map is monotone in the actual creation history. -/
theorem treeNode_parent_monotone {shape : LocalShape} (fixed : LocalFixed shape)
    {i j : Fin (parameterTree fixed).created.length} (hij : i.val ≤ j.val) :
    (treeNode fixed i).parent ≤ (treeNode fixed j).parent := by
  apply parameterTree_parent_monotone fixed (List.get_mem _ _) (List.get_mem _ _)
  change (treeNode fixed i).creation ≤ (treeNode fixed j).creation
  rw [treeNode_creation, treeNode_creation]
  omega

/-- Paper: b:sp-formal, b:sp-subs. A child coefficient callback reads only translations strictly
before its parent, never the parent's own averaging coordinate. -/
theorem treeCausalCoefficients_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ)
    (i : Fin (parameterTree fixed).created.length) (steps : ℕ → ℕ)
    (hx : ∀ j, j < (treeNode fixed i).parent → x j = x' j) :
    treeCausalCoefficients fixed hs grid datum x i steps =
      treeCausalCoefficients fixed hs grid datum x' i steps := by
  by_cases hp : (treeNode fixed i).parent = 0
  · funext j
    rw [treeCausalCoefficients_root fixed hs grid datum x i steps hp,
      treeCausalCoefficients_root fixed hs grid datum x' i steps hp]
  · let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
    have hr := parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp
    have hf := parameterTree_record_frontier fixed hr.1
    have hform := recordFormalPolynomial_congr datum r steps steps x x'
      rfl (fun _ _ => rfl) (fun _ _ => rfl) (by
        intro j hj
        apply hx
        rw [hr.2.1]
        rw [hf.1] at hj
        exact List.mem_range.1 hj)
    funext j
    simp only [treeCausalCoefficients, dif_neg hp]
    rw [hform]

/-- Paper: b:sp-step, b:sp-subs. The deterministic multiplier is unchanged when its actual
coefficient list is unchanged. -/
theorem causalMultiplier_congr {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ)
    (coefficients coefficients' : CausalCoefficients plan) (steps : ℕ → ℕ) (i : Fin count)
    (hcoeff : coefficients i steps = coefficients' i steps) :
    causalMultiplier plan N C modulus coefficients steps i =
      causalMultiplier plan N C modulus coefficients' steps i := by
  unfold causalMultiplier causalRootCoefficient
  rw [hcoeff]

/-- Paper: b:sp-step, b:sp-subs. Equality of the callbacks used in a finite prefix gives equality of
the entire constructed step function at that prefix. -/
theorem causalSteps_congr_prefix {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ)
    (coefficients coefficients' : CausalCoefficients plan) (rootStep length : ℕ)
    (hcoeff : ∀ i : Fin count, i.val < length → ∀ steps,
      coefficients i steps = coefficients' i steps) :
    causalSteps plan N C modulus coefficients rootStep length =
      causalSteps plan N C modulus coefficients' rootStep length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    have heq := ih (fun i hi => hcoeff i (by omega))
    simp only [causalSteps]
    rw [heq]
    split_ifs with h
    · rw [causalMultiplier_congr plan N C modulus coefficients coefficients' _
        ⟨length, h⟩ (hcoeff ⟨length, h⟩ (by simp) _)]
    · rfl

/-- Paper: b:sp-subs. All choices already constructed before a parent cutoff depend only on the
strictly earlier translation coordinates. -/
theorem actualTreeSteps_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ) (cutoff length : ℕ)
    (hx : ∀ j, j < cutoff → x j = x' j)
    (hparents : ∀ i : Fin (parameterTree fixed).created.length, i.val < length →
      (treeNode fixed i).parent ≤ cutoff) :
    actualTreeSteps fixed hs grid datum x length =
      actualTreeSteps fixed hs grid datum x' length := by
  apply causalSteps_congr_prefix
  intro i hi steps
  exact treeCausalCoefficients_input_congr fixed hs grid datum x x' i steps
    (fun j hj => hx j (hj.trans_le (hparents i hi)))

/-- Paper: b:sp-subs. The complete prefix through a child, including all older pending steps, is
independent of its parent's coordinate and every later coordinate. -/
theorem actualTreeSteps_child_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ)
    (i : Fin (parameterTree fixed).created.length)
    (hx : ∀ j, j < (treeNode fixed i).parent → x j = x' j) :
    actualTreeSteps fixed hs grid datum x (i.val + 1) =
      actualTreeSteps fixed hs grid datum x' (i.val + 1) := by
  apply actualTreeSteps_input_congr fixed hs grid datum x x' (treeNode fixed i).parent
    (i.val + 1) hx
  intro j hj
  exact treeNode_parent_monotone fixed (by omega)

/-- Paper: b:sp-subs. Every actual selected child multiplier is independent of the coordinate of its
own parent. -/
theorem actualTreeMultiplier_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ)
    (i : Fin (parameterTree fixed).created.length)
    (hx : ∀ j, j < (treeNode fixed i).parent → x j = x' j) :
    actualTreeMultiplier fixed hs grid datum x i =
      actualTreeMultiplier fixed hs grid datum x' i := by
  have hprefix := actualTreeSteps_input_congr fixed hs grid datum x x'
    (treeNode fixed i).parent i.val hx
    (fun j hj => treeNode_parent_monotone fixed (by omega))
  unfold actualTreeMultiplier
  rw [hprefix]
  exact causalMultiplier_congr _ _ _ _ _ _ _ _
    (treeCausalCoefficients_input_congr fixed hs grid datum x x' i _ hx)

/-- Paper: b:sp-subs. The final value of a child step has the same exact independence, because
subsequent extensions never change an existing step. -/
theorem actualTreeSteps_final_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ)
    (i : Fin (parameterTree fixed).created.length)
    (hx : ∀ j, j < (treeNode fixed i).parent → x j = x' j) :
    actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) =
      actualTreeSteps fixed hs grid datum x' (parameterTree fixed).created.length (i.val + 1) := by
  rw [show actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) =
      actualTreeSteps fixed hs grid datum x (i.val + 1) (i.val + 1) from
        causalSteps_stable _ _ _ _ _ _ (by omega) le_rfl]
  rw [show actualTreeSteps fixed hs grid datum x' (parameterTree fixed).created.length (i.val + 1) =
      actualTreeSteps fixed hs grid datum x' (i.val + 1) (i.val + 1) from
        causalSteps_stable _ _ _ _ _ _ (by omega) le_rfl]
  rw [actualTreeSteps_child_input_congr fixed hs grid datum x x' i hx]

/-- Paper: b:sp-subs, b:local-window. Every selected step is independent of every leaf input; in
fact only inputs strictly before the last internal node can be read. -/
theorem actualTreeSteps_internal_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ) (length : ℕ)
    (hx : ∀ j, j < (parameterTree fixed).processed.length → x j = x' j) :
    actualTreeSteps fixed hs grid datum x length =
      actualTreeSteps fixed hs grid datum x' length := by
  apply actualTreeSteps_input_congr fixed hs grid datum x x'
    (parameterTree fixed).processed.length length hx
  intro i _
  exact parameterTree_parent_processed_bound fixed (List.get_mem _ _)

/-- Paper: b:sp-subs, b:local-window. Every selected multiplier is unchanged when only leaf
coordinates are changed. -/
theorem actualTreeMultiplier_internal_input_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ)
    (i : Fin (parameterTree fixed).created.length)
    (hx : ∀ j, j < (parameterTree fixed).processed.length → x j = x' j) :
    actualTreeMultiplier fixed hs grid datum x i =
      actualTreeMultiplier fixed hs grid datum x' i := by
  apply actualTreeMultiplier_input_congr fixed hs grid datum x x' i
  intro j hj
  exact hx j (hj.trans_le (parameterTree_parent_processed_bound fixed (List.get_mem _ _)))

end GelfondSarnak.Parameters
