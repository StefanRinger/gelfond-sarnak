module

public import GelfondSarnak.Local.OriginalWindowOwners
public import GelfondSarnak.Local.ShiftedInputs

@[expose] public section

/-! # The exact upper affine form for every assigned original copied window -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter

/-- The selected original step of the actual assigned leaf. -/
def assignedUpperStep {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (e : Fin (leafCount fixed)) : ℕ :=
  actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
    ((originalLeafNodeIndex fixed e).val + 1)

/-- The literal copied argument with the presently averaged leaf coordinate deleted. -/
def assignedUpperOrigin {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x shift : ℕ → ℤ) (t : ℤ) (e : Fin (leafCount fixed)) : ℝ :=
  (actualTreeTranslation fixed hs grid datum (fun k => x k + shift k) : ℝ) +
    (datum.step : ℝ) * (t : ℝ) - (assignedUpperStep fixed hs grid datum x e : ℝ) *
      (x ((originalLeafNodeIndex fixed e).val + 1) : ℝ)

/-- The exact paper affine form, with the original polynomial, original base, actual assigned step
and actual enlarged leaf interval. -/
def AssignedUpperAffine {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x shift : ℕ → ℤ) (t : ℤ) (e : Fin (leafCount fixed)) (j : OriginalWindowIndex shape) : Prop :=
  let P := datum.polynomial j.1
  let z := assignedUpperOrigin fixed hs grid datum x shift t e
  let D := (assignedUpperStep fixed hs grid datum x e : ℝ)
  let M := (localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 : ℝ) ^ j.2
  ∃ g : Polynomial ℝ, g.natDegree ≤ shape.degree ∧
    (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
      P.eval z / M + D * P.derivative.eval z / M * (y : ℝ) + g.eval (y : ℝ) + n) ∧
    ∀ y : ℝ, |y| ≤ 3 * (actualUpperLeafLength fixed N e.val : ℝ) →
      |g.eval y| ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 10)⁻¹

/-- Paper: b:sp-aff, b:sp-iteration. Earlier admissible leaf displacements leave the selected step
unchanged, and deleting the untouched current leaf gives exactly the original subtree origin. -/
theorem actualUpperLeafPoint_shift_eq {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x shift : ℕ → ℤ) (t : ℤ) (e : Fin (leafCount fixed))
    (hzero : ∀ k, k ≤ (parameterTree fixed).processed.length → shift k = 0)
    (hcurrent : shift ((originalLeafNodeIndex fixed e).val + 1) = 0) :
    actualUpperLeafPoint fixed hs grid datum (fun k => x k + shift k) t (originalLeafNodeIndex fixed e) =
      assignedUpperOrigin fixed hs grid datum x shift t e := by
  unfold actualUpperLeafPoint assignedUpperOrigin assignedUpperStep
  rw [actualTreeSteps_add_leafShift fixed hs grid datum x shift hzero]
  dsimp only
  rw [hcurrent, add_zero]

/-- Paper: b:sp-aff, b:sp-iteration. Every assigned original window satisfies the exact upper affine
form at every earlier admissible cube displacement. Its group, base, height, polynomial, step and
interval are all obtained from the original owner, without any extra affine approximation
assumption. -/
theorem eventually_assigned_upper_affine_form {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (x shift : ℕ → ℤ),
      (∀ k, k ≤ (parameterTree fixed).processed.length → shift k = 0) →
      OriginalTreeInputBounds fixed N (fun k => x k + shift k) →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ (e : Fin (leafCount fixed)), shift ((originalLeafNodeIndex fixed e).val + 1) = 0 →
      ∀ j ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val,
        AssignedUpperAffine fixed hs grid datum x shift t e j := by
  filter_upwards [eventually_original_upper_affine_form fixed hs] with N haff
  intro grid datum hroot x shift hzero hbox t ht e hcurrent j hj
  have hcover := originalWindowOwner_covers hs grid e j hj
  have horder : (treeNode fixed (originalLeafNodeIndex fixed e)).order = 1 := by
    rw [treeNode_originalLeafNodeIndex]
    exact originalLeaf_order fixed hs e
  have hheight : j.2 ∈ nodeHeightRange grid (treeNode fixed (originalLeafNodeIndex fixed e)) := by
    simpa only [treeNode_originalLeafNodeIndex] using hcover.2.2
  have hP : NodePolynomial datum (treeNode fixed (originalLeafNodeIndex fixed e)) (datum.polynomial j.1) := by
    refine ⟨j.1, ?_, ?_, rfl⟩
    · rw [treeNode_originalLeafNodeIndex]
      exact hcover.1.symm
    · rw [treeNode_originalLeafNodeIndex]
      exact hcover.2.1.symm
  have h := haff grid datum hroot (fun k => x k + shift k) hbox t ht (originalLeafNodeIndex fixed e)
    horder j.2 hheight (datum.polynomial j.1) hP e.val
  dsimp only at h
  rw [actualUpperLeafPoint_shift_eq fixed hs grid datum x shift t e hzero hcurrent,
    actualTreeSteps_add_leafShift fixed hs grid datum x shift hzero,
    treeNode_originalLeafNodeIndex, hcover.2.1] at h
  exact h

/-- Paper: b:sp-aff, b:sp-iteration. For the actual original uniform tuple, every admissible earlier
leaf cube displacement automatically supplies the full original input-box hypotheses. -/
theorem eventually_assigned_originalSample_affine_form {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (shift : ℕ → ℤ), AdmissibleLeafShift fixed N shift →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ (e : Fin (leafCount fixed)), shift ((originalLeafNodeIndex fixed e).val + 1) = 0 →
      ∀ j ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val,
        AssignedUpperAffine fixed hs grid datum (originalSampleInput fixed N v) shift t e j := by
  filter_upwards [eventually_assigned_upper_affine_form fixed hs] with N haff
  intro grid datum hroot v shift hshift t ht e hcurrent j hj
  exact haff grid datum hroot (originalSampleInput fixed N v) shift hshift.1
    (shiftedSampleInput_bounds fixed N v shift hshift) t ht e hcurrent j hj

end GelfondSarnak.Local
