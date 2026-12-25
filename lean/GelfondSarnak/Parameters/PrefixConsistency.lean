module

public import GelfondSarnak.Parameters.CausalMetadata

@[expose] public section

/-! # Exact consistency of the constructed prefixes and the final formal coefficients -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:sp-formal`, the fixed part reads precisely the listed earlier translations. -/
theorem recordFixedShift_congr {shape : LocalShape} (r : ProcessingRecord shape)
    (steps steps' : ℕ → ℕ) (x x' : ℕ → ℤ)
    (hsteps : ∀ j ∈ r.earlier, steps j = steps' j)
    (hx : ∀ j ∈ r.earlier, x j = x' j) :
    recordFixedShift r steps x = recordFixedShift r steps' x' := by
  unfold recordFixedShift
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [translationStep, hsteps j hj, hx j hj]

/-- Paper: `b:sp-formal`, the variable part reads only the stored pending step list. -/
theorem recordVariableSteps_congr {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (steps steps' : ℕ → ℕ)
    (hsteps : ∀ j ∈ r.pendingOther, steps j = steps' j) :
    recordVariableSteps datum r steps = recordVariableSteps datum r steps' := by
  funext j
  unfold recordVariableSteps
  split_ifs
  · rfl
  · rw [hsteps _ (List.get_mem _ _)]

/-- Paper: `b:sp-formal`, an actual formal polynomial is determined by the parent step and its
stored earlier and pending inputs. -/
theorem recordFormalPolynomial_congr {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (steps steps' : ℕ → ℕ) (x x' : ℕ → ℤ)
    (hparent : steps r.node.creation = steps' r.node.creation)
    (hearlier : ∀ j ∈ r.earlier, steps j = steps' j)
    (hpending : ∀ j ∈ r.pendingOther, steps j = steps' j)
    (hx : ∀ j ∈ r.earlier, x j = x' j) :
    recordFormalPolynomial datum r steps x = recordFormalPolynomial datum r steps' x' := by
  funext label
  unfold recordFormalPolynomial
  rw [hparent, recordFixedShift_congr r steps steps' x x' hearlier hx,
    recordVariableSteps_congr datum r steps steps' hpending]

/-- Paper: `b:sp-formal`, the actual coefficient callback does not inspect any step at or after the
child being constructed. -/
theorem treeCausalCoefficients_prefix_congr {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x x' : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length)
    (steps steps' : ℕ → ℕ)
    (hsteps : ∀ j, j ≤ i.val → steps j = steps' j)
    (hx : ∀ j, j ≤ i.val → x j = x' j) :
    treeCausalCoefficients fixed hs grid datum x i steps =
      treeCausalCoefficients fixed hs grid datum x' i steps' := by
  funext j
  by_cases hp : (treeNode fixed i).parent = 0
  · rw [treeCausalCoefficients_root fixed hs grid datum x i steps hp,
      treeCausalCoefficients_root fixed hs grid datum x' i steps' hp]
  · let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
    have hr := parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp
    have hfields := parentRecord_causal_fields fixed (u := treeNode fixed i) (List.get_mem _ _) hp
    have hcreation := treeNode_creation fixed i
    have hparent := (treeCausalPlan fixed hs).parent_le i
    have hearlier : ∀ z ∈ r.earlier, z ≤ i.val := by
      intro z hz
      have hh := hfields.2.2.1 z hz
      omega
    have hpending : ∀ z ∈ r.pendingOther, z ≤ i.val := by
      intro z hz
      have hh := hfields.2.2.2 z hz
      omega
    have hform := recordFormalPolynomial_congr datum r steps steps' x x'
      (hsteps r.node.creation (by change (treeNode fixed i).parent ≤ i.val at hparent; rw [hr.2.1] at hparent; exact hparent))
      (fun z hz => hsteps z (hearlier z hz)) (fun z hz => hsteps z (hpending z hz))
      (fun z hz => hx z (hearlier z hz))
    simp only [treeCausalCoefficients, dif_neg hp]
    rw [hform]

/-- Paper: `b:sp-step`, the coefficient list used when choosing a child is exactly the same list
evaluated at the final constructed steps. -/
theorem treeCausalCoefficients_prefix_eq_final {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) :
    treeCausalCoefficients fixed hs grid datum x i (actualTreeSteps fixed hs grid datum x i.val) =
      treeCausalCoefficients fixed hs grid datum x i
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length) := by
  apply treeCausalCoefficients_prefix_congr fixed hs grid datum x x i
  · intro j hj
    exact (causalSteps_stable (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1)
      grid.targetModulus (treeCausalCoefficients fixed hs grid datum x) datum.returnModulus i.isLt.le hj).symm
  · intro j _
    rfl

end GelfondSarnak.Parameters
