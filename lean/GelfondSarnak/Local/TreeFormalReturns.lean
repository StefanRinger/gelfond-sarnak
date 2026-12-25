module

public import GelfondSarnak.Parameters.FinalTreeValues
public import GelfondSarnak.Local.FormalEvaluation

@[expose] public section

/-! # The proved parameter-tree choices control the actual formal derivatives -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter

/-- Paper: `b:sp-step`, every final child step equals the final parent step times the originally
selected multiplier. -/
theorem actualTreeSteps_final_parent_child {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length) :
    actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) =
      actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (treeNode fixed i).parent *
        actualTreeMultiplier fixed hs grid datum x i := by
  rw [actualTreeSteps_final_child]
  have hh := causalSteps_stable (treeCausalPlan fixed hs) N (datum.leading fixed.reference.1)
    grid.targetModulus (treeCausalCoefficients fixed hs grid datum x) datum.returnModulus i.isLt.le
      ((treeCausalPlan fixed hs).parent_le i)
  change actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (treeNode fixed i).parent =
    actualTreeSteps fixed hs grid datum x i.val (treeNode fixed i).parent at hh
  rw [hh]

/-- Paper: `b:sp-formal`, the nonroot callback is the exact normalized padded list of its actual
parent record. -/
theorem treeCausalCoefficients_nonroot {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length)
    (steps : ℕ → ℕ) (hp : (treeNode fixed i).parent ≠ 0)
    (j : Fin ((treeCausalPlan fixed hs).coefficients i)) :
    let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
    let hr := (parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp).1
    treeCausalCoefficients fixed hs grid datum x i steps j =
      formalCoefficientList (parameterTree_processed_orders fixed hs r hr).2.le
        (recordFormalPolynomial datum r steps x)
        ⟨j.val, by simpa only [treeCausalPlan, treeParentCoefficients, dif_neg hp, r,
          ProcessingRecord.coefficients] using j.isLt⟩ /
          treeChildModulus grid (treeNode fixed i) := by
  simp only [treeCausalCoefficients, dif_neg hp]
  rfl

/-- Paper: `b:sp-step`, the actual selected multiplier controls every formal coefficient, with the
original parent's gamma. -/
theorem eventually_actual_formal_returns {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length) (hp : (treeNode fixed i).parent ≠ 0),
      let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
      let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
      ∀ label d, circleNorm ((recordFormalPolynomial datum r steps x label).coeff d *
        (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order /
          treeChildModulus grid (treeNode fixed i)) ≤ N ^ (-r.gamma fixed) := by
  filter_upwards [eventually_actualTree_final_returns fixed hs, eventually_ge_atTop (1 : ℝ)] with N hreturn hN
  intro grid datum hroot x i hp
  dsimp only
  let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
  let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
  have hr := parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp
  have horder : treeParentOrder fixed i = r.node.order := by simp only [treeParentOrder, dif_neg hp, r]
  have hcount : treeParentCoefficients fixed i = r.coefficients := by simp only [treeParentCoefficients, dif_neg hp, r]
  have hscale : treeNodeScale fixed (treeNode fixed i).parent = r.nu := by
    rw [hr.2.1, treeNodeScale_record fixed hr.1]
  have htests := (hreturn grid datum hroot x i).2.2
  intro label d
  have hh := formalCoefficientList_controls_all (parameterTree_processed_orders fixed hs r hr.1).2.le
    (recordFormalPolynomial datum r steps x) (recordFormalPolynomial_degree datum r steps x)
    (Real.rpow_nonneg (zero_le_one.trans hN) (-r.gamma fixed))
    (scale := (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order /
      treeChildModulus grid (treeNode fixed i))
    (fun j => by
      let j' : Fin ((treeCausalPlan fixed hs).coefficients i) :=
        ⟨j.val, by change j.val < treeParentCoefficients fixed i; rw [hcount]; exact j.isLt⟩
      have ht := htests j'
      rw [treeCausalCoefficients_nonroot fixed hs grid datum x i steps hp j', horder, hcount, hscale] at ht
      change circleNorm _ ≤ N ^ (-r.gamma fixed) at ht
      convert ht using 1
      congr 1
      ring) label d
  simpa only [mul_div_assoc] using hh

/-- Paper: `b:sp-aff`, evaluating the literal selected formal polynomial at bounded integer inputs
incurs only its exact finite coefficient count. -/
theorem eventually_actual_formal_value_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length) (hp : (treeNode fixed i).parent ≠ 0),
      let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
      let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
      ∀ (label : Fin (shape.positionCount r.node.base)) (U : ℝ), 1 ≤ U →
      ∀ z : Fin (1 + r.pendingOther.length) → ℤ, (∀ j, |(z j : ℝ)| ≤ U) →
      circleNorm (MvPolynomial.eval (fun j => (z j : ℝ)) (recordFormalPolynomial datum r steps x label) *
        (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order /
          treeChildModulus grid (treeNode fixed i)) ≤
        (r.coefficients : ℝ) * U ^ (shape.degree - r.node.order) * N ^ (-r.gamma fixed) := by
  filter_upwards [eventually_actual_formal_returns fixed hs, eventually_ge_atTop (1 : ℝ)] with N hreturn hN
  intro grid datum hroot x i hp r steps label U hU z hz
  have hr := parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp
  have hh := formal_return_eval_le (recordFormalPolynomial datum r steps x label)
    (recordFormalPolynomial_degree datum r steps x label) z hU
    (Real.rpow_nonneg (zero_le_one.trans hN) (-r.gamma fixed)) hz
    (scale := (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order /
      treeChildModulus grid (treeNode fixed i))
    (fun d => by simpa only [mul_div_assoc] using hreturn grid datum hroot x i hp label d)
  rw [mul_div_assoc]
  apply hh.trans
  have hc : ((1 + r.pendingOther.length + (shape.degree - r.node.order)).choose
      (shape.degree - r.node.order) : ℝ) ≤ r.coefficients := by
    rw [parameterTree_record_coefficient_count fixed hs hr.1]
    exact_mod_cast Nat.le_mul_of_pos_left _ (shape.positionCount_pos r.node.base)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

end GelfondSarnak.Local
