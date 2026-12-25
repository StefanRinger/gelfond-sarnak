module

public import GelfondSarnak.Local.FreshFormalReturn
public import GelfondSarnak.Local.AffineEdge

@[expose] public section

/-! # The actual selected parent record supplies every analytic edge hypothesis -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Polynomial Filter

/-- Paper: `b:sp-aff`, actual processing records satisfy the precise shrinkage needed for higher
Taylor orders. -/
theorem actual_record_edge_margins {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    r.gamma fixed ≤ r.node.parentGamma / 1000000 ∧
      3 * (shape.degree : ℝ) * r.nu ≤ r.node.parentGamma / 100 := by
  have hp := (parameterTree fixed).processedParent r hr
  constructor
  · exact (r.gamma_le_previous fixed).trans (div_le_div_of_nonneg_right hp (by norm_num))
  · have hs : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
    have hden : 0 < 1000 * (shape.degree : ℝ) ^ 2 := by positivity
    have heq : r.nu * (1000 * (shape.degree : ℝ) ^ 2) = r.previousGamma := by
      unfold ProcessingRecord.nu nextNu
      field_simp
    have hprod := mul_nonneg r.nu_pos.le
      (show 0 ≤ (shape.degree : ℝ) ^ 2 - shape.degree by nlinarith)
    nlinarith [r.node.parentGamma_pos]

/-- Paper: `b:sp-aff`, the actual fresh polynomial return propagates all high orders across every
selected nonroot edge. Only the bounded integer outside-subtree coordinates and bounded sibling
displacement remain as inputs. -/
theorem eventually_actual_taylor_edge {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length) (hp : (treeNode fixed i).parent ≠ 0),
      let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
      let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
      ∀ height, height ∈ nodeHeightRange grid (treeNode fixed i) →
      ∀ (label : Fin (shape.positionCount r.node.base)) (z : Fin (1 + r.pendingOther.length) → ℤ),
      (∀ j, |(z j : ℝ)| ≤ N ^ (r.gamma fixed / (100 * (shape.degree : ℝ)))) →
      ∀ R : ℤ, |(R : ℝ)| ≤ 2 * N ^ (2 * r.nu) →
      let point := recordFormalPoint datum r steps x z
      let M := (localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height
      HigherReturns shape.degree (r.node.order + 1) (N ^ (-r.node.parentGamma / 2))
        (scaledTaylor (recordPolynomial datum r label) point (steps r.node.creation) M) →
      HigherReturns shape.degree r.node.order (N ^ (-r.gamma fixed / 2))
        (scaledTaylor (recordPolynomial datum r label) (point + (steps r.node.creation : ℝ) * (R : ℝ))
          (steps (i.val + 1)) M) := by
  have heach (j : Fin (parameterTree fixed).processed.length) :=
    eventually_higherReturns_child (s := shape.degree) (treeRecord fixed j).coefficients
      (Nat.cast_nonneg _) ((treeRecord fixed j).gamma_pos fixed) (treeRecord fixed j).node.parentGamma_pos
      (treeRecord fixed j).nu_pos.le
      (actual_record_edge_margins fixed (List.get_mem _ _)).1
      (actual_record_edge_margins fixed (List.get_mem _ _)).2
  filter_upwards [Filter.eventually_all.mpr heach, eventually_actual_fresh_return fixed hs,
    eventually_actualTree_final_returns fixed hs] with N hedges hfresh hreturns
  intro grid datum hroot x i hp r steps height hheight label z hz R hR point M hparent
  have hr := parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hr.1
  have hedge := hedges j
  change (parameterTree fixed).processed.get j = r at hj
  change treeRecord fixed j = r at hj
  simp only [hj] at hedge
  have hscale : treeNodeScale fixed (treeNode fixed i).parent = r.nu := by
    rw [hr.2.1, treeNodeScale_record fixed hr.1]
  have hl := (hreturns grid datum hroot x i).2.1
  rw [hscale] at hl
  have hcurrent := hfresh grid datum hroot x i hp height hheight label z hz
  rw [recordFormalPolynomial_eval] at hcurrent
  have hdiag : circleNorm
      ((scaledTaylor (recordPolynomial datum r label) point (steps r.node.creation) M).coeff r.node.order *
        (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order) ≤
      (r.coefficients : ℝ) * N ^ (-(89 / 100 : ℝ) * r.gamma fixed) := by
    rw [scaledTaylor_coeff]
    convert hcurrent using 1
    congr 1
    ring
  have hdegree : (scaledTaylor (recordPolynomial datum r label) point (steps r.node.creation) M).natDegree ≤ shape.degree :=
    (scaledTaylor_natDegree _ _ _ _).trans (datum.exactDegree _).le
  have hh := hedge _ hdegree r.node.order R (actualTreeMultiplier fixed hs grid datum x i) hl hR hdiag hparent
  rw [childTaylor_scaledTaylor] at hh
  have hstep := actualTreeSteps_final_parent_child fixed hs grid datum x i
  rw [hr.2.1] at hstep
  change steps (i.val + 1) = steps r.node.creation * actualTreeMultiplier fixed hs grid datum x i at hstep
  simpa only [hstep, Nat.cast_mul] using hh

end GelfondSarnak.Local
