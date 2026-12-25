module

public import GelfondSarnak.Local.ActualFormalPoint
public import GelfondSarnak.Local.TreeAncestry
public import GelfondSarnak.Local.RootTaylorReturn

@[expose] public section

/-! # Higher Taylor returns along the literal selected finite tree -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Polynomial Filter

/-- One of the unchanged original position polynomials attached to a node. -/
def NodePolynomial {shape : LocalShape} (datum : LocalDatum shape) (u : BandNode shape)
    (P : Polynomial ℝ) : Prop :=
  ∃ label, label.1 = u.group ∧ label.2.1 = u.base ∧ P = datum.polynomial label

/-- The extrinsic position membership is equivalent to the literal dependent index at the node. -/
theorem nodePolynomial_iff {shape : LocalShape} (datum : LocalDatum shape) (u : BandNode shape)
    (P : Polynomial ℝ) : NodePolynomial datum u P ↔
      ∃ j : Fin (shape.positionCount u.base), P = datum.polynomial (u.group, ⟨u.base, j⟩) := by
  constructor
  · rintro ⟨⟨g, ⟨a, j⟩⟩, hg, ha, hP⟩
    dsimp only at hg ha hP
    subst g
    subst a
    exact ⟨j, hP⟩
  · rintro ⟨j, hP⟩
    exact ⟨(u.group, ⟨u.base, j⟩), rfl, rfl, hP⟩

/-- The actual integer displacement at a parent after omitting one child subtree. -/
def actualSiblingDisplacement {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (parent : ℕ)
    (child : Fin (parameterTree fixed).created.length) : ℤ :=
  x parent + ∑ j ∈ Finset.univ.erase child, if (treeNode fixed j).parent = parent then
    (actualTreeMultiplier fixed hs grid datum x j : ℤ) * actualSubtreeValue fixed hs grid datum x j else 0

/-- Paper: `b:sp-aff`.
Every actual node has all Taylor returns above its own order. The proof follows literal parent
identifiers and literal rounded bands; bounded original subtree inputs are the only remaining
numerical hypotheses. -/
theorem eventually_actual_path_returns {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ) (t : ℤ),
      (∀ r ∈ (parameterTree fixed).processed, ∀ j,
        |(actualRecordVariables fixed hs grid datum x r t j : ℝ)| ≤ N ^ (r.gamma fixed / (100 * (shape.degree : ℝ)))) →
      (∀ (i : Fin (parameterTree fixed).created.length) (hp : (treeNode fixed i).parent ≠ 0),
        let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
        |(actualSiblingDisplacement fixed hs grid datum x r.node.creation i : ℝ)| ≤ 2 * N ^ (2 * r.nu)) →
      ∀ (i : Fin (parameterTree fixed).created.length) height,
        height ∈ nodeHeightRange grid (treeNode fixed i) → ∀ P : Polynomial ℝ,
        NodePolynomial datum (treeNode fixed i) P →
      HigherReturns shape.degree ((treeNode fixed i).order + 1)
        (N ^ (-(treeNode fixed i).parentGamma / 2))
        (scaledTaylor P ((actualSubtreeOrigin fixed hs grid datum x i : ℝ) + (datum.step : ℝ) * (t : ℝ))
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1))
          ((localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height)) := by
  filter_upwards [eventually_actual_root_high_return fixed hs, eventually_actual_taylor_edge fixed hs,
    eventual_local_radix_bounds fixed, eventually_gt_atTop (1 : ℝ)] with N hrootReturn hedge hradix hN
  intro grid datum htests x t hvariables hsiblings
  let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
  have aux (k : ℕ) : ∀ i : Fin (parameterTree fixed).created.length, i.val = k →
      ∀ height, height ∈ nodeHeightRange grid (treeNode fixed i) → ∀ P : Polynomial ℝ,
      NodePolynomial datum (treeNode fixed i) P →
      HigherReturns shape.degree ((treeNode fixed i).order + 1)
        (N ^ (-(treeNode fixed i).parentGamma / 2))
        (scaledTaylor P ((actualSubtreeOrigin fixed hs grid datum x i : ℝ) + (datum.step : ℝ) * (t : ℝ))
          (steps (i.val + 1)) ((localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik height hheight P hP
      have himem : treeNode fixed i ∈ (parameterTree fixed).created := List.get_mem _ _
      by_cases hp : (treeNode fixed i).parent = 0
      · have ho := actual_root_child_order fixed himem hp
        have hg := root_parent_gamma fixed himem hp
        have hord : (treeNode fixed i).order + 1 = shape.degree := by omega
        obtain ⟨label, rfl⟩ := (nodePolynomial_iff datum _ P).1 hP
        rw [hord, hg]
        exact hrootReturn grid datum htests x i hp height hheight _ (datum.exactDegree _) (datum.leading_eq _)
          ((actualSubtreeOrigin fixed hs grid datum x i : ℝ) + (datum.step : ℝ) * (t : ℝ))
      · let r := parentRecord fixed (treeNode fixed i) himem hp
        have hr := parentRecord_spec fixed (treeNode fixed i) himem hp
        have hfields := parentRecord_affine_fields fixed himem hp
        have hlabels := parentRecord_causal_fields fixed himem hp
        change (treeNode fixed i).group = r.node.group ∧ (treeNode fixed i).base = r.node.base ∧ _ at hlabels
        change (treeNode fixed i).order = r.node.order - 1 ∧ _ at hfields
        change r ∈ _ ∧ (treeNode fixed i).parent = r.node.creation ∧ (treeNode fixed i).parentGamma = r.gamma fixed at hr
        obtain ⟨p, hpnode⟩ := List.mem_iff_get.1 (processed_node_created fixed hr.1)
        change treeNode fixed p = r.node at hpnode
        have hpid : p.val + 1 = r.node.creation := by rw [← hpnode, treeNode_creation]
        have hpval : p.val < k := by
          have hh := parameterTree_parent_precedes fixed _ himem
          rw [treeNode_creation, hr.2.1, ← hpid] at hh
          omega
        have hparentHeight : height ∈ nodeHeightRange grid (treeNode fixed p) := by
          rw [hpnode]
          exact nested_node_height_range fixed hs grid (processed_node_created fixed hr.1) himem
            hlabels.2.1 hfields.2.1 hfields.2.2 hN (by have := (hradix.2 r.node.base).2.2; omega)
            (hradix.2 r.node.base).2.1 hheight
        have hparentP : NodePolynomial datum (treeNode fixed p) P := by
          rw [hpnode]
          simpa only [NodePolynomial, hlabels.1, hlabels.2.1] using hP
        have hparent := ih p.val hpval p rfl height hparentHeight P hparentP
        have hparentP' : NodePolynomial datum r.node P := by simpa only [hpnode] using hparentP
        obtain ⟨label, hpoly⟩ := (nodePolynomial_iff datum r.node P).1 hparentP'
        change P = recordPolynomial datum r label at hpoly
        let z := actualRecordVariables fixed hs grid datum x r t
        let R := actualSiblingDisplacement fixed hs grid datum x r.node.creation i
        have hpoint : recordFormalPoint datum r steps x z =
            (actualSubtreeOrigin fixed hs grid datum x p : ℝ) + (datum.step : ℝ) * (t : ℝ) := by
          rw [actual_recordFormalPoint fixed hs grid datum x hr.1 t]
          unfold actualSubtreeOrigin
          rw [← hpid, actualSubtreeAt_creation]
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          ring
        have hchildpoint :
            recordFormalPoint datum r steps x z + (steps r.node.creation : ℝ) * (R : ℝ) =
              (actualSubtreeOrigin fixed hs grid datum x i : ℝ) + (datum.step : ℝ) * (t : ℝ) := by
          have hhInt := actualSubtreeOrigin_child fixed hs grid datum x p i (hr.2.1.trans hpid.symm)
          rw [hpid] at hhInt
          change actualSubtreeOrigin fixed hs grid datum x i =
            actualSubtreeOrigin fixed hs grid datum x p + (steps r.node.creation : ℤ) * R at hhInt
          have hh := congrArg (fun y : ℤ => (y : ℝ)) hhInt
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
          rw [hpoint]
          change (actualSubtreeOrigin fixed hs grid datum x p : ℝ) + (datum.step : ℝ) * (t : ℝ) +
            (steps r.node.creation : ℝ) * (R : ℝ) = _
          change (actualSubtreeOrigin fixed hs grid datum x i : ℝ) =
            (actualSubtreeOrigin fixed hs grid datum x p : ℝ) + (steps r.node.creation : ℝ) * (R : ℝ) at hh
          linarith
        have hparent' : HigherReturns shape.degree (r.node.order + 1) (N ^ (-r.node.parentGamma / 2))
            (scaledTaylor (recordPolynomial datum r label) (recordFormalPoint datum r steps x z)
              (steps r.node.creation) ((localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height)) := by
          rw [hpoint, ← hpoly, hlabels.2.1]
          simpa only [hpnode, hpid] using hparent
        have hh := hedge grid datum htests x i hp height hheight label z (hvariables r hr.1) R (hsiblings i hp) hparent'
        have horder := (parameterTree_processed_orders fixed hs r hr.1).1
        have hord : (treeNode fixed i).order + 1 = r.node.order := by omega
        change HigherReturns shape.degree r.node.order (N ^ (-r.gamma fixed / 2))
          (scaledTaylor (recordPolynomial datum r label) _ (steps (i.val + 1)) _) at hh
        rw [hchildpoint, ← hpoly] at hh
        simpa only [hord, hr.2.2] using hh
  intro i
  exact aux i.val i rfl

end GelfondSarnak.Local
