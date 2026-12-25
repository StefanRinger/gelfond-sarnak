module

public import GelfondSarnak.Local.ActualPathReturns
public import GelfondSarnak.Local.ActualCoordinateBounds

@[expose] public section

/-! # The complete real affine form at every original upper leaf -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Polynomial Filter

/-- The actual uniform length assigned to the zero-based leaf. -/
def actualUpperLeafLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) (e : ℕ) : ℕ :=
  localRadix fixed (localEpsilon fixed) N ^ leafExponent shape.degree (leafCount fixed) e

/-- Paper: `b:sp-aff`, nodes of order one are genuine terminal leaves, beyond the processed prefix.
-/
theorem order_one_after_processed {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (i : Fin (parameterTree fixed).created.length)
    (horder : (treeNode fixed i).order = 1) :
    (parameterTree fixed).processed.length < i.val + 1 := by
  by_contra h
  have hi : i.val + 1 ≤ (parameterTree fixed).processed.length := by omega
  let j : Fin (parameterTree fixed).processed.length := ⟨i.val, by omega⟩
  have heq : treeNode fixed i = (treeRecord fixed j).node :=
    created_node_eq_of_creation_eq fixed (List.get_mem _ _) (processed_node_created fixed (List.get_mem _ _))
      (by rw [treeNode_creation, treeRecord_creation])
  have hh := (parameterTree_processed_orders fixed hs (treeRecord fixed j) (List.get_mem _ _)).1
  rw [← heq, horder] at hh
  omega

/-- Paper: `b:sp-aff`, an actual terminal subtree is exactly its original leaf variable. -/
theorem actualSubtreeValue_order_one {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (i : Fin (parameterTree fixed).created.length)
    (horder : (treeNode fixed i).order = 1) :
    actualSubtreeValue fixed hs grid datum x i = x (i.val + 1) := by
  have hi := order_one_after_processed fixed hs i horder
  have hn (j : Fin (parameterTree fixed).created.length) : (treeNode fixed j).parent ≠ i.val + 1 := by
    have hb := parameterTree_parent_processed_bound fixed (u := treeNode fixed j) (List.get_mem _ _)
    omega
  rw [actualSubtreeValue_eq]
  simp only [hn, ite_false, Finset.sum_const_zero, add_zero]

/-- The original argument with one leaf's linear displacement removed, including the unchanged inner
translate. -/
def actualUpperLeafPoint {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (t : ℤ)
    (i : Fin (parameterTree fixed).created.length) : ℝ :=
  (actualTreeTranslation fixed hs grid datum x : ℝ) + (datum.step : ℝ) * (t : ℝ) -
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℝ) * (x (i.val + 1) : ℝ)

/-- Paper: `b:sp-aff`, the analytic subtree origin is the literal leaf-deleted original argument. -/
theorem actualSubtreeOrigin_leaf_point {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (t : ℤ)
    (i : Fin (parameterTree fixed).created.length) (horder : (treeNode fixed i).order = 1) :
    (actualSubtreeOrigin fixed hs grid datum x i : ℝ) + (datum.step : ℝ) * (t : ℝ) =
      actualUpperLeafPoint fixed hs grid datum x t i := by
  unfold actualSubtreeOrigin actualUpperLeafPoint
  rw [actualSubtreeValue_order_one fixed hs grid datum x i horder]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

/-- Paper: `b:sp-aff`.
At one threshold before all data, original integer coordinates, labels, heights and frequencies, the
actual upper-leaf phase is affine modulo an integer polynomial, with a real residual at most `Q^-10`
on the entire enlarged real interval. -/
theorem eventually_actual_upper_affine_form {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ (i : Fin (parameterTree fixed).created.length), (treeNode fixed i).order = 1 →
      ∀ height, height ∈ nodeHeightRange grid (treeNode fixed i) → ∀ (P : Polynomial ℝ),
      NodePolynomial datum (treeNode fixed i) P → ∀ e : ℕ,
      let z := actualUpperLeafPoint fixed hs grid datum x t i
      let D := (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℝ)
      let M := (localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height
      ∃ g : Polynomial ℝ, g.natDegree ≤ shape.degree ∧
        (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
          P.eval z / M + D * P.derivative.eval z / M * (y : ℝ) + g.eval (y : ℝ) + n) ∧
        ∀ y : ℝ, |y| ≤ 3 * (actualUpperLeafLength fixed N e : ℝ) →
          |g.eval y| ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 10)⁻¹ := by
  have heach (i : Fin (parameterTree fixed).created.length) :=
    eventually_affine_form_from_high_returns fixed hs
      (minimumGamma_le_parent fixed (u := treeNode fixed i) (List.get_mem _ _))
  filter_upwards [Filter.eventually_all.mpr heach, eventually_actual_path_returns fixed hs,
    eventually_actual_record_variables fixed hs, eventually_actual_internal_partial_bounds fixed hs,
    eventual_local_radix_bounds fixed, eventually_gt_atTop (1 : ℝ)] with N hforms hpaths hvars hpartial hradix hN
  intro grid datum hroot x hx t ht i horder height hheight P hP e z D M
  have hp := hpaths grid datum hroot x t (hvars grid datum hroot x hx t ht) (by
    intro j hj
    exact hpartial grid datum hroot x hx _ (parentRecord_spec fixed (treeNode fixed j) (List.get_mem _ _) hj).1 (Finset.univ.erase j))
      i height hheight P hP
  rw [horder, actualSubtreeOrigin_leaf_point fixed hs grid datum x t i horder] at hp
  have hQnat : 1 ≤ localRadix fixed (localEpsilon fixed) N := by
    have hQa := (hradix.2 fixed.reference.2.1).2.2
    have hb := localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1
    omega
  have hQ : (1 : ℝ) ≤ localRadix fixed (localEpsilon fixed) N := by exact_mod_cast hQnat
  have hY : (1 : ℝ) ≤ actualUpperLeafLength fixed N e := by
    exact_mod_cast (one_le_pow₀ hQnat : 1 ≤ localRadix fixed (localEpsilon fixed) N ^ leafExponent shape.degree (leafCount fixed) e)
  have hYupper : (actualUpperLeafLength fixed N e : ℝ) ≤
      N ^ ((treeNode fixed i).parentGamma / (100000 * (shape.degree : ℝ) ^ 2)) := by
    unfold actualUpperLeafLength
    rw [Nat.cast_pow]
    apply (pow_le_pow_right₀ hQ (leafExponent_antitone shape.degree_pos (leafCount fixed) (Nat.zero_le e))).trans
    exact first_leaf_scale_bound fixed hs hN.le (zero_le_one.trans hQ) hradix.1
      (minimumGamma_le_parent fixed (u := treeNode fixed i) (List.get_mem _ _))
  have hdegree : P.natDegree ≤ shape.degree := by
    obtain ⟨label, rfl⟩ := (nodePolynomial_iff datum _ P).1 hP
    exact (datum.exactDegree _).le
  exact hforms i _ _ hQ hY hradix.1 hYupper P hdegree z D M hp

end GelfondSarnak.Local
