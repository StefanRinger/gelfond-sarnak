import GelfondSarnak.Local.OriginalModelAffine
import GelfondSarnak.Local.OriginalInputBoxes

/-!
# The upper affine form with perturbation `Q^{-20}`

Paper, `integer-fixed.tex` ("Changes to local elimination for two readouts", upper
elimination): for the readout `e ∈ {c,d}` "the true affine part has slope `ev`" and the
perturbation is `e` times the model perturbation; the stability lemma at the window radix needs
the perturbation at most `Q^{-10}`. The tree of the model gives the model perturbation with any
fixed power: the budget `eventually_affine_interval_budget` has the margin
`N^{-γ/2+o(γ)} ≤ Q^{-20}` (`ε · 10^5 s² ≤ γ`).

This file copies the chain
`AffineBudgets.eventually_affine_interval_budget` →
`AffineEdge.eventually_affine_form_from_high_returns` →
`ActualAffineForm.eventually_actual_upper_affine_form` →
`AssignedUpperAffine.{AssignedUpperAffine, eventually_assigned_upper_affine_form,
eventually_assigned_originalSample_affine_form}` →
`OriginalInputBoxes.eventually_original_upper_affine_form` →
`OriginalModelAffine.eventually_originalUpperModel_affine`
with the exponent `10` replaced by `20` (provenance: the cited declarations of
`GelfondSarnak.Local`; only the exponent and the names change).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local Polynomial

/-- The upper affine form with the perturbation bounded by `Q^{-20}` (copy of
`Local.UpperPolynomialAffineAt` with exponent `20`). -/
def UpperPolynomialAffineAt20 (P : Polynomial ℝ) (M : ℝ) (origin D : ℤ)
    (degree L Q : ℕ) : Prop :=
  ∃ g : Polynomial ℝ, g.natDegree ≤ degree ∧
    (∀ y : ℤ, |(y : ℝ)| ≤ 3 * L → ∃ m : ℤ,
      P.eval ((origin + D * y : ℤ) : ℝ) / M = P.eval (origin : ℝ) / M +
        ((D : ℝ) * P.derivative.eval (origin : ℝ) / M) * (y : ℝ) + g.eval (y : ℝ) + m) ∧
    ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 20

/-- Copy of `Local.eventually_affine_interval_budget` with `Q^{-20}`. -/
theorem eventually_affine_interval_budget20 {s : ℕ} (hs : 1 ≤ s) {gamma epsilon : ℝ}
    (hgamma : 0 < gamma) (hepsilon : 0 < epsilon)
    (hsmall : epsilon * (100000 * (s : ℝ) ^ 2) ≤ gamma) :
    ∀ᶠ N : ℝ in atTop, ∀ Q Y : ℝ, 1 ≤ Q → 1 ≤ Y →
      Q ≤ N ^ epsilon → Y ≤ N ^ (gamma / (100000 * (s : ℝ) ^ 2)) →
      ((s : ℝ) + 1) * (3 * Y) ^ s * N ^ (-gamma / 2) ≤ (Q ^ 20)⁻¹ := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : 0 < 100000 * (s : ℝ) ^ 2 := by positivity
  have hsmall' : epsilon ≤ gamma / (100000 * (s : ℝ) ^ 2) := (le_div_iff₀ hden).2 hsmall
  have hdecay : gamma / (100000 * (s : ℝ) ^ 2) * s - gamma / 2 < -(20 * epsilon) := by
    have hbound : gamma / (100000 * (s : ℝ) ^ 2) * (s : ℝ) ≤ gamma / 100000 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 100000)).2
      nlinarith [mul_nonneg hgamma.le (show 0 ≤ (s : ℝ) ^ 2 - s by nlinarith)]
    have heps : epsilon ≤ gamma / 100000 :=
      hsmall'.trans (div_le_div_of_nonneg_left hgamma.le (by norm_num) (by nlinarith))
    linarith
  filter_upwards [eventually_const_mul_rpow_le (((s : ℝ) + 1) * (3 : ℝ) ^ s) hdecay,
    eventually_gt_atTop (1 : ℝ)] with N hbudget hN
  intro Q Y hQ hY hQupper hYupper
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hpoly : ((s : ℝ) + 1) * (3 * Y) ^ s * N ^ (-gamma / 2) ≤
      (((s : ℝ) + 1) * (3 : ℝ) ^ s) *
        N ^ (gamma / (100000 * (s : ℝ) ^ 2) * s - gamma / 2) := by
    calc
      _ ≤ ((s : ℝ) + 1) * (3 * N ^ (gamma / (100000 * (s : ℝ) ^ 2))) ^ s * N ^ (-gamma / 2) := by
        gcongr
      _ = _ := by
        rw [mul_pow, rpow_nat_power hNpos.le]
        calc
          _ = (((s : ℝ) + 1) * (3 : ℝ) ^ s) *
              (N ^ (gamma / (100000 * (s : ℝ) ^ 2) * s) * N ^ (-gamma / 2)) := by ring
          _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; ring
  apply hpoly.trans (hbudget.trans _)
  have hQpow := pow_le_pow_left₀ (zero_le_one.trans hQ) hQupper 20
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < Q ^ 20) hQpow
  simpa only [one_div, rpow_nat_power hNpos.le, ← Real.rpow_neg hNpos.le, Nat.cast_ofNat,
    mul_comm epsilon] using hinv

/-- Copy of `Local.eventually_affine_form_from_high_returns` with `Q^{-20}`. -/
theorem eventually_affine_form_from_high_returns20 {shape : Targets.LocalShape}
    (fixed : Targets.LocalFixed shape) (hs : 2 ≤ shape.degree) {gamma : ℝ}
    (hgamma : minimumGamma fixed ≤ gamma) :
    ∀ᶠ N : ℝ in atTop, ∀ (Q Y : ℝ), 1 ≤ Q → 1 ≤ Y →
      Q ≤ N ^ localEpsilon fixed → Y ≤ N ^ (gamma / (100000 * (shape.degree : ℝ) ^ 2)) →
      ∀ (P : ℝ[X]), P.natDegree ≤ shape.degree → ∀ z D M : ℝ,
      HigherReturns shape.degree 2 (N ^ (-gamma / 2)) (scaledTaylor P z D M) →
      ∃ g : ℝ[X], g.natDegree ≤ shape.degree ∧
        (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
          P.eval z / M + (D * P.derivative.eval z / M) * (y : ℝ) + g.eval (y : ℝ) + (n : ℝ)) ∧
        (∀ y : ℝ, |y| ≤ 3 * Y → |g.eval y| ≤ (Q ^ 20)⁻¹) := by
  have hg := (minimumGamma_pos fixed).trans_le hgamma
  filter_upwards [eventually_affine_interval_budget20 shape.degree_pos hg (localEpsilon_pos fixed)
    (localEpsilon_internal_budget fixed hs hgamma), eventually_gt_atTop (1 : ℝ)] with N hbudget hN
  intro Q Y hQ hY hQupper hYupper P hP z D M hreturns
  obtain ⟨g, hgdegree, hgeval, hgnorm⟩ := affine_form_of_taylor_bounds P shape.degree_pos hP z D M
    (Real.rpow_nonneg (zero_le_one.trans hN.le) _) (by linarith : 1 ≤ 3 * Y)
    (by intro i hi his; simpa only [scaledTaylor_coeff] using hreturns i hi his)
  refine ⟨g, hgdegree, hgeval, ?_⟩
  intro y hy
  exact (hgnorm y hy).trans (hbudget Q Y hQ hY hQupper hYupper)

/-- Copy of `Local.eventually_actual_upper_affine_form` with `Q^{-20}`. -/
theorem eventually_actual_upper_affine_form20 {shape : LocalShape} (fixed : LocalFixed shape)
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
          |g.eval y| ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 20)⁻¹ := by
  have heach (i : Fin (parameterTree fixed).created.length) :=
    eventually_affine_form_from_high_returns20 fixed hs
      (minimumGamma_le_parent fixed (u := treeNode fixed i) (List.get_mem _ _))
  filter_upwards [Filter.eventually_all.mpr heach, eventually_actual_path_returns fixed hs,
    eventually_actual_record_variables fixed hs, eventually_actual_internal_partial_bounds fixed hs,
    eventual_local_radix_bounds fixed, eventually_gt_atTop (1 : ℝ)]
    with N hforms hpaths hvars hpartial hradix hN
  intro grid datum hroot x hx t ht i horder height hheight P hP e z D M
  have hp := hpaths grid datum hroot x t (hvars grid datum hroot x hx t ht) (by
    intro j hj
    exact hpartial grid datum hroot x hx _
      (parentRecord_spec fixed (treeNode fixed j) (List.get_mem _ _) hj).1 (Finset.univ.erase j))
      i height hheight P hP
  rw [horder, actualSubtreeOrigin_leaf_point fixed hs grid datum x t i horder] at hp
  have hQnat : 1 ≤ localRadix fixed (localEpsilon fixed) N := by
    have hQa := (hradix.2 fixed.reference.2.1).2.2
    have hb := localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1
    omega
  have hQ : (1 : ℝ) ≤ localRadix fixed (localEpsilon fixed) N := by exact_mod_cast hQnat
  have hY : (1 : ℝ) ≤ actualUpperLeafLength fixed N e := by
    exact_mod_cast (one_le_pow₀ hQnat : 1 ≤ localRadix fixed (localEpsilon fixed) N ^
      leafExponent shape.degree (leafCount fixed) e)
  have hYupper : (actualUpperLeafLength fixed N e : ℝ) ≤
      N ^ ((treeNode fixed i).parentGamma / (100000 * (shape.degree : ℝ) ^ 2)) := by
    unfold actualUpperLeafLength
    rw [Nat.cast_pow]
    apply (pow_le_pow_right₀ hQ (leafExponent_antitone shape.degree_pos (leafCount fixed)
      (Nat.zero_le e))).trans
    exact first_leaf_scale_bound fixed hs hN.le (zero_le_one.trans hQ) hradix.1
      (minimumGamma_le_parent fixed (u := treeNode fixed i) (List.get_mem _ _))
  have hdegree : P.natDegree ≤ shape.degree := by
    obtain ⟨label, rfl⟩ := (nodePolynomial_iff datum _ P).1 hP
    exact (datum.exactDegree _).le
  exact hforms i _ _ hQ hY hradix.1 hYupper P hdegree z D M hp

/-- Copy of `Local.eventually_original_upper_affine_form` with `Q^{-20}`. -/
theorem eventually_original_upper_affine_form20 {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      OriginalTreeInputBounds fixed N x →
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
          |g.eval y| ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 20)⁻¹ := by
  filter_upwards [eventually_original_tree_inputs fixed, eventually_actual_upper_affine_form20 fixed hs]
    with N hbox haff
  intro grid datum hroot x hx
  exact haff grid datum hroot x (hbox x hx)

/-- Copy of `Local.AssignedUpperAffine` with `Q^{-20}`. -/
def AssignedUpperAffine20 {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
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
      |g.eval y| ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 20)⁻¹

/-- Copy of `Local.eventually_assigned_upper_affine_form` with `Q^{-20}`. -/
theorem eventually_assigned_upper_affine_form20 {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (x shift : ℕ → ℤ),
      (∀ k, k ≤ (parameterTree fixed).processed.length → shift k = 0) →
      OriginalTreeInputBounds fixed N (fun k => x k + shift k) →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ (e : Fin (leafCount fixed)), shift ((originalLeafNodeIndex fixed e).val + 1) = 0 →
      ∀ j ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val,
        AssignedUpperAffine20 fixed hs grid datum x shift t e j := by
  filter_upwards [eventually_original_upper_affine_form20 fixed hs] with N haff
  intro grid datum hroot x shift hzero hbox t ht e hcurrent j hj
  have hcover := originalWindowOwner_covers hs grid e j hj
  have horder : (treeNode fixed (originalLeafNodeIndex fixed e)).order = 1 := by
    rw [treeNode_originalLeafNodeIndex]
    exact originalLeaf_order fixed hs e
  have hheight : j.2 ∈ nodeHeightRange grid (treeNode fixed (originalLeafNodeIndex fixed e)) := by
    simpa only [treeNode_originalLeafNodeIndex] using hcover.2.2
  have hP : NodePolynomial datum (treeNode fixed (originalLeafNodeIndex fixed e))
      (datum.polynomial j.1) := by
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

/-- Copy of `Local.eventually_assigned_originalSample_affine_form` with `Q^{-20}`. -/
theorem eventually_assigned_originalSample_affine_form20 {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (shift : ℕ → ℤ), AdmissibleLeafShift fixed N shift →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ (e : Fin (leafCount fixed)), shift ((originalLeafNodeIndex fixed e).val + 1) = 0 →
      ∀ j ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val,
        AssignedUpperAffine20 fixed hs grid datum (originalSampleInput fixed N v) shift t e j := by
  filter_upwards [eventually_assigned_upper_affine_form20 fixed hs] with N haff
  intro grid datum hroot v shift hshift t ht e hcurrent j hj
  exact haff grid datum hroot (originalSampleInput fixed N v) shift hshift.1
    (shiftedSampleInput_bounds fixed N v shift hshift) t ht e hcurrent j hj

/-- Copy of `Local.eventually_originalUpperModel_affine` with `Q^{-20}`: every assigned factor of
every actual original model history satisfies the affine identity with perturbation at most
`Q^{-20}` at its present-coordinate-deleted original origin. -/
theorem eventually_originalUpperModel_affine20 {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (n : ℕ), n < leafCount fixed →
      let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
      ∀ (d : History.{0,0} model.DrawPool n) (u : History.{0,0} model.UniformPool n),
      ∀ pair ∈ model.assigned n, ∀ z : model.UniformPool,
        UpperPolynomialAffineAt20 (model.polynomial pair.2) (model.modulus pair.2)
          (((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) +
            (model.copies n d pair.1).offset)
          ((model.state n u).coefficient (model.current n)) model.degree
          (model.length (model.current n)) model.radix := by
  filter_upwards [eventually_assigned_originalSample_affine_form20 fixed hs,
    eventually_originalHistoryLeafShifts_admissible fixed, eventually_original_lower_le_upper fixed]
    with N haff hadmissible hheight
  intro grid weights datum hroot v hQ n hn
  dsimp only
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  intro d u pair hp z
  let e : Fin (leafCount fixed) := ⟨n, hn⟩
  have hfresh : ∀ i, i < n → model.current i ≠ model.current n :=
    originalUpperCurrent_fresh fixed hn
  have hfreshPrefix : ∀ i j, i < j → j < n → model.current i ≠ model.current j := by
    intro i j hij hj
    exact originalUpperCurrent_fresh fixed (hj.trans hn) i hij
  have hcur : model.current n = e.succ := originalUpperCurrent_eq fixed n hn
  let frozen : UpperUniformPool (originalUpperPoolLength fixed N) := model.deletedFrozenSample n u z
  let v' := originalReplaceLeaves fixed N v frozen
  let x' := originalSampleInput fixed N v'
  let shift := originalHistoryLeafShifts fixed N n d pair.1
  let t : ℤ := upperPoolInput (originalUpperPoolLength fixed N) frozen 0
  have hshift : AdmissibleLeafShift fixed N shift := hadmissible n hn.le d pair.1
  have hshiftCurrent : shift ((originalLeafNodeIndex fixed e).val + 1) = 0 :=
    originalHistoryLeafShifts_current fixed N e d pair.1
  have hsteps (length : ℕ) : actualTreeSteps fixed hs grid datum x' length =
      actualTreeSteps fixed hs grid datum (originalSampleInput fixed N v) length := by
    dsimp only [x', v']
    with_unfolding_all rw [originalReplaceLeaves_reader fixed N v frozen, actualTreeSteps_pool]
  have hcurrent : x' ((originalLeafNodeIndex fixed e).val + 1) = 0 := by
    dsimp only [x', v']
    with_unfolding_all rw [originalReplaceLeaves_reader fixed N v frozen]
    change originalPoolInput fixed (originalSampleInput fixed N v)
      (upperPoolInput (originalUpperPoolLength fixed N) frozen)
      ((parameterTree fixed).processed.length + e.val + 1) = 0
    rw [originalPoolInput_leaf]
    have hz := model.deletedFrozenSample_current n u z hfresh
    change (frozen (model.current n)).val = 0 at hz
    rw [hcur] at hz
    change ((frozen e.succ).val : ℤ) = 0
    exact_mod_cast hz
  have ht : |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) := by
    have hlen : (frozen 0).val ≤ localInnerLength fixed (localEpsilon fixed) N := (frozen 0).isLt.le
    have hlenR : ((frozen 0).val : ℝ) ≤ localInnerLength fixed (localEpsilon fixed) N := by
      exact_mod_cast hlen
    dsimp only [t, upperPoolInput]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [show (0 : ℝ) ≤ localInnerLength fixed (localEpsilon fixed) N from Nat.cast_nonneg _]
  have hstate : ((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) =
      actualTreeTranslation fixed hs grid datum x' + (datum.step : ℤ) * t := by
    rw [model.deletedFrozenSample_eval n u z hfreshPrefix]
    change (originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
      (upperPoolInput (originalUpperPoolLength fixed N) frozen) = _
    rw [originalUpperState_eval]
    with_unfolding_all rw [← originalReplaceLeaves_reader fixed N v frozen]
  have hpoint : shiftedTreePoint fixed hs grid datum x' shift =
      actualTreeTranslation fixed hs grid datum x' + (model.copies n d pair.1).offset := by
    apply upperHistoryLeafShift_point fixed hs grid datum x' (originalUpperDirections fixed)
      model.step model.readDraw _ n hn.le d pair.1
    intro e'
    rw [hsteps]
    exact originalUpperModel_step fixed hs grid weights datum (originalSampleInput fixed N v) hQ e'
  have horigin : assignedUpperOrigin fixed hs grid datum x' shift t e =
      ((((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) +
        (model.copies n d pair.1).offset : ℤ) : ℝ) := by
    unfold assignedUpperOrigin
    rw [← shiftedTreePoint_eq_translation fixed hs grid datum x' shift hshift.1, hpoint,
      hcurrent, hstate]
    simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  have hstep : (assignedUpperStep fixed hs grid datum x' e : ℝ) =
      (((model.state n u).coefficient (model.current n) : ℤ) : ℝ) := by
    rw [model.state_current_coefficient n u hfresh]
    change (actualTreeSteps fixed hs grid datum x' (parameterTree fixed).created.length
      ((originalLeafNodeIndex fixed e).val + 1) : ℝ) = ((model.step n : ℤ) : ℝ)
    rw [hsteps, originalUpperModel_step fixed hs grid weights datum (originalSampleInput fixed N v) hQ e]
    simp only [Int.cast_natCast]
  have hcount : originalUpperStageCount fixed = leafCount fixed := by
    rw [originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)]
  have hj : pair.2 ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val := by
    have hh := (Finset.mem_product.1 hp).2
    change pair.2 ∈ assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N)
      (originalScheduledOwner grid) n at hh
    rw [originalScheduledOwner_assigned grid (hheight grid) n (by simpa only [hcount] using hn)] at hh
    exact hh
  have ha := haff grid datum hroot v' shift hshift t ht e hshiftCurrent pair.2 hj
  change AssignedUpperAffine20 fixed hs grid datum x' shift t e pair.2 at ha
  obtain ⟨g, hg, heq, hsmall⟩ := ha
  have hlength : model.length (model.current n) = actualUpperLeafLength fixed N n := by
    rw [hcur]
    rfl
  refine ⟨g, hg, ?_, ?_⟩
  · intro y _
    obtain ⟨m, hm⟩ := heq y
    refine ⟨m, ?_⟩
    with_unfolding_all simpa only [horigin, hstep, Int.cast_add, Int.cast_mul, model,
      originalUpperModel] using hm
  · intro y hy
    rw [hlength] at hy
    with_unfolding_all simpa only [one_div, originalUpperModel] using hsmall y hy

end GelfondSarnak.AutomaticOrbits
