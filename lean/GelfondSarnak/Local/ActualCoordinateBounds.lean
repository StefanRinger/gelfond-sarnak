module

public import GelfondSarnak.Local.ActualSubtreeBounds
public import GelfondSarnak.Local.ActualFormalPoint
public import GelfondSarnak.Parameters.PendingScales

@[expose] public section

/-! # Bounds for the literal coordinates in the actual formal tests -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-aff. Every original pending identifier is an actual nonroot node. -/
theorem actual_pending_index {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    {j : ℕ} (hj : j ∈ r.pendingOther) :
    1 ≤ j ∧ j ≤ (parameterTree fixed).created.length := by
  have hf := parameterTree_record_frontier fixed hr
  rw [hf.2.1, List.mem_range'_1] at hj
  have := hf.2.2.1
  omega

/-- Paper: b:sp-aff. The original inner interval fits the current formal-coordinate exponent. -/
theorem inner_interval_exponent_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    localEpsilon fixed * 300 ≤ r.gamma fixed / (200 * (shape.degree : ℝ)) := by
  have hgamma := nonlinearEpsilon_gamma_budget fixed (minimumGamma_le_record fixed hr)
  have heps : localEpsilon fixed = nonlinearEpsilon fixed := by
    simp only [localEpsilon, if_neg (by omega : shape.degree ≠ 1)]
  rw [← heps] at hgamma
  have hE : (300 : ℝ) ≤ leafExponent shape.degree (leafCount fixed) 0 := by
    exact_mod_cast leafExponent_ge_terminal shape.degree_pos (leafCount fixed) 0
  apply ((mul_le_mul_of_nonneg_left hE (localEpsilon_pos fixed).le).trans hgamma).trans
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  exact div_le_div_of_nonneg_left (r.gamma_pos fixed).le (by positivity)
    (by nlinarith [sq_nonneg ((shape.degree : ℝ) - 1)])

/-- Paper: b:sp-formal, b:sp-aff.
All actual pending subtree values and every original inner translate satisfy
the formal-input bound at one threshold before all data and coordinates. -/
theorem eventually_actual_record_variables {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ r ∈ (parameterTree fixed).processed, ∀ j,
        |(actualRecordVariables fixed hs grid datum x r t j : ℝ)| ≤
          N ^ (r.gamma fixed / (100 * (shape.degree : ℝ))) := by
  have heach (i : Fin (parameterTree fixed).processed.length) :
      ∀ᶠ N : ℝ in atTop, 3 * N ^ ((treeRecord fixed i).gamma fixed / (200 * (shape.degree : ℝ))) ≤
        N ^ ((treeRecord fixed i).gamma fixed / (100 * (shape.degree : ℝ))) := by
    apply eventually_const_mul_rpow_le
    have hsR : (0 : ℝ) < shape.degree := by exact_mod_cast shape.degree_pos
    have hg := (treeRecord fixed i).gamma_pos fixed
    exact div_lt_div_of_pos_left hg (by positivity) (by nlinarith)
  filter_upwards [Filter.eventually_all.mpr heach, eventually_actual_subtree_bounds fixed hs,
    eventual_local_radix_bounds fixed, eventually_ge_atTop (1 : ℝ)] with N hmargin hsub hradix hN
  intro grid datum hroot x hx t ht r hr j
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr
  change treeRecord fixed i = r at hi
  have hmarginr := hmargin i
  rw [hi] at hmarginr
  unfold actualRecordVariables
  split_ifs with hj
  · apply ht.trans
    have hinner : (localInnerLength fixed (localEpsilon fixed) N : ℝ) ≤
        N ^ (r.gamma fixed / (200 * (shape.degree : ℝ))) := by
      unfold localInnerLength
      push_cast
      calc
        (localRadix fixed (localEpsilon fixed) N : ℝ) ^ 300 ≤ (N ^ localEpsilon fixed) ^ 300 :=
          pow_le_pow_left₀ (by positivity) hradix.1 300
        _ = N ^ (localEpsilon fixed * 300) := by rw [rpow_nat_power (zero_le_one.trans hN)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (inner_interval_exponent_budget fixed hs hr)
    exact (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 3)).trans hmarginr
  · let k := r.pendingOther.get ⟨j.val - 1, by have := j.isLt; omega⟩
    have hkmem : k ∈ r.pendingOther := List.get_mem _ _
    have hk := actual_pending_index fixed hr hkmem
    let p : Fin (parameterTree fixed).created.length := ⟨k - 1, by omega⟩
    have hpid : p.val + 1 = k := by dsimp [p]; omega
    have hv := (hsub grid datum hroot x hx p).trans (treeSubtreeBound_le_majorant fixed hN p)
    have ha := actualSubtreeAt_creation fixed hs grid datum x p
    rw [hpid] at ha
    change |(actualSubtreeAt fixed hs grid datum x k : ℝ)| ≤ _
    rw [ha]
    apply hv.trans
    rw [hpid]
    calc
      2 * N ^ (5 * treeNodeScale fixed k) ≤ 2 * N ^ (r.gamma fixed / (200 * (shape.degree : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (pending_scale_budget fixed hs hr hkmem)) (by norm_num)
      _ ≤ 3 * N ^ (r.gamma fixed / (200 * (shape.degree : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hN) _)
      _ ≤ _ := hmarginr

/-- Paper: b:sp-aff. Every actual internal partial subtree, with any
chosen children omitted, satisfies the original sibling displacement bound. -/
theorem eventually_actual_internal_partial_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ r ∈ (parameterTree fixed).processed, ∀ S : Finset (Fin (parameterTree fixed).created.length),
        |((x r.node.creation + ∑ j ∈ S, if (treeNode fixed j).parent = r.node.creation then
          (actualTreeMultiplier fixed hs grid datum x j : ℤ) * actualSubtreeValue fixed hs grid datum x j else 0 : ℤ) : ℝ)| ≤
          2 * N ^ (2 * r.nu) := by
  filter_upwards [eventually_actual_partial_subtree_bounds fixed hs] with N hpartial
  intro grid datum hroot x hx r hr S
  obtain ⟨p, hp⟩ := List.mem_iff_get.1 (processed_node_created fixed hr)
  change treeNode fixed p = r.node at hp
  have hpid : p.val + 1 = r.node.creation := by rw [← hp, treeNode_creation]
  have hrbound : r.node.creation ≤ (parameterTree fixed).processed.length := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr
    change treeRecord fixed i = r at hi
    rw [← hi, treeRecord_creation]
    exact i.isLt
  have hh := hpartial grid datum hroot x hx p S
  simp only [treeSubtreeBound, hpid, if_pos hrbound, treeNodeScale_record fixed hr] at hh
  exact hh

end GelfondSarnak.Local
