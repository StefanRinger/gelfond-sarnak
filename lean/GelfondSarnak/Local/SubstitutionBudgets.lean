module

public import GelfondSarnak.Local.SubstitutionProduct
public import GelfondSarnak.Local.OriginalTranslationBounds

@[expose] public section

/-! # The actual selected scales pay every original substitution error -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter
open scoped BigOperators

/-- Paper: b:sp-subs. The already selected epsilon is strictly smaller than every processed
coordinate scale by a uniform factor one hundred. -/
theorem substitution_epsilon_margin {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (k : ℕ) (hk : k ≤ (parameterTree fixed).processed.length) :
    100 * localEpsilon fixed < treeNodeScale fixed k := by
  have heps := localEpsilon_pos fixed
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  have hsq : (1 : ℝ) ≤ (shape.degree : ℝ) ^ 2 := by nlinarith
  have hfactor := mul_le_mul_of_nonneg_left hsq heps.le
  by_cases hz : k = 0
  · rw [hz, treeNodeScale_zero]
    have hbase := localEpsilon_internal_budget fixed hs (minimumGamma_le_root fixed)
    have hgamma := nodeGamma_le_kappa_nu (kappa_pos fixed).le (show (0 : ℝ) ≤ 1 by norm_num) 1 shape.degree
    change rootGamma fixed ≤ fixed.kappa * 1 / 1000 at hgamma
    have hκ := kappa_le_one fixed
    nlinarith
  · let r := treeRecord fixed ⟨k - 1, by omega⟩
    have hr : r ∈ (parameterTree fixed).processed := List.get_mem _ _
    have hcreation : r.node.creation = k := by
      dsimp only [r]
      rw [treeRecord_creation]
      change k - 1 + 1 = k
      omega
    have hscale : treeNodeScale fixed k = r.nu := by
      rw [← hcreation, treeNodeScale_record fixed hr]
    have hbase := localEpsilon_internal_budget fixed hs (minimumGamma_le_record fixed hr)
    have hgamma := nodeGamma_le_kappa_nu (kappa_pos fixed).le r.nu_pos.le r.coefficients r.node.order
    change r.gamma fixed ≤ fixed.kappa * r.nu / 1000 at hgamma
    have hκ := mul_le_mul_of_nonneg_right (kappa_le_one fixed) r.nu_pos.le
    rw [hscale]
    nlinarith

/-- Paper: b:sp-subs. A floor interval costs only a factor two, and every strict power margin
absorbs its fixed endpoint constant. -/
theorem eventually_floor_substitution_cost (constant : ℝ) (hc : 0 ≤ constant)
    {a b target : ℝ} (hb : 0 < b) (hgap : a - b < -target) :
    ∀ᶠ N : ℝ in atTop,
      2 * (constant * N ^ a) / (⌊N ^ b⌋₊ : ℝ) ≤ N ^ (-target) := by
  filter_upwards [eventually_floor_rpow_bounds hb,
    eventually_const_mul_rpow_le (4 * constant) hgap,
    eventually_ge_atTop (1 : ℝ)] with N hfloor hsmall hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  calc
    _ ≤ 2 * (constant * N ^ a) / (N ^ b / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfloor.2.1
    _ = 4 * constant * N ^ (a - b) := by
      rw [Real.rpow_sub hNpos]
      field_simp
      <;> ring
    _ ≤ _ := hsmall

/-- The literal shift budget for the root and every nonroot processed node. -/
def insertionShiftBudget {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (datum : LocalDatum shape) (k : ℕ) : ℝ :=
  (if k = 0 then (datum.returnModulus : ℝ) else 1) *
    (2 * ((parameterTree fixed).created.length : ℝ) * N ^ ((101 / 100 : ℝ) * treeNodeScale fixed k))

/-- Paper: b:sp-subs. The actual unmodified input boxes and the proved multiplier choices
bound each new-child shift. -/
theorem eventually_insertionShift_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      OriginalTreeInputBounds fixed N x → ∀ k : ℕ,
        |(insertionShift fixed hs grid datum x k : ℝ)| ≤ insertionShiftBudget fixed N datum k := by
  filter_upwards [eventually_actualTree_final_returns fixed hs,
    eventually_original_tree_inputs fixed, eventually_ge_atTop (1 : ℝ)] with N hsteps hinputs hN
  intro grid datum hroot x hx k
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have heach (i : Fin (parameterTree fixed).created.length) :
      |((if (treeNode fixed i).parent = k then
        (actualTreeMultiplier fixed hs grid datum x i : ℤ) * x (i.val + 1) else 0 : ℤ) : ℝ)| ≤
        2 * N ^ ((101 / 100 : ℝ) * treeNodeScale fixed k) := by
    by_cases hi : (treeNode fixed i).parent = k
    · rw [if_pos hi, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hm := (hsteps grid datum hroot x i).2.1
      rw [hi] at hm
      have hin : |(x (i.val + 1) : ℝ)| ≤ 2 * N ^ (5 * treeNodeScale fixed (i.val + 1)) := by
        apply (hinputs x hx i).trans
        apply le_trans (b := treeSubtreeBound fixed N i)
        · unfold treeInputBound treeSubtreeBound
          split_ifs
          · nlinarith [Real.rpow_nonneg hNpos.le (2 * treeNodeScale fixed (i.val + 1))]
          · exact le_rfl
        · exact treeSubtreeBound_le_majorant fixed hN i
      have hchild := treeNodeScale_child_margin fixed hs (u := treeNode fixed i) (List.get_mem _ _)
      rw [treeNode_creation, hi] at hchild
      have hκ := mul_le_mul_of_nonneg_right (kappa_le_one fixed) (treeNodeScale_pos fixed k).le
      have hsmall : treeNodeScale fixed k + 5 * treeNodeScale fixed (i.val + 1) ≤
          (101 / 100 : ℝ) * treeNodeScale fixed k := by
        nlinarith [treeNodeScale_pos fixed k]
      calc
        _ ≤ N ^ treeNodeScale fixed k * (2 * N ^ (5 * treeNodeScale fixed (i.val + 1))) :=
          mul_le_mul hm hin (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)
        _ = 2 * N ^ (treeNodeScale fixed k + 5 * treeNodeScale fixed (i.val + 1)) := by
          rw [Real.rpow_add hNpos]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hsmall) (by norm_num)
    · simp only [if_neg hi, Int.cast_zero, abs_zero]
      positivity
  have hsum :
      |((∑ i : Fin (parameterTree fixed).created.length,
        if (treeNode fixed i).parent = k then
          (actualTreeMultiplier fixed hs grid datum x i : ℤ) * x (i.val + 1) else 0 : ℤ) : ℝ)| ≤
      2 * ((parameterTree fixed).created.length : ℝ) * N ^ ((101 / 100 : ℝ) * treeNodeScale fixed k) := by
    rw [Int.cast_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => heach i)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    exact le_rfl
  unfold insertionShift insertionShiftBudget
  rw [Int.cast_mul, abs_mul]
  split_ifs <;> simp only [Int.cast_natCast, Int.cast_one, abs_one,
    abs_of_nonneg (show (0 : ℝ) ≤ datum.returnModulus from Nat.cast_nonneg _)]
  · exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left hsum (by norm_num)

end GelfondSarnak.Local
