module

public import GelfondSarnak.Local.TreeStepBounds
public import GelfondSarnak.Local.OriginalInputBoxes

@[expose] public section

/-! # The complete original translation stays in the affine-input domain -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-subs, b:sp-aff.
The original translated argument is congruent to its original root input,
with the exact given return modulus. -/
theorem actualTreeTranslation_modEq {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) :
    Int.ModEq (datum.returnModulus : ℤ) (actualTreeTranslation fixed hs grid datum x) (x 0) := by
  have hdiv : (datum.returnModulus : ℤ) ∣
      ∑ i : Fin (parameterTree fixed).created.length,
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) * x (i.val + 1) := by
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    exact_mod_cast actual_steps_root_dvd fixed hs grid datum x (i.val + 1) i.isLt
  have hh := (Int.ModEq.refl (n := (datum.returnModulus : ℤ)) (x 0)).add (Int.modEq_zero_iff_dvd.2 hdiv)
  simpa only [actualTreeTranslation, add_zero] using hh

/-- Paper: b:sp-subs. Each original nonroot displacement has an
absolute bound with exponent 1.78, including the root-modulus cost 0.76. -/
theorem eventually_actual_node_displacement_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ i : Fin (parameterTree fixed).created.length,
        |((actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℝ) *
          (x (i.val + 1) : ℝ))| ≤ 2 * N ^ (89 / 50 : ℝ) := by
  filter_upwards [eventually_actual_steps_power_bound fixed hs, eventually_ge_atTop (1 : ℝ)] with N hsteps hN
  intro grid datum hroot hR x hx i
  have hinput : |(x (i.val + 1) : ℝ)| ≤ 2 * N ^ (5 * treeNodeScale fixed (i.val + 1)) := by
    apply (hx i).trans
    apply le_trans (b := treeSubtreeBound fixed N i)
    · unfold treeInputBound treeSubtreeBound
      split_ifs
      · have hh := Real.rpow_nonneg (zero_le_one.trans hN) (2 * treeNodeScale fixed (i.val + 1))
        linarith
      · exact le_rfl
    · exact treeSubtreeBound_le_majorant fixed hN i
  have hstep := hsteps grid datum hroot x (i.val + 1) i.isLt
  have hexp : (101 / 100 : ℝ) * (1 - treeNodeScale fixed (i.val + 1)) +
      5 * treeNodeScale fixed (i.val + 1) ≤ (51 / 50 : ℝ) := by
    have := actual_nonroot_scale_small fixed hs i
    linarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ ((datum.returnModulus : ℝ) * N ^ ((101 / 100 : ℝ) * (1 - treeNodeScale fixed (i.val + 1)))) *
        (2 * N ^ (5 * treeNodeScale fixed (i.val + 1))) :=
      mul_le_mul hstep hinput (abs_nonneg _) (by positivity)
    _ = 2 * (datum.returnModulus : ℝ) * N ^ ((101 / 100 : ℝ) * (1 - treeNodeScale fixed (i.val + 1)) +
        5 * treeNodeScale fixed (i.val + 1)) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hN)]
      ring
    _ ≤ 2 * (datum.returnModulus : ℝ) * N ^ (51 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (by positivity)
    _ ≤ 2 * N ^ (19 / 25 : ℝ) * N ^ (51 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (by positivity)
    _ = 2 * N ^ (89 / 50 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hN)]
      norm_num

/-- Paper: b:sp-subs, b:sp-aff.
The literal original boxes, including all enlarged leaf ranges, imply
the required absolute bound on the actual translated integer argument. -/
theorem eventually_original_translation_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) → ∀ (x : ℕ → ℤ),
      OriginalTreeInputBounds fixed N x →
        |(actualTreeTranslation fixed hs grid datum x : ℝ)| ≤ 2 * N ^ (2 : ℕ) := by
  have hcount := eventually_const_mul_rpow_le
    (2 * ((parameterTree fixed).created.length : ℝ)) (by norm_num : (89 / 50 : ℝ) < 2)
  filter_upwards [eventually_actual_node_displacement_bound fixed hs,
    eventually_original_tree_inputs fixed, hcount] with N hnode hbox hsmall
  intro grid datum hroot hR x hx
  have heach := hnode grid datum hroot hR x (hbox x hx)
  have hsum : (∑ i : Fin (parameterTree fixed).created.length,
      |(actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℝ) *
        (x (i.val + 1) : ℝ)|) ≤ N ^ (2 : ℕ) := by
    apply (Finset.sum_le_sum (fun i _ => heach i)).trans
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_comm ((parameterTree fixed).created.length : ℝ) 2, Real.rpow_two] using hsmall
  unfold actualTreeTranslation
  push_cast
  apply (abs_add_le _ _).trans
  apply (add_le_add hx.1 ((Finset.abs_sum_le_sum_abs _ _).trans hsum)).trans
  ring_nf
  exact le_rfl

end GelfondSarnak.Local
