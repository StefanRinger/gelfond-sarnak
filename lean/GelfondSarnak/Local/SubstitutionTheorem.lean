module

public import GelfondSarnak.Local.SubstitutionBudgets

@[expose] public section

/-! # The complete substitution estimate for the actual original parameter tree -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter
open scoped BigOperators

/-- Paper: b:sp-subs. Every actual coordinate endpoint cost is uniformly below `N^(-5ε)`, including
the root factor `R₀ ≤ N^(19/25)`. -/
theorem eventually_original_substitution_costs {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ datum : LocalDatum shape,
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ k : OriginalInputIndex fixed, k.val ≤ (parameterTree fixed).processed.length →
        2 * insertionShiftBudget fixed N datum k.val / originalInputLength fixed N k ≤
          N ^ (-(5 * localEpsilon fixed)) := by
  have heach (k : OriginalInputIndex fixed) : ∀ᶠ N : ℝ in atTop,
      ∀ datum : LocalDatum shape, (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      k.val ≤ (parameterTree fixed).processed.length →
      2 * insertionShiftBudget fixed N datum k.val / originalInputLength fixed N k ≤
        N ^ (-(5 * localEpsilon fixed)) := by
    by_cases hk : k.val ≤ (parameterTree fixed).processed.length
    · have hmargin := substitution_epsilon_margin fixed hs k.val hk
      have hscale := treeNodeScale_pos fixed k.val
      by_cases hz : k.val = 0
      · have hkzero : k = 0 := Fin.ext hz
        subst k
        simp only [Fin.val_zero, treeNodeScale_zero] at hmargin
        have hcost := eventually_floor_substitution_cost
          (2 * ((parameterTree fixed).created.length : ℝ)) (by positivity)
          (a := (177 / 100 : ℝ)) (b := 2) (target := 5 * localEpsilon fixed)
          (by norm_num) (by linarith)
        filter_upwards [hcost, eventually_ge_atTop (1 : ℝ)] with N hcostN hN
        intro datum hR _
        have hNpos : 0 < N := zero_lt_one.trans_le hN
        have hB : insertionShiftBudget fixed N datum 0 ≤
            2 * ((parameterTree fixed).created.length : ℝ) * N ^ (177 / 100 : ℝ) := by
          simp only [insertionShiftBudget, if_pos rfl, treeNodeScale_zero, mul_one]
          calc
            _ ≤ N ^ (19 / 25 : ℝ) *
                (2 * ((parameterTree fixed).created.length : ℝ) * N ^ (101 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_right hR (by positivity)
            _ = _ := by
              rw [show N ^ (19 / 25 : ℝ) *
                  (2 * ((parameterTree fixed).created.length : ℝ) * N ^ (101 / 100 : ℝ)) =
                  (2 * ((parameterTree fixed).created.length : ℝ)) *
                    (N ^ (19 / 25 : ℝ) * N ^ (101 / 100 : ℝ)) by ring,
                ← Real.rpow_add hNpos]
              norm_num
        apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num))
          (Nat.cast_nonneg (originalInputLength fixed N 0))).trans
        simpa only [originalInputLength_zero, localOuterLength, Int.floor_toNat,
          Real.rpow_two, Fin.val_zero] using hcostN
      · let j : Fin (parameterTree fixed).created.length := ⟨k.val - 1, by have := k.isLt; omega⟩
        have hj : j.succ = k := Fin.ext (by dsimp [j]; omega)
        have hjval : j.val + 1 = k.val := by dsimp [j]; omega
        have hlen (N : ℝ) : originalInputLength fixed N k = ⌊N ^ (2 * treeNodeScale fixed k.val)⌋₊ := by
          calc
            originalInputLength fixed N k = originalInputLength fixed N j.succ :=
              congrArg (originalInputLength fixed N) hj.symm
            _ = _ := by
              rw [originalInputLength_succ, originalNodeInputLength,
                if_pos (by rw [hjval]; exact hk), hjval]
        have hcost := eventually_floor_substitution_cost
          (2 * ((parameterTree fixed).created.length : ℝ)) (by positivity)
          (a := (101 / 100 : ℝ) * treeNodeScale fixed k.val)
          (b := 2 * treeNodeScale fixed k.val) (target := 5 * localEpsilon fixed)
          (by positivity) (by linarith)
        filter_upwards [hcost] with N hcostN
        intro datum _ _
        simpa only [insertionShiftBudget, if_neg hz, one_mul, hlen N] using hcostN
    · exact Filter.Eventually.of_forall (fun _ _ _ h => (hk h).elim)
  filter_upwards [Filter.eventually_all.mpr heach] with N hN
  intro datum hR k hk
  exact hN k datum hR hk

/-- Paper: b:sp-subs. The actual substitution changes the original mean of every bounded test by at
most `Q^-4`, uniformly before all polynomial data and test functions. -/
theorem eventually_original_tree_substitution {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k) (f : ℤ → ℂ),
      (∀ z, ‖f z‖ ≤ 1) →
      ‖(originalTreeLaw fixed N hpos).complex (fun v =>
          f (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v))) -
        intervalMean 0 (localOuterLength N) f‖ ≤
        ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  have hcount := eventually_const_mul_rpow_le
    (((parameterTree fixed).processed.length + 1 : ℕ) : ℝ)
    (a := -(5 * localEpsilon fixed)) (b := -(4 * localEpsilon fixed))
    (by linarith [localEpsilon_pos fixed])
  filter_upwards [eventually_insertionShift_bound fixed hs,
    eventually_original_substitution_costs fixed hs, hcount,
    eventual_local_radix_bounds fixed, eventually_ge_atTop (1 : ℝ)] with N hshift hcost hcountN hQ hN
  intro grid datum hroot hR hpos f hf
  have h := originalTreeLaw_substitution_error fixed hs grid datum hpos f hf
    (fun _ => N ^ (-(5 * localEpsilon fixed))) (by
      intro k hk
      exact ⟨insertionShiftBudget fixed N datum k.val,
        fun v => hshift grid datum hroot (originalSampleInput fixed N v)
          (originalSampleInput_bounds fixed N v) k.val,
        hcost datum hR k hk⟩)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hQpos : (0 : ℝ) < localRadix fixed (localEpsilon fixed) N := by
    exact_mod_cast (show 0 < localRadix fixed (localEpsilon fixed) N from
      pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _)
  apply h.trans
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply hcountN.trans
  have hh := Real.rpow_le_rpow_of_nonpos hQpos hQ.1 (by norm_num : (-4 : ℝ) ≤ 0)
  rw [← Real.rpow_mul hNpos.le, Real.rpow_neg hQpos.le] at hh
  simpa only [Real.rpow_ofNat, show localEpsilon fixed * (-4 : ℝ) = -(4 * localEpsilon fixed) by ring] using hh

/-- Paper: b:sp-subs. Original real event averages obey the same complete substitution estimate
without moving an absolute value inside any coordinate mean. -/
theorem eventually_original_tree_substitution_real {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k) (f : ℤ → ℝ),
      (∀ z, |f z| ≤ 1) →
      |(originalTreeLaw fixed N hpos).real (fun v =>
          f (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v))) -
        ((∑ z : Fin (localOuterLength N), f (z.val : ℤ)) / localOuterLength N)| ≤
        ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_original_tree_substitution fixed hs] with N h
  intro grid datum hroot hR hpos f hf
  have hc := h grid datum hroot hR hpos (fun z => (f z : ℂ))
    (fun z => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf z)
  have hr := (Complex.abs_re_le_norm _).trans hc
  simp only [Complex.sub_re, FiniteLaw.complex_re, Complex.ofReal_re, intervalMean_real_part,
    zero_add] at hr
  rw [Finset.sum_range (fun n : ℕ => f (n : ℤ))] at hr
  simpa only [div_eq_mul_inv, mul_comm] using hr

end GelfondSarnak.Local
