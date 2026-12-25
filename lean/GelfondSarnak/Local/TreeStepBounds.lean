module

public import GelfondSarnak.Local.ActualSubtreeBounds

@[expose] public section

/-! # Global bounds and divisibility from the original causal edges -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-subs. A rapidly decreasing scale stays below its
root scale at every actual creation index. -/
theorem causal_scale_le_one {n : ℕ} (parent : Fin n → ℕ)
    (hp : ∀ i, parent i ≤ i.val) (scale : ℕ → ℝ)
    (hzero : scale 0 = 1) (hpos : ∀ j, 0 ≤ scale j)
    (hchild : ∀ i, scale (i.val + 1) ≤ scale (parent i) / 1000000) :
    ∀ j ≤ n, scale j ≤ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => rw [hzero]
    | succ k =>
      let i : Fin n := ⟨k, by omega⟩
      have hpar := ih (parent i) (by have := hp i; dsimp [i] at *; omega) (by have := hp i; dsimp [i] at *; omega)
      have hc := hchild i
      dsimp only [i] at hc
      linarith

/-- Paper: b:sp-subs. A causal product of the selected multipliers
has a uniform exponent bound independent of the depth and branching. -/
theorem causal_steps_power_bound {n : ℕ} (parent : Fin n → ℕ)
    (hp : ∀ i, parent i ≤ i.val) (scale : ℕ → ℝ)
    (hzero : scale 0 = 1) (hpos : ∀ j, 0 ≤ scale j)
    (hchild : ∀ i, scale (i.val + 1) ≤ scale (parent i) / 1000000)
    (D : ℕ → ℕ) (mult : Fin n → ℕ) {N : ℝ} (hN : 1 ≤ N)
    (hedge : ∀ i, D (i.val + 1) = D (parent i) * mult i)
    (hmult : ∀ i, (mult i : ℝ) ≤ N ^ scale (parent i)) :
    ∀ j ≤ n, (D j : ℝ) ≤ (D 0 : ℝ) * N ^ ((101 / 100 : ℝ) * (1 - scale j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simp only [hzero, sub_self, mul_zero, Real.rpow_zero, mul_one, le_refl]
    | succ k =>
      let i : Fin n := ⟨k, by omega⟩
      have hpar := ih (parent i) (by have := hp i; dsimp [i] at *; omega) (by have := hp i; dsimp [i] at *; omega)
      have hc := hchild i
      have hnon := hpos (parent i)
      have hexp : (101 / 100 : ℝ) * (1 - scale (parent i)) + scale (parent i) ≤
          (101 / 100 : ℝ) * (1 - scale (i.val + 1)) := by nlinarith
      change (D (i.val + 1) : ℝ) ≤ _
      rw [hedge i, Nat.cast_mul]
      calc
        (D (parent i) : ℝ) * (mult i : ℝ) ≤
            ((D 0 : ℝ) * N ^ ((101 / 100 : ℝ) * (1 - scale (parent i)))) * N ^ scale (parent i) :=
          mul_le_mul hpar (hmult i) (Nat.cast_nonneg _) (by positivity)
        _ = (D 0 : ℝ) * N ^ ((101 / 100 : ℝ) * (1 - scale (parent i)) + scale (parent i)) := by
          rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hN)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (Nat.cast_nonneg _)

/-- Paper: b:sp-subs. Every nonroot step is a multiple of the root modulus. -/
theorem causal_steps_root_dvd {n : ℕ} (parent : Fin n → ℕ)
    (hp : ∀ i, parent i ≤ i.val) (D : ℕ → ℕ) (mult : Fin n → ℕ)
    (hedge : ∀ i, D (i.val + 1) = D (parent i) * mult i) :
    ∀ j ≤ n, D 0 ∣ D j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact dvd_refl _
    | succ k =>
      let i : Fin n := ⟨k, by omega⟩
      have hpar := ih (parent i) (by have := hp i; dsimp [i] at *; omega) (by have := hp i; dsimp [i] at *; omega)
      change D 0 ∣ D (i.val + 1)
      rw [hedge i]
      exact dvd_mul_of_dvd_left hpar _

/-- Paper: b:sp-subs. Every actual nonroot scale is at most one millionth. -/
theorem actual_nonroot_scale_small {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (i : Fin (parameterTree fixed).created.length) :
    treeNodeScale fixed (i.val + 1) ≤ (1 / 1000000 : ℝ) := by
  have hc (j : Fin (parameterTree fixed).created.length) :
      treeNodeScale fixed (j.val + 1) ≤ treeNodeScale fixed (treeNode fixed j).parent / 1000000 := by
    have hh := treeNodeScale_child_margin fixed hs (u := treeNode fixed j) (List.get_mem _ _)
    rw [treeNode_creation] at hh
    have hκ := mul_le_mul_of_nonneg_right (kappa_le_one fixed) (treeNodeScale_pos fixed (treeNode fixed j).parent).le
    linarith
  have hscale := causal_scale_le_one _ (treeCausalPlan fixed hs).parent_le (treeNodeScale fixed)
    (treeNodeScale_zero fixed) (fun j => (treeNodeScale_pos fixed j).le) hc
  have hp := (treeCausalPlan fixed hs).parent_le i
  change (treeNode fixed i).parent ≤ i.val at hp
  have hh := hscale (treeNode fixed i).parent (by omega)
  linarith [hc i]

/-- Paper: b:sp-subs. The actual complete recursion has the global
step bound at a threshold preceding all polynomial data and coordinates. -/
theorem eventually_actual_steps_power_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      ∀ j ≤ (parameterTree fixed).created.length,
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length j : ℝ) ≤
          (datum.returnModulus : ℝ) * N ^ ((101 / 100 : ℝ) * (1 - treeNodeScale fixed j)) := by
  filter_upwards [eventually_actualTree_final_returns fixed hs, eventually_ge_atTop (1 : ℝ)] with N hm hN
  intro grid datum hroot x
  have hc (j : Fin (parameterTree fixed).created.length) :
      treeNodeScale fixed (j.val + 1) ≤ treeNodeScale fixed (treeNode fixed j).parent / 1000000 := by
    have hh := treeNodeScale_child_margin fixed hs (u := treeNode fixed j) (List.get_mem _ _)
    rw [treeNode_creation] at hh
    have hκ := mul_le_mul_of_nonneg_right (kappa_le_one fixed) (treeNodeScale_pos fixed (treeNode fixed j).parent).le
    linarith
  have hh := causal_steps_power_bound _ (treeCausalPlan fixed hs).parent_le (treeNodeScale fixed)
    (treeNodeScale_zero fixed) (fun j => (treeNodeScale_pos fixed j).le) hc
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length)
    (actualTreeMultiplier fixed hs grid datum x) hN
    (actualTreeSteps_final_parent_child fixed hs grid datum x)
    (fun i => (hm grid datum hroot x i).2.1)
  simpa only [actualTreeSteps, causalSteps_root] using hh

/-- Paper: b:sp-subs. The original root divisibility is exact at every node. -/
theorem actual_steps_root_dvd {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (j : ℕ)
    (hj : j ≤ (parameterTree fixed).created.length) :
    datum.returnModulus ∣ actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length j := by
  have hh := causal_steps_root_dvd _ (treeCausalPlan fixed hs).parent_le
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length)
    (actualTreeMultiplier fixed hs grid datum x)
    (actualTreeSteps_final_parent_child fixed hs grid datum x) j hj
  simpa only [actualTreeSteps, causalSteps_root] using hh

end GelfondSarnak.Local
