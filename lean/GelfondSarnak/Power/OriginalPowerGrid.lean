import GelfondSarnak.Power.EventualActualLowerSlopes

/-! # The literal original grid and product modulus for power inputs

The common modulus is the product of the original bottom moduli, as in
the power construction. The retained height is the prescribed fixed
prime-factor separation height. Its admissibility follows directly from
the actual radix upper bound and the positive capped epsilon.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer
open Targets Parameters TestGeometry Transfer

/-- Paper: b:sp-powerscales. The literal product of every
original lower modulus; no least-common-multiple replacement is made. -/
def originalPowerModulus {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) : ℕ :=
  ∏ a : Fin shape.baseCount,
    localBaseRadix fixed epsilon N a ^
      ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)

/-- Paper: b:sp-powerscales. The actual rounded heights,
prescribed target height and original product modulus form a LocalGrid. -/
def originalPowerGrid {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (targetHeight : ℕ) (hN : 1 < N)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (htargetPositive : 1 ≤ targetHeight)
    (htargetBound : targetHeight ≤
      ceilingHeight (localBaseRadix fixed epsilon N fixed.reference.2.1)
        N (fixed.heightScale fixed.reference.2.1)) : LocalGrid fixed epsilon N where
  lowerHeight a := ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)
  lowerHeight_pos a := by
    have hlog : 0 < Real.logb (localBaseRadix fixed epsilon N a : ℝ) N :=
      div_pos (Real.log_pos hN) (Real.log_pos (by exact_mod_cast hQ a))
    exact Nat.one_le_ceil_iff.mpr (mul_pos (fixed.heightScale_pos a) hlog)
  lowerHeight_near a := by
    obtain ⟨hlower, hupper⟩ :=
      ceilingHeight_bounds (hQ a) hN.le (fixed.heightScale_pos a).le
    rw [abs_of_nonneg (by simpa only [Real.logb] using sub_nonneg.mpr hlower)]
    have hdegree : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    simp only [Real.logb] at hupper
    linarith
  retainedHeight := targetHeight
  retainedHeight_pos := htargetPositive
  retainedHeight_le := htargetBound
  commonModulus := originalPowerModulus fixed epsilon N
  commonModulus_pos :=
    Nat.succ_le_of_lt (Finset.prod_pos fun a _ => pow_pos (by have := hQ a; omega) _)
  lowerModulus_dvd a := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)

/-- Paper: b:sp-powerscales. The prescribed fixed target
height lies below the actual selected rounded lower height whenever
its product with epsilon is at most the original height scale ten. -/
theorem originalPowerGrid_target_bound {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon N : ℝ} (targetHeight : ℕ)
    (hN : 1 < N) (hQ : 2 ≤ localRadix fixed epsilon N)
    (hQsize : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon)
    (hheight : fixed.heightScale fixed.reference.2.1 = 10)
    (hbudget : (targetHeight : ℝ) * epsilon ≤ 10) :
    targetHeight ≤ ceilingHeight (localBaseRadix fixed epsilon N fixed.reference.2.1)
      N (fixed.heightScale fixed.reference.2.1) := by
  rw [Drawing.localBaseRadix_reference, hheight]
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogQ : 0 < Real.log (localRadix fixed epsilon N : ℝ) :=
    Real.log_pos (by exact_mod_cast hQ)
  have hlog := Real.log_le_log
    (by exact_mod_cast (show 0 < localRadix fixed epsilon N by omega)) hQsize
  rw [Real.log_rpow (by linarith : 0 < N)] at hlog
  have hscale : (targetHeight : ℝ) ≤
      10 * Real.logb (localRadix fixed epsilon N : ℝ) N := by
    rw [Real.logb, ← mul_div_assoc, le_div_iff₀ hlogQ]
    have hfirst := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg targetHeight : (0 : ℝ) ≤ targetHeight)
    have hsecond := mul_le_mul_of_nonneg_right hbudget hlogN.le
    nlinarith
  have hceil := hscale.trans
    (Nat.le_ceil (10 * Real.logb (localRadix fixed epsilon N : ℝ) N))
  exact_mod_cast hceil

/-- Paper: b:sp-powerscales, b:sp-marg, b:sp-mix. Every
sufficiently large scale admits the literal power grid and one actual
simultaneous original lower-slope choice. The product modulus, all
rounded heights, prescribed target height, retained equalities and
every original data measure are present in the conclusion. The local
epsilon application and the other three local tests remain separate. -/
theorem eventually_exists_original_power_grid_and_slopes {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hheight : ∀ a, fixed.heightScale a = 10)
    (hindependent : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hretained : ∀ label : LocalLabel shape, label.1 = fixed.reference.1 →
      label.2.1 = fixed.reference.2.1 → label ∈ fixed.retained)
    (hepsilonCap : epsilon ≤ 1 /
      (1000000 * (powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) : ℝ))) :
    ∀ᶠ N : ℝ in atTop, ∃ (grid : LocalGrid fixed epsilon N) (slope : Fin shape.groups → ℝ),
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) ∧
      grid.retainedHeight = powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) ∧
      grid.commonModulus = originalPowerModulus fixed epsilon N ∧
      (∀ group, slope group ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ (count : ℕ) (data : LocalData shape count),
        LocalSlopeTests grid data (fun _ _ label => slope label.1) := by
  let D := powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1)
  have hD : 1 ≤ D := by dsimp only [D, powerTargetHeight]; omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hbudget : (D : ℝ) * epsilon ≤ 10 := by
    have hcap := mul_le_mul_of_nonneg_left hepsilonCap hDr.le
    have hcancel : (D : ℝ) * (1 / (1000000 * (D : ℝ))) = 1 / 1000000 := by
      field_simp [hDr.ne']
      <;> ring
    change (D : ℝ) * epsilon ≤ (D : ℝ) * (1 / (1000000 * (D : ℝ))) at hcap
    rw [hcancel] at hcap
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_actual_power_local_slopes fixed hepsilon hindependent hretained]
    with N hN hradix hslopes
  have hQ (a) : 2 ≤ localBaseRadix fixed epsilon N a := by
    rw [localBaseRadix_eq_repeated]
    have := (hradix a).2.2.1
    omega
  have hselected : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon := by
    have h := (hradix fixed.reference.2.1).2.1
    rwa [repeatedRadix_selected (shape.base_ge_two _), ← localRadix_eq_selected] at h
  have hQstar : 2 ≤ localRadix fixed epsilon N := by
    simpa only [Drawing.localBaseRadix_reference] using hQ fixed.reference.2.1
  let grid := originalPowerGrid fixed epsilon N D hN hQ hD
    (originalPowerGrid_target_bound fixed D hN hQstar hselected
      (hheight fixed.reference.2.1) hbudget)
  obtain ⟨slope, hbox, hequal, htests⟩ := hslopes grid (fun _ => rfl) rfl
  exact ⟨grid, slope, (fun _ => rfl), rfl, rfl, hbox, hequal, htests⟩

end GelfondSarnak.PowerTransfer
