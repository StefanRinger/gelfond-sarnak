import GelfondSarnak.Local.AffineOriginalInputs
import GelfondSarnak.Local.OriginalGridComparison
import GelfondSarnak.Local.OriginalUpperNonempty

/-! # Actual radix and population budgets at a smaller affine epsilon

The original base radices and endpoint rounding are unchanged. A smaller
epsilon requires a new fixed height cap, a new window cap and therefore
new affine direction and copy budgets. This file proves those numerical
and cardinality statements; it does not assert the complete local theorem
at the smaller epsilon.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter TestGeometry

/-- The actual fixed height cap for the specified positive epsilon. -/
def localHeightCapAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) : ℕ :=
  ⌈2 * fixed.windowLength / epsilon + (shape.degree : ℝ) + 5⌉₊

/-- The actual fixed count of all original labeled windows at this epsilon. -/
def localWindowCapAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) : ℕ :=
  Fintype.card (LocalLabel shape) * localHeightCapAtEpsilon fixed epsilon

/-- The actual one-stage direction count pays every original window and
the fixed twist degree; it is chosen before the scale and original data. -/
def affineDirectionsAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) : ℕ :=
  localWindowCapAtEpsilon fixed epsilon + shape.twistDegree + 1

/-- Paper: b:local-window, b:window-tree. The actual two-floor radices
satisfy the original bounds for every fixed positive epsilon. -/
theorem eventual_local_radix_bounds_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop,
      (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
      ∀ a, N ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) ∧
        (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon ∧
        4 ≤ localBaseRadix fixed epsilon N a := by
  filter_upwards [eventual_family_radix_bounds shape.base shape.base_ge_two
    fixed.reference.2.1 hepsilon] with N hN
  constructor
  · have hh := (hN fixed.reference.2.1).2.1
    rw [repeatedRadix_selected (shape.base_ge_two fixed.reference.2.1),
      ← localRadix_eq_selected] at hh
    exact hh
  · intro a
    simpa only [localBaseRadix_eq_repeated] using
      ⟨(hN a).1, (hN a).2.1, (hN a).2.2.1⟩

/-- Paper: b:local-window. Every fixed structural count is
eventually below the actual selected radix at the specified epsilon. -/
theorem eventually_localRadix_ge_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon) (bound : ℕ) :
    ∀ᶠ N : ℝ in atTop, bound ≤ localRadix fixed epsilon N := by
  filter_upwards [eventual_local_radix_bounds_atEpsilon fixed hepsilon,
    eventually_constant_le_rpow (div_pos hepsilon (by norm_num : (0 : ℝ) < 2)) (bound : ℝ)]
      with N hradix hb
  have hh := hb.trans (hradix.2 fixed.reference.2.1).1
  exact (by exact_mod_cast hh : bound ≤ localBaseRadix fixed epsilon N fixed.reference.2.1).trans
    (localBaseRadix_le_selected fixed epsilon N fixed.reference.2.1)

/-- Paper: b:sp-iteration. The original two-floor comparisons
and every base support budget hold at one threshold for the supplied epsilon. -/
theorem eventually_original_grid_sizes_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop, ∀ a,
      4 ≤ localBaseRadix fixed epsilon N a ∧
      localBaseRadix fixed epsilon N a ≤ localRadix fixed epsilon N ∧
      localRadix fixed epsilon N ≤ shape.base a * localBaseRadix fixed epsilon N a ∧
      2 + shape.base a ≤ localRadix fixed epsilon N := by
  filter_upwards [eventual_local_radix_bounds_atEpsilon fixed hepsilon,
    eventually_localRadix_ge_atEpsilon fixed hepsilon (2 + localBaseCap shape)] with N hradix hQ
  intro a
  exact ⟨(hradix.2 a).2.2, localBaseRadix_le_selected fixed epsilon N a,
    localBaseRadix_original_comparison fixed epsilon N a,
    (Nat.add_le_add_left (localBaseCap_ge shape a) 2).trans hQ⟩

/-- Paper: b:local-window, b:sp-width. The height cap must be
recomputed using the actual epsilon, preserving the original rounding. -/
theorem eventually_local_height_cap_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N, ∀ a,
      grid.lowerHeight a ≤ localHeightCapAtEpsilon fixed epsilon ∧
      localUpperHeight fixed epsilon N a ≤ localHeightCapAtEpsilon fixed epsilon := by
  filter_upwards [eventual_local_radix_bounds_atEpsilon fixed hepsilon,
    eventually_gt_atTop (1 : ℝ)] with N hradix hN
  intro grid a
  have hQ : 2 ≤ localBaseRadix fixed epsilon N a := by have := (hradix.2 a).2.2; omega
  have hlog := logb_upper_of_radix_lower hQ hN hepsilon (hradix.2 a).1
  have hlognonneg : 0 ≤ Real.logb (localBaseRadix fixed epsilon N a : ℝ) N :=
    div_nonneg (Real.log_nonneg hN.le)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ localBaseRadix fixed epsilon N a by omega)))
  have hwindow : 0 < fixed.windowLength := by
    have := fixed.windowLength_large a
    have := fixed.heightScale_pos a
    linarith
  have hheight : fixed.heightScale a ≤ fixed.windowLength := by
    have := fixed.windowLength_large a
    linarith
  have hupper : fixed.windowLength * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N ≤
      2 * fixed.windowLength / epsilon := by
    have hh := mul_le_mul_of_nonneg_left hlog hwindow.le
    convert hh using 1 <;> ring
  have hcap : 2 * fixed.windowLength / epsilon + (shape.degree : ℝ) + 5 ≤
      (localHeightCapAtEpsilon fixed epsilon : ℝ) := Nat.le_ceil _
  constructor
  · have hh := (abs_le.mp (grid.lowerHeight_near a)).2
    have hscale := mul_le_mul_of_nonneg_right hheight hlognonneg
    change (grid.lowerHeight a : ℝ) - fixed.heightScale a *
      Real.logb (localBaseRadix fixed epsilon N a : ℝ) N ≤ _ at hh
    exact_mod_cast (show (grid.lowerHeight a : ℝ) ≤ localHeightCapAtEpsilon fixed epsilon by linarith)
  · rw [localUpperHeight_eq_rounded]
    unfold roundedHeight
    apply Nat.ceil_le.mpr
    have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    linarith

/-- Paper: b:local-window. The literal labeled height family
has the new fixed cardinality cap for the actual epsilon. -/
theorem window_family_card_le_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) (height : LocalLabel shape → ℕ)
    (hheight : ∀ label, height label ≤ localHeightCapAtEpsilon fixed epsilon) :
    ((Finset.univ : Finset (LocalLabel shape)).sigma
      (fun label => Finset.Icc 1 (height label))).card ≤ localWindowCapAtEpsilon fixed epsilon := by
  rw [Finset.card_sigma]
  have hh (label : LocalLabel shape) :
      (Finset.Icc 1 (height label)).card ≤ localHeightCapAtEpsilon fixed epsilon := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hheight label
  exact (Finset.sum_le_sum (fun label _ => hh label)).trans (by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      localWindowCapAtEpsilon, le_refl])

/-- Paper: b:sp-iteration. The upper-window count is bounded
by the new cap, not by the cap belonging to the previous epsilon. -/
theorem originalUpperWindows_card_le_atEpsilon {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, localUpperHeight fixed epsilon N a ≤ localHeightCapAtEpsilon fixed epsilon) :
    (originalUpperWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon := by
  unfold originalUpperWindows
  rw [Finset.card_sigma]
  have hh (label : LocalLabel shape) :
      (Finset.Ioc (grid.lowerHeight label.2.1)
        (localUpperHeight fixed epsilon N label.2.1)).card ≤ localHeightCapAtEpsilon fixed epsilon := by
    simp only [Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (hheight label.2.1)
  exact (Finset.sum_le_sum (fun label _ => hh label)).trans (by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      localWindowCapAtEpsilon, le_refl])

/-- Paper: b:sp-iteration. The actual lower windows obey
the same new fixed epsilon-dependent cardinality cap. -/
theorem originalLowerWindows_card_le_atEpsilon {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localHeightCapAtEpsilon fixed epsilon) :
    (originalLowerWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon :=
  window_family_card_le_atEpsilon fixed epsilon (fun label => grid.lowerHeight label.2.1)
    (fun label => hheight label.2.1)

/-- Paper: b:sp-iteration. The new affine direction count
covers every actual upper window and strictly exceeds the twist degree. -/
theorem affineDirectionsAtEpsilon_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) :
    localWindowCapAtEpsilon fixed epsilon ≤ affineDirectionsAtEpsilon fixed epsilon ∧
      shape.twistDegree < affineDirectionsAtEpsilon fixed epsilon := by
  unfold affineDirectionsAtEpsilon
  omega

/-- Paper: b:sp-width. Every smaller positive epsilon
preserves the genuine strict gap between original lower and upper heights. -/
theorem eventually_original_lower_lt_upper_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N, ∀ a,
      grid.lowerHeight a < localUpperHeight fixed epsilon N a := by
  have htolerance : (shape.degree : ℝ) + 5 < 1 / epsilon :=
    (localEpsilon_height_tolerance fixed).trans_le
      (one_div_le_one_div_of_le hepsilon hsmaller)
  filter_upwards [eventual_local_radix_bounds_atEpsilon fixed hepsilon,
    eventually_gt_atTop (1 : ℝ)] with N hradix hN
  intro grid a
  have hQ : 2 ≤ localBaseRadix fixed epsilon N a := by have := (hradix.2 a).2.2; omega
  have hlog := logb_lower_of_radix_upper hQ hN hepsilon (hradix.2 a).2.1
  have hloglarge := htolerance.trans_le hlog
  have hlogpos : 0 < Real.logb (localBaseRadix fixed epsilon N a : ℝ) N := by
    have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    linarith
  have hwindow := mul_lt_mul_of_pos_right (fixed.windowLength_large a) hlogpos
  have hlower := (abs_le.mp (grid.lowerHeight_near a)).2
  change (grid.lowerHeight a : ℝ) - fixed.heightScale a *
    Real.logb (localBaseRadix fixed epsilon N a : ℝ) N ≤ _ at hlower
  have hupper : fixed.windowLength * Real.logb (localBaseRadix fixed epsilon N a : ℝ) N ≤
      (localUpperHeight fixed epsilon N a : ℝ) := by
    rw [localUpperHeight_eq_rounded]
    exact Nat.le_ceil _
  exact_mod_cast (show (grid.lowerHeight a : ℝ) < localUpperHeight fixed epsilon N a by nlinarith)

/-- Paper: b:sp-iteration. The exact affine Q^200 draws
fit the original outer interval for any fixed smaller positive epsilon
and any fixed direction cap selected for that same epsilon. -/
theorem eventually_affine_cube_budget_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hsmaller : epsilon ≤ localEpsilon fixed) (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ a : ℕ, a ≤ A →
      (a + 1) * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N ∧
      localRadix fixed epsilon N ^ 6 * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N := by
  have heps := hsmaller.trans (affine_localEpsilon_le fixed hs)
  have hcount := eventually_const_mul_rpow_le (2 * ((A + 1 : ℕ) : ℝ))
    (a := epsilon * 200) (b := 2) (by linarith)
  have hmargin := eventually_const_mul_rpow_le (2 : ℝ)
    (a := epsilon * 206) (b := 2) (by linarith)
  filter_upwards [hcount, hmargin,
    eventually_floor_rpow_bounds (power := (2 : ℝ)) (by norm_num),
    eventual_local_radix_bounds_atEpsilon fixed hepsilon,
    eventually_ge_atTop (1 : ℝ)] with N hcountN hmarginN hfloor hQ hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hpow (d : ℕ) : (localRadix fixed epsilon N : ℝ) ^ d ≤ N ^ (epsilon * d) := by
    calc
      _ ≤ (N ^ epsilon) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ.1 d
      _ = _ := rpow_nat_power hNpos.le _ _
  have hlen : (localOuterLength N : ℝ) ≥ N ^ (2 : ℕ) / 2 := by
    simpa only [localOuterLength, Int.floor_toNat, Real.rpow_two] using hfloor.2.1
  have hfirst : ((A + 1 : ℕ) : ℝ) * (localRadix fixed epsilon N : ℝ) ^ 200 ≤ localOuterLength N := by
    have h := mul_le_mul_of_nonneg_left (hpow 200) (Nat.cast_nonneg (A + 1))
    simp only [Nat.cast_ofNat, Real.rpow_two] at hcountN h
    linarith
  have hsecond : (localRadix fixed epsilon N : ℝ) ^ 206 ≤ localOuterLength N := by
    have h := hpow 206
    simp only [Nat.cast_ofNat, Real.rpow_two] at hmarginN h
    linarith
  intro a ha
  constructor
  · apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha 1)).trans
    exact_mod_cast hfirst
  · rw [← pow_add]
    exact_mod_cast hsecond

/-- Paper: b:sp-lowform. Every new fixed lower copy count
fits the unchanged original inner length Q^300 at the specified epsilon. -/
theorem eventually_original_lower_lengths_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon) (A : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      let Q := localRadix fixed epsilon N
      (Q : ℝ) ^ (100 : ℝ) ≤ ((Q ^ 100 : ℕ) : ℝ) ∧
        Q ^ 6 * Q ^ 100 ≤ localInnerLength fixed epsilon N ∧
        ∀ a ≤ A, (a + 2) * Q ^ 100 ≤ localInnerLength fixed epsilon N := by
  filter_upwards [eventually_localRadix_ge_atEpsilon fixed hepsilon (A + 2)] with N hQ
  have hh := lower_standard_lengths (by omega : 1 ≤ localRadix fixed epsilon N) hQ
  exact ⟨hh.1, hh.2.1,
    fun a ha => (Nat.mul_le_mul_right _ (by omega : a + 2 ≤ A + 2)).trans hh.2.2⟩

end GelfondSarnak.Local
