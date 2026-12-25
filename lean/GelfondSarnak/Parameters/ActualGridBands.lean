module

public import GelfondSarnak.Parameters.TreeGaps

@[expose] public section

/-! # The paper's literal endpoint rounding on the actual local radices -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter TestGeometry

/-- Paper: `b:local-window`, the selected target radix agrees with the exact floor construction. -/
theorem localRadix_eq_selected {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) :
    localRadix fixed epsilon N = selectedRadix (shape.base fixed.reference.2.1) N epsilon := by
  rw [selectedRadix_integer_floor]
  rfl

/-- Paper: `b:local-window`, every target base radix agrees with the second exact floor. -/
theorem localBaseRadix_eq_repeated {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localBaseRadix fixed epsilon N a = repeatedRadix (shape.base a) (shape.base fixed.reference.2.1) N epsilon := by
  unfold localBaseRadix repeatedRadix
  rw [radixExponent_integer_floor, localRadix_eq_selected]

/-- Paper: `b:sp-width`, the upper target height is exactly the rounded fixed endpoint. -/
theorem localUpperHeight_eq_rounded {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localUpperHeight fixed epsilon N a = roundedHeight (localBaseRadix fixed epsilon N a) N fixed.windowLength := by
  simp only [localUpperHeight, roundedHeight, Real.logb, Int.ceil_toNat]

/-- Paper: `b:sp-width`, every base radix is bounded above by the original selected radix. -/
theorem localBaseRadix_le_selected {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localBaseRadix fixed epsilon N a ≤ localRadix fixed epsilon N := by
  have hQ : 1 ≤ selectedRadix (shape.base fixed.reference.2.1) N epsilon :=
    one_le_pow₀ (show 1 ≤ shape.base fixed.reference.2.1 by have := shape.base_ge_two fixed.reference.2.1; omega)
  have hh := (radix_power_bounds (shape.base_ge_two a) hQ).2
  rw [localBaseRadix_eq_repeated, localRadix_eq_selected]
  exact_mod_cast hh

/-- Paper: `b:window-tree`, all literal target radices satisfy the uniform scale estimates for the
already chosen epsilon. -/
theorem eventual_local_radix_bounds {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop,
      (localRadix fixed (localEpsilon fixed) N : ℝ) ≤ N ^ localEpsilon fixed ∧
      ∀ a, N ^ (localEpsilon fixed / 2) ≤ (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) ∧
        (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) ≤ N ^ localEpsilon fixed ∧
        4 ≤ localBaseRadix fixed (localEpsilon fixed) N a := by
  filter_upwards [eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1
    (localEpsilon_pos fixed)] with N hN
  constructor
  · have hh := (hN fixed.reference.2.1).2.1
    rw [repeatedRadix_selected (shape.base_ge_two fixed.reference.2.1), ← localRadix_eq_selected] at hh
    exact hh
  · intro a
    simpa only [localBaseRadix_eq_repeated] using ⟨(hN a).1, (hN a).2.1, (hN a).2.2.1⟩

/-- The literal lower-endpoint convention: only the original bottom is replaced by `H_a`. -/
def nodeLowerHeight {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (u : BandNode shape) : ℕ :=
  if u.band.lower = fixed.heightScale u.base then grid.lowerHeight u.base
  else roundedHeight (localBaseRadix fixed epsilon N u.base) N u.band.lower

/-- Every upper endpoint uses the same ceiling convention. -/
def nodeUpperHeight {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (_grid : LocalGrid fixed epsilon N) (u : BandNode shape) : ℕ :=
  roundedHeight (localBaseRadix fixed epsilon N u.base) N u.band.upper

/-- The exact half-open integer height range attached to a nonroot node. -/
def nodeHeightRange {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (u : BandNode shape) : Finset ℕ :=
  Finset.Ioc (nodeLowerHeight grid u) (nodeUpperHeight grid u)

/-- Paper: `b:sp-width`, every literal lower endpoint satisfies the original `s+5` tolerance. -/
theorem nodeLowerHeight_near {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created)
    (hN : 1 ≤ N) (hQ : 2 ≤ localBaseRadix fixed epsilon N u.base) :
    |(nodeLowerHeight grid u : ℝ) - u.band.lower * Real.logb (localBaseRadix fixed epsilon N u.base : ℝ) N| ≤
      (shape.degree : ℝ) + 5 := by
  unfold nodeLowerHeight
  split_ifs with hbottom
  · rw [hbottom]
    exact grid.lowerHeight_near u.base
  · have hh := roundedHeight_bounds hQ hN (parameterTree_endpoint_pos fixed hu).1.le
    rw [abs_of_nonneg (sub_nonneg.2 hh.1)]
    have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    linarith

/-- Paper: `b:sp-width`, every actual child interval is nonempty after the literal endpoint
rounding. -/
theorem nodeHeightRange_nonempty {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hN : 1 < N)
    (hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base)
    (hQupper : (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ≤ N ^ localEpsilon fixed) :
    (nodeHeightRange grid u).Nonempty := by
  apply Finset.nonempty_Ioc.2
  exact roundedBand_nonempty_of_localEpsilon fixed hs hQ hN hQupper
    (minimumGamma_le_parent fixed hu) u.width_lower (parameterTree_endpoint_pos fixed hu).2.le
    (nodeLowerHeight_near grid hu hN.le hQ)

/-- Paper: `b:sp-width`, all noninitial lower endpoints stay strictly above the shifted bottom
height. -/
theorem nodeLowerHeight_ge_bottom {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hN : 1 < N)
    (hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base)
    (hQupper : (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ≤ N ^ localEpsilon fixed) :
    grid.lowerHeight u.base ≤ nodeLowerHeight grid u := by
  unfold nodeLowerHeight
  split_ifs with hbottom
  · exact le_rfl
  · have hgap := parameterTree_lower_gap fixed u hu
    have hgap' := hgap.resolve_left hbottom
    exact (roundedBand_nonempty_of_localEpsilon fixed hs hQ hN hQupper
      (minimumGamma_le_parent fixed hu) hgap' (parameterTree_endpoint_pos fixed hu).1.le
      (grid.lowerHeight_near u.base)).le

/-- Paper: `b:sp-width`, the largest child height lies in the original range of the root tests. -/
theorem nodeUpperHeight_root_range {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hN : 1 < N)
    (hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base)
    (hQupper : (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ≤ N ^ localEpsilon fixed) :
    grid.lowerHeight u.base < nodeUpperHeight grid u ∧
      nodeUpperHeight grid u ≤ localUpperHeight fixed (localEpsilon fixed) N u.base := by
  constructor
  · have hlo := nodeLowerHeight_ge_bottom hs grid hu hN hQ hQupper
    have hh := Finset.nonempty_Ioc.1 (nodeHeightRange_nonempty hs grid hu hN hQ hQupper)
    exact hlo.trans_lt hh
  · rw [localUpperHeight_eq_rounded]
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right (parameterTree_in_root_band fixed u hu).2
      (div_nonneg (Real.log_nonneg hN.le) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base by omega))))

/-- Paper: `b:sp-width`, the full divisibility and both quotient bounds hold on every actual rounded
child range. -/
theorem actual_node_width {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hN : 1 < N)
    (hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base)
    (hQmax : (localRadix fixed (localEpsilon fixed) N : ℝ) ≤ N ^ localEpsilon fixed)
    {height : ℕ} (hheight : height ∈ nodeHeightRange grid u) :
    localBaseRadix fixed (localEpsilon fixed) N u.base ^ height ∣
      localBaseRadix fixed (localEpsilon fixed) N u.base ^ nodeUpperHeight grid u ∧
    (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ^ nodeUpperHeight grid u /
        (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ^ height ≤
      (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (shape.degree + 7) * N ^ (u.parentGamma / 20) ∧
    (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (shape.degree + 7) * N ^ (u.parentGamma / 20) ≤
      N ^ (u.parentGamma / 10) := by
  refine ⟨roundedBand_power_dvd hheight, ?_, ?_⟩
  · exact roundedBand_paper_width hQ (localBaseRadix_le_selected fixed _ _ _) hN
      (parameterTree_endpoint_pos fixed hu).2.le (nodeLowerHeight_near grid hu hN.le hQ) u.width_upper hheight
  · exact width_power_absorption hN.le hQmax (localEpsilon_width_budget fixed hs (minimumGamma_le_parent fixed hu))

end GelfondSarnak.Parameters
