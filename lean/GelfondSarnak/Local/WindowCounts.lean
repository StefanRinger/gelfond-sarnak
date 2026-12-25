module

public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # Frequency-independent bounds for every original window index set -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- A fixed integer cap for all original lower and upper heights. -/
def localHeightCap {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  ⌈2 * fixed.windowLength / localEpsilon fixed + (shape.degree : ℝ) + 5⌉₊

/-- The corresponding fixed cap for the number of original labeled windows. -/
def localWindowCap {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  Fintype.card (LocalLabel shape) * localHeightCap fixed

/-- Paper: b:local-window. The uniform lower radix bound controls
the exact ratio of logarithms, including the second radix floor. -/
theorem logb_upper_of_radix_lower {Q : ℕ} (hQ : 2 ≤ Q) {N epsilon : ℝ}
    (hN : 1 < N) (hepsilon : 0 < epsilon) (hQlower : N ^ (epsilon / 2) ≤ (Q : ℝ)) :
    Real.logb (Q : ℝ) N ≤ 2 / epsilon := by
  have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _) hQlower
  rw [Real.log_rpow (zero_lt_one.trans hN)] at hlog
  apply (div_le_div_iff₀ hlogQ hepsilon).2
  nlinarith

/-- Paper: b:local-window. All original lower and upper heights have
one bound chosen before the data, digit weights and growing scale. -/
theorem eventually_local_height_cap {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N, ∀ a,
      grid.lowerHeight a ≤ localHeightCap fixed ∧
      localUpperHeight fixed (localEpsilon fixed) N a ≤ localHeightCap fixed := by
  filter_upwards [eventual_local_radix_bounds fixed, eventually_gt_atTop (1 : ℝ)] with N hradix hN
  intro grid a
  have hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N a := by have := (hradix.2 a).2.2; omega
  have hlog := logb_upper_of_radix_lower hQ hN (localEpsilon_pos fixed) (hradix.2 a).1
  have hlognonneg : 0 ≤ Real.logb (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) N :=
    div_nonneg (Real.log_nonneg hN.le) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ localBaseRadix fixed (localEpsilon fixed) N a by omega)))
  have hwindow : 0 < fixed.windowLength := by have := fixed.windowLength_large a; have := fixed.heightScale_pos a; linarith
  have hheight : fixed.heightScale a ≤ fixed.windowLength := by have := fixed.windowLength_large a; linarith
  have hupper : fixed.windowLength * Real.logb (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) N ≤
      2 * fixed.windowLength / localEpsilon fixed := by
    have hh := mul_le_mul_of_nonneg_left hlog hwindow.le
    convert hh using 1 <;> ring
  have hcap : 2 * fixed.windowLength / localEpsilon fixed + (shape.degree : ℝ) + 5 ≤
      (localHeightCap fixed : ℝ) := Nat.le_ceil _
  constructor
  · have hh := (abs_le.1 (grid.lowerHeight_near a)).2
    have hscale := mul_le_mul_of_nonneg_right hheight hlognonneg
    change (grid.lowerHeight a : ℝ) - fixed.heightScale a * Real.logb (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) N ≤ _ at hh
    exact_mod_cast (show (grid.lowerHeight a : ℝ) ≤ localHeightCap fixed by linarith)
  · rw [localUpperHeight_eq_rounded]
    unfold roundedHeight
    apply Nat.ceil_le.2
    have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    linarith

/-- Paper: b:local-window. Every original labeled height family has
the fixed total-cardinality bound, regardless of unequal base heights. -/
theorem window_family_card_le {shape : LocalShape} (fixed : LocalFixed shape)
    (height : LocalLabel shape → ℕ) (hheight : ∀ label, height label ≤ localHeightCap fixed) :
    ((Finset.univ : Finset (LocalLabel shape)).sigma (fun label => Finset.Icc 1 (height label))).card ≤
      localWindowCap fixed := by
  rw [Finset.card_sigma]
  have hh (label : LocalLabel shape) : (Finset.Icc 1 (height label)).card ≤ localHeightCap fixed := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hheight label
  exact (Finset.sum_le_sum (fun label _ => hh label)).trans (by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, localWindowCap, le_refl])

/-- Paper: b:sp-iteration. At every cube stage the number of actual
copies is uniformly bounded by the fixed tree depth and original window cap. -/
theorem cube_window_count_le {shape : LocalShape} (fixed : LocalFixed shape)
    {stage total windows : ℕ} (hstage : stage ≤ total) (hwindows : windows ≤ localWindowCap fixed) :
    2 ^ stage * windows ≤ 2 ^ total * localWindowCap fixed :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 2) hstage) hwindows

end GelfondSarnak.Local
