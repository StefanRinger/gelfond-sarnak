module

public import GelfondSarnak.Local.CubeLowerData
public import GelfondSarnak.Local.AffineOriginalDraw

@[expose] public section

/-! # The separate affine cube uses the original outer interval directly -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter
open scoped BigOperators

/-- Paper: b:window-tree. The separate affine exponent is capped at exactly `10^-6`. -/
theorem affine_localEpsilon_le {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) : localEpsilon fixed ≤ (1 / 1000000 : ℝ) := by
  rw [localEpsilon, if_pos hs]
  exact min_le_left _ _

/-- Paper: b:sp-iteration, b:sp-lowform. On the separate affine stage, the exact choices `B₁=Q^200`
and `Y₁=⌊N²⌋` pay every fixed direction budget and the full `Q^6` stability margin. -/
theorem eventually_affine_original_cube_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ a : ℕ, a ≤ A →
      (a + 1) * localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N ∧
      localRadix fixed (localEpsilon fixed) N ^ 6 * localRadix fixed (localEpsilon fixed) N ^ 200 ≤
        localOuterLength N := by
  have heps := affine_localEpsilon_le fixed hs
  have hcount := eventually_const_mul_rpow_le (2 * ((A + 1 : ℕ) : ℝ))
    (a := localEpsilon fixed * 200) (b := 2) (by linarith)
  have hmargin := eventually_const_mul_rpow_le (2 : ℝ)
    (a := localEpsilon fixed * 206) (b := 2) (by linarith)
  filter_upwards [hcount, hmargin, eventually_floor_rpow_bounds (power := (2 : ℝ)) (by norm_num),
    eventual_local_radix_bounds fixed, eventually_ge_atTop (1 : ℝ)] with N hcountN hmarginN hfloor hQ hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hpow (d : ℕ) : (localRadix fixed (localEpsilon fixed) N : ℝ) ^ d ≤ N ^ (localEpsilon fixed * d) := by
    calc
      _ ≤ (N ^ localEpsilon fixed) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ.1 d
      _ = _ := rpow_nat_power hNpos.le _ _
  have hlen : (localOuterLength N : ℝ) ≥ N ^ (2 : ℕ) / 2 := by
    simpa only [localOuterLength, Int.floor_toNat, Real.rpow_two] using hfloor.2.1
  have hfirst : ((A + 1 : ℕ) : ℝ) * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ 200 ≤ localOuterLength N := by
    have h := mul_le_mul_of_nonneg_left (hpow 200) (Nat.cast_nonneg (A + 1))
    simp only [Nat.cast_ofNat, Real.rpow_two] at hcountN h
    linarith
  have hsecond : (localRadix fixed (localEpsilon fixed) N : ℝ) ^ 206 ≤ localOuterLength N := by
    have h := hpow 206
    simp only [Nat.cast_ofNat, Real.rpow_two] at hmarginN h
    linarith
  intro a ha
  constructor
  · apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha 1)).trans
    exact_mod_cast hfirst
  · rw [← pow_add]
    exact_mod_cast hsecond

/-- Paper: b:sp-lowform. Every affine upper cube vertex is inside the original whole affine-input
domain. -/
theorem affine_original_point_bound (N : ℝ) (x : Fin (localOuterLength N)) (shift : ℤ)
    (hshift : |(shift : ℝ)| ≤ localOuterLength N) :
    |(((x.val : ℤ) + shift : ℤ) : ℝ)| ≤ 2 * N ^ (2 : ℕ) := by
  have hx : |((x.val : ℤ) : ℝ)| ≤ localOuterLength N := by
    simp only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ x.val from Nat.cast_nonneg _)]
    exact_mod_cast x.isLt.le
  have hL : (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) := by
    simpa only [localOuterLength, Int.floor_toNat] using Nat.floor_le (sq_nonneg N)
  rw [Int.cast_add]
  have h := (abs_add_le _ _).trans (add_le_add hx hshift)
  linarith

/-- The literal original affine copied window: `zσ=x+rσ`, `D₁=1`, and `R₀=1`. -/
def affineOriginalLowerCopy {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hR : datum.returnModulus = 1) (x : Fin (localOuterLength N))
    (label : LocalLabel shape) (height : ℕ) (hheight : 1 ≤ height)
    (hheightMax : height ≤ grid.lowerHeight label.2.1) (shift : ℤ)
    (hshift : |(shift : ℝ)| ≤ localOuterLength N) : LowerWindowCopy grid datum x where
  label := label
  height := height
  height_pos := hheight
  height_le := hheightMax
  start := (x.val : ℤ) + shift
  start_bound := affine_original_point_bound N x shift hshift
  start_mod := by simp [hR, Int.ModEq]

/-- Paper: b:sp-lowform. The separate affine construction reads the exact original polynomial at
`x+rσ+dt`. -/
theorem affineOriginalLowerCopy_actualWindow {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hR : datum.returnModulus = 1) (x : Fin (localOuterLength N))
    (label : LocalLabel shape) (height : ℕ) (hheight : 1 ≤ height)
    (hheightMax : height ≤ grid.lowerHeight label.2.1) (shift : ℤ)
    (hshift : |(shift : ℝ)| ≤ localOuterLength N) (w : ℕ → ℝ) (t : ℤ) :
    (affineOriginalLowerCopy grid datum hR x label height hheight hheightMax shift hshift).actualWindow w t =
      digitWindow (shape.base label.2.1) (localBaseRadix fixed epsilon N label.2.1) w
        ((datum.polynomial label).eval ((x.val : ℝ) + (shift : ℝ) + (datum.step : ℝ) * (t : ℝ)) /
          (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) := by
  simp only [affineOriginalLowerCopy, LowerWindowCopy.actualWindow, LowerWindowCopy.modulus,
    Int.cast_add, Int.cast_natCast, Nat.cast_pow]

/-- Paper: b:sp-lowform. Every actual affine cube generated by the exact `Q^200` draws constructs a
true admissible lower-window copy, without any extra input bound assumption. -/
theorem eventually_affine_original_cube_copies {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (x : Fin (localOuterLength N)) (a : ℕ), a ≤ A →
      ∀ (mask : Finset (Fin a)) (draws : Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N ×
        AffineOriginalDrawSample fixed (localEpsilon fixed) N)
        (label : LocalLabel shape) (height : ℕ),
      1 ≤ height → height ≤ grid.lowerHeight label.2.1 →
      ∃ copy : LowerWindowCopy grid datum x,
        copy.label = label ∧ copy.height = height ∧ copy.start = (x.val : ℤ) + cubePairShiftInt mask draws := by
  filter_upwards [eventually_affine_original_cube_budget fixed hs A] with N hbudget
  intro grid datum hroot x a ha mask draws label height hheight hheightMax
  have hr := hroot
  rw [LocalRootTests, if_pos hs] at hr
  have hshift := cubePairShiftInt_abs_le_length mask draws
    ((Nat.mul_le_mul_right _ (Nat.le_succ a)).trans (hbudget a ha).1)
  exact ⟨affineOriginalLowerCopy grid datum hr.1 x label height hheight hheightMax
    (cubePairShiftInt mask draws) hshift, rfl, rfl, rfl⟩

end GelfondSarnak.Local
