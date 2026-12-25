import GelfondSarnak.Targets.Local
import GelfondSarnak.Power.SignedLevelCounting
import GelfondSarnak.Power.PowerJet
import GelfondSarnak.Power.OriginalRowScales
import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Power.FixedPositivePowerBounds
import GelfondSarnak.Geometry.GridScales
import GelfondSarnak.Parameters.ActualGridBands

/-! # Root tests for nonintegral power data on the original multigrid

Paper (`b:sp-root`): for both `degree ≥ 2` and `degree = 1`, counting near-integer
events of each tested leading-coefficient linear form along the integer center interval
`[Y, 3 * Y]` controls the proportion of bad centers across all groups, bases, heights,
and bounded test frequencies.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

open Classical Filter Set Targets Parameters TestGeometry
open scoped BigOperators

private theorem nonintegral_sub_nat_cast {alpha : ℝ}
    (halpha : alpha ∉ Set.range (Int.cast : ℤ → ℝ)) (k : ℕ) :
    alpha - (k : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  intro ⟨z, hz⟩
  exact halpha ⟨z + (k : ℤ), by push_cast; linarith⟩

private theorem rpow_sub_one_eq_div {Y alpha : ℝ} (hY : 0 < Y) :
    Y ^ (alpha - 1) = Y ^ alpha / Y := by
  rw [sub_eq_add_neg, Real.rpow_add hY, Real.rpow_neg hY.le, Real.rpow_one, div_eq_mul_inv]

/-- Paper: `b:sp-root`.
For any nonzero amplitude and nonintegral exponent `alpha`, the count of integer centers
`n ∈ sample ⊆ [Y, 3 * Y]` at which `circleNorm (amplitude * n ^ alpha) ≤ radius`
splits into the four canonical terms in `(1 + W) * (radius / W + 1 / Y)` scaled by `Y`. -/
theorem single_power_near_integer_count {alpha amplitude Y radius : ℝ}
    (halpha : alpha ∉ Set.range (Int.cast : ℤ → ℝ)) (hamp : amplitude ≠ 0)
    (hY : 0 < Y) (hr0 : 0 ≤ radius) (hr1 : radius ≤ 1)
    (sample : Finset ℤ) (hsample : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) :
    ((sample.filter (fun n : ℤ => circleNorm (amplitude * (n : ℝ) ^ alpha) ≤ radius)).card : ℝ) ≤
      Y * ((4 * powerDerivativeUpper alpha 1 / powerDerivativeLower alpha 1) * radius +
        (2 * powerDerivativeUpper alpha 1) * ((|amplitude| * Y ^ alpha) / Y) +
        (6 / powerDerivativeLower alpha 1) * (radius / (|amplitude| * Y ^ alpha)) + 3 / Y) := by
  let cLo : ℝ := powerDerivativeLower alpha 1
  let cHi : ℝ := powerDerivativeUpper alpha 1
  let W : ℝ := |amplitude| * Y ^ alpha
  have hcLo : 0 < cLo := powerDerivativeLower_pos halpha 1
  have hcHi : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
  have hAmpPos : 0 < |amplitude| := abs_pos.mpr hamp
  have hW : 0 < W := mul_pos hAmpPos (Real.rpow_pos_of_pos hY alpha)
  let lower : ℝ := |amplitude| * cLo * Y ^ (alpha - ((1 : ℕ) : ℝ))
  let upper : ℝ := |amplitude| * cHi * Y ^ (alpha - ((1 : ℕ) : ℝ))
  have hlower : 0 < lower := by positivity
  have hchain : DerivativeChainOn (powerJet alpha amplitude 0) 1 Y (3 * Y) :=
    powerJet_chain alpha amplitude 0 1 (by linarith)
  have hbounds : SignedBoundsOn (powerJet alpha amplitude 0 1) (Set.Ioo Y (3 * Y)) lower upper :=
    powerJet_signedBounds (c := alpha) (amplitude := amplitude) (shift := 0) 1 hY
      (Set.Ioo Y (3 * Y)) (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        exact ⟨by linarith, by linarith⟩)
  have hcount := card_near_integer_of_signed_deriv_bounds sample (powerJet alpha amplitude 0)
    (by linarith : Y ≤ 3 * Y) hlower hr0
    (fun n hn => Set.mem_Icc.mpr (hsample n hn)) hchain hbounds
  have hfilter :
      sample.filter (fun n : ℤ => circleNorm (amplitude * (n : ℝ) ^ alpha) ≤ radius) =
        sample.filter (fun n : ℤ => circleNorm (powerJet alpha amplitude 0 0 (n : ℝ)) ≤ radius) := by
    ext n
    simp only [Finset.mem_filter, powerJet_zero, add_zero]
  rw [hfilter]
  have hupper_eq : upper * (3 * Y - Y) = 2 * cHi * W := by
    dsimp only [upper, W, cHi]
    rw [Nat.cast_one, rpow_sub_one_eq_div hY]
    field_simp [hY.ne']
    ring
  have hlower_eq : 2 * radius / lower = (2 / cLo) * (radius / W) * Y := by
    dsimp only [lower, W, cLo]
    rw [Nat.cast_one, rpow_sub_one_eq_div hY]
    field_simp [hY.ne', hcLo.ne', hAmpPos.ne']
  have hleft_le : upper * (3 * Y - Y) + 2 * radius + 1 ≤ 2 * cHi * W + 3 := by
    rw [hupper_eq]
    linarith
  have hright_eq : 2 * radius / lower + 1 = (2 / cLo) * (radius / W) * Y + 1 := by
    rw [hlower_eq]
  have hright_nonneg : 0 ≤ 2 * radius / lower + 1 := by
    have : 0 ≤ 2 * radius / lower := div_nonneg (by linarith) hlower.le
    linarith
  calc
    ((sample.filter (fun n : ℤ => circleNorm (powerJet alpha amplitude 0 0 (n : ℝ)) ≤ radius)).card : ℝ)
      ≤ (upper * (3 * Y - Y) + 2 * radius + 1) * (2 * radius / lower + 1) := hcount
    _ ≤ (2 * cHi * W + 3) * ((2 / cLo) * (radius / W) * Y + 1) := by
      rw [hright_eq]
      exact mul_le_mul_of_nonneg_right hleft_le (by rw [← hright_eq]; exact hright_nonneg)
    _ = Y * ((4 * cHi / cLo) * radius + (2 * cHi) * (W / Y) +
        (6 / cLo) * (radius / W) + 3 / Y) := by
      field_simp [hY.ne', hW.ne', hcLo.ne']
      ring

/-- The finite set of integer centers `n ∈ sample` failing `LocalRootTests grid (datum n)`. -/
def powerRootBadCenters {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (datum : ℤ → LocalDatum shape) (sample : Finset ℤ) :
    Finset ℤ :=
  sample.filter (fun n => ¬ LocalRootTests grid (datum n))

/-- Paper: `b:sp-root`. Any center in `sample` outside `powerRootBadCenters` satisfies
`LocalRootTests`. -/
theorem localRootTests_of_not_mem_powerRootBadCenters {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (datum : ℤ → LocalDatum shape) (sample : Finset ℤ) {n : ℤ}
    (hn : n ∈ sample) (hgood : n ∉ powerRootBadCenters grid datum sample) :
    LocalRootTests grid (datum n) := by
  by_contra hbad
  exact hgood (Finset.mem_filter.mpr ⟨hn, hbad⟩)

private theorem localBaseRadix_eq_repeatedRadix {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localBaseRadix fixed epsilon N a =
      repeatedRadix (shape.base a) (shape.base fixed.reference.2.fst) N epsilon := by
  simp only [localBaseRadix, localRadix, repeatedRadix, selectedRadix, primeScaleHeight,
    radixExponent, Real.logb, Int.floor_toNat]

private theorem localRadix_eq_selectedRadix {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) :
    localRadix fixed epsilon N = selectedRadix (shape.base fixed.reference.2.fst) N epsilon := by
  simp only [localRadix, selectedRadix, primeScaleHeight, Real.logb, Int.floor_toNat]

private theorem eventually_radix_scales {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon : ℝ} (heps : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop,
      1 < N ∧
      2 ≤ localRadix fixed epsilon N ∧
      (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon ∧
      N ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ∧
      ∀ a : Fin shape.baseCount,
        2 ≤ localBaseRadix fixed epsilon N a ∧
        N ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) ∧
        (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon ∧
        localUpperHeight fixed epsilon N a ≤ ⌈2 * fixed.windowLength / epsilon⌉₊ := by
  let maxBase : ℕ := (Finset.univ.image shape.base).max' ⟨shape.base fixed.reference.2.fst,
    Finset.mem_image.mpr ⟨fixed.reference.2.fst, Finset.mem_univ _, rfl⟩⟩
  have hBaseLe : ∀ a : Fin shape.baseCount, shape.base a ≤ maxBase := fun a =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  let cFactor : ℝ := 2 * (shape.base fixed.reference.2.fst : ℝ) * (maxBase : ℝ)
  have hEv1 : ∀ᶠ N : ℝ in atTop, cFactor * N ^ (epsilon / 2) ≤ N ^ epsilon :=
    eventually_const_mul_rpow_le cFactor (by linarith : epsilon / 2 < epsilon)
  have hEv2 : ∀ᶠ N : ℝ in atTop, (2 : ℝ) * (shape.base fixed.reference.2.fst : ℝ) ≤ N ^ (epsilon / 2) := by
    filter_upwards [eventually_const_mul_rpow_le (2 * (shape.base fixed.reference.2.fst : ℝ))
      (by linarith : (0 : ℝ) < epsilon / 2)] with N hN
    simpa only [Real.rpow_zero, mul_one] using hN
  filter_upwards [eventually_gt_atTop (1 : ℝ), hEv1, hEv2] with N hN1 hC1 hC2
  have hN0 : 1 ≤ N := hN1.le
  have hNpos : 0 < N := zero_lt_one.trans hN1
  have hRefGe2 : 2 ≤ shape.base fixed.reference.2.fst := shape.base_ge_two _
  have hRefPos : (0 : ℝ) < shape.base fixed.reference.2.fst := by
    exact_mod_cast (by omega : 0 < shape.base fixed.reference.2.fst)
  have hSel := primeScale_bounds hRefGe2 hN0 heps.le
  change N ^ epsilon / (shape.base fixed.reference.2.fst : ℝ) ≤ (localRadix fixed epsilon N : ℝ) ∧
    (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon at hSel
  have hHalfLeEps : epsilon / 2 ≤ epsilon := by linarith
  have hHalfLeN : N ^ (epsilon / 2) ≤ N ^ epsilon := Real.rpow_le_rpow_of_exponent_le hN0 hHalfLeEps
  have hQlow : N ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ) ≤
      (localRadix fixed epsilon N : ℝ) := by
    calc N ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ)
        ≤ N ^ epsilon / (shape.base fixed.reference.2.fst : ℝ) :=
          div_le_div_of_nonneg_right hHalfLeN hRefPos.le
      _ ≤ (localRadix fixed epsilon N : ℝ) := hSel.1
  have hQge2Real : (2 : ℝ) ≤ (localRadix fixed epsilon N : ℝ) := by
    have hdiv := (le_div_iff₀ hRefPos).mpr (hC2.trans hHalfLeN)
    exact hdiv.trans hSel.1
  have hQge2 : 2 ≤ localRadix fixed epsilon N := by exact_mod_cast hQge2Real
  refine ⟨hN1, hQge2, hSel.2, hQlow, ?_⟩
  intro a
  have hAGe2 : 2 ≤ shape.base a := shape.base_ge_two a
  have hRep := repeatedRadix_bounds hAGe2 hRefGe2 hN0 heps.le
  rw [← localBaseRadix_eq_repeatedRadix] at hRep
  have hAPos : (0 : ℝ) < shape.base a := by exact_mod_cast (by omega : 0 < shape.base a)
  have hDenomPos : (0 : ℝ) < (shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ) := by
    positivity
  have hDenomLe : 2 * (shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ) ≤ cFactor := by
    have h1 : (shape.base a : ℝ) ≤ maxBase := by exact_mod_cast hBaseLe a
    dsimp only [cFactor]
    nlinarith [hRefPos]
  have hProd : 2 * ((shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) * N ^ (epsilon / 2) ≤
      N ^ epsilon := by
    calc 2 * ((shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) * N ^ (epsilon / 2)
        = (2 * (shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) * N ^ (epsilon / 2) := by ring
      _ ≤ cFactor * N ^ (epsilon / 2) := mul_le_mul_of_nonneg_right hDenomLe (Real.rpow_nonneg hNpos.le _)
      _ ≤ N ^ epsilon := hC1
  have h2LePow : (2 : ℝ) ≤ N ^ (epsilon / 2) := by
    have hRef1 : (1 : ℝ) ≤ shape.base fixed.reference.2.fst := by
      exact_mod_cast (by omega : 1 ≤ shape.base fixed.reference.2.fst)
    linarith [hC2]
  have hHalfLower : 2 * N ^ (epsilon / 2) ≤
      N ^ epsilon / ((shape.base fixed.reference.2.fst : ℝ) * (shape.base a : ℝ)) := by
    rw [le_div_iff₀ hDenomPos]
    linarith
  have hQalow : N ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon N a : ℝ) := by
    have h1 : N ^ (epsilon / 2) ≤ 2 * N ^ (epsilon / 2) := by
      have : 0 ≤ N ^ (epsilon / 2) := Real.rpow_nonneg hNpos.le _
      linarith
    exact (h1.trans hHalfLower).trans hRep.1
  have hQage2Real : (2 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) := h2LePow.trans hQalow
  have hQage2 : 2 ≤ localBaseRadix fixed epsilon N a := by exact_mod_cast hQage2Real
  have hWinNonneg : 0 ≤ fixed.windowLength := by
    have := fixed.heightScale_pos a
    have := fixed.windowLength_large a
    linarith
  have hCeil := ceilingHeight_uniform_bound hQage2 hN1 heps hWinNonneg hQalow
  have hUpperEq : localUpperHeight fixed epsilon N a =
      ceilingHeight (localBaseRadix fixed epsilon N a) N fixed.windowLength := by
    rw [localUpperHeight_eq_rounded]
    rfl
  refine ⟨hQage2, hQalow, hRep.2, ?_⟩
  rw [hUpperEq]
  exact hCeil

private theorem baseRadix_pow_height_lower {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (a : Fin shape.baseCount)
    (height : ℕ) (hN : 1 < N) (hQa : 2 ≤ localBaseRadix fixed epsilon N a)
    (hQaUpper : (localBaseRadix fixed epsilon N a : ℝ) ≤ N ^ epsilon)
    (hHeightScale : 10 ≤ fixed.heightScale a)
    (hEpsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ 1)
    (hHeight : grid.lowerHeight a < height) :
    N ^ (9 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height := by
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hQaReal : (2 : ℝ) ≤ localBaseRadix fixed epsilon N a := by exact_mod_cast hQa
  have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by linarith
  have hLogQaPos : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) := Real.log_pos (by linarith)
  have hNear := (abs_le.mp (grid.lowerHeight_near a)).1
  have hHeightGe : (grid.lowerHeight a : ℝ) ≤ (height : ℝ) := by exact_mod_cast hHeight.le
  have hLogUpper : Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤ epsilon * Real.log N := by
    have h := Real.log_le_log hQaPos hQaUpper
    rwa [Real.log_rpow hNpos] at h
  have hStep1 : fixed.heightScale a * Real.log N -
        ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤
      (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
    have hmul : fixed.heightScale a * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) -
        ((shape.degree + 5 : ℕ) : ℝ) ≤ (height : ℝ) := by
      have hcast : ((shape.degree + 5 : ℕ) : ℝ) = (shape.degree : ℝ) + 5 := by push_cast; ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul hLogQaPos.le
    calc fixed.heightScale a * Real.log N -
          ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ)
        = (fixed.heightScale a * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) -
            ((shape.degree + 5 : ℕ) : ℝ)) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
          field_simp [hLogQaPos.ne']
      _ ≤ (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := hmul2
  have hLogNnonneg : 0 ≤ Real.log N := Real.log_nonneg hN.le
  have hDegMul : ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) ≤
      Real.log N := by
    calc ((shape.degree + 5 : ℕ) : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ)
        ≤ ((shape.degree + 5 : ℕ) : ℝ) * (epsilon * Real.log N) :=
          mul_le_mul_of_nonneg_left hLogUpper (Nat.cast_nonneg _)
      _ = (((shape.degree + 5 : ℕ) : ℝ) * epsilon) * Real.log N := by ring
      _ ≤ 1 * Real.log N := mul_le_mul_of_nonneg_right hEpsDeg hLogNnonneg
      _ = Real.log N := one_mul _
  have hExpGe : 9 * Real.log N ≤ (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) := by
    nlinarith
  have hExpEq : (9 : ℝ) * Real.log N = Real.log (N ^ (9 : ℝ)) := (Real.log_rpow hNpos 9).symm
  have hPowEq : (height : ℝ) * Real.log (localBaseRadix fixed epsilon N a : ℝ) =
      Real.log ((localBaseRadix fixed epsilon N a : ℝ) ^ height) := by
    rw [← Real.log_pow]
  rw [hExpEq, hPowEq] at hExpGe
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hNpos 9) (pow_pos hQaPos height)).mp hExpGe

private theorem domination_of_prod_le {c kabs B Tstar : ℝ}
    (hB : 0 < B) (hT : 0 < Tstar)
    (hprod : 2 * kabs * (16 : ℝ) ^ c * Tstar ≤ B) :
    kabs * (4 : ℝ) ^ c / B ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) := by
  have h14 : (0 : ℝ) < (1 / 4 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
  have hsq : (1 / 4 : ℝ) ^ c * (16 : ℝ) ^ c = (4 : ℝ) ^ c := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ hB]
  calc kabs * (4 : ℝ) ^ c
      = ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)) * (2 * kabs * (16 : ℝ) ^ c * Tstar) := by
        rw [← hsq]
        field_simp [hT.ne']
    _ ≤ ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)) * B :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

private theorem integer_box_card_le {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2 * R + 1 := by
  have hf0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  rw [Int.card_Icc]
  have hnonneg : (0 : ℤ) ≤ ⌊R⌋ + 1 - (-⌊R⌋) := by omega
  have hcast : (((⌊R⌋ + 1 - (-⌊R⌋)).toNat : ℕ) : ℝ) = ((⌊R⌋ + 1 - (-⌊R⌋) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast]
  have hfloor : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  push_cast
  linarith

private theorem mem_integer_box_of_abs_le {k : ℤ} {R : ℝ} (hk : |(k : ℝ)| ≤ R) :
    k ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hk
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h2⟩
  have hk2 : (-k : ℤ) ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith)
  omega

private theorem abs_le_of_mem_integer_box {k : ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hk : k ∈ Finset.Icc (-⌊R⌋) ⌊R⌋) : |(k : ℝ)| ≤ R := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  have hfl : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  apply abs_le.mpr
  constructor
  · have : (-(⌊R⌋ : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  · have : (k : ℝ) ≤ (⌊R⌋ : ℝ) := by exact_mod_cast h2
    linarith

private theorem card_biUnion_le_mul {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (bound : ℝ)
    (hbound : ∀ x ∈ s, ((f x).card : ℝ) ≤ bound) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ) * bound := by
  have h1 : (s.biUnion f).card ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
  have h2 : ((s.biUnion f).card : ℝ) ≤ ∑ x ∈ s, ((f x).card : ℝ) := by exact_mod_cast h1
  calc ((s.biUnion f).card : ℝ)
      ≤ ∑ x ∈ s, ((f x).card : ℝ) := h2
    _ ≤ ∑ _x ∈ s, bound := Finset.sum_le_sum hbound
    _ = (s.card : ℝ) * bound := by simp only [Finset.sum_const, nsmul_eq_mul]

private theorem rootExpression_rewrite {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {c scale y : ℝ} (multiplier : Fin shape.groups → ℝ)
    (datum : LocalDatum shape) (hRet : datum.returnModulus = 1)
    (hLead : ∀ g, datum.leading g =
      scale * (multiplier g) ^ c * powerBinomial c shape.degree * y ^ (c - (shape.degree : ℝ)))
    (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ) (k l : ℤ) :
    localRootExpression grid datum g a height k l =
      (scale * powerBinomial c shape.degree *
        ((k : ℝ) * (multiplier g) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height +
         (l : ℝ) * (multiplier fixed.reference.1) ^ c / (grid.targetModulus : ℝ))) *
        y ^ (c - (shape.degree : ℝ)) := by
  unfold localRootExpression
  rw [hRet, Nat.cast_one, one_pow, one_mul, hLead g, hLead fixed.reference.1]
  ring

private theorem rootAmplitude_W_bounds {c scale X Y : ℝ} {s : ℕ} {B Tstar : ℝ}
    (hcPos : 0 < c) (hscale : 0 < scale) (hX : 0 < X) (hY : 0 < Y)
    (hB : 0 < B) (hT : 0 < Tstar) (binCoeff : ℝ)
    {mGrp mRef : ℝ} (hmGrpPos : 0 < mGrp) (hmRefPos : 0 < mRef)
    (hmGrpLo : 1 / 4 ≤ normalizedPowerMultiplier X Y mGrp)
    (hmGrpHi : normalizedPowerMultiplier X Y mGrp ≤ 4)
    (hmRefLo : 1 / 4 ≤ normalizedPowerMultiplier X Y mRef)
    (hmRefHi : normalizedPowerMultiplier X Y mRef ≤ 4)
    (k l : ℤ) (hl : 1 ≤ |(l : ℝ)|)
    (hDom : |(k : ℝ)| * (4 : ℝ) ^ c / B ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)) :
    ((1 / 2 : ℝ) * scale * |binCoeff| * (1 / 4 : ℝ) ^ c) * |(l : ℝ)| * (X ^ c * Y ^ (-(s : ℝ))) / Tstar ≤
      |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ)) ∧
    |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ)) ≤
      ((3 / 2 : ℝ) * scale * |binCoeff| * (4 : ℝ) ^ c) * |(l : ℝ)| * (X ^ c * Y ^ (-(s : ℝ))) / Tstar := by
  let ellG := normalizedPowerMultiplier X Y mGrp
  let ellR := normalizedPowerMultiplier X Y mRef
  have hellGPos : 0 < ellG := normalizedPowerMultiplier_pos hX hY hmGrpPos
  have hellRPos : 0 < ellR := normalizedPowerMultiplier_pos hX hY hmRefPos
  have hYsplit : Y ^ (c - (s : ℝ)) = Y ^ c * Y ^ (-(s : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hY]
  have hm_eq (m : ℝ) (hm : 0 < m) :
      m ^ c * Y ^ (c - (s : ℝ)) = (normalizedPowerMultiplier X Y m) ^ c * (X ^ c * Y ^ (-(s : ℝ))) := by
    have hellPos : 0 < normalizedPowerMultiplier X Y m := normalizedPowerMultiplier_pos hX hY hm
    have hmul : normalizedPowerMultiplier X Y m * X = m * Y :=
      normalizedPowerMultiplier_mul_scale hX.ne'
    calc m ^ c * Y ^ (c - (s : ℝ))
        = (m ^ c * Y ^ c) * Y ^ (-(s : ℝ)) := by rw [hYsplit]; ring
      _ = (m * Y) ^ c * Y ^ (-(s : ℝ)) := by rw [← Real.mul_rpow hm.le hY.le]
      _ = (normalizedPowerMultiplier X Y m * X) ^ c * Y ^ (-(s : ℝ)) := by rw [hmul]
      _ = (normalizedPowerMultiplier X Y m) ^ c * (X ^ c * Y ^ (-(s : ℝ))) := by
          rw [Real.mul_rpow hellPos.le hX.le]; ring
  have hPull :
      |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ)) =
        scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
          |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
    have hYnonneg : 0 ≤ Y ^ (c - (s : ℝ)) := (Real.rpow_pos_of_pos hY _).le
    have hXnonneg : 0 ≤ X ^ c * Y ^ (-(s : ℝ)) := by positivity
    calc
      |scale * binCoeff * ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar)| * Y ^ (c - (s : ℝ))
          = scale * |binCoeff| * |((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar) * Y ^ (c - (s : ℝ))| := by
            rw [abs_mul, abs_mul, abs_of_pos hscale, abs_mul, abs_of_nonneg hYnonneg]
            ring
      _ = scale * |binCoeff| * |((k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar) * (X ^ c * Y ^ (-(s : ℝ)))| := by
            congr 2
            have h1 := hm_eq mGrp hmGrpPos
            have h2 := hm_eq mRef hmRefPos
            dsimp only [ellG, ellR]
            calc ((k : ℝ) * mGrp ^ c / B + (l : ℝ) * mRef ^ c / Tstar) * Y ^ (c - (s : ℝ))
                = (k : ℝ) * (mGrp ^ c * Y ^ (c - (s : ℝ))) / B +
                  (l : ℝ) * (mRef ^ c * Y ^ (c - (s : ℝ))) / Tstar := by ring
              _ = (k : ℝ) * (normalizedPowerMultiplier X Y mGrp ^ c * (X ^ c * Y ^ (-(s : ℝ)))) / B +
                  (l : ℝ) * (normalizedPowerMultiplier X Y mRef ^ c * (X ^ c * Y ^ (-(s : ℝ)))) / Tstar := by
                  rw [h1, h2]
              _ = _ := by ring
      _ = scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
            |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
            rw [abs_mul, abs_of_nonneg hXnonneg]
            ring
  have hG_hi : ellG ^ c ≤ (4 : ℝ) ^ c :=
    Real.rpow_le_rpow hellGPos.le hmGrpHi hcPos.le
  have hR_lo : (1 / 4 : ℝ) ^ c ≤ ellR ^ c :=
    Real.rpow_le_rpow (by norm_num) hmRefLo hcPos.le
  have hR_hi : ellR ^ c ≤ (4 : ℝ) ^ c :=
    Real.rpow_le_rpow hellRPos.le hmRefHi hcPos.le
  have hQuarterLeFour : (1 / 4 : ℝ) ^ c ≤ (4 : ℝ) ^ c :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hcPos.le
  have hTerm1 : |(k : ℝ) * ellG ^ c / B| ≤ (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) := by
    rw [abs_div, abs_mul, abs_of_pos hB, abs_of_nonneg (Real.rpow_nonneg hellGPos.le _)]
    have h1 : |(k : ℝ)| * ellG ^ c / B ≤ |(k : ℝ)| * (4 : ℝ) ^ c / B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG_hi (abs_nonneg _)) hB.le
    have h2 : (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) ≤ (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) := by
      have hp : 0 ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) := by positivity
      calc (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar)
          = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) * 1 := (mul_one _).symm
        _ ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / Tstar) * |(l : ℝ)| := mul_le_mul_of_nonneg_left hl hp
        _ = (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) := by ring
    exact (h1.trans hDom).trans h2
  have hTerm2_lo : |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) ≤ |(l : ℝ) * ellR ^ c / Tstar| := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (Real.rpow_nonneg hellRPos.le _)]
    calc |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) = |(l : ℝ)| * (1 / 4 : ℝ) ^ c / Tstar := by ring
      _ ≤ |(l : ℝ)| * ellR ^ c / Tstar :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_lo (abs_nonneg _)) hT.le
  have hTerm2_hi : |(l : ℝ) * ellR ^ c / Tstar| ≤ |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (Real.rpow_nonneg hellRPos.le _)]
    calc |(l : ℝ)| * ellR ^ c / Tstar ≤ |(l : ℝ)| * (4 : ℝ) ^ c / Tstar :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_hi (abs_nonneg _)) hT.le
      _ = |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by ring
  have hRev : |(l : ℝ) * ellR ^ c / Tstar| - |(k : ℝ) * ellG ^ c / B| ≤
      |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
    have h := abs_sub_abs_le_abs_sub ((l : ℝ) * ellR ^ c / Tstar) (-((k : ℝ) * ellG ^ c / B))
    rwa [abs_neg, sub_neg_eq_add, add_comm] at h
  have hSum_lo : (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) ≤
      |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| := by
    linarith [hTerm1, hTerm2_lo, hRev]
  have hTri : |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| ≤
      |(k : ℝ) * ellG ^ c / B| + |(l : ℝ) * ellR ^ c / Tstar| := abs_add_le _ _
  have hSum_hi : |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| ≤
      (3 / 2 : ℝ) * |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by
    have h14 : (1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar) ≤
        (1 / 2 : ℝ) * |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar) := by
      gcongr
    linarith [hTri, hTerm1, h14, hTerm2_hi]
  have hCoeffPos : 0 ≤ scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) := by positivity
  rw [hPull]
  constructor
  · calc ((1 / 2 : ℝ) * scale * |binCoeff| * (1 / 4 : ℝ) ^ c) * |(l : ℝ)| *
          (X ^ c * Y ^ (-(s : ℝ))) / Tstar
        = scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
          ((1 / 2 : ℝ) * |(l : ℝ)| * ((1 / 4 : ℝ) ^ c / Tstar)) := by ring
      _ ≤ scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
          |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar| :=
        mul_le_mul_of_nonneg_left hSum_lo hCoeffPos
  · calc scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
          |(k : ℝ) * ellG ^ c / B + (l : ℝ) * ellR ^ c / Tstar|
        ≤ scale * |binCoeff| * (X ^ c * Y ^ (-(s : ℝ))) *
          ((3 / 2 : ℝ) * |(l : ℝ)| * ((4 : ℝ) ^ c / Tstar)) :=
        mul_le_mul_of_nonneg_left hSum_hi hCoeffPos
      _ = ((3 / 2 : ℝ) * scale * |binCoeff| * (4 : ℝ) ^ c) * |(l : ℝ)| *
          (X ^ c * Y ^ (-(s : ℝ))) / Tstar := by ring

private theorem powerRootBadCenters_card_le {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {c scale X Y V radius maxK maxL : ℝ} {maxHeight : ℕ}
    (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hcPos : 0 < c) (hscale : 0 < scale)
    (hXpos : 0 < X) (hYpos : 0 < Y) (hVeq : X ^ c * Y ^ (-(shape.degree : ℝ)) = V)
    (hr0 : 0 ≤ radius) (hr1 : radius ≤ 1)
    (hmaxK : 0 ≤ maxK) (hmaxL : 1 ≤ maxL)
    (hQaPos : ∀ a, 0 < (localBaseRadix fixed epsilon N a : ℝ))
    (hTpos : 0 < (grid.targetModulus : ℝ))
    (hUpperLe : ∀ a : Fin shape.baseCount, localUpperHeight fixed epsilon N a ≤ maxHeight)
    (hDom : ∀ a height (k : ℤ), grid.lowerHeight a < height → height ≤ maxHeight →
      |(k : ℝ)| ≤ maxK →
      |(k : ℝ)| * (4 : ℝ) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height ≤
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / (grid.targetModulus : ℝ)))
    (multiplier : Fin shape.groups → ℝ)
    (hm : ∀ g, 0 < multiplier g ∧
      1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
      normalizedPowerMultiplier X Y (multiplier g) ≤ 4)
    (datum : ℤ → LocalDatum shape) (sample : Finset ℤ)
    (hSample : ∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y)
    (hRet : ∀ n ∈ sample, (datum n).returnModulus = 1)
    (hLead : ∀ n ∈ sample, ∀ g, (datum n).leading g =
      scale * (multiplier g) ^ c * powerBinomial c shape.degree *
        (n : ℝ) ^ (c - (shape.degree : ℝ)))
    (hBadMem : ∀ n ∈ powerRootBadCenters grid datum sample,
      ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
        grid.lowerHeight a < height ∧ height ≤ localUpperHeight fixed epsilon N a ∧
        ∃ k l : ℤ, |(k : ℝ)| ≤ maxK ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ maxL ∧
          circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius) :
    ((powerRootBadCenters grid datum sample).card : ℝ) ≤
      (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
        (2 * maxK + 1) * (2 * maxL + 1) * Y *
        ((4 * powerDerivativeUpper (c - (shape.degree : ℝ)) 1 /
            powerDerivativeLower (c - (shape.degree : ℝ)) 1) * radius +
         (2 * powerDerivativeUpper (c - (shape.degree : ℝ)) 1) *
            (((3 / 2 : ℝ) * scale * |powerBinomial c shape.degree| * (4 : ℝ) ^ c) *
              maxL * V / ((grid.targetModulus : ℝ) * Y)) +
         (6 / powerDerivativeLower (c - (shape.degree : ℝ)) 1) *
            (radius * (grid.targetModulus : ℝ) /
              (((1 / 2 : ℝ) * scale * |powerBinomial c shape.degree| * (1 / 4 : ℝ) ^ c) * V)) +
         3 / Y) := by
  let alpha : ℝ := c - (shape.degree : ℝ)
  have hAlphaNonint : alpha ∉ Set.range (Int.cast : ℤ → ℝ) := nonintegral_sub_nat_cast hcNonint _
  let cLo : ℝ := powerDerivativeLower alpha 1
  let cHi : ℝ := powerDerivativeUpper alpha 1
  let bin : ℝ := |powerBinomial c shape.degree|
  have hBinPos : 0 < bin := abs_pos.mpr (powerBinomial_ne_zero hcNonint shape.degree)
  let c1 : ℝ := (1 / 2 : ℝ) * scale * bin * (1 / 4 : ℝ) ^ c
  let c2 : ℝ := (3 / 2 : ℝ) * scale * bin * (4 : ℝ) ^ c
  have hc1Pos : 0 < c1 := by positivity
  let singleBound : ℝ := Y * ((4 * cHi / cLo) * radius +
    (2 * cHi) * (c2 * maxL * V / ((grid.targetModulus : ℝ) * Y)) +
    (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y)
  let boxK : Finset ℤ := Finset.Icc (-⌊maxK⌋) ⌊maxK⌋
  let boxL : Finset ℤ := (Finset.Icc (-⌊maxL⌋) ⌊maxL⌋).filter (fun l : ℤ => 1 ≤ |(l : ℝ)|)
  let cover : Finset ℤ :=
    (Finset.univ : Finset (Fin shape.groups)).biUnion (fun g =>
      (Finset.univ : Finset (Fin shape.baseCount)).biUnion (fun a =>
        (Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion (fun height =>
          boxK.biUnion (fun k =>
            boxL.biUnion (fun l =>
              sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))))))
  have hSub : powerRootBadCenters grid datum sample ⊆ cover := by
    intro n hn
    obtain ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hcirc⟩ := hBadMem n hn
    have hnsamp : n ∈ sample := (Finset.mem_filter.mp hn).1
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨height, Finset.mem_Ioc.mpr ⟨hlo, hhi.trans (hUpperLe a)⟩,
        Finset.mem_biUnion.mpr ⟨k, mem_integer_box_of_abs_le hk,
          Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨mem_integer_box_of_abs_le hlmax, hl1⟩,
            Finset.mem_filter.mpr ⟨hnsamp, hcirc⟩⟩⟩⟩⟩⟩
  have hSliceBound : ∀ g a height, grid.lowerHeight a < height → height ≤ maxHeight →
      ∀ k ∈ boxK, ∀ l ∈ boxL,
      ((sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius)).card : ℝ) ≤
        singleBound := by
    intro g a height hlo hhi k hk l hl
    have hkAbs : |(k : ℝ)| ≤ maxK := abs_le_of_mem_integer_box hmaxK hk
    obtain ⟨hlBox, hl1⟩ := Finset.mem_filter.mp hl
    have hlAbs : |(l : ℝ)| ≤ maxL := abs_le_of_mem_integer_box (by linarith) hlBox
    have hBpos : 0 < (localBaseRadix fixed epsilon N a : ℝ) ^ height := pow_pos (hQaPos a) height
    let amp : ℝ := scale * powerBinomial c shape.degree *
      ((k : ℝ) * (multiplier g) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height +
       (l : ℝ) * (multiplier fixed.reference.1) ^ c / (grid.targetModulus : ℝ))
    have hWbounds := rootAmplitude_W_bounds (s := shape.degree) hcPos hscale hXpos hYpos hBpos hTpos
      (powerBinomial c shape.degree) (hm g).1 (hm fixed.reference.1).1
      (hm g).2.1 (hm g).2.2 (hm fixed.reference.1).2.1 (hm fixed.reference.1).2.2
      k l hl1 (hDom a height k hlo hhi hkAbs)
    rw [hVeq] at hWbounds
    have hVpos : 0 < V := by rw [← hVeq]; positivity
    let W : ℝ := |amp| * Y ^ alpha
    have hW_lo : c1 * V / (grid.targetModulus : ℝ) ≤ W := by
      have h1 : c1 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) ≤ W := hWbounds.1
      have h2 : c1 * V / (grid.targetModulus : ℝ) ≤ c1 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) := by
        have hp : 0 ≤ c1 * V / (grid.targetModulus : ℝ) := by positivity
        calc c1 * V / (grid.targetModulus : ℝ)
            = (c1 * V / (grid.targetModulus : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (c1 * V / (grid.targetModulus : ℝ)) * |(l : ℝ)| := mul_le_mul_of_nonneg_left hl1 hp
          _ = c1 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) := by ring
      exact h2.trans h1
    have hW_hi : W ≤ c2 * maxL * V / (grid.targetModulus : ℝ) := by
      have h1 : W ≤ c2 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) := hWbounds.2
      have h2 : c2 * |(l : ℝ)| * V / (grid.targetModulus : ℝ) ≤ c2 * maxL * V / (grid.targetModulus : ℝ) := by
        gcongr
      exact h1.trans h2
    have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW_lo
    have hAmpPos : 0 < |amp| := by
      by_contra hle
      have hzero : |amp| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      simp only [W, hzero, zero_mul] at hWpos
      exact lt_irrefl 0 hWpos
    have hSingle := single_power_near_integer_count hAlphaNonint (abs_pos.mp hAmpPos) hYpos hr0 hr1
      sample hSample
    have hFilterEq :
        sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius) =
          sample.filter (fun n : ℤ => circleNorm (amp * (n : ℝ) ^ alpha) ≤ radius) := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hnS, hcn⟩
        refine ⟨hnS, ?_⟩
        rwa [← rootExpression_rewrite grid multiplier (datum n) (hRet n hnS) (hLead n hnS) g a height k l]
      · rintro ⟨hnS, hcn⟩
        refine ⟨hnS, ?_⟩
        rwa [rootExpression_rewrite grid multiplier (datum n) (hRet n hnS) (hLead n hnS) g a height k l]
    rw [hFilterEq]
    have hTerm2 : W / Y ≤ c2 * maxL * V / ((grid.targetModulus : ℝ) * Y) := by
      calc W / Y ≤ (c2 * maxL * V / (grid.targetModulus : ℝ)) / Y :=
            div_le_div_of_nonneg_right hW_hi hYpos.le
        _ = c2 * maxL * V / ((grid.targetModulus : ℝ) * Y) := div_div _ _ _
    have hTerm3 : radius / W ≤ radius * (grid.targetModulus : ℝ) / (c1 * V) := by
      calc radius / W ≤ radius / (c1 * V / (grid.targetModulus : ℝ)) :=
            div_le_div_of_nonneg_left hr0 (by positivity) hW_lo
        _ = radius * (grid.targetModulus : ℝ) / (c1 * V) := by
            rw [div_div_eq_mul_div]
    refine hSingle.trans ?_
    dsimp only [singleBound]
    have hcLoPos : 0 < cLo := powerDerivativeLower_pos hAlphaNonint 1
    have hcHiNonneg : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
    apply mul_le_mul_of_nonneg_left _ hYpos.le
    gcongr
  have hVpos : 0 < V := by rw [← hVeq]; positivity
  have hcLoPos : 0 < cLo := powerDerivativeLower_pos hAlphaNonint 1
  have hcHiNonneg : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
  have hNonnegSingle : 0 ≤ singleBound := by
    dsimp only [singleBound]
    positivity
  have hCardL : (boxL.card : ℝ) ≤ 2 * maxL + 1 := by
    have h1 : (boxL.card : ℝ) ≤ ((Finset.Icc (-⌊maxL⌋) ⌊maxL⌋).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact h1.trans (integer_box_card_le (by linarith))
  have hCardK : (boxK.card : ℝ) ≤ 2 * maxK + 1 := integer_box_card_le hmaxK
  have hUnion : ((cover.card : ℝ)) ≤
      (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
        (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
    have hG : ∀ g ∈ (Finset.univ : Finset (Fin shape.groups)),
        (((Finset.univ : Finset (Fin shape.baseCount)).biUnion (fun a =>
          (Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion (fun height =>
            boxK.biUnion (fun k =>
              boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius)))))).card : ℝ) ≤
          (shape.baseCount : ℝ) * (maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
      intro g _
      have hA : ∀ a ∈ (Finset.univ : Finset (Fin shape.baseCount)),
          (((Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion (fun height =>
            boxK.biUnion (fun k =>
              boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))))).card : ℝ) ≤
            (maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
        intro a _
        have hH : ∀ height ∈ Finset.Ioc (grid.lowerHeight a) maxHeight,
            ((boxK.biUnion (fun k =>
              boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius)))).card : ℝ) ≤
              (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
          intro height hheight
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hheight
          have hK : ∀ k ∈ boxK,
              ((boxL.biUnion (fun l =>
                sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))).card : ℝ) ≤
                (2 * maxL + 1) * singleBound := by
            intro k hk
            calc ((boxL.biUnion (fun l =>
                  sample.filter (fun n => circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius))).card : ℝ)
                ≤ (boxL.card : ℝ) * singleBound :=
                  card_biUnion_le_mul boxL _ singleBound (fun l hl => hSliceBound g a height hlo hhi k hk l hl)
              _ ≤ (2 * maxL + 1) * singleBound := mul_le_mul_of_nonneg_right hCardL hNonnegSingle
          calc ((boxK.biUnion _).card : ℝ)
              ≤ (boxK.card : ℝ) * ((2 * maxL + 1) * singleBound) :=
                card_biUnion_le_mul boxK _ _ hK
            _ ≤ (2 * maxK + 1) * ((2 * maxL + 1) * singleBound) :=
              mul_le_mul_of_nonneg_right hCardK (by positivity)
            _ = _ := by ring
        have hCardH : ((Finset.Ioc (grid.lowerHeight a) maxHeight).card : ℝ) ≤ maxHeight := by
          rw [Nat.card_Ioc]
          exact_mod_cast Nat.sub_le maxHeight (grid.lowerHeight a)
        calc (((Finset.Ioc (grid.lowerHeight a) maxHeight).biUnion _).card : ℝ)
            ≤ ((Finset.Ioc (grid.lowerHeight a) maxHeight).card : ℝ) * ((2 * maxK + 1) * (2 * maxL + 1) * singleBound) :=
              card_biUnion_le_mul _ _ _ hH
          _ ≤ (maxHeight : ℝ) * ((2 * maxK + 1) * (2 * maxL + 1) * singleBound) :=
            mul_le_mul_of_nonneg_right hCardH (by positivity)
          _ = _ := by ring
      calc (((Finset.univ : Finset (Fin shape.baseCount)).biUnion _).card : ℝ)
          ≤ ((Finset.univ : Finset (Fin shape.baseCount)).card : ℝ) *
            ((maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound) :=
            card_biUnion_le_mul _ _ _ hA
        _ = (shape.baseCount : ℝ) * (maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound := by
            simp only [Finset.card_univ, Fintype.card_fin]; ring
    calc ((cover.card : ℝ))
        ≤ ((Finset.univ : Finset (Fin shape.groups)).card : ℝ) *
          ((shape.baseCount : ℝ) * (maxHeight : ℝ) * (2 * maxK + 1) * (2 * maxL + 1) * singleBound) :=
          card_biUnion_le_mul _ _ _ hG
      _ = _ := by simp only [Finset.card_univ, Fintype.card_fin]; ring
  have hCardSub : ((powerRootBadCenters grid datum sample).card : ℝ) ≤ (cover.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  calc ((powerRootBadCenters grid datum sample).card : ℝ)
      ≤ (cover.card : ℝ) := hCardSub
    _ ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
          (2 * maxK + 1) * (2 * maxL + 1) * singleBound := hUnion
    _ = _ := by dsimp only [singleBound, cHi, cLo, c1, c2, bin, alpha]; ring

/-- Paper: `b:sp-root`.
For `shape.degree ≥ 2`, the proportion of integer centers `n ∈ sample ⊆ [Y, 3 * Y]` at which
`LocalRootTests grid (datum n)` fails is at most `(Y ^ zeta) ^ (-(1 / 4 : ℝ))` for all
sufficiently large `Y`, uniformly across local grids and normalized multipliers. -/
theorem eventually_powerRootTests_bad_count_ge_two {shape : LocalShape} (fixed : LocalFixed shape)
    (hdegree : 2 ≤ shape.degree) {c scale v zeta epsilon : ℝ}
    (hc : 1 < c) (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hv : 0 < v) (hzeta : 0 < zeta) (hzetaV : zeta ≤ v / 100)
    (heps : 0 < epsilon) (hepsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ 1)
    (hHeightScale : ∀ a, 10 ≤ fixed.heightScale a) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho : ℝ) (grid : LocalGrid fixed epsilon (Y ^ zeta))
      (multiplier : Fin shape.groups → ℝ) (datum : ℤ → LocalDatum shape) (sample : Finset ℤ),
      X = Y ^ rho →
      -(zeta / 1000) ≤ c * rho - (shape.degree : ℝ) →
      c * rho - (shape.degree : ℝ) ≤ 1 - v →
      (grid.targetModulus : ℝ) ≤ (Y ^ zeta) ^ (1 / 1000000 : ℝ) →
      (∀ g, 0 < multiplier g ∧
        1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
        normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
      (∀ n ∈ sample, (datum n).returnModulus = 1) →
      (∀ n ∈ sample, ∀ g, (datum n).leading g =
        scale * (multiplier g) ^ c * powerBinomial c shape.degree *
          (n : ℝ) ^ (c - (shape.degree : ℝ))) →
      (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters grid datum sample).card : ℝ) ≤ Y * (Y ^ zeta) ^ (-(1 / 4 : ℝ)) := by
  by_cases hvRange : v ≤ 1 + zeta / 1000
  · have hzetaCap : zeta ≤ 1 / 99 := by linarith
    have hcPos : 0 < c := zero_lt_one.trans hc
    let alpha : ℝ := c - (shape.degree : ℝ)
    have hAlphaNonint : alpha ∉ Set.range (Int.cast : ℤ → ℝ) := nonintegral_sub_nat_cast hcNonint _
    let cLo : ℝ := powerDerivativeLower alpha 1
    let cHi : ℝ := powerDerivativeUpper alpha 1
    let bin : ℝ := |powerBinomial c shape.degree|
    let c1 : ℝ := (1 / 2 : ℝ) * scale * bin * (1 / 4 : ℝ) ^ c
    let c2 : ℝ := (3 / 2 : ℝ) * scale * bin * (4 : ℝ) ^ c
    let maxHeight : ℕ := ⌈2 * fixed.windowLength / epsilon⌉₊
    let cGrid : ℝ := 9 * (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ)
    have hEvRadix : ∀ᶠ Y : ℝ in atTop,
        1 < Y ^ zeta ∧ 2 ≤ localRadix fixed epsilon (Y ^ zeta) ∧
        (localRadix fixed epsilon (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ epsilon ∧
        (Y ^ zeta) ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ) ≤
          (localRadix fixed epsilon (Y ^ zeta) : ℝ) ∧
        ∀ a : Fin shape.baseCount,
          2 ≤ localBaseRadix fixed epsilon (Y ^ zeta) a ∧
          (Y ^ zeta) ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon (Y ^ zeta) a : ℝ) ∧
          (localBaseRadix fixed epsilon (Y ^ zeta) a : ℝ) ≤ (Y ^ zeta) ^ epsilon ∧
          localUpperHeight fixed epsilon (Y ^ zeta) a ≤ maxHeight :=
      (tendsto_rpow_atTop hzeta).eventually (eventually_radix_scales fixed heps)
    have hDomEvN : ∀ᶠ N : ℝ in atTop,
        (2 : ℝ) * (16 : ℝ) ^ c * N ^ (1 / 10 + 1 / 1000000 : ℝ) ≤ N ^ (9 : ℝ) :=
      eventually_const_mul_rpow_le _ (by norm_num)
    have hDomEv : ∀ᶠ Y : ℝ in atTop,
        (2 : ℝ) * (16 : ℝ) ^ c * (Y ^ zeta) ^ (1 / 10 + 1 / 1000000 : ℝ) ≤ (Y ^ zeta) ^ (9 : ℝ) :=
      (tendsto_rpow_atTop hzeta).eventually hDomEvN
    let k1 : ℝ := cGrid * (4 * cHi / cLo)
    let k2 : ℝ := cGrid * (2 * cHi * c2)
    let k3 : ℝ := cGrid * (6 / (cLo * c1))
    let k4 : ℝ := cGrid * 3
    have hk1 : ∀ᶠ Y : ℝ in atTop,
        k1 * (Y ^ zeta) ^ (-(3 / 10 : ℝ)) ≤ (1 / 4 : ℝ) * (Y ^ zeta) ^ (-(1 / 4 : ℝ)) := by
      have hN := eventually_const_mul_rpow_le (4 * k1) (by norm_num : -(3 / 10 : ℝ) < -(1 / 4 : ℝ))
      filter_upwards [(tendsto_rpow_atTop hzeta).eventually hN] with Y hY
      linarith
    have hk2 : ∀ᶠ Y : ℝ in atTop,
        k2 * Y ^ ((3 / 10 : ℝ) * zeta - v) ≤ (1 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ) * zeta) := by
      have hexp : (3 / 10 : ℝ) * zeta - v < -(1 / 4 : ℝ) * zeta := by linarith
      filter_upwards [eventually_const_mul_rpow_le (4 * k2) hexp] with Y hY
      linarith
    have hk3 : ∀ᶠ Y : ℝ in atTop,
        k3 * (Y ^ zeta) ^ (-(298999 / 1000000 : ℝ)) ≤ (1 / 4 : ℝ) * (Y ^ zeta) ^ (-(1 / 4 : ℝ)) := by
      have hN := eventually_const_mul_rpow_le (4 * k3)
        (by norm_num : -(298999 / 1000000 : ℝ) < -(1 / 4 : ℝ))
      filter_upwards [(tendsto_rpow_atTop hzeta).eventually hN] with Y hY
      linarith
    have hk4 : ∀ᶠ Y : ℝ in atTop,
        k4 * Y ^ ((1 / 5 : ℝ) * zeta - 1) ≤ (1 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ) * zeta) := by
      have hexp : (1 / 5 : ℝ) * zeta - 1 < -(1 / 4 : ℝ) * zeta := by linarith
      filter_upwards [eventually_const_mul_rpow_le (4 * k4) hexp] with Y hY
      linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ), hEvRadix, hDomEv, hk1, hk2, hk3, hk4] with
      Y hY1 hRad hDomY hT1 hT2 hT3 hT4
    intro X rho grid multiplier datum sample hX hExpLo hExpHi hTarget hm hRet hLead hSample
    have hYpos : 0 < Y := zero_lt_one.trans hY1
    have hXpos : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hYpos rho
    let N : ℝ := Y ^ zeta
    obtain ⟨hN1, hQge2, hQle, hQlow, hBases⟩ := hRad
    have hNpos : 0 < N := zero_lt_one.trans hN1
    let maxK : ℝ := N ^ fixed.testPower
    have hTestNonneg : 0 ≤ fixed.testPower := fixed.testPower_pos.le
    have hMaxK_ge1 : 1 ≤ maxK := Real.one_le_rpow hN1.le hTestNonneg
    have hMaxK_le : maxK ≤ N ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le fixed.testPower_le
    have hRadius0 : 0 ≤ N ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hNpos _).le
    have hRadius1 : N ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by norm_num)
    have hTge1 : (1 : ℝ) ≤ (grid.targetModulus : ℝ) := by
      have h1 : 1 ≤ grid.targetModulus := by
        rw [LocalGrid.targetModulus]
        exact one_le_pow₀ (by omega)
      exact_mod_cast h1
    have hTpos : 0 < (grid.targetModulus : ℝ) := zero_lt_one.trans_le hTge1
    have hVeq : X ^ c * Y ^ (-(shape.degree : ℝ)) = Y ^ (c * rho - (shape.degree : ℝ)) := by
      rw [hX, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
      congr 2
      ring
    have hQaPosAll : ∀ a, 0 < (localBaseRadix fixed epsilon N a : ℝ) := fun a => by
      have hQa2 := (hBases a).1
      dsimp only [N] at hQa2 ⊢
      exact_mod_cast (by omega : 0 < localBaseRadix fixed epsilon (Y ^ zeta) a)
    have hDomCond : ∀ a height (k : ℤ), grid.lowerHeight a < height → height ≤ maxHeight →
        |(k : ℝ)| ≤ maxK →
        |(k : ℝ)| * (4 : ℝ) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height ≤
          (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / (grid.targetModulus : ℝ)) := by
      intro a height k hlo _ hk
      obtain ⟨hQaGe2, _, hQaLe, _⟩ := hBases a
      have hBge : N ^ (9 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height :=
        baseRadix_pow_height_lower grid a height hN1 hQaGe2 hQaLe (hHeightScale a) hepsDeg hlo
      have hQaPos : (0 : ℝ) < (localBaseRadix fixed epsilon N a : ℝ) ^ height :=
        pow_pos (hQaPosAll a) height
      have hProd : 2 * |(k : ℝ)| * (16 : ℝ) ^ c * (grid.targetModulus : ℝ) ≤
          (localBaseRadix fixed epsilon N a : ℝ) ^ height := by
        calc 2 * |(k : ℝ)| * (16 : ℝ) ^ c * (grid.targetModulus : ℝ)
            ≤ 2 * N ^ (1 / 10 : ℝ) * (16 : ℝ) ^ c * N ^ (1 / 1000000 : ℝ) := by
              gcongr
              exact hk.trans hMaxK_le
          _ = 2 * (16 : ℝ) ^ c * (N ^ (1 / 10 : ℝ) * N ^ (1 / 1000000 : ℝ)) := by ring
          _ = 2 * (16 : ℝ) ^ c * N ^ (1 / 10 + 1 / 1000000 : ℝ) := by rw [← Real.rpow_add hNpos]
          _ ≤ N ^ (9 : ℝ) := hDomY
          _ ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height := hBge
      exact domination_of_prod_le hQaPos hTpos hProd
    have hBadMem : ∀ n ∈ powerRootBadCenters grid datum sample,
        ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
          grid.lowerHeight a < height ∧ height ≤ localUpperHeight fixed epsilon N a ∧
          ∃ k l : ℤ, |(k : ℝ)| ≤ maxK ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ maxK ∧
            circleNorm (localRootExpression grid (datum n) g a height k l) ≤ N ^ (-(1 / 2 : ℝ)) := by
      intro n hn
      have hNot := (Finset.mem_filter.mp hn).2
      simp only [LocalRootTests, if_neg (by omega : shape.degree ≠ 1)] at hNot
      push_neg at hNot
      obtain ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hlt⟩ := hNot
      exact ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hlt.le⟩
    have hRaw := powerRootBadCenters_card_le grid hcNonint hcPos hscale hXpos hYpos hVeq
      hRadius0 hRadius1 (by linarith) hMaxK_ge1 hQaPosAll hTpos (fun a => (hBases a).2.2.2)
      hDomCond multiplier hm datum sample hSample hRet hLead hBadMem
    have hBoxProd : (2 * maxK + 1) * (2 * maxK + 1) ≤ 9 * N ^ (1 / 5 : ℝ) := by
      have h3 : 2 * maxK + 1 ≤ 3 * N ^ (1 / 10 : ℝ) := by linarith
      calc (2 * maxK + 1) * (2 * maxK + 1)
          ≤ (3 * N ^ (1 / 10 : ℝ)) * (3 * N ^ (1 / 10 : ℝ)) := by
            gcongr
        _ = 9 * (N ^ (1 / 10 : ℝ) * N ^ (1 / 10 : ℝ)) := by ring
        _ = 9 * N ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_add hNpos]
            norm_num
    have hcLoPos : 0 < cLo := powerDerivativeLower_pos hAlphaNonint 1
    have hcHiNonneg : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
    have hBinPos : 0 < bin := abs_pos.mpr (powerBinomial_ne_zero hcNonint shape.degree)
    have hc1Pos : 0 < c1 := by positivity
    let V : ℝ := Y ^ (c * rho - (shape.degree : ℝ))
    have hVge : N ^ (-(1 / 1000 : ℝ)) ≤ V := by
      have h1 : N ^ (-(1 / 1000 : ℝ)) = Y ^ (-(zeta / 1000)) := by
        dsimp only [N]
        rw [← Real.rpow_mul hYpos.le]
        congr 1
        ring
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hY1.le hExpLo
    have hVle : V ≤ Y ^ (1 - v) := Real.rpow_le_rpow_of_exponent_le hY1.le hExpHi
    have hTerm1 : cGrid * N ^ (1 / 5 : ℝ) * ((4 * cHi / cLo) * N ^ (-(1 / 2 : ℝ))) ≤
        (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := by
      calc cGrid * N ^ (1 / 5 : ℝ) * ((4 * cHi / cLo) * N ^ (-(1 / 2 : ℝ)))
          = k1 * (N ^ (1 / 5 : ℝ) * N ^ (-(1 / 2 : ℝ))) := by dsimp only [k1]; ring
        _ = k1 * N ^ (-(3 / 10 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := hT1
    have hTerm2 : cGrid * N ^ (1 / 5 : ℝ) *
        ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y))) ≤
        (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := by
      have hVdiv : maxK * V / ((grid.targetModulus : ℝ) * Y) ≤
          N ^ (1 / 10 : ℝ) * Y ^ (-v) := by
        calc maxK * V / ((grid.targetModulus : ℝ) * Y)
            ≤ N ^ (1 / 10 : ℝ) * Y ^ (1 - v) / (1 * Y) := by
              gcongr
          _ = N ^ (1 / 10 : ℝ) * (Y ^ (1 - v) / Y) := by ring
          _ = N ^ (1 / 10 : ℝ) * Y ^ (-v) := by
              rw [← rpow_sub_one_eq_div hYpos, show 1 - v - 1 = -v by ring]
      have hSub : cGrid * N ^ (1 / 5 : ℝ) * ((2 * cHi) * (c2 * (N ^ (1 / 10 : ℝ) * Y ^ (-v)))) =
          k2 * Y ^ ((3 / 10 : ℝ) * zeta - v) := by
        have hPow : N ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ) * Y ^ (-v) = Y ^ ((3 / 10 : ℝ) * zeta - v) := by
          dsimp only [N]
          rw [← Real.rpow_add hNpos, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
          congr 2
          ring
        calc cGrid * N ^ (1 / 5 : ℝ) * ((2 * cHi) * (c2 * (N ^ (1 / 10 : ℝ) * Y ^ (-v))))
            = k2 * (N ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ) * Y ^ (-v)) := by dsimp only [k2]; ring
          _ = k2 * Y ^ ((3 / 10 : ℝ) * zeta - v) := by rw [hPow]
      have hRhsEq : (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) = (1 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ) * zeta) := by
        dsimp only [N]
        rw [← Real.rpow_mul hYpos.le]
        congr 2
        ring
      calc cGrid * N ^ (1 / 5 : ℝ) * ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)))
          ≤ cGrid * N ^ (1 / 5 : ℝ) * ((2 * cHi) * (c2 * (N ^ (1 / 10 : ℝ) * Y ^ (-v)))) := by
            have hcGridPos : 0 ≤ cGrid := by dsimp only [cGrid]; positivity
            have : c2 * maxK * V / ((grid.targetModulus : ℝ) * Y) =
                c2 * (maxK * V / ((grid.targetModulus : ℝ) * Y)) := by ring
            rw [this]
            gcongr
        _ = k2 * Y ^ ((3 / 10 : ℝ) * zeta - v) := hSub
        _ ≤ (1 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ) * zeta) := hT2
        _ = (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := hRhsEq.symm
    have hTerm3 : cGrid * N ^ (1 / 5 : ℝ) *
        ((6 / cLo) * (N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V))) ≤
        (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := by
      have hRatio : N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / V ≤
          N ^ (-(498999 / 1000000 : ℝ)) := by
        calc N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / V
            ≤ N ^ (-(1 / 2 : ℝ)) * N ^ (1 / 1000000 : ℝ) / N ^ (-(1 / 1000 : ℝ)) := by
              gcongr
          _ = N ^ (-(498999 / 1000000 : ℝ)) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]
              congr 2
              norm_num
      have hSub : cGrid * N ^ (1 / 5 : ℝ) * ((6 / cLo) * (N ^ (-(498999 / 1000000 : ℝ)) / c1)) =
          k3 * N ^ (-(298999 / 1000000 : ℝ)) := by
        calc cGrid * N ^ (1 / 5 : ℝ) * ((6 / cLo) * (N ^ (-(498999 / 1000000 : ℝ)) / c1))
            = k3 * (N ^ (1 / 5 : ℝ) * N ^ (-(498999 / 1000000 : ℝ))) := by dsimp only [k3]; ring
          _ = k3 * N ^ (-(298999 / 1000000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
      calc cGrid * N ^ (1 / 5 : ℝ) *
            ((6 / cLo) * (N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V)))
          = cGrid * N ^ (1 / 5 : ℝ) *
              ((6 / cLo) * ((N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / V) / c1)) := by
            congr 2; ring
        _ ≤ cGrid * N ^ (1 / 5 : ℝ) * ((6 / cLo) * (N ^ (-(498999 / 1000000 : ℝ)) / c1)) := by
            have hcGridPos : 0 ≤ cGrid := by dsimp only [cGrid]; positivity
            gcongr
        _ = k3 * N ^ (-(298999 / 1000000 : ℝ)) := hSub
        _ ≤ (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := hT3
    have hTerm4 : cGrid * N ^ (1 / 5 : ℝ) * (3 / Y) ≤ (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := by
      have hPow : N ^ (1 / 5 : ℝ) / Y = Y ^ ((1 / 5 : ℝ) * zeta - 1) := by
        dsimp only [N]
        rw [← Real.rpow_mul hYpos.le, ← rpow_sub_one_eq_div hYpos, mul_comm zeta (1 / 5 : ℝ)]
      have hRhsEq : (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) = (1 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ) * zeta) := by
        dsimp only [N]
        rw [← Real.rpow_mul hYpos.le]
        congr 2
        ring
      calc cGrid * N ^ (1 / 5 : ℝ) * (3 / Y)
          = k4 * (N ^ (1 / 5 : ℝ) / Y) := by dsimp only [k4]; ring
        _ = k4 * Y ^ ((1 / 5 : ℝ) * zeta - 1) := by rw [hPow]
        _ ≤ (1 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ) * zeta) := hT4
        _ = (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) := hRhsEq.symm
    have hInnerNonneg : 0 ≤ (4 * cHi / cLo) * N ^ (-(1 / 2 : ℝ)) +
        (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
        (6 / cLo) * (N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y := by
      have hVpos : 0 < V := by dsimp only [V]; exact Real.rpow_pos_of_pos hYpos _
      positivity
    calc ((powerRootBadCenters grid datum sample).card : ℝ)
        ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
            ((2 * maxK + 1) * (2 * maxK + 1)) * Y *
            ((4 * cHi / cLo) * N ^ (-(1 / 2 : ℝ)) +
             (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
             (6 / cLo) * (N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y) := by
          convert hRaw using 1; ring
      _ ≤ (cGrid * N ^ (1 / 5 : ℝ)) * Y *
            ((4 * cHi / cLo) * N ^ (-(1 / 2 : ℝ)) +
             (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
             (6 / cLo) * (N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y) := by
          have hPref : (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
              ((2 * maxK + 1) * (2 * maxK + 1)) ≤ cGrid * N ^ (1 / 5 : ℝ) := by
            calc (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
                  ((2 * maxK + 1) * (2 * maxK + 1))
                ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) * (9 * N ^ (1 / 5 : ℝ)) := by
                  gcongr
              _ = cGrid * N ^ (1 / 5 : ℝ) := by dsimp only [cGrid]; ring
          gcongr
      _ = Y * (cGrid * N ^ (1 / 5 : ℝ) * ((4 * cHi / cLo) * N ^ (-(1 / 2 : ℝ))) +
            cGrid * N ^ (1 / 5 : ℝ) * ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y))) +
            cGrid * N ^ (1 / 5 : ℝ) * ((6 / cLo) * (N ^ (-(1 / 2 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V))) +
            cGrid * N ^ (1 / 5 : ℝ) * (3 / Y)) := by ring
      _ ≤ Y * ((1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) + (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) +
            (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ)) + (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ))) := by
          gcongr
      _ = Y * (Y ^ zeta) ^ (-(1 / 4 : ℝ)) := by dsimp only [N]; ring
  · filter_upwards with Y
    intro X rho grid multiplier datum sample _ hExpLo hExpHi _ _ _ _ _
    exfalso
    exact hvRange (by linarith)

/-- Paper: `b:sp-root`.
For `shape.degree = 1`, the proportion of integer centers `n ∈ sample ⊆ [Y, 3 * Y]` at which
`LocalRootTests grid (datum n)` fails is at most
`(localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ))` for all sufficiently large `Y`, uniformly
across local grids and normalized multipliers. -/
theorem eventually_powerRootTests_bad_count_one {shape : LocalShape} (fixed : LocalFixed shape)
    (hdegree : shape.degree = 1) {c scale v zeta epsilon targetExp : ℝ}
    (hc : 1 < c) (hcNonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hv : 0 < v) (hzeta : 0 < zeta) (hzetaV : zeta ≤ v / 100)
    (heps : 0 < epsilon) (hepsCap : epsilon ≤ 1 / 1000000)
    (htargPos : 0 < targetExp) (htargCap : targetExp ≤ 1 / 1000000)
    (htargMargin : zeta * targetExp ≤ (c - 1) / 2)
    (hHeightScale : ∀ a, 10 ≤ fixed.heightScale a) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho : ℝ) (grid : LocalGrid fixed epsilon (Y ^ zeta))
      (multiplier : Fin shape.groups → ℝ) (datum : ℤ → LocalDatum shape) (sample : Finset ℤ),
      X = Y ^ rho →
      1 ≤ rho →
      c * rho - 1 ≤ 1 - v →
      (grid.targetModulus : ℝ) ≤ (Y ^ zeta) ^ targetExp →
      (∀ g, 0 < multiplier g ∧
        1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
        normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
      (∀ n ∈ sample, (datum n).returnModulus = 1) →
      (∀ n ∈ sample, ∀ g, (datum n).leading g =
        scale * (multiplier g) ^ c * powerBinomial c shape.degree *
          (n : ℝ) ^ (c - (shape.degree : ℝ))) →
      (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      ((powerRootBadCenters grid datum sample).card : ℝ) ≤
        Y * (localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ)) := by
  by_cases hvRange : v < 1
  · have hzetaCap : zeta < 1 / 100 := by linarith
    have hcPos : 0 < c := zero_lt_one.trans hc
    have hepsDeg : ((shape.degree + 5 : ℕ) : ℝ) * epsilon ≤ 1 := by
      rw [hdegree]
      norm_num
      linarith
    let alpha : ℝ := c - (shape.degree : ℝ)
    have hAlphaNonint : alpha ∉ Set.range (Int.cast : ℤ → ℝ) := nonintegral_sub_nat_cast hcNonint _
    let cLo : ℝ := powerDerivativeLower alpha 1
    let cHi : ℝ := powerDerivativeUpper alpha 1
    let bin : ℝ := |powerBinomial c shape.degree|
    let c1 : ℝ := (1 / 2 : ℝ) * scale * bin * (1 / 4 : ℝ) ^ c
    let c2 : ℝ := (3 / 2 : ℝ) * scale * bin * (4 : ℝ) ^ c
    let maxHeight : ℕ := ⌈2 * fixed.windowLength / epsilon⌉₊
    let cGrid : ℝ := 9 * (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ)
    have hEvRadix : ∀ᶠ Y : ℝ in atTop,
        1 < Y ^ zeta ∧ 2 ≤ localRadix fixed epsilon (Y ^ zeta) ∧
        (localRadix fixed epsilon (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ epsilon ∧
        (Y ^ zeta) ^ (epsilon / 2) / (shape.base fixed.reference.2.fst : ℝ) ≤
          (localRadix fixed epsilon (Y ^ zeta) : ℝ) ∧
        ∀ a : Fin shape.baseCount,
          2 ≤ localBaseRadix fixed epsilon (Y ^ zeta) a ∧
          (Y ^ zeta) ^ (epsilon / 2) ≤ (localBaseRadix fixed epsilon (Y ^ zeta) a : ℝ) ∧
          (localBaseRadix fixed epsilon (Y ^ zeta) a : ℝ) ≤ (Y ^ zeta) ^ epsilon ∧
          localUpperHeight fixed epsilon (Y ^ zeta) a ≤ maxHeight :=
      (tendsto_rpow_atTop hzeta).eventually (eventually_radix_scales fixed heps)
    have hDomEvN : ∀ᶠ N : ℝ in atTop,
        (2 : ℝ) * (16 : ℝ) ^ c * N ^ (30 * epsilon + targetExp) ≤ N ^ (9 : ℝ) := by
      apply eventually_const_mul_rpow_le
      linarith
    have hDomEv : ∀ᶠ Y : ℝ in atTop,
        (2 : ℝ) * (16 : ℝ) ^ c * (Y ^ zeta) ^ (30 * epsilon + targetExp) ≤ (Y ^ zeta) ^ (9 : ℝ) :=
      (tendsto_rpow_atTop hzeta).eventually hDomEvN
    let k1 : ℝ := cGrid * (4 * cHi / cLo)
    let k2 : ℝ := cGrid * (2 * cHi * c2)
    let k3 : ℝ := cGrid * (6 / (cLo * c1))
    let k4 : ℝ := cGrid * 3
    let refBase : ℝ := (shape.base fixed.reference.2.fst : ℝ)
    have hQlarge : ∀ᶠ Y : ℝ in atTop,
        4 * max k1 k3 ≤ (localRadix fixed epsilon (Y ^ zeta) : ℝ) := by
      have hN := eventually_const_mul_rpow_le (4 * refBase * max k1 k3)
        (by linarith : (0 : ℝ) < epsilon / 2)
      filter_upwards [(tendsto_rpow_atTop hzeta).eventually hN, hEvRadix] with Y hN hRad
      have hRefPos : 0 < refBase := by
        dsimp only [refBase]
        exact_mod_cast (by have := shape.base_ge_two fixed.reference.2.fst; omega :
          0 < shape.base fixed.reference.2.fst)
      have hstep : 4 * max k1 k3 ≤ (Y ^ zeta) ^ (epsilon / 2) / refBase := by
        have hN' : 4 * max k1 k3 * refBase ≤ (Y ^ zeta) ^ (epsilon / 2) := by
          have h0 : 4 * refBase * max k1 k3 ≤ (Y ^ zeta) ^ (epsilon / 2) := by
            simpa only [Real.rpow_zero, mul_one] using hN
          rw [show 4 * max k1 k3 * refBase = 4 * refBase * max k1 k3 by ring]
          exact h0
        exact (le_div_iff₀ hRefPos).mpr hN'
      exact hstep.trans hRad.2.2.2.1
    have hk2 : ∀ᶠ Y : ℝ in atTop,
        k2 * Y ^ (90 * epsilon * zeta - v) ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := by
      have hexp : 90 * epsilon * zeta - v < -(30 * epsilon * zeta) := by nlinarith
      filter_upwards [eventually_const_mul_rpow_le (4 * k2) hexp] with Y hY
      linarith
    have hk4 : ∀ᶠ Y : ℝ in atTop,
        k4 * Y ^ (60 * epsilon * zeta - 1) ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := by
      have hexp : 60 * epsilon * zeta - 1 < -(30 * epsilon * zeta) := by nlinarith
      filter_upwards [eventually_const_mul_rpow_le (4 * k4) hexp] with Y hY
      linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ), hEvRadix, hDomEv, hQlarge, hk2, hk4] with
      Y hY1 hRad hDomY hQbig hT2 hT4
    intro X rho grid multiplier datum sample hX hRho hExpHi hTarget hm hRet hLead hSample
    have hYpos : 0 < Y := zero_lt_one.trans hY1
    have hXpos : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hYpos rho
    let N : ℝ := Y ^ zeta
    obtain ⟨hN1, hQge2, hQle, hQlow, hBases⟩ := hRad
    have hNpos : 0 < N := zero_lt_one.trans hN1
    let Q : ℝ := (localRadix fixed epsilon N : ℝ)
    have hQge2Real : (2 : ℝ) ≤ Q := by
      dsimp only [Q, N]
      exact_mod_cast hQge2
    have hQge1 : 1 ≤ Q := by linarith
    have hQpos : 0 < Q := zero_lt_one.trans_le hQge1
    let maxK : ℝ := Q ^ (30 : ℕ)
    have hMaxK_ge1 : 1 ≤ maxK := one_le_pow₀ hQge1
    have hMaxK_leN : maxK ≤ N ^ (30 * epsilon) := by
      dsimp only [maxK]
      calc Q ^ (30 : ℕ) ≤ (N ^ epsilon) ^ (30 : ℕ) := pow_le_pow_left₀ hQpos.le hQle 30
        _ = N ^ (30 * epsilon) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
            norm_num
    let radius : ℝ := (Q ^ (100 : ℕ))⁻¹
    have hRadiusEq : radius = Q ^ (-(100 : ℝ)) := by
      dsimp only [radius]
      rw [Real.rpow_neg hQpos.le, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hRadius0 : 0 ≤ radius := by dsimp only [radius]; positivity
    have hRadius1 : radius ≤ 1 := by
      dsimp only [radius]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hQge1)
    have hTge1 : (1 : ℝ) ≤ (grid.targetModulus : ℝ) := by
      have h1 : 1 ≤ grid.targetModulus := by
        rw [LocalGrid.targetModulus]
        exact one_le_pow₀ (by omega)
      exact_mod_cast h1
    have hTpos : 0 < (grid.targetModulus : ℝ) := zero_lt_one.trans_le hTge1
    have hVeq : X ^ c * Y ^ (-(shape.degree : ℝ)) = Y ^ (c * rho - (shape.degree : ℝ)) := by
      rw [hX, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
      congr 2
      ring
    have hQaPosAll : ∀ a, 0 < (localBaseRadix fixed epsilon N a : ℝ) := fun a => by
      have hQa2 := (hBases a).1
      dsimp only [N] at hQa2 ⊢
      exact_mod_cast (by omega : 0 < localBaseRadix fixed epsilon (Y ^ zeta) a)
    have hDomCond : ∀ a height (k : ℤ), grid.lowerHeight a < height → height ≤ maxHeight →
        |(k : ℝ)| ≤ maxK →
        |(k : ℝ)| * (4 : ℝ) ^ c / (localBaseRadix fixed epsilon N a : ℝ) ^ height ≤
          (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ c / (grid.targetModulus : ℝ)) := by
      intro a height k hlo _ hk
      obtain ⟨hQaGe2, _, hQaLe, _⟩ := hBases a
      have hBge : N ^ (9 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height :=
        baseRadix_pow_height_lower grid a height hN1 hQaGe2 hQaLe (hHeightScale a) hepsDeg hlo
      have hQaPos : (0 : ℝ) < (localBaseRadix fixed epsilon N a : ℝ) ^ height :=
        pow_pos (hQaPosAll a) height
      have hProd : 2 * |(k : ℝ)| * (16 : ℝ) ^ c * (grid.targetModulus : ℝ) ≤
          (localBaseRadix fixed epsilon N a : ℝ) ^ height := by
        calc 2 * |(k : ℝ)| * (16 : ℝ) ^ c * (grid.targetModulus : ℝ)
            ≤ 2 * N ^ (30 * epsilon) * (16 : ℝ) ^ c * N ^ targetExp := by
              gcongr
              exact hk.trans hMaxK_leN
          _ = 2 * (16 : ℝ) ^ c * (N ^ (30 * epsilon) * N ^ targetExp) := by ring
          _ = 2 * (16 : ℝ) ^ c * N ^ (30 * epsilon + targetExp) := by rw [← Real.rpow_add hNpos]
          _ ≤ N ^ (9 : ℝ) := hDomY
          _ ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ height := hBge
      exact domination_of_prod_le hQaPos hTpos hProd
    have hBadMem : ∀ n ∈ powerRootBadCenters grid datum sample,
        ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
          grid.lowerHeight a < height ∧ height ≤ localUpperHeight fixed epsilon N a ∧
          ∃ k l : ℤ, |(k : ℝ)| ≤ maxK ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ maxK ∧
            circleNorm (localRootExpression grid (datum n) g a height k l) ≤ radius := by
      intro n hn
      obtain ⟨hnS, hNot⟩ := Finset.mem_filter.mp hn
      simp only [LocalRootTests, if_pos hdegree, hRet n hnS, true_and] at hNot
      push_neg at hNot
      obtain ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hlt⟩ := hNot
      exact ⟨g, a, height, hlo, hhi, k, l, hk, hl1, hlmax, hlt.le⟩
    have hRaw := powerRootBadCenters_card_le grid hcNonint hcPos hscale hXpos hYpos hVeq
      hRadius0 hRadius1 (by linarith) hMaxK_ge1 hQaPosAll hTpos (fun a => (hBases a).2.2.2)
      hDomCond multiplier hm datum sample hSample hRet hLead hBadMem
    have hBoxProd : (2 * maxK + 1) * (2 * maxK + 1) ≤ 9 * Q ^ (60 : ℝ) := by
      have h3 : 2 * maxK + 1 ≤ 3 * maxK := by linarith
      calc (2 * maxK + 1) * (2 * maxK + 1)
          ≤ (3 * maxK) * (3 * maxK) := by gcongr
        _ = 9 * ((Q ^ (30 : ℝ)) * (Q ^ (30 : ℝ))) := by
            dsimp only [maxK]
            rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ = 9 * Q ^ (60 : ℝ) := by rw [← Real.rpow_add hQpos]; norm_num
    have hQpowLower : Y ^ (-(30 * epsilon * zeta)) ≤ Q ^ (-(30 : ℝ)) := by
      have hQleY : Q ≤ Y ^ (epsilon * zeta) := by
        calc Q ≤ N ^ epsilon := hQle
          _ = Y ^ (epsilon * zeta) := by dsimp only [N]; rw [← Real.rpow_mul hYpos.le]; ring_nf
      have h1 : (Y ^ (epsilon * zeta)) ^ (-(30 : ℝ)) ≤ Q ^ (-(30 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hQpos hQleY (by norm_num)
      have h2 : Y ^ (-(30 * epsilon * zeta)) = (Y ^ (epsilon * zeta)) ^ (-(30 : ℝ)) := by
        rw [← Real.rpow_mul hYpos.le]
        congr 1
        ring
      linarith
    have hQneg40 : ∀ {K : ℝ}, 0 ≤ K → 4 * K ≤ Q →
        K * Q ^ (-(40 : ℝ)) ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      intro K hKpos hKQ
      have hQstep : K ≤ (1 / 4 : ℝ) * Q ^ (10 : ℝ) := by
        have h1 : Q ≤ Q ^ (10 : ℝ) := by
          calc Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
            _ ≤ Q ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQge1 (by norm_num)
        linarith
      calc K * Q ^ (-(40 : ℝ)) ≤ ((1 / 4 : ℝ) * Q ^ (10 : ℝ)) * Q ^ (-(40 : ℝ)) :=
            mul_le_mul_of_nonneg_right hQstep (Real.rpow_nonneg hQpos.le _)
        _ = (1 / 4 : ℝ) * (Q ^ (10 : ℝ) * Q ^ (-(40 : ℝ))) := by ring
        _ = (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by rw [← Real.rpow_add hQpos]; norm_num
    have hcGridPos : 0 ≤ cGrid := by dsimp only [cGrid]; positivity
    have hcLoPos : 0 < cLo := powerDerivativeLower_pos hAlphaNonint 1
    have hcHiNonneg : 0 ≤ cHi := powerDerivativeUpper_nonneg alpha 1
    have hBinPos : 0 < bin := abs_pos.mpr (powerBinomial_ne_zero hcNonint shape.degree)
    have hc1Pos : 0 < c1 := by positivity
    let V : ℝ := Y ^ (c * rho - (shape.degree : ℝ))
    have hExpDeq : shape.degree = 1 := hdegree
    have hTdivV : (grid.targetModulus : ℝ) / V ≤ 1 := by
      have hExpGe : zeta * targetExp ≤ c * rho - (shape.degree : ℝ) := by
        rw [hExpDeq]
        push_cast
        have hcRho : c ≤ c * rho := by nlinarith
        linarith [htargMargin]
      have hVgeT : (grid.targetModulus : ℝ) ≤ V := by
        calc (grid.targetModulus : ℝ) ≤ N ^ targetExp := hTarget
          _ = Y ^ (zeta * targetExp) := by dsimp only [N]; rw [← Real.rpow_mul hYpos.le]
          _ ≤ Y ^ (c * rho - (shape.degree : ℝ)) := Real.rpow_le_rpow_of_exponent_le hY1.le hExpGe
      have hVpos : 0 < V := by dsimp only [V]; exact Real.rpow_pos_of_pos hYpos _
      exact (div_le_one hVpos).mpr hVgeT
    have hVle : V ≤ Y ^ (1 - v) := by
      have hexp : c * rho - (shape.degree : ℝ) ≤ 1 - v := by
        rw [hExpDeq]
        push_cast
        exact hExpHi
      exact Real.rpow_le_rpow_of_exponent_le hY1.le hexp
    have hk1Nonneg : 0 ≤ k1 := by dsimp only [k1]; positivity
    have hk3Nonneg : 0 ≤ k3 := by dsimp only [k3]; positivity
    have hTerm1 : cGrid * Q ^ (60 : ℝ) * ((4 * cHi / cLo) * radius) ≤
        (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      rw [hRadiusEq]
      calc cGrid * Q ^ (60 : ℝ) * ((4 * cHi / cLo) * Q ^ (-(100 : ℝ)))
          = k1 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) := by dsimp only [k1]; ring
        _ = k1 * Q ^ (-(40 : ℝ)) := by rw [← Real.rpow_add hQpos]; norm_num
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := hQneg40 hk1Nonneg (by linarith [le_max_left k1 k3])
    have hTerm2 : cGrid * Q ^ (60 : ℝ) *
        ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y))) ≤
        (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      have hQ90 : Q ^ (60 : ℝ) * maxK ≤ Y ^ (90 * epsilon * zeta) := by
        have hQ90eq : Q ^ (60 : ℝ) * maxK = Q ^ (90 : ℝ) := by
          dsimp only [maxK]
          rw [← Real.rpow_natCast Q 30, ← Real.rpow_add hQpos]
          norm_num
        rw [hQ90eq]
        have hQleY : Q ≤ Y ^ (epsilon * zeta) := by
          calc Q ≤ N ^ epsilon := hQle
            _ = Y ^ (epsilon * zeta) := by dsimp only [N]; rw [← Real.rpow_mul hYpos.le]; ring_nf
        calc Q ^ (90 : ℝ) ≤ (Y ^ (epsilon * zeta)) ^ (90 : ℝ) :=
              Real.rpow_le_rpow hQpos.le hQleY (by norm_num)
          _ = Y ^ (90 * epsilon * zeta) := by rw [← Real.rpow_mul hYpos.le]; congr 1; ring
      have hVdivY : V / ((grid.targetModulus : ℝ) * Y) ≤ Y ^ (-v) := by
        calc V / ((grid.targetModulus : ℝ) * Y) ≤ Y ^ (1 - v) / (1 * Y) := by gcongr
          _ = Y ^ (1 - v) / Y := by ring
          _ = Y ^ (-v) := by
              rw [← rpow_sub_one_eq_div hYpos, show 1 - v - 1 = -v by ring]
      calc cGrid * Q ^ (60 : ℝ) * ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)))
          = k2 * ((Q ^ (60 : ℝ) * maxK) * (V / ((grid.targetModulus : ℝ) * Y))) := by
            dsimp only [k2]; ring
        _ ≤ k2 * (Y ^ (90 * epsilon * zeta) * Y ^ (-v)) := by
            have hk2Nonneg : 0 ≤ k2 := by dsimp only [k2]; positivity
            have h1 : 0 ≤ Q ^ (60 : ℝ) * maxK := by positivity
            have h2 : 0 ≤ Y ^ (-v) := (Real.rpow_pos_of_pos hYpos _).le
            exact mul_le_mul_of_nonneg_left (mul_le_mul hQ90 hVdivY (by positivity) (by positivity)) hk2Nonneg
        _ = k2 * Y ^ (90 * epsilon * zeta - v) := by
            rw [← Real.rpow_add hYpos, sub_eq_add_neg]
        _ ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := hT2
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_left hQpowLower (by norm_num)
    have hTerm3 : cGrid * Q ^ (60 : ℝ) *
        ((6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V))) ≤
        (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      rw [hRadiusEq]
      calc cGrid * Q ^ (60 : ℝ) *
            ((6 / cLo) * (Q ^ (-(100 : ℝ)) * (grid.targetModulus : ℝ) / (c1 * V)))
          = k3 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) * ((grid.targetModulus : ℝ) / V) := by
            dsimp only [k3]; ring
        _ ≤ k3 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) * 1 := by
            have : 0 ≤ k3 * (Q ^ (60 : ℝ) * Q ^ (-(100 : ℝ))) := by positivity
            exact mul_le_mul_of_nonneg_left hTdivV this
        _ = k3 * Q ^ (-(40 : ℝ)) := by rw [mul_one, ← Real.rpow_add hQpos]; norm_num
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := hQneg40 hk3Nonneg (by linarith [le_max_right k1 k3])
    have hTerm4 : cGrid * Q ^ (60 : ℝ) * (3 / Y) ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := by
      have hQ60 : Q ^ (60 : ℝ) ≤ Y ^ (60 * epsilon * zeta) := by
        have hQleY : Q ≤ Y ^ (epsilon * zeta) := by
          calc Q ≤ N ^ epsilon := hQle
            _ = Y ^ (epsilon * zeta) := by dsimp only [N]; rw [← Real.rpow_mul hYpos.le]; ring_nf
        calc Q ^ (60 : ℝ) ≤ (Y ^ (epsilon * zeta)) ^ (60 : ℝ) :=
              Real.rpow_le_rpow hQpos.le hQleY (by norm_num)
          _ = Y ^ (60 * epsilon * zeta) := by rw [← Real.rpow_mul hYpos.le]; congr 1; ring
      have hYpos' : 0 ≤ Y⁻¹ := inv_nonneg.mpr hYpos.le
      calc cGrid * Q ^ (60 : ℝ) * (3 / Y)
          = k4 * (Q ^ (60 : ℝ) / Y) := by dsimp only [k4]; ring
        _ ≤ k4 * (Y ^ (60 * epsilon * zeta) / Y) := by
            have hk4Nonneg : 0 ≤ k4 := by dsimp only [k4]; positivity
            gcongr
        _ = k4 * Y ^ (60 * epsilon * zeta - 1) := by
            rw [← rpow_sub_one_eq_div hYpos]
        _ ≤ (1 / 4 : ℝ) * Y ^ (-(30 * epsilon * zeta)) := hT4
        _ ≤ (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_left hQpowLower (by norm_num)
    have hVpos : 0 < V := by dsimp only [V]; exact Real.rpow_pos_of_pos hYpos _
    have hInnerNonneg : 0 ≤ (4 * cHi / cLo) * radius +
        (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
        (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y := by
      positivity
    calc ((powerRootBadCenters grid datum sample).card : ℝ)
        ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
            ((2 * maxK + 1) * (2 * maxK + 1)) * Y *
            ((4 * cHi / cLo) * radius +
             (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
             (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y) := by
          convert hRaw using 1; ring
      _ ≤ (cGrid * Q ^ (60 : ℝ)) * Y *
            ((4 * cHi / cLo) * radius +
             (2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y)) +
             (6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V)) + 3 / Y) := by
          have hPref : (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
              ((2 * maxK + 1) * (2 * maxK + 1)) ≤ cGrid * Q ^ (60 : ℝ) := by
            calc (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) *
                  ((2 * maxK + 1) * (2 * maxK + 1))
                ≤ (shape.groups : ℝ) * (shape.baseCount : ℝ) * (maxHeight : ℝ) * (9 * Q ^ (60 : ℝ)) := by
                  gcongr
              _ = cGrid * Q ^ (60 : ℝ) := by dsimp only [cGrid]; ring
          gcongr
      _ = Y * (cGrid * Q ^ (60 : ℝ) * ((4 * cHi / cLo) * radius) +
            cGrid * Q ^ (60 : ℝ) * ((2 * cHi) * (c2 * maxK * V / ((grid.targetModulus : ℝ) * Y))) +
            cGrid * Q ^ (60 : ℝ) * ((6 / cLo) * (radius * (grid.targetModulus : ℝ) / (c1 * V))) +
            cGrid * Q ^ (60 : ℝ) * (3 / Y)) := by ring
      _ ≤ Y * ((1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) + (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) +
            (1 / 4 : ℝ) * Q ^ (-(30 : ℝ)) + (1 / 4 : ℝ) * Q ^ (-(30 : ℝ))) := by gcongr
      _ = Y * (localRadix fixed epsilon (Y ^ zeta) : ℝ) ^ (-(30 : ℝ)) := by
          dsimp only [Q, N]; ring
  · filter_upwards with Y
    intro X rho grid multiplier datum sample _ hRho hExpHi _ _ _ _ _
    exfalso
    have : c ≤ c * rho := by nlinarith
    exact hvRange (by linarith)

end GelfondSarnak.PowerTransfer
