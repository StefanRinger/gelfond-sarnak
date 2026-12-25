import GelfondSarnak.Power.OriginalRowCoordinates
import GelfondSarnak.Power.Taylor
import GelfondSarnak.Power.FixedPositivePowerBounds
import GelfondSarnak.Power.OriginalRowScales
import GelfondSarnak.Inverse.Counting
import GelfondSarnak.Parameters.PowerBudgets

/-! # Coordinate movement for nonintegral power row weights

Paper (`b:sp-move`): shifting the center `center ↦ center + (x + u * t)` expands
each Taylor row coefficient by binomial powers of `w = x + u * t`. Splitting `w^l` into
`u^b * t^b * x^(l - b)` absorbs `u^b` into higher-order coordinates `k + b ≤ j + l`
already constrained by `originalPowerRowWeight` with zero target and radius `N^(-10(j+l))`,
so both the main Taylor sum and the Lagrange remainder stay within `N^(-3) * radius`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

open Transfer Filter Set Classical Parameters
open scoped BigOperators

private theorem taylorRemainderConstant_nonneg (c : ℝ) (s : ℕ) :
    0 ≤ taylorRemainderConstant c s := by
  unfold taylorRemainderConstant
  positivity

/-- Paper: `b:sp-move`. Falling coefficients compose multiplicatively across adjacent
shifts of order. -/
theorem fallingCoefficient_add (c : ℝ) (j l : ℕ) :
    fallingCoefficient c j * fallingCoefficient (c - (j : ℝ)) l =
      fallingCoefficient c (j + l) := by
  induction l with
  | zero =>
      simp [fallingCoefficient]
  | succ l ih =>
      have hsucc1 : fallingCoefficient (c - (j : ℝ)) (l + 1) =
          fallingCoefficient (c - (j : ℝ)) l * ((c - (j : ℝ)) - (l : ℝ)) :=
        fallingCoefficient_succ (c - (j : ℝ)) l
      have hsucc2 : fallingCoefficient c (j + (l + 1)) =
          fallingCoefficient c (j + l) * (c - ((j + l : ℕ) : ℝ)) := by
        rw [← Nat.add_assoc]
        exact fallingCoefficient_succ c (j + l)
      rw [hsucc1, hsucc2, ← mul_assoc, ih]
      push_cast
      ring

/-- Paper: `b:sp-move`. Generalized binomial coefficients compose with ordinary binomial
multiplicity `Nat.choose (j + l) j`. -/
theorem powerBinomial_mul_powerBinomial (c : ℝ) (j l : ℕ) :
    powerBinomial c j * powerBinomial (c - (j : ℝ)) l =
      (Nat.choose (j + l) j : ℝ) * powerBinomial c (j + l) := by
  unfold powerBinomial
  have hnum := fallingCoefficient_add c j l
  have hden : (Nat.choose (j + l) j : ℝ) * (j.factorial : ℝ) * (l.factorial : ℝ) =
      ((j + l).factorial : ℝ) := by
    have h : (j + l).choose j * j.factorial * ((j + l) - j).factorial = (j + l).factorial :=
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j l)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
  have h3 : ((j + l).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j + l)).ne'
  rw [← hnum]
  field_simp [h1, h2, h3]
  calc fallingCoefficient c j * fallingCoefficient (c - (j : ℝ)) l * ((j + l).factorial : ℝ)
      = fallingCoefficient c j * fallingCoefficient (c - (j : ℝ)) l *
          ((Nat.choose (j + l) j : ℝ) * (j.factorial : ℝ) * (l.factorial : ℝ)) := by rw [hden]
    _ = _ := by ring

private theorem powerTaylor_remainder_on_box {c Y x z : ℝ} (s : ℕ) (hY : 0 < Y)
    (hx : Y ≤ x ∧ x ≤ 3 * Y) (hxz : Y ≤ x + z ∧ x + z ≤ 3 * Y) :
    |(x + z) ^ c - powerTaylor c s x z| ≤
      taylorRemainderConstant c s * Y ^ (c - (s + 1 : ℕ)) * |z| ^ (s + 1) := by
  have hxpos : 0 < x := hY.trans_le hx.1
  have hxzpos : 0 < x + z := hY.trans_le hxz.1
  by_cases hz : z = 0
  · subst hz
    simp only [add_zero, abs_zero, zero_pow (Nat.succ_ne_zero s), mul_zero]
    have hp : powerTaylor c s x 0 = x ^ c := by
      unfold powerTaylor
      rw [Finset.sum_eq_single 0]
      · simp [powerBinomial, fallingCoefficient]
      · intro j _ hj
        simp [zero_pow hj]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos s)))
    rw [hp, sub_self, abs_zero]
  · obtain ⟨y, hy, heq⟩ := powerTaylor_lagrange s hxpos hxzpos hz
    have hybox : Y / 2 ≤ y ∧ y ≤ 4 * Y := by
      have hy' : y ∈ uIcc x (x + z) := ⟨hy.1.le, hy.2.le⟩
      have hmin : Y / 2 ≤ min x (x + z) := le_min (by linarith) (by linarith)
      have hmax : max x (x + z) ≤ 4 * Y := max_le (by linarith) (by linarith)
      exact ⟨hmin.trans hy'.1, hy'.2.trans hmax⟩
    have hypos : 0 < y := (by positivity : 0 < Y / 2).trans_le hybox.1
    have hpow := rpow_in_box_bound hY hybox.1 hybox.2 (c - (s + 1 : ℕ))
    rw [heq, abs_div, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Real.rpow_nonneg hypos.le _), Nat.abs_cast]
    have hfac : (0 : ℝ) < (s + 1).factorial := by exact_mod_cast Nat.factorial_pos (s + 1)
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg (fallingCoefficient c (s + 1))))
      (pow_nonneg (abs_nonneg z) (s + 1))
    have h2 := div_le_div_of_nonneg_right h1 hfac.le
    convert h2 using 1 <;> unfold taylorRemainderConstant <;> ring

/-- Relabel an original power row to the higher Taylor order `j + l ≤ order h`. -/
def shiftedPowerRow {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) (l : ℕ)
    (hl : originalPowerRowJ row + l ≤ order row.2.1) :
    OriginalPowerRowLabel Group order :=
  (row.1, ⟨row.2.1, ⟨row.2.2.val + l, by dsimp [originalPowerRowJ] at hl; omega⟩⟩)

@[simp]
theorem shiftedPowerRow_group {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) (l : ℕ)
    (hl : originalPowerRowJ row + l ≤ order row.2.1) :
    originalPowerRowGroup (shiftedPowerRow row l hl) = originalPowerRowGroup row := rfl

@[simp]
theorem shiftedPowerRow_h {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) (l : ℕ)
    (hl : originalPowerRowJ row + l ≤ order row.2.1) :
    originalPowerRowH (shiftedPowerRow row l hl) = originalPowerRowH row := rfl

@[simp]
theorem shiftedPowerRow_j {Group : Type*} {d : ℕ} {order : Fin (d + 1) → ℕ}
    (row : OriginalPowerRowLabel Group order) (l : ℕ)
    (hl : originalPowerRowJ row + l ≤ order row.2.1) :
    originalPowerRowJ (shiftedPowerRow row l hl) = originalPowerRowJ row + l := by
  dsimp [shiftedPowerRow, originalPowerRowJ]
  omega

private theorem powerTaylor_split_zero (alpha : ℝ) (M : ℕ) (center w : ℝ) :
    powerTaylor alpha M center w =
      center ^ alpha +
        ∑ l ∈ Finset.Icc 1 M, powerBinomial alpha l * center ^ (alpha - (l : ℝ)) * w ^ l := by
  unfold powerTaylor
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [powerBinomial, fallingCoefficient, Nat.factorial_zero,
    Nat.cast_one, div_one, descPochhammer_zero, Polynomial.eval_one, Nat.cast_zero, sub_zero,
    pow_zero, mul_one, one_mul]

/-- Paper: `b:sp-move`. Shifting `center` to `center + w` expands an original power row
coefficient into higher Taylor rows `j + l` (`1 ≤ l ≤ order h - j`) plus a uniform
Lagrange remainder on the `[Y, 3 * Y]` box. -/
theorem originalPowerRowCoefficient_shift_bound {Group : Type*} {d : ℕ}
    (order : Fin (d + 1) → ℕ) (c scale Y : ℝ) (multiplier : Group → ℝ)
    (row : OriginalPowerRowLabel Group order) (center w : ℝ)
    (hY : 0 < Y) (hmpos : 0 < multiplier (originalPowerRowGroup row))
    (hcenter : Y ≤ center ∧ center ≤ 3 * Y)
    (hshifted : Y ≤ center + w ∧ center + w ≤ 3 * Y) :
    |originalPowerRowCoefficient order c scale multiplier (center + w) row -
      originalPowerRowCoefficient order c scale multiplier center row -
      ∑ l ∈ (Finset.Icc 1 (order row.2.1 - originalPowerRowJ row)).attach,
        (Nat.choose (originalPowerRowJ row + l.1) (originalPowerRowJ row) : ℝ) *
          originalPowerRowCoefficient order c scale multiplier center
            (shiftedPowerRow row l.1 (by
              have hj := (originalPowerRow_bounds row).2.2
              have hl := (Finset.mem_Icc.mp l.2).2
              omega)) * w ^ l.1| ≤
      |scale| * |powerBinomial c (originalPowerRowH row) *
          powerBinomial (c - (originalPowerRowH row : ℝ)) (originalPowerRowJ row)| *
        taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (originalPowerRowJ row : ℝ))
          (order row.2.1 - originalPowerRowJ row) *
        (multiplier (originalPowerRowGroup row)) ^ (c - (originalPowerRowH row : ℝ)) *
        Y ^ (c - (originalPowerRowH row : ℝ) - ((order row.2.1 + 1 : ℕ) : ℝ)) *
        |w| ^ (order row.2.1 - originalPowerRowJ row + 1) := by
  let h : ℕ := originalPowerRowH row
  let j : ℕ := originalPowerRowJ row
  let s : ℕ := order row.2.1
  let M : ℕ := s - j
  let alpha : ℝ := c - (h : ℝ) - (j : ℝ)
  let prefix_ : ℝ := scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) j *
    (multiplier (originalPowerRowGroup row)) ^ (c - (h : ℝ))
  have hjle : j ≤ s := (originalPowerRow_bounds row).2.2
  have hrem := powerTaylor_remainder_on_box (c := alpha) M hY hcenter hshifted
  have hmul : |prefix_| * |(center + w) ^ alpha - powerTaylor alpha M center w| ≤
      |prefix_| * (taylorRemainderConstant alpha M * Y ^ (alpha - (M + 1 : ℕ)) * |w| ^ (M + 1)) :=
    mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
  have hMainEq :
      prefix_ * ((center + w) ^ alpha - powerTaylor alpha M center w) =
        originalPowerRowCoefficient order c scale multiplier (center + w) row -
        originalPowerRowCoefficient order c scale multiplier center row -
        ∑ l ∈ (Finset.Icc 1 M).attach,
          (Nat.choose (j + l.1) j : ℝ) *
            originalPowerRowCoefficient order c scale multiplier center
              (shiftedPowerRow row l.1 (by
                have hl := (Finset.mem_Icc.mp l.2).2
                omega)) * w ^ l.1 := by
    rw [powerTaylor_split_zero alpha M center w]
    have hcoeff0 :
        originalPowerRowCoefficient order c scale multiplier center row = prefix_ * center ^ alpha := by
      simp only [originalPowerRowCoefficient, originalPowerTaylorRow, div_one, prefix_, h, j, alpha]
    have hcoeff1 :
        originalPowerRowCoefficient order c scale multiplier (center + w) row =
          prefix_ * (center + w) ^ alpha := by
      simp only [originalPowerRowCoefficient, originalPowerTaylorRow, div_one, prefix_, h, j, alpha]
    have hsum :
        prefix_ * ∑ l ∈ Finset.Icc 1 M, powerBinomial alpha l * center ^ (alpha - (l : ℝ)) * w ^ l =
          ∑ l ∈ (Finset.Icc 1 M).attach,
            (Nat.choose (j + l.1) j : ℝ) *
              originalPowerRowCoefficient order c scale multiplier center
                (shiftedPowerRow row l.1 (by
                  have hl := (Finset.mem_Icc.mp l.2).2
                  omega)) * w ^ l.1 := by
      rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 M)]
      apply Finset.sum_congr rfl
      intro l _
      have hpb := powerBinomial_mul_powerBinomial (c - (h : ℝ)) j l.1
      have hterm :
          originalPowerRowCoefficient order c scale multiplier center
            (shiftedPowerRow row l.1 (by have hl := (Finset.mem_Icc.mp l.2).2; omega)) =
            scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) (j + l.1) *
              (multiplier (originalPowerRowGroup row)) ^ (c - (h : ℝ)) *
              center ^ (alpha - (l.1 : ℝ)) := by
        simp only [originalPowerRowCoefficient, originalPowerTaylorRow, div_one,
          shiftedPowerRow_group, shiftedPowerRow_h, shiftedPowerRow_j]
        have hexp : c - (h : ℝ) - ((j + l.1 : ℕ) : ℝ) = alpha - (l.1 : ℝ) := by
          dsimp only [alpha]; push_cast; ring
        rw [hexp]
      rw [hterm]
      calc prefix_ * (powerBinomial alpha l.1 * center ^ (alpha - (l.1 : ℝ)) * w ^ l.1)
          = scale * powerBinomial c h * (powerBinomial (c - (h : ℝ)) j * powerBinomial alpha l.1) *
              (multiplier (originalPowerRowGroup row)) ^ (c - (h : ℝ)) *
              center ^ (alpha - (l.1 : ℝ)) * w ^ l.1 := by
            dsimp only [prefix_]; ring
        _ = scale * powerBinomial c h *
              ((Nat.choose (j + l.1) j : ℝ) * powerBinomial (c - (h : ℝ)) (j + l.1)) *
              (multiplier (originalPowerRowGroup row)) ^ (c - (h : ℝ)) *
              center ^ (alpha - (l.1 : ℝ)) * w ^ l.1 := by
            dsimp only [alpha]; rw [hpb]
        _ = _ := by ring
    rw [hcoeff0, hcoeff1, ← hsum]
    ring
  rw [← hMainEq, abs_mul]
  refine hmul.trans_eq ?_
  have hMpos : 0 ≤ (multiplier (originalPowerRowGroup row)) ^ (c - (h : ℝ)) :=
    (Real.rpow_pos_of_pos hmpos _).le
  have hprefixAbs : |prefix_| =
      |scale| * |powerBinomial c h * powerBinomial (c - (h : ℝ)) j| *
        (multiplier (originalPowerRowGroup row)) ^ (c - (h : ℝ)) := by
    dsimp only [prefix_]
    rw [abs_mul, abs_of_nonneg hMpos,
      show scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) j =
        scale * (powerBinomial c h * powerBinomial (c - (h : ℝ)) j) by ring, abs_mul]
  have hexpY : alpha - ((M + 1 : ℕ) : ℝ) = c - (h : ℝ) - ((s + 1 : ℕ) : ℝ) := by
    have hadd : M + 1 + j = s + 1 := by dsimp only [M]; omega
    have hcast : ((M + 1 : ℕ) : ℝ) = (s : ℝ) + 1 - (j : ℝ) := by
      have hR : ((M + 1 + j : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hadd
      push_cast at hR ⊢
      linarith
    dsimp only [alpha]
    rw [hcast]
    push_cast
    ring
  rw [hprefixAbs, hexpY]
  ring

private theorem eventually_coordinate_movement_forward {Group : Type*} [Fintype Group]
    {d r : ℕ} (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ r) (hr : 1 ≤ r)
    {c scale v tau zeta : ℝ} (hc : 1 < c) (hscale : 0 < scale) (hv : 0 < v)
    (htau : 0 < tau) (hzeta : 0 < zeta)
    (hmargin : 3 * ((r + 1 : ℕ) : ℝ) * tau + ((10 * r + 3 : ℕ) : ℝ) * zeta < v) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho modulus : ℝ) (multiplier omega : Group → ℝ) (center x t u : ℤ),
      X = Y ^ rho →
      0 < modulus →
      (∀ g, 0 < multiplier g ∧
        1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
        normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
      (∀ h : Fin (d + 1), (c - (h.val : ℝ)) * rho - (order h : ℝ) ≤ 1 - v) →
      (Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y) →
      (Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧ ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y) →
      |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      |(u : ℝ)| ≤ Y ^ (2 * tau) →
      |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      originalPowerRowWeight order c scale (Y ^ zeta) modulus multiplier (center : ℝ) omega u ≠ 0 →
      ∀ coord : OriginalPowerRowCoordinate Group order,
        ‖(originalPowerRowCoordinates Group order).coordinate
            (originalPowerRowValue order c scale modulus multiplier ((center + (x + u * t) : ℤ) : ℝ))
            (originalPowerRowTarget order modulus omega) u coord -
          (originalPowerRowCoordinates Group order).coordinate
            (originalPowerRowValue order c scale modulus multiplier (center : ℝ))
            (originalPowerRowTarget order modulus omega) u coord‖ ≤
          (1 * (Y ^ zeta) ^ (-(3 : ℝ))) * originalPowerRowRadius Group order (Y ^ zeta) modulus coord := by
  let cMain : ℝ := (r : ℝ) * ((r : ℝ) + 1) * (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r
  let cRem : ℝ := 1 + ∑ h : Fin (d + 1), ∑ j ∈ Finset.Icc 1 (order h),
    scale * |powerBinomial c h.val * powerBinomial (c - (h.val : ℝ)) j| *
      taylorRemainderConstant (c - (h.val : ℝ) - (j : ℝ)) (order h - j) *
      quarterPowerUpper (c - (h.val : ℝ))
  have hMainEv : ∀ᶠ Y : ℝ in atTop, cMain * (Y ^ zeta) ^ (-(8 : ℝ)) ≤ (1 / 2 : ℝ) * (Y ^ zeta) ^ (-(3 : ℝ)) := by
    have hN := eventually_const_mul_rpow_le (2 * cMain) (by norm_num : -(8 : ℝ) < -(3 : ℝ))
    filter_upwards [(tendsto_rpow_atTop hzeta).eventually hN] with Y hY
    linarith
  let remExp : ℝ := -(v - 3 * ((r + 1 : ℕ) : ℝ) * tau - ((10 * r + 3 : ℕ) : ℝ) * zeta)
  have hRemNeg : remExp < 0 := by
    dsimp only [remExp]
    linarith
  have hRemEv : ∀ᶠ Y : ℝ in atTop, cRem * Y ^ remExp ≤ (1 / 2 : ℝ) := by
    filter_upwards [eventually_const_mul_rpow_le (2 * cRem) hRemNeg] with Y hY
    rw [Real.rpow_zero] at hY
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), hMainEv, hRemEv] with Y hY1 hMainBound hRemBound
  intro X rho modulus multiplier omega center x t u hX hmod hm hRho hCenter hShifted
    hx ht hu hw hSupport coord
  have hYpos : 0 < Y := zero_lt_one.trans_le hY1
  have hXpos : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hYpos rho
  let N : ℝ := Y ^ zeta
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hzeta.le
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  rw [originalPowerRowCoordinates_coordinate, originalPowerRowCoordinates_coordinate]
  have hSubCircle :
      ‖(((originalPowerRowCoefficient order c scale multiplier ((center + (x + u * t) : ℤ) : ℝ) coord.1 *
            (u : ℝ) ^ originalPowerCoordinateK coord -
          (if originalPowerRowH coord.1 = 0 ∧ originalPowerRowJ coord.1 = 1 ∧
              originalPowerCoordinateK coord = 1 then
            omega (originalPowerRowGroup coord.1) else 0)) / modulus : ℝ) : UnitAddCircle) -
        (((originalPowerRowCoefficient order c scale multiplier (center : ℝ) coord.1 *
            (u : ℝ) ^ originalPowerCoordinateK coord -
          (if originalPowerRowH coord.1 = 0 ∧ originalPowerRowJ coord.1 = 1 ∧
              originalPowerCoordinateK coord = 1 then
            omega (originalPowerRowGroup coord.1) else 0)) / modulus : ℝ) : UnitAddCircle)‖ =
        circleNorm ((originalPowerRowCoefficient order c scale multiplier
            ((center + (x + u * t) : ℤ) : ℝ) coord.1 -
          originalPowerRowCoefficient order c scale multiplier (center : ℝ) coord.1) *
            (u : ℝ) ^ originalPowerCoordinateK coord / modulus) := by
    rw [← QuotientAddGroup.mk_sub]
    congr 2
    ring
  rw [hSubCircle]
  let row := coord.1
  let hFin := row.2.1
  let j : ℕ := originalPowerRowJ row
  let k : ℕ := originalPowerCoordinateK coord
  let s : ℕ := order hFin
  let M : ℕ := s - j
  let w : ℝ := ((x + u * t : ℤ) : ℝ)
  have hWcast : w = (x : ℝ) + (u : ℝ) * (t : ℝ) := by dsimp only [w]; push_cast; ring
  have hShiftedCast : ((center + (x + u * t) : ℤ) : ℝ) = (center : ℝ) + w := by
    dsimp only [w]; push_cast; ring
  have hShiftedReal : Y ≤ (center : ℝ) + w ∧ (center : ℝ) + w ≤ 3 * Y := by
    rwa [← hShiftedCast]
  have hjBounds := originalPowerRow_bounds row
  have hkBounds := originalPowerCoordinateK_bounds coord
  have hsLe : s ≤ r := horder hFin
  have hjle : j ≤ s := hjBounds.2.2
  have hljOfMem : ∀ l ∈ Finset.Icc 1 M, originalPowerRowJ row + l ≤ order row.2.1 := fun l hl => by
    have hl2 := (Finset.mem_Icc.mp hl).2
    dsimp only [M, s, j, hFin] at hl2 hjle ⊢
    omega
  have hShiftBound := originalPowerRowCoefficient_shift_bound order c scale Y multiplier row
    (center : ℝ) w hYpos (hm (originalPowerRowGroup row)).1 hCenter hShiftedReal
  rw [← hShiftedCast] at hShiftBound
  let mainSum : ℝ := ∑ l ∈ (Finset.Icc 1 M).attach,
    (Nat.choose (j + l.1) j : ℝ) *
      originalPowerRowCoefficient order c scale multiplier (center : ℝ)
        (shiftedPowerRow row l.1 (hljOfMem l.1 l.2)) *
      w ^ l.1
  let remCoeff : ℝ := originalPowerRowCoefficient order c scale multiplier ((center + (x + u * t) : ℤ) : ℝ) row -
    originalPowerRowCoefficient order c scale multiplier (center : ℝ) row - mainSum
  have hSplit :
      (originalPowerRowCoefficient order c scale multiplier ((center + (x + u * t) : ℤ) : ℝ) row -
        originalPowerRowCoefficient order c scale multiplier (center : ℝ) row) *
          (u : ℝ) ^ k / modulus =
        mainSum * (u : ℝ) ^ k / modulus + remCoeff * (u : ℝ) ^ k / modulus := by
    dsimp only [remCoeff]
    ring
  have hMainTerms : ∃ Ztot : ℤ,
      |mainSum * (u : ℝ) ^ k / modulus - (Ztot : ℝ)| ≤
        cMain * N ^ (-(8 : ℝ)) * originalPowerRowRadius Group order N modulus coord := by
    have hPairTerm : ∀ (l : ℕ) (hl : l ∈ Finset.Icc 1 M) (b : ℕ) (hb : b ∈ Finset.range (l + 1)),
        ∃ z : ℤ,
          |((Nat.choose (j + l) j : ℝ) *
              originalPowerRowCoefficient order c scale multiplier (center : ℝ)
                (shiftedPowerRow row l (hljOfMem l hl)) *
              (((u : ℝ) * (t : ℝ)) ^ b * (x : ℝ) ^ (l - b) * (Nat.choose l b : ℝ)) *
              (u : ℝ) ^ k / modulus) - (z : ℝ)| ≤
            ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r) * N ^ (-(8 : ℝ)) *
              originalPowerRowRadius Group order N modulus coord := by
      intro l hl b hb
      have hlIcc := Finset.mem_Icc.mp hl
      have hlj : j + l ≤ s := hljOfMem l hl
      have hbLe : b ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hkj : k ≤ j := hkBounds.2
      have hkb : k + b ≤ j + l := Nat.add_le_add hkj hbLe
      let row' := shiftedPowerRow row l hlj
      have hrow'J : originalPowerRowJ row' = j + l := shiftedPowerRow_j row l hlj
      let kIdx : Fin (originalPowerRowJ row') := ⟨k + b - 1, by
        rw [hrow'J]
        have : 1 ≤ k := hkBounds.1
        omega⟩
      let coord' : OriginalPowerRowCoordinate Group order := ⟨row', kIdx⟩
      have hcoord'K : originalPowerCoordinateK coord' = k + b := by
        dsimp only [coord', originalPowerCoordinateK, kIdx]
        have : 1 ≤ k := hkBounds.1
        omega
      have hSupp := originalPowerRowWeight_support order c scale hNpos hmod multiplier
        (center : ℝ) omega u hSupport coord'
      have hNoTarg : ¬ (originalPowerRowH coord'.1 = 0 ∧ originalPowerRowJ coord'.1 = 1 ∧
          originalPowerCoordinateK coord' = 1) := by
        have hJ2 : 2 ≤ originalPowerRowJ coord'.1 := by
          change 2 ≤ originalPowerRowJ row'
          rw [hrow'J]
          have : 1 ≤ j := hjBounds.2.1
          have : 1 ≤ l := hlIcc.1
          omega
        omega
      simp only [if_neg hNoTarg, sub_zero] at hSupp
      obtain ⟨z, hz⟩ := hSupp
      have hcoord'J : originalPowerRowJ coord'.1 = j + l := hrow'J
      rw [hcoord'K, hcoord'J] at hz
      dsimp only [coord'] at hz
      let mInt : ℤ := ((Nat.choose (j + l) j : ℕ) : ℤ) * ((Nat.choose l b : ℕ) : ℤ) *
        x ^ (l - b) * t ^ b
      refine ⟨mInt * z, ?_⟩
      have hErrId :
          ((Nat.choose (j + l) j : ℝ) *
              originalPowerRowCoefficient order c scale multiplier (center : ℝ) row' *
              (((u : ℝ) * (t : ℝ)) ^ b * (x : ℝ) ^ (l - b) * (Nat.choose l b : ℝ)) *
              (u : ℝ) ^ k / modulus) - ((mInt * z : ℤ) : ℝ) =
            (mInt : ℝ) * (originalPowerRowCoefficient order c scale multiplier (center : ℝ) row' *
              (u : ℝ) ^ (k + b) - modulus * (z : ℝ)) / modulus := by
        have hupow : (u : ℝ) ^ (k + b) = (u : ℝ) ^ k * (u : ℝ) ^ b := pow_add (u : ℝ) k b
        dsimp only [mInt]
        push_cast
        rw [hupow, mul_pow]
        field_simp [hmod.ne']
      rw [hErrId, abs_div, abs_mul, abs_of_pos hmod]
      have hChoose1 : (Nat.choose (j + l) j : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
        have hsum : Nat.choose (j + l) j ≤ ∑ m ∈ Finset.range (j + l + 1), Nat.choose (j + l) m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega : j < j + l + 1))
        rw [Nat.sum_range_choose] at hsum
        have hle : j + l ≤ 2 * r := by omega
        have hpow : (2 : ℕ) ^ (j + l) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) hle
        exact_mod_cast hsum.trans hpow
      have hChoose2 : (Nat.choose l b : ℝ) ≤ (2 : ℝ) ^ r := by
        have hsum : Nat.choose l b ≤ ∑ m ∈ Finset.range (l + 1), Nat.choose l m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega : b < l + 1))
        rw [Nat.sum_range_choose] at hsum
        have hle : l ≤ r := by omega
        have hpow : (2 : ℕ) ^ l ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hle
        exact_mod_cast hsum.trans hpow
      have hXpow : |(x : ℝ) ^ (l - b)| ≤ N ^ (2 * (l - b) : ℕ) := by
        rw [abs_pow]
        calc |(x : ℝ)| ^ (l - b) ≤ (N ^ 2) ^ (l - b) := pow_le_pow_left₀ (abs_nonneg _) hx _
          _ = N ^ (2 * (l - b)) := by rw [← pow_mul]
      have hTpow : |(t : ℝ) ^ b| ≤ N ^ (2 * b : ℕ) := by
        rw [abs_pow]
        calc |(t : ℝ)| ^ b ≤ (N ^ 2) ^ b := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = N ^ (2 * b) := by rw [← pow_mul]
      have hmAbs : |(mInt : ℝ)| ≤ (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r * N ^ ((2 * l : ℕ) : ℝ) := by
        have hmCast : (mInt : ℝ) =
            (Nat.choose (j + l) j : ℝ) * (Nat.choose l b : ℝ) *
              (x : ℝ) ^ (l - b) * (t : ℝ) ^ b := by
          dsimp only [mInt]; push_cast; rfl
        rw [hmCast, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        calc (Nat.choose (j + l) j : ℝ) * (Nat.choose l b : ℝ) * |(x : ℝ) ^ (l - b)| * |(t : ℝ) ^ b|
            ≤ (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r * N ^ (2 * (l - b)) * N ^ (2 * b) := by
              gcongr
          _ = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r * N ^ (2 * (l - b) + 2 * b) := by
              rw [mul_assoc ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r), ← pow_add N]
          _ = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r * N ^ ((2 * l : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              have hexp : 2 * (l - b) + 2 * b = 2 * l := by omega
              rw [hexp]
      have hNexp : N ^ ((2 * l : ℕ) : ℝ) * N ^ (-((10 * (j + l) : ℕ) : ℝ)) ≤
          N ^ (-(8 : ℝ)) * N ^ (-((10 * j : ℕ) : ℝ)) := by
        have h1 : N ^ ((2 * l : ℕ) : ℝ) * N ^ (-((10 * (j + l) : ℕ) : ℝ)) =
            N ^ (-((8 * l : ℕ) : ℝ)) * N ^ (-((10 * j : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1
          push_cast
          ring
        rw [h1]
        have hle8 : -((8 * l : ℕ) : ℝ) ≤ -(8 : ℝ) := by
          have : 1 ≤ l := hlIcc.1
          have : (8 : ℝ) ≤ ((8 * l : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 8 * l)
          linarith
        have hpowle : N ^ (-((8 * l : ℕ) : ℝ)) ≤ N ^ (-(8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hle8
        exact mul_le_mul_of_nonneg_right hpowle (Real.rpow_nonneg hNpos.le _)
      calc |(mInt : ℝ)| * |originalPowerRowCoefficient order c scale multiplier (center : ℝ) row' *
              (u : ℝ) ^ (k + b) - modulus * (z : ℝ)| / modulus
          ≤ ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r * N ^ ((2 * l : ℕ) : ℝ)) *
              N ^ (-((10 * (j + l) : ℕ) : ℝ)) / modulus := by gcongr
        _ = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r *
              (N ^ ((2 * l : ℕ) : ℝ) * N ^ (-((10 * (j + l) : ℕ) : ℝ))) / modulus := by ring
        _ ≤ (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r *
              (N ^ (-(8 : ℝ)) * N ^ (-((10 * j : ℕ) : ℝ))) / modulus := by gcongr
        _ = ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r) * N ^ (-(8 : ℝ)) *
              originalPowerRowRadius Group order N modulus coord := by
            dsimp only [originalPowerRowRadius]
            change _ = ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r) * N ^ (-(8 : ℝ)) *
              (N ^ (-((10 * j : ℕ) : ℝ)) / modulus)
            ring
    choose zFun hzFun using hPairTerm
    let Ztot : ℤ := ∑ l ∈ (Finset.Icc 1 M).attach,
      ∑ b ∈ Finset.range (l.1 + 1), if hb : b ∈ Finset.range (l.1 + 1) then zFun l.1 l.2 b hb else 0
    refine ⟨Ztot, ?_⟩
    let pairTerm (l : {x // x ∈ Finset.Icc 1 M}) (b : {y // y ∈ Finset.range (l.1 + 1)}) : ℝ :=
      ((Nat.choose (j + l.1) j : ℝ) *
          originalPowerRowCoefficient order c scale multiplier (center : ℝ)
            (shiftedPowerRow row l.1 (hljOfMem l.1 l.2)) *
          (((u : ℝ) * (t : ℝ)) ^ b.1 * (x : ℝ) ^ (l.1 - b.1) * (Nat.choose l.1 b.1 : ℝ)) *
          (u : ℝ) ^ k / modulus) - ((zFun l.1 l.2 b.1 b.2 : ℤ) : ℝ)
    have hRewrite :
        mainSum * (u : ℝ) ^ k / modulus - (Ztot : ℝ) =
          ∑ l ∈ (Finset.Icc 1 M).attach, ∑ b ∈ (Finset.range (l.1 + 1)).attach, pairTerm l b := by
      have hmainExp : mainSum * (u : ℝ) ^ k / modulus =
          ∑ l ∈ (Finset.Icc 1 M).attach, ∑ b ∈ (Finset.range (l.1 + 1)).attach,
            ((Nat.choose (j + l.1) j : ℝ) *
              originalPowerRowCoefficient order c scale multiplier (center : ℝ)
                (shiftedPowerRow row l.1 (hljOfMem l.1 l.2)) *
              (((u : ℝ) * (t : ℝ)) ^ b.1 * (x : ℝ) ^ (l.1 - b.1) * (Nat.choose l.1 b.1 : ℝ)) *
              (u : ℝ) ^ k / modulus) := by
        dsimp only [mainSum]
        rw [Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        rw [hWcast, add_comm (x : ℝ) ((u : ℝ) * (t : ℝ)), add_pow,
          ← Finset.sum_attach (Finset.range (l.1 + 1))]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      have hZcast : (Ztot : ℝ) = ∑ l ∈ (Finset.Icc 1 M).attach,
          ∑ b ∈ (Finset.range (l.1 + 1)).attach, ((zFun l.1 l.2 b.1 b.2 : ℤ) : ℝ) := by
        dsimp only [Ztot]
        push_cast
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_attach (Finset.range (l.1 + 1))]
        apply Finset.sum_congr rfl
        intro b _
        simp [b.2]
      rw [hmainExp, hZcast, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_sub_distrib]
    rw [hRewrite]
    let singleTerm : ℝ := ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r) * N ^ (-(8 : ℝ)) *
      originalPowerRowRadius Group order N modulus coord
    have hNonnegTerm : 0 ≤ singleTerm := by
      have := (originalPowerRowRadius_pos order hNpos hmod coord).le
      dsimp only [singleTerm]
      positivity
    calc
      |∑ l ∈ (Finset.Icc 1 M).attach, ∑ b ∈ (Finset.range (l.1 + 1)).attach, pairTerm l b|
        ≤ ∑ l ∈ (Finset.Icc 1 M).attach, |∑ b ∈ (Finset.range (l.1 + 1)).attach, pairTerm l b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ (Finset.Icc 1 M).attach, ∑ b ∈ (Finset.range (l.1 + 1)).attach, |pairTerm l b| := by
          apply Finset.sum_le_sum
          intro l _
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ (Finset.Icc 1 M).attach, ∑ _b ∈ (Finset.range (l.1 + 1)).attach, singleTerm := by
          apply Finset.sum_le_sum
          intro l _
          apply Finset.sum_le_sum
          intro b _
          exact hzFun l.1 l.2 b.1 b.2
      _ ≤ ((r : ℝ) * ((r : ℝ) + 1)) * singleTerm := by
          have hcardM : ((Finset.Icc 1 M).attach.card : ℝ) ≤ r := by
            rw [Finset.card_attach, Nat.card_Icc]
            exact_mod_cast (by dsimp only [M]; omega : M + 1 - 1 ≤ r)
          calc ∑ l ∈ (Finset.Icc 1 M).attach, ∑ _b ∈ (Finset.range (l.1 + 1)).attach, singleTerm
              = ∑ l ∈ (Finset.Icc 1 M).attach, ((l.1 + 1 : ℕ) : ℝ) * singleTerm := by
                apply Finset.sum_congr rfl
                intro l _
                simp only [Finset.sum_const, Finset.card_attach, Finset.card_range, nsmul_eq_mul]
            _ ≤ ∑ _l ∈ (Finset.Icc 1 M).attach, ((r : ℝ) + 1) * singleTerm := by
                apply Finset.sum_le_sum
                intro l _
                have hl := (Finset.mem_Icc.mp l.2).2
                have hle : ((l.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
                  exact_mod_cast (by dsimp only [M] at hl; omega : l.1 + 1 ≤ r + 1)
                exact mul_le_mul_of_nonneg_right hle hNonnegTerm
            _ = ((Finset.Icc 1 M).attach.card : ℝ) * (((r : ℝ) + 1) * singleTerm) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (r : ℝ) * (((r : ℝ) + 1) * singleTerm) :=
                mul_le_mul_of_nonneg_right hcardM (mul_nonneg (by positivity) hNonnegTerm)
            _ = ((r : ℝ) * ((r : ℝ) + 1)) * singleTerm := by ring
      _ = cMain * N ^ (-(8 : ℝ)) * originalPowerRowRadius Group order N modulus coord := by
          dsimp only [cMain, singleTerm]
          ring
  have hRemTerm : |remCoeff * (u : ℝ) ^ k / modulus| ≤
      (1 / 2 : ℝ) * N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord := by
    let g := originalPowerRowGroup row
    let ellG := normalizedPowerMultiplier X Y (multiplier g)
    have hellPos : 0 < ellG := normalizedPowerMultiplier_pos hXpos hYpos (hm g).1
    have hEllBox := rpow_quarter_box (hm g).2.1 (hm g).2.2 (c - (originalPowerRowH row : ℝ))
    have hMultY : (multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
        Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ)) =
        ellG ^ (c - (originalPowerRowH row : ℝ)) *
          Y ^ ((c - (originalPowerRowH row : ℝ)) * rho - ((s + 1 : ℕ) : ℝ)) := by
      have hmul : ellG * X = multiplier g * Y := normalizedPowerMultiplier_mul_scale hXpos.ne'
      have hsplit : Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ)) =
          Y ^ (c - (originalPowerRowH row : ℝ)) * Y ^ (-((s + 1 : ℕ) : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hYpos]
      have hXexp : X ^ (c - (originalPowerRowH row : ℝ)) =
          Y ^ ((c - (originalPowerRowH row : ℝ)) * rho) := by
        rw [hX, ← Real.rpow_mul hYpos.le]
        congr 1
        ring
      calc (multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
            Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ))
          = ((multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
              Y ^ (c - (originalPowerRowH row : ℝ))) * Y ^ (-((s + 1 : ℕ) : ℝ)) := by
            rw [hsplit]; ring
        _ = (multiplier g * Y) ^ (c - (originalPowerRowH row : ℝ)) * Y ^ (-((s + 1 : ℕ) : ℝ)) := by
            rw [← Real.mul_rpow (hm g).1.le hYpos.le]
        _ = (ellG * X) ^ (c - (originalPowerRowH row : ℝ)) * Y ^ (-((s + 1 : ℕ) : ℝ)) := by
            rw [hmul]
        _ = ellG ^ (c - (originalPowerRowH row : ℝ)) *
              (X ^ (c - (originalPowerRowH row : ℝ)) * Y ^ (-((s + 1 : ℕ) : ℝ))) := by
            rw [Real.mul_rpow hellPos.le hXpos.le]; ring
        _ = ellG ^ (c - (originalPowerRowH row : ℝ)) *
              Y ^ ((c - (originalPowerRowH row : ℝ)) * rho - ((s + 1 : ℕ) : ℝ)) := by
            rw [hXexp, ← Real.rpow_add hYpos]
            congr 2
    have hYnegV : Y ^ ((c - (originalPowerRowH row : ℝ)) * rho - ((s + 1 : ℕ) : ℝ)) ≤ Y ^ (-v) := by
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have hr' := hRho hFin
      change (c - (originalPowerRowH row : ℝ)) * rho - (s : ℝ) ≤ 1 - v at hr'
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
    have hWpow : |w| ^ (M + 1) * |(u : ℝ)| ^ k ≤ Y ^ (3 * ((r + 1 : ℕ) : ℝ) * tau) := by
      have h1 : |w| ^ (M + 1) ≤ (Y ^ (3 * tau)) ^ (M + 1) :=
        pow_le_pow_left₀ (abs_nonneg w) hw _
      have h2 : |(u : ℝ)| ^ k ≤ (Y ^ (2 * tau)) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) hu _
      have hExp : ((M + 1 : ℕ) : ℝ) * (3 * tau) + (k : ℝ) * (2 * tau) ≤
          3 * ((r + 1 : ℕ) : ℝ) * tau := by
        have hk1 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkBounds.2
        have hj1 : ((M + 1 : ℕ) : ℝ) + (j : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
          have : M + 1 + j ≤ r + 1 := by dsimp only [M]; omega
          exact_mod_cast this
        nlinarith [htau]
      calc |w| ^ (M + 1) * |(u : ℝ)| ^ k
          ≤ (Y ^ (3 * tau)) ^ (M + 1) * (Y ^ (2 * tau)) ^ k := mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ = Y ^ (((M + 1 : ℕ) : ℝ) * (3 * tau) + (k : ℝ) * (2 * tau)) := by
            rw [← Real.rpow_natCast (Y ^ (3 * tau)), ← Real.rpow_natCast (Y ^ (2 * tau)),
              ← Real.rpow_mul hYpos.le, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
            congr 1
            ring
        _ ≤ Y ^ (3 * ((r + 1 : ℕ) : ℝ) * tau) :=
            Real.rpow_le_rpow_of_exponent_le hY1 hExp
    have hSingleRem :
        scale * |powerBinomial c (originalPowerRowH row) * powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
          taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
          quarterPowerUpper (c - (originalPowerRowH row : ℝ)) ≤ cRem := by
      have hmemH : hFin ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ _
      have hmemJ : j ∈ Finset.Icc 1 (order hFin) := Finset.mem_Icc.mpr ⟨hjBounds.2.1, hjBounds.2.2⟩
      let remTerm (h0 : Fin (d + 1)) (j0 : ℕ) : ℝ :=
        scale * |powerBinomial c h0.val * powerBinomial (c - (h0.val : ℝ)) j0| *
          taylorRemainderConstant (c - (h0.val : ℝ) - (j0 : ℝ)) (order h0 - j0) *
          quarterPowerUpper (c - (h0.val : ℝ))
      have hRemNonneg : ∀ (h0 : Fin (d + 1)) (j0 : ℕ), 0 ≤ remTerm h0 j0 := fun h0 j0 => by
        have hq := (quarterPowerUpper_pos (c - (h0.val : ℝ))).le
        have ht := taylorRemainderConstant_nonneg (c - (h0.val : ℝ) - (j0 : ℝ)) (order h0 - j0)
        dsimp only [remTerm]
        positivity
      have hSumNonneg : ∀ h0 ∈ (Finset.univ : Finset (Fin (d + 1))),
          0 ≤ ∑ j0 ∈ Finset.Icc 1 (order h0), remTerm h0 j0 := fun h0 _ =>
        Finset.sum_nonneg (fun j0 _ => hRemNonneg h0 j0)
      have hTermLeJ : remTerm hFin j ≤ ∑ j0 ∈ Finset.Icc 1 (order hFin), remTerm hFin j0 :=
        Finset.single_le_sum (fun j0 _ => hRemNonneg hFin j0) hmemJ
      have hTermLeH : (∑ j0 ∈ Finset.Icc 1 (order hFin), remTerm hFin j0) ≤
          ∑ h0 : Fin (d + 1), ∑ j0 ∈ Finset.Icc 1 (order h0), remTerm h0 j0 :=
        Finset.single_le_sum hSumNonneg hmemH
      have hcomb : remTerm hFin j ≤
          ∑ h0 : Fin (d + 1), ∑ j0 ∈ Finset.Icc 1 (order h0), remTerm h0 j0 :=
        hTermLeJ.trans hTermLeH
      have hAddOne : (∑ h0 : Fin (d + 1), ∑ j0 ∈ Finset.Icc 1 (order h0), remTerm h0 j0) ≤ cRem := by
        change _ ≤ 1 + ∑ h0 : Fin (d + 1), ∑ j0 ∈ Finset.Icc 1 (order h0), remTerm h0 j0
        linarith
      exact hcomb.trans hAddOne
    have hRadiusInv : N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord =
        Y ^ (-(((10 * j + 3 : ℕ) : ℝ) * zeta)) / modulus := by
      dsimp only [originalPowerRowRadius, N]
      change (Y ^ zeta) ^ (-(3 : ℝ)) * ((Y ^ zeta) ^ (-((10 * j : ℕ) : ℝ)) / modulus) = _
      rw [← Real.rpow_mul hYpos.le, ← Real.rpow_mul hYpos.le]
      calc (Y ^ (zeta * -(3 : ℝ))) * (Y ^ (zeta * -((10 * j : ℕ) : ℝ)) / modulus)
          = (Y ^ (zeta * -(3 : ℝ)) * Y ^ (zeta * -((10 * j : ℕ) : ℝ))) / modulus := by ring
        _ = Y ^ (zeta * -(3 : ℝ) + zeta * -((10 * j : ℕ) : ℝ)) / modulus := by
            rw [← Real.rpow_add hYpos]
        _ = Y ^ (-(((10 * j + 3 : ℕ) : ℝ) * zeta)) / modulus := by
            congr 2; push_cast; ring
    have hExpCompare : -v + 3 * ((r + 1 : ℕ) : ℝ) * tau ≤
        remExp + (-(((10 * j + 3 : ℕ) : ℝ) * zeta)) := by
      dsimp only [remExp]
      have h10r : ((10 * j + 3 : ℕ) : ℝ) * zeta ≤ ((10 * r + 3 : ℕ) : ℝ) * zeta := by
        have hle : ((10 * j + 3 : ℕ) : ℝ) ≤ ((10 * r + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 10 * j + 3 ≤ 10 * r + 3)
        exact mul_le_mul_of_nonneg_right hle hzeta.le
      linarith
    have hYPowBound :
        Y ^ (-v) * Y ^ (3 * ((r + 1 : ℕ) : ℝ) * tau) ≤
          Y ^ remExp * Y ^ (-(((10 * j + 3 : ℕ) : ℝ) * zeta)) := by
      rw [← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
      exact Real.rpow_le_rpow_of_exponent_le hY1 hExpCompare
    have hcRemPos : 0 ≤ cRem := by
      have hq := (quarterPowerUpper_pos (c - (originalPowerRowH row : ℝ))).le
      have ht := taylorRemainderConstant_nonneg (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j)
      have hnn : 0 ≤ scale * |powerBinomial c (originalPowerRowH row) *
            powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
          taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
          quarterPowerUpper (c - (originalPowerRowH row : ℝ)) := by positivity
      exact hnn.trans hSingleRem
    rw [abs_div, abs_mul, abs_of_pos hmod, abs_pow]
    calc |remCoeff| * |(u : ℝ)| ^ k / modulus
        ≤ (scale * |powerBinomial c (originalPowerRowH row) *
              powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
            taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
            (multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
            Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ)) * |w| ^ (M + 1)) *
            |(u : ℝ)| ^ k / modulus := by
          have hremAbs : |remCoeff| ≤
              scale * |powerBinomial c (originalPowerRowH row) *
                  powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
                taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
                (multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
                Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ)) * |w| ^ (M + 1) := by
            simpa only [abs_of_pos hscale] using hShiftBound
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hremAbs (pow_nonneg (abs_nonneg _) _)) hmod.le
      _ = (scale * |powerBinomial c (originalPowerRowH row) *
              powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
            taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
            ellG ^ (c - (originalPowerRowH row : ℝ))) *
            (Y ^ ((c - (originalPowerRowH row : ℝ)) * rho - ((s + 1 : ℕ) : ℝ)) *
              (|w| ^ (M + 1) * |(u : ℝ)| ^ k)) / modulus := by
          calc (scale * |powerBinomial c (originalPowerRowH row) *
                  powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
                taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
                (multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
                Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ)) * |w| ^ (M + 1)) *
                |(u : ℝ)| ^ k / modulus
              = (scale * |powerBinomial c (originalPowerRowH row) *
                  powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
                taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j)) *
                ((multiplier g) ^ (c - (originalPowerRowH row : ℝ)) *
                  Y ^ (c - (originalPowerRowH row : ℝ) - ((s + 1 : ℕ) : ℝ))) *
                (|w| ^ (M + 1) * |(u : ℝ)| ^ k) / modulus := by ring
            _ = (scale * |powerBinomial c (originalPowerRowH row) *
                  powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
                taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j)) *
                (ellG ^ (c - (originalPowerRowH row : ℝ)) *
                  Y ^ ((c - (originalPowerRowH row : ℝ)) * rho - ((s + 1 : ℕ) : ℝ))) *
                (|w| ^ (M + 1) * |(u : ℝ)| ^ k) / modulus := by rw [hMultY]
            _ = _ := by ring
      _ ≤ cRem * (Y ^ (-v) * Y ^ (3 * ((r + 1 : ℕ) : ℝ) * tau)) / modulus := by
          have hEllLe : ellG ^ (c - (originalPowerRowH row : ℝ)) ≤
              quarterPowerUpper (c - (originalPowerRowH row : ℝ)) := hEllBox.2
          have hC1 : scale * |powerBinomial c (originalPowerRowH row) *
                powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
              taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
              ellG ^ (c - (originalPowerRowH row : ℝ)) ≤ cRem := by
            have hNonneg : 0 ≤ scale * |powerBinomial c (originalPowerRowH row) *
                powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
                taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) := by
              have := taylorRemainderConstant_nonneg (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j)
              positivity
            exact (mul_le_mul_of_nonneg_left hEllLe hNonneg).trans hSingleRem
          have hC2 : Y ^ ((c - (originalPowerRowH row : ℝ)) * rho - ((s + 1 : ℕ) : ℝ)) *
              (|w| ^ (M + 1) * |(u : ℝ)| ^ k) ≤ Y ^ (-v) * Y ^ (3 * ((r + 1 : ℕ) : ℝ) * tau) :=
            mul_le_mul hYnegV hWpow (by positivity) (by positivity)
          have hC1n : 0 ≤ scale * |powerBinomial c (originalPowerRowH row) *
                powerBinomial (c - (originalPowerRowH row : ℝ)) j| *
              taylorRemainderConstant (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j) *
              ellG ^ (c - (originalPowerRowH row : ℝ)) := by
            have := taylorRemainderConstant_nonneg (c - (originalPowerRowH row : ℝ) - (j : ℝ)) (order hFin - j)
            positivity
          exact div_le_div_of_nonneg_right (mul_le_mul hC1 hC2 (by positivity) hcRemPos) hmod.le
      _ ≤ cRem * (Y ^ remExp * Y ^ (-(((10 * j + 3 : ℕ) : ℝ) * zeta))) / modulus := by
          gcongr
      _ = (cRem * Y ^ remExp) * (Y ^ (-(((10 * j + 3 : ℕ) : ℝ) * zeta)) / modulus) := by ring
      _ ≤ (1 / 2 : ℝ) * (N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord) := by
          rw [hRadiusInv]
          exact mul_le_mul_of_nonneg_right hRemBound (by positivity)
      _ = (1 / 2 : ℝ) * N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord := by ring
  obtain ⟨Ztot, hZtot⟩ := hMainTerms
  rw [hSplit, ← circleNorm_sub_int _ Ztot]
  have hSubInt : mainSum * (u : ℝ) ^ k / modulus + remCoeff * (u : ℝ) ^ k / modulus - (Ztot : ℝ) =
      (mainSum * (u : ℝ) ^ k / modulus - (Ztot : ℝ)) + remCoeff * (u : ℝ) ^ k / modulus := by ring
  rw [hSubInt]
  calc circleNorm ((mainSum * (u : ℝ) ^ k / modulus - (Ztot : ℝ)) + remCoeff * (u : ℝ) ^ k / modulus)
      ≤ circleNorm (mainSum * (u : ℝ) ^ k / modulus - (Ztot : ℝ)) +
          circleNorm (remCoeff * (u : ℝ) ^ k / modulus) := circleNorm_add_le _ _
    _ ≤ |mainSum * (u : ℝ) ^ k / modulus - (Ztot : ℝ)| + |remCoeff * (u : ℝ) ^ k / modulus| :=
        add_le_add (circleNorm_le_abs _) (circleNorm_le_abs _)
    _ ≤ cMain * N ^ (-(8 : ℝ)) * originalPowerRowRadius Group order N modulus coord +
          (1 / 2 : ℝ) * N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord :=
        add_le_add hZtot hRemTerm
    _ ≤ (1 / 2 : ℝ) * N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord +
          (1 / 2 : ℝ) * N ^ (-(3 : ℝ)) * originalPowerRowRadius Group order N modulus coord := by
        have hrPos := (originalPowerRowRadius_pos order hNpos hmod coord).le
        have hMainN : cMain * N ^ (-(8 : ℝ)) ≤ (1 / 2 : ℝ) * N ^ (-(3 : ℝ)) := hMainBound
        exact add_le_add (mul_le_mul_of_nonneg_right hMainN hrPos) le_rfl
    _ = (1 * (Y ^ zeta) ^ (-(3 : ℝ))) * originalPowerRowRadius Group order (Y ^ zeta) modulus coord := by
        dsimp only [N]; ring

/-- Paper: `b:sp-move`. Bidirectional coordinate movement on the union of the supports
of `originalPowerRowWeight` at `center` and `center + (x + u * t)`. -/
theorem eventually_originalPowerRow_coordinate_movement {Group : Type*} [Fintype Group]
    {d r : ℕ} (order : Fin (d + 1) → ℕ) (horder : ∀ h, order h ≤ r) (hr : 1 ≤ r)
    {c scale v tau zeta : ℝ} (hc : 1 < c) (hscale : 0 < scale) (hv : 0 < v)
    (htau : 0 < tau) (hzeta : 0 < zeta)
    (hmargin : 3 * ((r + 1 : ℕ) : ℝ) * tau + ((10 * r + 3 : ℕ) : ℝ) * zeta < v) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho modulus : ℝ) (multiplier omega : Group → ℝ) (center x t u : ℤ),
      X = Y ^ rho →
      0 < modulus →
      (∀ g, 0 < multiplier g ∧
        1 / 4 ≤ normalizedPowerMultiplier X Y (multiplier g) ∧
        normalizedPowerMultiplier X Y (multiplier g) ≤ 4) →
      (∀ h : Fin (d + 1), (c - (h.val : ℝ)) * rho - (order h : ℝ) ≤ 1 - v) →
      (Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 3 * Y) →
      (Y ≤ ((center + (x + u * t) : ℤ) : ℝ) ∧ ((center + (x + u * t) : ℤ) : ℝ) ≤ 3 * Y) →
      |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      |(u : ℝ)| ≤ Y ^ (2 * tau) →
      |((x + u * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
      (originalPowerRowWeight order c scale (Y ^ zeta) modulus multiplier (center : ℝ) omega u ≠ 0 ∨
        originalPowerRowWeight order c scale (Y ^ zeta) modulus multiplier
          ((center + (x + u * t) : ℤ) : ℝ) omega u ≠ 0) →
      ∀ coord : OriginalPowerRowCoordinate Group order,
        ‖(originalPowerRowCoordinates Group order).coordinate
            (originalPowerRowValue order c scale modulus multiplier ((center + (x + u * t) : ℤ) : ℝ))
            (originalPowerRowTarget order modulus omega) u coord -
          (originalPowerRowCoordinates Group order).coordinate
            (originalPowerRowValue order c scale modulus multiplier (center : ℝ))
            (originalPowerRowTarget order modulus omega) u coord‖ ≤
          (1 * (Y ^ zeta) ^ (-(3 : ℝ))) * originalPowerRowRadius Group order (Y ^ zeta) modulus coord := by
  filter_upwards [eventually_coordinate_movement_forward (Group := Group)
      order horder hr hc hscale hv htau hzeta hmargin]
    with Y hFwd
  intro X rho modulus multiplier omega center x t u hX hmod hm hRho hCenter hShifted
    hx ht hu hw hSupport coord
  rcases hSupport with h1 | h2
  · exact hFwd X rho modulus multiplier omega center x t u hX hmod hm hRho hCenter hShifted
      hx ht hu hw h1 coord
  · have hxNeg : |((-x : ℤ) : ℝ)| ≤ (Y ^ zeta) ^ 2 := by simpa only [Int.cast_neg, abs_neg] using hx
    have htNeg : |((-t : ℤ) : ℝ)| ≤ (Y ^ zeta) ^ 2 := by simpa only [Int.cast_neg, abs_neg] using ht
    have hShiftBack : (center + (x + u * t)) + (-x + u * (-t)) = center := by ring
    have hwNeg : |(((-x + u * (-t) : ℤ) : ℝ))| ≤ Y ^ (3 * tau) := by
      have : (-x + u * (-t) : ℤ) = -(x + u * t) := by ring
      rw [this]
      simpa only [Int.cast_neg, abs_neg] using hw
    have hCenterBack : Y ≤ (((center + (x + u * t)) + (-x + u * (-t)) : ℤ) : ℝ) ∧
        (((center + (x + u * t)) + (-x + u * (-t)) : ℤ) : ℝ) ≤ 3 * Y := by
      simpa only [hShiftBack] using hCenter
    have hRev := hFwd X rho modulus multiplier omega (center + (x + u * t)) (-x) (-t) u
      hX hmod hm hRho hShifted hCenterBack hxNeg htNeg hu hwNeg h2 coord
    rw [hShiftBack] at hRev
    simpa only [norm_sub_rev] using hRev

end GelfondSarnak.PowerTransfer
