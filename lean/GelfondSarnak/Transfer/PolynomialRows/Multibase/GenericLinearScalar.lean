module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarParameters

@[expose] public section

/-! The linear scalar count with arbitrary positive decay and saving
exponents, retaining the original interval and all coefficient uniformity. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters TestGeometry

/-- Paper: b:sp-scalar.
The degree-one scalar phase has the full uniform Fourier saving on every
allowed Type-II multiplier interval, with arbitrary constant part. -/
theorem eventually_general_linear_scalar_fourier {omega alpha lengthPower : ℝ}
    (homega : 0 < omega) (hupper : 100 * omega < 2 * alpha)
    (hlength : 1 + 200 * omega < lengthPower) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ lengthPower ≤ L →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * alpha)) →
      ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ N ^ (100 * omega) →
      ‖intervalMean A L (fun y => e ((z : ℝ) * (a * (y : ℝ) + c)))‖ ≤
        N ^ (-(200 * omega)) := by
  have hmargin : 100 * omega - 2 * alpha < 0 := by linarith
  have hlengthmargin : 1 - lengthPower < -(200 * omega) := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 2 hmargin,
    eventually_const_mul_rpow_le (1 / 2) hlengthmargin]
    with N hN hcoefficient hbudget
  intro L A a c hL haLow haHigh z hz hzHeight
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hLpos : 0 < L := by
    have hh := (Real.rpow_pos_of_pos hNpos lengthPower).trans_le hL
    exact_mod_cast hh
  have hzOne : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hh : 1 ≤ z.natAbs := by omega
    have hhReal : (1 : ℝ) ≤ z.natAbs := by exact_mod_cast hh
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hhReal
  have hprodHigh : |(z : ℝ) * a| ≤ N ^ (100 * omega - 2 * alpha) := by
    rw [abs_mul]
    calc
      _ ≤ N ^ (100 * omega) * N ^ (-(2 * alpha)) :=
        mul_le_mul hzHeight haHigh (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)
      _ = _ := by rw [← Real.rpow_add hNpos]; rfl
  have hhalf : |(z : ℝ) * a| ≤ 1 / 2 := by
    simp only [Real.rpow_zero] at hcoefficient
    linarith
  have hgap : N ^ (-1 : ℝ) ≤ circleNorm ((z : ℝ) * a) := by
    rw [circleNorm_eq_abs_of_abs_le_half hhalf, abs_mul]
    exact haLow.trans (le_mul_of_one_le_left (abs_nonneg _) hzOne)
  have hgeo := norm_intervalMean_linear_le_of_lower hLpos A ((z : ℝ) * a) ((z : ℝ) * c)
    (N ^ (-1 : ℝ)) (Real.rpow_pos_of_pos hNpos _) hgap
  have heq : (fun y : ℤ => e ((z : ℝ) * a * (y : ℝ) + (z : ℝ) * c)) =
      (fun y : ℤ => e ((z : ℝ) * (a * (y : ℝ) + c))) := by
    funext y
    congr 1
    ring
  rw [heq] at hgeo
  apply hgeo.trans
  calc
    _ ≤ 1 / (2 * N ^ lengthPower * N ^ (-1 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity))
    _ = (1 / 2 : ℝ) * N ^ (1 - lengthPower) := by
      rw [mul_assoc, ← Real.rpow_add hNpos]
      rw [show (1 : ℝ) - lengthPower = -(lengthPower + -1) by ring,
        Real.rpow_neg hNpos.le]
      ring
    _ ≤ _ := hbudget

/-- Paper: b:sp-scalar.
The degree-one scalar alternative loses at most `7 N^(-50ω)` of the
original Type-II multiplier interval, with all constants uniform. -/
theorem eventually_general_linear_scalar_count {omega alpha lengthPower : ℝ}
    (homega : 0 < omega) (hupper : 100 * omega < 2 * alpha)
    (hlength : 1 + 200 * omega < lengthPower) (hsmall : 50 * omega ≤ 1 / 2) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ lengthPower ≤ L →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * alpha)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + p.val : ℤ) : ℝ)) + c) < N ^ (-2 : ℝ))).card : ℝ) / L ≤
          7 * N ^ (-(50 * omega)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_general_linear_scalar_fourier homega hupper hlength,
    eventually_floor_rpow_bounds (show 0 < 100 * omega by positivity)]
    with N hN hfourier hcutoff
  intro L A a c hL haLow haHigh
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hLpos : 0 < L := by
    have hh := (Real.rpow_pos_of_pos hNpos lengthPower).trans_le hL
    exact_mod_cast hh
  letI : NeZero L := ⟨hLpos.ne'⟩
  have hmodes : ∀ z : ℤ, z ≠ 0 → |z| < (⌊N ^ (100 * omega)⌋₊ : ℤ) →
      ‖(FiniteLaw.uniform (Fin L)).complex
        (fun p => e ((z : ℝ) * (a * (((A + p.val : ℤ) : ℝ)) + c)))‖ ≤
          N ^ (-(200 * omega)) := by
    intro z hz hzcut
    rw [uniform_interval_complex hLpos A (fun y => e ((z : ℝ) * (a * (y : ℝ) + c)))]
    apply hfourier L A a c hL haLow haHigh z hz
    have hh : |(z : ℝ)| ≤ (⌊N ^ (100 * omega)⌋₊ : ℝ) := by exact_mod_cast hzcut.le
    exact hh.trans hcutoff.2.2
  have hcount := finite_small_arc_mass (FiniteLaw.uniform (Fin L))
    (fun p => a * (((A + p.val : ℤ) : ℝ)) + c) hcutoff.1
    (Real.rpow_nonneg hNpos.le (-(1 / 2 : ℝ)))
    (Real.rpow_nonneg hNpos.le (-(200 * omega))) hmodes
  have herror := upper_arc_error_bound hN (show 0 ≤ 10 * omega by positivity)
    (show 5 * (10 * omega) ≤ 1 / 2 by linarith)
    (F := ⌊N ^ (100 * omega)⌋₊)
    (by simpa only [show (10 : ℝ) * (10 * omega) = 100 * omega by ring] using hcutoff.2.1)
    (by simpa only [show (10 : ℝ) * (10 * omega) = 100 * omega by ring] using hcutoff.2.2)
  have hsmall : N ^ (-2 : ℝ) ≤ N ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hmono : (FiniteLaw.uniform (Fin L)).real (fun p =>
      if circleNorm (a * (((A + p.val : ℤ) : ℝ)) + c) < N ^ (-2 : ℝ) then 1 else 0) ≤
      (FiniteLaw.uniform (Fin L)).real (fun p =>
      if circleNorm (a * (((A + p.val : ℤ) : ℝ)) + c) < N ^ (-(1 / 2 : ℝ)) then 1 else 0) := by
    apply FiniteLaw.real_mono
    intro p
    by_cases hp : circleNorm (a * (((A + p.val : ℤ) : ℝ)) + c) < N ^ (-2 : ℝ)
    · simp only [if_pos hp, if_pos (hp.trans_le hsmall), le_refl]
    · simp only [if_neg hp]
      split_ifs <;> norm_num
  have hlast : (FiniteLaw.uniform (Fin L)).real (fun p =>
      if circleNorm (a * (((A + p.val : ℤ) : ℝ)) + c) < N ^ (-2 : ℝ) then 1 else 0) ≤
      7 * N ^ (-(50 * omega)) := by
    apply (hmono.trans hcount).trans
    convert herror using 1 <;> congr 2 <;> ring
  simpa only [uniform_event_card, Fintype.card_fin] using hlast

end
end GelfondSarnak.Transfer.PolynomialRows
