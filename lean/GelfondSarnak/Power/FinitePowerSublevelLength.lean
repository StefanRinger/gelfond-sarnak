import GelfondSarnak.Power.FinitePowerSublevelCells
import GelfondSarnak.Power.UniformInterpolationNodes
import GelfondSarnak.Parameters.Epsilon
import GelfondSarnak.Parameters.PowerBudgets

/-!
# Quantitative lengths of the actual finite-power sublevel intervals

The coefficient lower constant and the positive normalizing-power bound are
fixed before all amplitudes, levels and intervals. Actual small values on an
interval feed the proved Lagrange estimate. The one-term case is handled by
its constant coefficient polynomial. Thus no sublevel-length hypothesis is
introduced as an analytic input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical Polynomial Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- A fixed positive lower factor for every exposed coefficient, capped
by one and defined also for the empty auxiliary family. -/
def finitePowerCoefficientLower (c : ℝ) (s k : ℕ) : ℝ :=
  Parameters.positiveMinimum ((Finset.univ : Finset (Fin s)).toList.map
    (fun index => |fallingCoefficient (c - (index.val + 1 : ℕ)) k|))

/-- Paper: b:sp-analytic. Nonintegrality gives one strictly
positive coefficient factor before any original amplitudes are chosen. -/
theorem finitePowerCoefficientLower_pos {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s k : ℕ) :
    0 < finitePowerCoefficientLower c s k := by
  apply Parameters.positiveMinimum_pos
  intro value hvalue
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hvalue
  exact abs_pos.mpr (fallingCoefficient_ne_zero
    (nonintegral_sub_nat hc (index.val + 1)) k)

/-- Paper: b:sp-analytic. The fixed lower factor is below the
actual falling coefficient at every original index. -/
theorem finitePowerCoefficientLower_le {s : ℕ} (c : ℝ) (k : ℕ) (index : Fin s) :
    finitePowerCoefficientLower c s k ≤
      |fallingCoefficient (c - (index.val + 1 : ℕ)) k| := by
  apply Parameters.positiveMinimum_le
  exact List.mem_map.mpr ⟨index, by simp, rfl⟩

/-- Paper: b:sp-analytic. The real coefficient at its actual
reversed monomial retains a fixed proportion of the original amplitude. -/
theorem finitePowerPolynomial_coefficient_lower {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (index : Fin s) :
    finitePowerCoefficientLower c s k * |amplitude index| ≤
      |(finitePowerPolynomial c amplitude k).coeff (s - 1 - index.val)| := by
  rw [finitePowerPolynomial_coeff, abs_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right
    (finitePowerCoefficientLower_le c k index) (abs_nonneg (amplitude index))

/-- A fixed upper bound for the positive normalizing power on `[1,3]`. -/
def finitePowerNormalizationBound (c : ℝ) (s k : ℕ) : ℝ :=
  1 + max ((1 / 2 : ℝ) ^ ((k : ℝ) + s - c))
    ((4 : ℝ) ^ ((k : ℝ) + s - c))

/-- Paper: b:sp-analytic. The normalizing-power bound is positive
and depends only on the fixed exponent, number of terms and order. -/
theorem finitePowerNormalizationBound_pos (c : ℝ) (s k : ℕ) :
    0 < finitePowerNormalizationBound c s k := by
  have hmax : 0 ≤ max ((1 / 2 : ℝ) ^ ((k : ℝ) + s - c))
      ((4 : ℝ) ^ ((k : ℝ) + s - c)) :=
    le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  unfold finitePowerNormalizationBound
  linarith

/-- Paper: b:sp-analytic. The literal polynomializing factor
is uniformly bounded on the original normalized positive box. -/
theorem finitePower_normalizing_power_le (c : ℝ) (s k : ℕ) {x : ℝ}
    (hxlow : 1 ≤ x) (hxhigh : x ≤ 3) :
    x ^ ((k : ℝ) + s - c) ≤ finitePowerNormalizationBound c s k := by
  have h := rpow_in_box_bound (Y := 1) (x := x) (by norm_num : (0 : ℝ) < 1)
    (by linarith : (1 : ℝ) / 2 ≤ x) (by linarith : x ≤ 4 * (1 : ℝ))
    ((k : ℝ) + s - c)
  simp only [Real.one_rpow, mul_one] at h
  unfold finitePowerNormalizationBound
  linarith

/-- Paper: b:sp-analytic. Actual small values of the original
power derivative give small values of its exact coefficient polynomial. -/
theorem finitePowerPolynomial_eval_abs_bound {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) {x level : ℝ}
    (hxlow : 1 ≤ x) (hxhigh : x ≤ 3) (hlevel : 0 ≤ level)
    (hvalue : |finitePowerJet c amplitude 0 k x| ≤ level) :
    |(finitePowerPolynomial c amplitude k).eval x| ≤
      finitePowerNormalizationBound c s k * level := by
  have hx : 0 < x := zero_lt_one.trans_le hxlow
  have heq := finitePowerJet_polynomialization c amplitude 0 k
    (x := x) (by simpa only [add_zero] using hx)
  simp only [add_zero] at heq
  rw [← heq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  exact mul_le_mul (finitePower_normalizing_power_le c s k hxlow hxhigh) hvalue
    (abs_nonneg _) (finitePowerNormalizationBound_pos c s k).le

/-- The explicit coefficient-to-length constant for one derivative order. -/
def finitePowerIntervalConstant (c : ℝ) (s k : ℕ) : ℝ :=
  ((s : ℝ) * finitePowerNormalizationBound c s k *
    (4 * ((s - 1 : ℕ) : ℝ)) ^ (s - 1)) / finitePowerCoefficientLower c s k

/-- Paper: b:sp-analytic. The fixed interval constant is
positive for every nonempty actual family of nonintegral powers. -/
theorem finitePowerIntervalConstant_pos {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    0 < finitePowerIntervalConstant c s k := by
  have hfactor : 0 < (4 * ((s - 1 : ℕ) : ℝ)) ^ (s - 1) := by
    by_cases h : s = 1
    · simp [h]
    · apply pow_pos
      have : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - 1 by omega)
      positivity
  exact div_pos (mul_pos (mul_pos (by exact_mod_cast (show 0 < s by omega))
    (finitePowerNormalizationBound_pos c s k)) hfactor)
    (finitePowerCoefficientLower_pos hc s k)

/-- Paper: b:sp-analytic. A true sublevel interval has the full
interpolation length bound. The coefficient attaining the actual amplitude
scale is explicit, and the one-term constant-polynomial case is included. -/
theorem finitePower_sublevel_interval_power_bound {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s : ℕ} (hs : 1 ≤ s)
    (amplitude : Fin s → ℝ) (k : ℕ) {W w first last : ℝ}
    (hW : 0 < W) (hw : 0 ≤ w) (hmaximum : ∃ index, |amplitude index| = W)
    (hfirst : 1 ≤ first) (hlast : last ≤ 3) (hinterval : first < last)
    (hsmall : ∀ x ∈ Icc first last, |finitePowerJet c amplitude 0 k x| ≤ w * W) :
    (last - first) ^ (s - 1) ≤ finitePowerIntervalConstant c s k * w := by
  obtain ⟨index, hindex⟩ := hmaximum
  let lower := finitePowerCoefficientLower c s k
  let upper := finitePowerNormalizationBound c s k
  let factor := (4 * ((s - 1 : ℕ) : ℝ)) ^ (s - 1)
  have hlower : 0 < lower := finitePowerCoefficientLower_pos hc s k
  have hupper : 0 < upper := finitePowerNormalizationBound_pos c s k
  have hcoefficient : lower * W ≤
      |(finitePowerPolynomial c amplitude k).coeff (s - 1 - index.val)| := by
    simpa only [← hindex] using finitePowerPolynomial_coefficient_lower c amplitude k index
  have hvalues (x : ℝ) (hx : x ∈ Icc first last) :
      |(finitePowerPolynomial c amplitude k).eval x| ≤ upper * (w * W) :=
    finitePowerPolynomial_eval_abs_bound c amplitude k (hfirst.trans hx.1)
      (hx.2.trans hlast) (mul_nonneg hw hW.le) (hsmall x hx)
  have hlength : (lower * W) * (last - first) ^ (s - 1) ≤
      (s : ℝ) * (upper * (w * W)) * factor := by
    by_cases hsone : s = 1
    · subst s
      have hdeg0 : (finitePowerPolynomial c amplitude k).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (by simpa only [Nat.sub_self] using finitePowerPolynomial_natDegree c amplitude k)
      have hconstant : (finitePowerPolynomial c amplitude k).coeff (1 - 1 - index.val) =
          (finitePowerPolynomial c amplitude k).eval first := by
        rw [show 1 - 1 - index.val = 0 by omega, Polynomial.eq_C_of_natDegree_eq_zero hdeg0,
          Polynomial.coeff_C_zero, Polynomial.eval_C]
      have hpoint : lower * W ≤ upper * (w * W) := hcoefficient.trans (by
        rw [hconstant]
        exact hvalues first ⟨le_rfl, hinterval.le⟩)
      simpa [factor] using hpoint
    · have hsTwo : 2 ≤ s := by omega
      have hdegree : (finitePowerPolynomial c amplitude k).degree < s := by
        apply lt_of_le_of_lt Polynomial.degree_le_natDegree
        exact_mod_cast (lt_of_le_of_lt (finitePowerPolynomial_natDegree c amplitude k)
          (show s - 1 < s by omega))
      exact interval_length_power_bound_of_coefficient hsTwo hfirst hlast hinterval
        (finitePowerPolynomial c amplitude k) hdegree (upper * (w * W)) (lower * W)
        (mul_nonneg hupper.le (mul_nonneg hw hW.le)) hvalues
        (s - 1 - index.val) hcoefficient
  have hcancel : lower * (last - first) ^ (s - 1) ≤ (s : ℝ) * upper * factor * w := by
    apply (mul_le_mul_iff_right₀ hW).mp
    calc
      _ = (lower * W) * (last - first) ^ (s - 1) := by ring
      _ ≤ _ := hlength
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ hlower).mp
  calc
    lower * (last - first) ^ (s - 1) ≤ (s : ℝ) * upper * factor * w := hcancel
    _ = lower * (finitePowerIntervalConstant c s k * w) := by
      unfold finitePowerIntervalConstant
      dsimp only [lower, upper, factor]
      field_simp [(finitePowerCoefficientLower_pos hc s k).ne']

/-- Paper: b:sp-analytic. The interpolation power implies the
paper's weaker common `r`th-power interval bound when the number of terms
is at most `r`; all constants precede the amplitude and the sublevel. -/
theorem finitePower_sublevel_interval_rpow_bound {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (amplitude : Fin s → ℝ) (k : ℕ)
    {W w first last : ℝ} (hW : 0 < W) (hw : 0 ≤ w)
    (hmaximum : ∃ index, |amplitude index| = W)
    (hfirst : 1 ≤ first) (hlast : last ≤ 3) (hinterval : first < last)
    (hsmall : ∀ x ∈ Icc first last, |finitePowerJet c amplitude 0 k x| ≤ w * W) :
    last - first ≤ ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^
        (1 / (r : ℝ)) * w ^ (1 / (r : ℝ)) := by
  have hlength := finitePower_sublevel_interval_power_bound hc hs amplitude k
    hW hw hmaximum hfirst hlast hinterval hsmall
  have hconstant := finitePowerIntervalConstant_pos hc hs k
  have hspan : 0 ≤ last - first := (sub_pos.mpr hinterval).le
  have hspanTwo : last - first ≤ 2 := by linarith
  have horder : s - 1 ≤ r := by omega
  have hremaining : (last - first) ^ (r - (s - 1)) ≤ (2 : ℝ) ^ r := by
    exact (pow_le_pow_left₀ hspan hspanTwo _).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le _ _))
  have hpower : (last - first) ^ r ≤
      ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) * w := by
    calc
      _ = (last - first) ^ (s - 1) * (last - first) ^ (r - (s - 1)) := by
        rw [← pow_add, show (s - 1) + (r - (s - 1)) = r by omega]
      _ ≤ (finitePowerIntervalConstant c s k * w) * (2 : ℝ) ^ r :=
        mul_le_mul hlength hremaining (pow_nonneg hspan _) (mul_nonneg hconstant.le hw)
      _ = _ := by ring
  have hr : 0 < r := by omega
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  let bound := ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) * w
  have hbound : 0 ≤ bound := mul_nonneg (mul_pos (by positivity) hconstant).le hw
  have hroot : (bound ^ (1 / (r : ℝ))) ^ r = bound := by
    rw [Parameters.rpow_nat_power hbound]
    have he : (1 / (r : ℝ)) * r = 1 := by field_simp [hrReal]
    rw [he, Real.rpow_one]
  have hrootBound : last - first ≤ bound ^ (1 / (r : ℝ)) := by
    apply (pow_le_pow_iff_left₀ hspan (Real.rpow_nonneg hbound _) hr.ne').mp
    rw [hroot]
    exact hpower
  simpa only [bound, Real.mul_rpow
    (mul_pos (by positivity : (0 : ℝ) < 2 ^ r) hconstant).le hw] using hrootBound

/-- Paper: b:sp-analytic. Every actual sublevel cell has the
claimed uniform diameter, including empty cells and singleton roots.
This is the bound used when counting original integer centers in the cell. -/
theorem finitePowerSublevelCell_diameter_bound {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (amplitude : Fin s → ℝ) (k : ℕ)
    {W w : ℝ} (hW : 0 < W) (hw : 0 ≤ w)
    (hmaximum : ∃ index, |amplitude index| = W)
    (index : FinitePowerSublevelIndex c amplitude k) {first last : ℝ}
    (hfirst : first ∈ finitePowerSublevelCell c amplitude k 1 3 (w * W) index)
    (hlast : last ∈ finitePowerSublevelCell c amplitude k 1 3 (w * W) index) :
    |last - first| ≤ ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^
        (1 / (r : ℝ)) * w ^ (1 / (r : ℝ)) := by
  have hforward (x y : ℝ)
      (hx : x ∈ finitePowerSublevelCell c amplitude k 1 3 (w * W) index)
      (hy : y ∈ finitePowerSublevelCell c amplitude k 1 3 (w * W) index)
      (hxy : x ≤ y) :
      y - x ≤ ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^
          (1 / (r : ℝ)) * w ^ (1 / (r : ℝ)) := by
    rcases eq_or_lt_of_le hxy with heq | hlt
    · subst y
      rw [sub_self]
      exact mul_nonneg (Real.rpow_nonneg (by
        exact mul_nonneg (by positivity) (finitePowerIntervalConstant_pos hc hs k).le) _)
        (Real.rpow_nonneg hw _)
    · exact finitePower_sublevel_interval_rpow_bound hc hs hsr amplitude k hW hw hmaximum
        hx.1.1 hy.1.2 hlt
        (finitePowerSublevelCell_interval_bound c amplitude k (by norm_num : (0 : ℝ) < 1)
          3 (w * W) index hx hy)
  rcases le_total first last with horder | horder
  · rw [abs_of_nonneg (sub_nonneg.mpr horder)]
    exact hforward first last hfirst hlast horder
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr horder)]
    exact hforward last first hlast hfirst horder

end GelfondSarnak.PowerTransfer
