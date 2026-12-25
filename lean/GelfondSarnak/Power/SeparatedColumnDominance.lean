import GelfondSarnak.Parameters.PowerBudgets
import GelfondSarnak.Power.OriginalRowScales

/-! # Quantitative dominance of the actual least occupied power column

A fixed positive separation between successive h exponents makes the
least occupied h dominate after the original leading-coefficient lower
bound and original tail bounds are supplied. The threshold precedes the
actual occupied index, base exponent and multiplier scale ratio.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. Fixed constants on both sides can be
absorbed into a strict power gap before any moving row data are chosen. -/
theorem eventually_fixed_rpow_comparison (left : ℝ) {right a b : ℝ}
    (hright : 0 < right) (hab : a < b) :
    ∀ᶠ Y : ℝ in atTop, left * Y ^ a ≤ right * Y ^ b := by
  filter_upwards [Parameters.eventually_const_mul_rpow_le (left / right) hab] with Y hY
  have h := mul_le_mul_of_nonneg_left hY hright.le
  convert h using 1 <;> field_simp [hright.ne'] <;> ring

/-- The actual ordered h-column sum after its common positive power is exposed. -/
def separatedPowerColumn {d : ℕ} (coefficient : Fin (d + 1) → ℝ)
    (Y base gap : ℝ) : ℝ :=
  ∑ h : Fin (d + 1), coefficient h * Y ^ (base - (h.val : ℝ) * gap)

/-- Paper: b:sp-powerscales. The actual h+j column exponent has
exactly the ordered h spacing rho-1; no asymptotic replacement is involved. -/
theorem original_column_exponent (c rho : ℝ) (h j : ℕ) :
    (c - (h : ℝ)) * rho - (j : ℝ) =
      (c * rho - ((h + j : ℕ) : ℝ)) - (h : ℝ) * (rho - 1) := by
  push_cast
  ring

private theorem finite_sum_abs_lower_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (value : ι → ℝ) (index : ι) :
    |value index| - ∑ other ∈ (Finset.univ : Finset ι).erase index, |value other| ≤
      |∑ other : ι, value other| := by
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset ι) value (Finset.mem_univ index)
  have hidentity : value index = (∑ other : ι, value other) +
      -(∑ other ∈ (Finset.univ : Finset ι).erase index, value other) := by linarith
  have htriangle := abs_add_le (∑ other : ι, value other)
    (-(∑ other ∈ (Finset.univ : Finset ι).erase index, value other))
  rw [← hidentity, abs_neg] at htriangle
  have htail := Finset.abs_sum_le_sum_abs value (Finset.univ.erase index)
  linarith

/-- Paper: b:sp-powerscales. The actual least occupied h has the
claimed lower dominance once its true separated leading coefficient and
true frequency-sized tails are inserted. The fixed strict exponent gap
is the only asymptotic budget. The threshold precedes all column data. -/
theorem eventually_separatedPowerColumn_lower (d : ℕ)
    {lower upper separation leadingLoss tailGrowth : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hseparation : 0 < separation)
    (hmargin : leadingLoss + tailGrowth < separation) :
    ∀ᶠ Y : ℝ in atTop, ∀ (coefficient : Fin (d + 1) → ℝ)
      (first : Fin (d + 1)) (base gap : ℝ),
      separation ≤ gap → (∀ h, h < first → coefficient h = 0) →
      lower * Y ^ (-leadingLoss) ≤ |coefficient first| →
      (∀ h, |coefficient h| ≤ upper * Y ^ tailGrowth) →
      (lower / 2) * Y ^ (base - (first.val : ℝ) * gap - leadingLoss) ≤
        |separatedPowerColumn coefficient Y base gap| := by
  have hexponent : tailGrowth - separation < -leadingLoss := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_fixed_rpow_comparison (((d + 1 : ℕ) : ℝ) * upper)
      (show 0 < lower / 2 by positivity) hexponent] with Y hY hbudget
  intro coefficient first base gap hgap hbefore hleading htail
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hgapPos : 0 < gap := hseparation.trans_le hgap
  let value := fun h : Fin (d + 1) => coefficient h * Y ^ (base - (h.val : ℝ) * gap)
  let target := Y ^ (base - (first.val : ℝ) * gap - leadingLoss)
  let tailBound := upper * Y ^ (base - (first.val : ℝ) * gap + tailGrowth - separation)
  have htailBound : 0 ≤ tailBound := mul_nonneg hupper (Real.rpow_nonneg hYpos.le _)
  have hterm (h : Fin (d + 1)) (hh : h ∈ (Finset.univ : Finset (Fin (d + 1))).erase first) :
      |value h| ≤ tailBound := by
    have hne : h ≠ first := (Finset.mem_erase.mp hh).1
    rcases lt_or_gt_of_ne hne with hbefore' | hafter
    · simp only [value, hbefore h hbefore', zero_mul, abs_zero]
      exact htailBound
    · have hdistance : (1 : ℝ) ≤ (h.val : ℝ) - first.val := by
        have hstepNat : first.val + 1 ≤ h.val := by omega
        have hstepReal : (first.val : ℝ) + 1 ≤ (h.val : ℝ) := by
          exact_mod_cast hstepNat
        linarith
      have hexp : base - (h.val : ℝ) * gap ≤
          base - (first.val : ℝ) * gap - separation := by nlinarith
      dsimp only [value]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hYpos.le _)]
      calc
        _ ≤ (upper * Y ^ tailGrowth) *
            Y ^ (base - (first.val : ℝ) * gap - separation) :=
          mul_le_mul (htail h) (Real.rpow_le_rpow_of_exponent_le hY hexp)
            (Real.rpow_nonneg hYpos.le _) (mul_nonneg hupper (Real.rpow_nonneg hYpos.le _))
        _ = tailBound := by
          dsimp only [tailBound]
          rw [mul_assoc, ← Real.rpow_add hYpos]
          congr 1
          congr 1
          ring
  have htailSum : (∑ h ∈ (Finset.univ : Finset (Fin (d + 1))).erase first, |value h|) ≤
      ((d + 1 : ℕ) : ℝ) * tailBound := by
    calc
      _ ≤ ∑ _h ∈ (Finset.univ : Finset (Fin (d + 1))).erase first, tailBound :=
        Finset.sum_le_sum hterm
      _ = (((Finset.univ : Finset (Fin (d + 1))).erase first).card : ℝ) * tailBound := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d + 1 : ℕ) : ℝ) * tailBound := by
        apply mul_le_mul_of_nonneg_right _ htailBound
        exact_mod_cast (show ((Finset.univ : Finset (Fin (d + 1))).erase first).card ≤ d + 1 by
          have hsubset : (Finset.univ : Finset (Fin (d + 1))).erase first ⊆ Finset.univ := by
            intro h hh
            exact Finset.mem_univ h
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsubset)
  have htailPower :
      Y ^ (base - (first.val : ℝ) * gap + tailGrowth - separation) =
        Y ^ (tailGrowth - separation) * Y ^ (base - (first.val : ℝ) * gap) := by
    rw [← Real.rpow_add hYpos]
    congr 1
    ring
  have htargetPower : target =
      Y ^ (-leadingLoss) * Y ^ (base - (first.val : ℝ) * gap) := by
    dsimp only [target]
    rw [← Real.rpow_add hYpos]
    congr 1
    ring
  have htailSmall : ((d + 1 : ℕ) : ℝ) * tailBound ≤ (lower / 2) * target := by
    have h := mul_le_mul_of_nonneg_right hbudget
      (Real.rpow_nonneg hYpos.le (base - (first.val : ℝ) * gap))
    simpa only [tailBound, htailPower, htargetPower, mul_assoc] using h
  have hleadingValue : lower * target ≤ |value first| := by
    dsimp only [value]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hYpos.le _)]
    have h := mul_le_mul_of_nonneg_right hleading
      (Real.rpow_nonneg hYpos.le (base - (first.val : ℝ) * gap))
    simpa only [htargetPower, mul_assoc] using h
  have hreverse := finite_sum_abs_lower_at value first
  have hhalf : (lower / 2) * target + (lower / 2) * target = lower * target := by ring
  calc
    (lower / 2) * target = lower * target - (lower / 2) * target := by linarith [hhalf]
    _ ≤ |value first| -
        ∑ other ∈ (Finset.univ : Finset (Fin (d + 1))).erase first, |value other| :=
      sub_le_sub hleadingValue (htailSum.trans htailSmall)
    _ ≤ |separatedPowerColumn coefficient Y base gap| := hreverse

/-- Paper: b:sp-powerscales. The same actual finite column has its
original uniform upper amplitude bound whenever its h exponents decrease. -/
theorem separatedPowerColumn_upper {d : ℕ} (coefficient : Fin (d + 1) → ℝ)
    {Y base gap upper tailGrowth : ℝ} (hY : 1 ≤ Y) (hgap : 0 ≤ gap)
    (hupper : 0 ≤ upper) (hcoefficient : ∀ h, |coefficient h| ≤ upper * Y ^ tailGrowth) :
    |separatedPowerColumn coefficient Y base gap| ≤
      ((d + 1 : ℕ) : ℝ) * upper * Y ^ (base + tailGrowth) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  unfold separatedPowerColumn
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _h : Fin (d + 1), upper * Y ^ (base + tailGrowth) := by
      apply Finset.sum_le_sum
      intro h _
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hYpos.le _)]
      have hexponent : base - (h.val : ℝ) * gap ≤ base :=
        sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hgap)
      have hbound := mul_le_mul (hcoefficient h)
        (Real.rpow_le_rpow_of_exponent_le hY hexponent)
        (Real.rpow_nonneg hYpos.le _) (mul_nonneg hupper (Real.rpow_nonneg hYpos.le _))
      apply hbound.trans_eq
      rw [mul_assoc, ← Real.rpow_add hYpos, add_comm tailGrowth base]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end GelfondSarnak.PowerTransfer
