import GelfondSarnak.Power.DegreeGaps
import Mathlib.Data.Finset.Max

/-! # The first actual empty gap and the original local Taylor orders

The decreasing gap family is fixed before the growing-scale ratio. The
selected gap is the minimum of the genuine finite set of empty gaps.
Every local Taylor order is the natural part of the original asymmetric
integer rounding; neither the gap nor the order list is an existence input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. The actual
height exponent for the original position order h at the supplied scale ratio. -/
def localPowerExponent (c rho : ℝ) (h : ℕ) : ℝ := (c - (h : ℝ)) * rho

/-- Paper: b:sp-gap. The genuine finite set
of gaps containing none of the original ceiling defects. -/
def localPowerGapCandidates (d : ℕ) (v : Fin (d + 3) → ℝ) (c rho : ℝ) :
    Finset (Fin (d + 2)) :=
  Finset.univ.filter (fun gap => ∀ h : Fin (d + 1),
    ¬ (v gap.succ < (⌈localPowerExponent c rho h.val⌉ : ℝ) -
        localPowerExponent c rho h.val ∧
      (⌈localPowerExponent c rho h.val⌉ : ℝ) - localPowerExponent c rho h.val ≤
        v gap.castSucc))

/-- Paper: b:sp-gap. The actual candidate set is nonempty by the finite empty-gap argument.
-/
theorem localPowerGapCandidates_nonempty (d : ℕ) (v : Fin (d + 3) → ℝ)
    (hv : StrictAnti v) (c rho : ℝ) : (localPowerGapCandidates d v c rho).Nonempty := by
  obtain ⟨gap, hgap⟩ := exists_empty_degree_gap d v hv
    (fun h => (⌈localPowerExponent c rho h.val⌉ : ℝ) - localPowerExponent c rho h.val)
  exact ⟨gap, Finset.mem_filter.mpr ⟨Finset.mem_univ gap, hgap⟩⟩

/-- Paper: b:sp-gap. The first actual empty
gap is selected by the ordinary minimum in its original finite index set. -/
def firstLocalPowerGap (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) : Fin (d + 2) :=
  (localPowerGapCandidates d v c rho).min' (localPowerGapCandidates_nonempty d v hv c rho)

/-- Paper: b:sp-gap. The selected actual gap
misses every original ceiling defect simultaneously. -/
theorem firstLocalPowerGap_spec (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) (h : Fin (d + 1)) :
    ¬ (v (firstLocalPowerGap d v hv c rho).succ <
        (⌈localPowerExponent c rho h.val⌉ : ℝ) - localPowerExponent c rho h.val ∧
      (⌈localPowerExponent c rho h.val⌉ : ℝ) - localPowerExponent c rho h.val ≤
        v (firstLocalPowerGap d v hv c rho).castSucc) := by
  have hmem := Finset.min'_mem (localPowerGapCandidates d v c rho)
    (localPowerGapCandidates_nonempty d v hv c rho)
  exact (Finset.mem_filter.mp hmem).2 h

/-- Paper: b:sp-gap. No earlier actual gap
with the required emptiness property is passed over by the selection. -/
theorem firstLocalPowerGap_le (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) (gap : Fin (d + 2))
    (hgap : ∀ h : Fin (d + 1),
      ¬ (v gap.succ < (⌈localPowerExponent c rho h.val⌉ : ℝ) -
          localPowerExponent c rho h.val ∧
        (⌈localPowerExponent c rho h.val⌉ : ℝ) - localPowerExponent c rho h.val ≤
          v gap.castSucc)) :
    firstLocalPowerGap d v hv c rho ≤ gap :=
  Finset.min'_le (localPowerGapCandidates d v c rho) gap
    (Finset.mem_filter.mpr ⟨Finset.mem_univ gap, hgap⟩)

/-- The lower endpoint of the actually selected original degree gap. -/
def localPowerLowerGap (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) : ℝ := v (firstLocalPowerGap d v hv c rho).succ

/-- The upper endpoint of the actually selected original degree gap. -/
def localPowerUpperGap (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) : ℝ := v (firstLocalPowerGap d v hv c rho).castSucc

/-- Paper: b:sp-gap. The first actual gap
retains the positive strict separation and the fixed upper endpoint cap. -/
theorem localPowerGap_bounds (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (hvpos : ∀ index, 0 < v index)
    (hvone : v ⟨0, by omega⟩ ≤ 1) (c rho : ℝ) :
    0 < localPowerLowerGap d v hv c rho ∧
      localPowerLowerGap d v hv c rho < localPowerUpperGap d v hv c rho ∧
      localPowerUpperGap d v hv c rho ≤ 1 := by
  let gap := firstLocalPowerGap d v hv c rho
  have hsucc : gap.castSucc < gap.succ := by
    change gap.val < gap.val + 1
    omega
  have hzero : (⟨0, by omega⟩ : Fin (d + 3)) ≤ gap.castSucc := by
    change 0 ≤ gap.val
    omega
  exact ⟨hvpos gap.succ, hv hsucc, (hv.antitone hzero).trans hvone⟩

/-- Paper: b:sp-gap. The actual local Taylor
order is the natural part of the prescribed asymmetric integer rounding. -/
def localPowerDegree (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) (h : ℕ) : ℕ :=
  (roundedDegree (localPowerLowerGap d v hv c rho) (localPowerExponent c rho h)).toNat

/-- Paper: b:sp-gap. The original position
order range keeps every actual height exponent positive. -/
theorem localPowerExponent_pos {d h : ℕ} {c rho : ℝ}
    (hc : (d : ℝ) < c) (hrho : 1 ≤ rho) (hh : h ≤ d) :
    0 < localPowerExponent c rho h := by
  have hhreal : (h : ℝ) ≤ d := by exact_mod_cast hh
  unfold localPowerExponent
  exact mul_pos (by linarith) (zero_lt_one.trans_le hrho)

/-- Paper: b:sp-gap. Converting the actual
integer degree to a natural number loses nothing in the original positive range. -/
theorem localPowerDegree_cast (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (c rho : ℝ) (hc : (d : ℝ) < c) (hrho : 1 ≤ rho) (h : ℕ) (hh : h ≤ d) :
    (localPowerDegree d v hv c rho h : ℝ) =
      (roundedDegree (localPowerLowerGap d v hv c rho) (localPowerExponent c rho h) : ℝ) := by
  unfold localPowerDegree
  exact_mod_cast Int.toNat_of_nonneg
    (roundedDegree_nonneg (localPowerExponent_pos hc hrho hh).le)

/-- Paper: b:sp-gap. Every actual selected
Taylor order has exactly the original asymmetric lower and upper error bounds. -/
theorem localPowerDegree_residual_bounds (d : ℕ) (v : Fin (d + 3) → ℝ)
    (hv : StrictAnti v) (hvpos : ∀ index, 0 < v index)
    (hvone : v ⟨0, by omega⟩ ≤ 1) (c rho : ℝ)
    (hc : (d : ℝ) < c) (hrho : 1 ≤ rho) (h : ℕ) (hh : h ≤ d) :
    -localPowerLowerGap d v hv c rho ≤
        localPowerExponent c rho h - (localPowerDegree d v hv c rho h : ℝ) ∧
      localPowerExponent c rho h - (localPowerDegree d v hv c rho h : ℝ) ≤
        1 - localPowerUpperGap d v hv c rho := by
  have hgap := localPowerGap_bounds d v hv hvpos hvone c rho
  rw [localPowerDegree_cast d v hv c rho hc hrho h hh]
  exact roundedDegree_bounds hgap.1.le hgap.2.2
    (firstLocalPowerGap_spec d v hv c rho ⟨h, by omega⟩)

/-- Paper: b:sp-gap. The genuine order-zero
Taylor degree is positive and bounded by the already fixed candidate degree. -/
theorem localPowerDegree_zero_bounds (d r : ℕ) (v : Fin (d + 3) → ℝ)
    (hv : StrictAnti v) (hvpos : ∀ index, 0 < v index)
    (hvone : v ⟨0, by omega⟩ ≤ 1) (c rho : ℝ)
    (hc : (d : ℝ) < c) (hrho : 1 ≤ rho)
    (hfirst : 1 < c * rho) (hupper : c * rho ≤ (r : ℝ) - 1) :
    1 ≤ localPowerDegree d v hv c rho 0 ∧ localPowerDegree d v hv c rho 0 ≤ r := by
  have hgap := localPowerGap_bounds d v hv hvpos hvone c rho
  have hresidual := localPowerDegree_residual_bounds d v hv hvpos hvone c rho hc hrho 0
    (Nat.zero_le d)
  simp only [localPowerExponent, Nat.cast_zero, sub_zero] at hresidual
  have hpositive : (0 : ℝ) < localPowerDegree d v hv c rho 0 := by
    linarith [hgap.1, hgap.2.1, hresidual.2]
  have hpositiveNat : 0 < localPowerDegree d v hv c rho 0 := by exact_mod_cast hpositive
  have hcap : (localPowerDegree d v hv c rho 0 : ℝ) ≤ r := by
    linarith [hgap.2.1, hgap.2.2, hresidual.1]
  exact ⟨by omega, by exact_mod_cast hcap⟩

/-- Paper: b:sp-gap. Each actual lower
position order retains the original natural column constraint s_h <= s_0-h. -/
theorem localPowerDegree_column_bound (d : ℕ) (v : Fin (d + 3) → ℝ)
    (hv : StrictAnti v) (hvpos : ∀ index, 0 < v index)
    (hvone : v ⟨0, by omega⟩ ≤ 1) (c rho : ℝ)
    (hc : (d : ℝ) < c) (hrho : 1 ≤ rho) (h : ℕ) (hh : h ≤ d) :
    localPowerDegree d v hv c rho h ≤ localPowerDegree d v hv c rho 0 - h := by
  have hgap := localPowerGap_bounds d v hv hvpos hvone c rho
  have hgapZero : ¬ (localPowerLowerGap d v hv c rho <
      (⌈c * rho⌉ : ℝ) - c * rho ∧
      (⌈c * rho⌉ : ℝ) - c * rho ≤ localPowerUpperGap d v hv c rho) := by
    simpa only [localPowerLowerGap, localPowerUpperGap, localPowerExponent,
      Nat.cast_zero, sub_zero] using
      firstLocalPowerGap_spec d v hv c rho ⟨0, by omega⟩
  have hgapH := firstLocalPowerGap_spec d v hv c rho ⟨h, by omega⟩
  have hmargin : localPowerLowerGap d v hv c rho <
      localPowerUpperGap d v hv c rho + (h : ℝ) * (rho - 1) := by
    have hterm : 0 ≤ (h : ℝ) * (rho - 1) :=
      mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr hrho)
    linarith [hgap.2.1]
  have hinteger := roundedDegree_column_bound h hgap.1.le hgap.2.2 hgapZero hgapH hmargin
  have hreal :
      (roundedDegree (localPowerLowerGap d v hv c rho) ((c - (h : ℝ)) * rho) : ℝ) + h ≤
        (roundedDegree (localPowerLowerGap d v hv c rho) (c * rho) : ℝ) := by
    exact_mod_cast (le_sub_iff_add_le.mp hinteger)
  have hcastH := localPowerDegree_cast d v hv c rho hc hrho h hh
  have hcastZero := localPowerDegree_cast d v hv c rho hc hrho 0 (Nat.zero_le d)
  simp only [localPowerExponent, Nat.cast_zero, sub_zero] at hcastH hcastZero
  rw [← hcastH, ← hcastZero] at hreal
  have hnat : localPowerDegree d v hv c rho h + h ≤ localPowerDegree d v hv c rho 0 := by
    exact_mod_cast hreal
  omega

/-- Paper: b:sp-gap. The complete actual
order list has the common positive local degree, all original gap bounds
and every natural column constraint, without a chosen-order assumption. -/
theorem localPowerDegree_family (d r : ℕ) (v : Fin (d + 3) → ℝ)
    (hv : StrictAnti v) (hvpos : ∀ index, 0 < v index)
    (hvone : v ⟨0, by omega⟩ ≤ 1) (c rho : ℝ)
    (hc : (d : ℝ) < c) (hrho : 1 ≤ rho)
    (hfirst : 1 < c * rho) (hupper : c * rho ≤ (r : ℝ) - 1) :
    1 ≤ localPowerDegree d v hv c rho 0 ∧ localPowerDegree d v hv c rho 0 ≤ r ∧
      ∀ h ≤ d,
        (-localPowerLowerGap d v hv c rho ≤
            localPowerExponent c rho h - (localPowerDegree d v hv c rho h : ℝ) ∧
          localPowerExponent c rho h - (localPowerDegree d v hv c rho h : ℝ) ≤
            1 - localPowerUpperGap d v hv c rho) ∧
        localPowerDegree d v hv c rho h ≤ localPowerDegree d v hv c rho 0 - h := by
  have hzero := localPowerDegree_zero_bounds d r v hv hvpos hvone c rho hc hrho hfirst hupper
  exact ⟨hzero.1, hzero.2, fun h hh =>
    ⟨localPowerDegree_residual_bounds d v hv hvpos hvone c rho hc hrho h hh,
      localPowerDegree_column_bound d v hv hvpos hvone c rho hc hrho h hh⟩⟩

end GelfondSarnak.PowerTransfer
