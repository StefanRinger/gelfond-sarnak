module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarBounds
public import GelfondSarnak.Transfer.PolynomialGrid
public import GelfondSarnak.Geometry.Nonzero

@[expose] public section

/-! # Foreign bases cannot enter the original static cancellation branch -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Transfer.PolynomialRows
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Paper: b:mb-nonzero, b:mb-slopeleading. The original prime-separation
bound excludes the actual rational cancellation at every foreign height,
including lower heights. The denominators remain the original base powers. -/
theorem foreign_rational_test_ne_zero {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ a, 2 ≤ q a) (star : ι)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (q a) (q star))
    (a : ι) (ha : a ≠ star) (height targetHeight : ℕ)
    {N nu : ℝ} (hN : 1 < N) (hnu : 0 ≤ nu)
    (hnuSmall : nu ≤ baseSeparation q star / 1000)
    (htarget : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (((q star) ^ targetHeight : ℕ) : ℝ))
    {k l : ℤ} (hl : l ≠ 0) (hk : |(k : ℝ)| ≤ N ^ nu) (hlbound : |(l : ℝ)| ≤ N ^ nu) :
    (k : ℝ) / ((q a ^ height : ℕ) : ℝ) +
      (l : ℝ) / ((q star ^ targetHeight : ℕ) : ℝ) ≠ 0 := by
  have hn := foreign_upper_numerator_ne_zero q hq star hindep a ha height targetHeight
    hN hnu hnuSmall htarget hl hk hlbound
  have hleft : ((q a ^ height : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (pow_pos (by have := hq a; omega : 0 < q a) height).ne'
  have hright : ((q star ^ targetHeight : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (pow_pos (by have := hq star; omega : 0 < q star) targetHeight).ne'
  intro hzero
  field_simp [hleft, hright] at hzero
  apply hn
  exact_mod_cast (by simpa only [mul_zero, mul_comm] using hzero :
    (k : ℝ) * ((q star ^ targetHeight : ℕ) : ℝ) +
      (l : ℝ) * ((q a ^ height : ℕ) : ℝ) = 0)

/-- Paper: b:mb-nonzero, b:mb-slopedifference. For the actual original
lower-test family a static slope cancellation necessarily has the selected
base. Marginal cancellation is excluded internally by its nonzero frequency;
the mixed case uses the original eighth-power frequency box and target log.
No positional distinctness or cancellation conclusion is assumed. -/
theorem localGrid_staticCancellation_same_base {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N nu : ℝ}
    (grid : LocalGrid fixed epsilon N)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hN : 1 < N) (hnu : 0 ≤ nu)
    (hnuSmall : nu ≤ baseSeparation shape.base fixed.reference.2.1 / 1000)
    (hfrequency : (localRadix fixed epsilon N : ℝ) ^ 8 ≤ N ^ nu)
    (htarget : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (grid.targetModulus : ℝ))
    (H : ℕ) (sameGroup : LocalLabel shape → Bool)
    (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid))
    (hcancel : staticSlopeCancellation sameGroup
      (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
      (grid.targetModulus : ℝ) i.val) :
    i.val.label.2.1 = fixed.reference.2.1 := by
  by_contra hforeign
  have hcases := lowerTestFamily_original_cases
    (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid) i
  have hradix : 0 < localBaseRadix fixed epsilon N i.val.label.2.1 := by
    unfold localBaseRadix
    exact pow_pos (by have := shape.base_ge_two i.val.label.2.1; omega) _
  rcases hcases.2.2.2 with hmarginal | hmixed
  · have hrelation := hcancel.2
    rw [hmarginal.2.1, Int.cast_zero, zero_div, add_zero] at hrelation
    have hk : (i.val.frequency : ℝ) ≠ 0 := by exact_mod_cast hcases.2.2.1
    have hden : (localBaseRadix fixed epsilon N i.val.label.2.1 : ℝ) ^ i.val.height ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast hradix.ne')
    exact div_ne_zero hk hden hrelation
  · let exponent (a : Fin shape.baseCount) : ℕ :=
      (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) / Real.log (shape.base a : ℝ))).toNat
    have hselected : shape.base fixed.reference.2.1 ^ exponent fixed.reference.2.1 =
        localRadix fixed epsilon N := polynomialGrid_selected_radix fixed epsilon N
    have hleft : shape.base i.val.label.2.1 ^ (exponent i.val.label.2.1 * i.val.height) =
        localBaseRadix fixed epsilon N i.val.label.2.1 ^ i.val.height := by rw [pow_mul]; rfl
    have hright : shape.base fixed.reference.2.1 ^ (exponent fixed.reference.2.1 * grid.retainedHeight) =
        grid.targetModulus := by rw [pow_mul, hselected]; rfl
    have hk : |(i.val.frequency : ℝ)| ≤ N ^ nu := by
      apply le_trans _ hfrequency
      exact_mod_cast hmixed.2.2.1
    have hl : |(i.val.targetFrequency : ℝ)| ≤ N ^ nu := by
      apply le_trans _ hfrequency
      exact_mod_cast hmixed.2.2.2
    have hn := foreign_rational_test_ne_zero shape.base shape.base_ge_two fixed.reference.2.1
      hindep i.val.label.2.1 hforeign (exponent i.val.label.2.1 * i.val.height)
      (exponent fixed.reference.2.1 * grid.retainedHeight) hN hnu hnuSmall
      (by simpa only [hright] using htarget) hmixed.2.1 hk hl
    apply hn
    simpa only [hleft, hright, Nat.cast_pow] using hcancel.2

end GelfondSarnak.Transfer.PolynomialRows
