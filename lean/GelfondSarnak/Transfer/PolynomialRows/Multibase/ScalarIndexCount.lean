module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarUnion
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.TestIndices

@[expose] public section

/-! Count every original test, every possible clearing factor, and every
signed Fourier multiplier before the actual row data are selected. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters TestGeometry

/-- The full possible clearing-factor and signed-multiplier population. -/
abbrev ScalarExpandedIndex (κ : Type*) (B F : ℕ) := κ × Fin B × Fin (2 * F + 1)

/-- Every allowed positive clearing factor has an actual finite index. -/
theorem exists_scalar_clearing_index {B b : ℕ} (hb : 1 ≤ b) (hbB : b ≤ B) :
    ∃ i : Fin B, i.val + 1 = b := by
  refine ⟨⟨b - 1, by omega⟩, ?_⟩
  change b - 1 + 1 = b
  omega

/-- Paper: b:sp-scalar. Counting all possible clearing
factors and signed Fourier multipliers costs at most `3 C N^(20 omega)`
before any actual row data, stopping stage, or multiplier pair is chosen. -/
theorem scalarExpandedIndex_card_bound {κ : Type*} [Fintype κ]
    {N omega C : ℝ} (hN : 1 ≤ N) (homega : 0 < omega) (homegaSmall : omega ≤ 1 / 100)
    (hC : 0 ≤ C) (Q : ℕ) (hQ : (Q : ℝ) ≤ N ^ (omega ^ 4))
    (hcard : (Fintype.card κ : ℝ) ≤ C * (Q : ℝ) ^ 30) :
    (Fintype.card (ScalarExpandedIndex κ ⌊N ^ (omega ^ 3)⌋₊ ⌊N ^ (10 * omega)⌋₊) : ℝ) ≤
      (3 * C) * N ^ (20 * omega) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have homegaOne : omega ≤ 1 := by linarith
  have hsquare : omega ^ 2 ≤ omega / 100 := by nlinarith
  have hcube : omega ^ 3 ≤ omega ^ 2 := by
    calc
      _ = omega ^ 2 * omega := by ring
      _ ≤ omega ^ 2 * 1 := mul_le_mul_of_nonneg_left homegaOne (sq_nonneg _)
      _ = _ := mul_one _
  have hfour : omega ^ 4 ≤ omega ^ 2 := by
    calc
      _ = omega ^ 2 * omega ^ 2 := by ring
      _ ≤ omega ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ homega.le homegaOne) (sq_nonneg _)
      _ = _ := mul_one _
  have hexponent : 30 * omega ^ 4 + omega ^ 3 + 10 * omega ≤ 20 * omega := by nlinarith
  have hQpower : (Q : ℝ) ^ 30 ≤ N ^ (30 * omega ^ 4) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 30
    simpa only [rpow_nat_power hNpos.le, Nat.cast_ofNat, mul_comm (omega ^ 4)] using hh
  have hB := Nat.floor_le (Real.rpow_nonneg hNpos.le (omega ^ 3))
  have hF := Nat.floor_le (Real.rpow_nonneg hNpos.le (10 * omega))
  have hFone : 1 ≤ N ^ (10 * omega) := Real.one_le_rpow hN (by positivity)
  have hFbound : ((2 * ⌊N ^ (10 * omega)⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * N ^ (10 * omega) := by
    push_cast
    linarith
  simp only [ScalarExpandedIndex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ (C * (Q : ℝ) ^ 30) * (N ^ (omega ^ 3) * (3 * N ^ (10 * omega))) :=
      mul_le_mul hcard (mul_le_mul hB hFbound (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg hC (by positivity))
    _ ≤ (C * N ^ (30 * omega ^ 4)) * (N ^ (omega ^ 3) * (3 * N ^ (10 * omega))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQpower hC) (by positivity)
    _ = (3 * C) * N ^ (30 * omega ^ 4 + omega ^ 3 + 10 * omega) := by
      rw [Real.rpow_add hNpos, Real.rpow_add hNpos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexponent) (by positivity)

/-- Paper: b:sp-marg, b:sp-mix, b:sp-scalar. The actual signed lower
tests, all positive possible clearing factors, and all signed extra
frequencies form one concrete original family of size at most
`36 labels heights N^(20 omega)`. -/
theorem actual_scalar_test_family_card {Label : Type*} [Fintype Label]
    {N omega : ℝ} (hN : 1 ≤ N) (homega : 0 < omega) (homegaSmall : omega ≤ 1 / 100)
    (H Q : ℕ) (hQpos : 1 ≤ Q) (hQ : (Q : ℝ) ≤ N ^ (omega ^ 4))
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop) :
    (Fintype.card (ScalarExpandedIndex ↥(lowerTestFamily H Q lowerHeight near)
      ⌊N ^ (omega ^ 3)⌋₊ ⌊N ^ (10 * omega)⌋₊) : ℝ) ≤
      (36 * (Fintype.card Label : ℝ) * H) * N ^ (20 * omega) := by
  have hcard : (Fintype.card ↥(lowerTestFamily H Q lowerHeight near) : ℝ) ≤
      (12 * (Fintype.card Label : ℝ) * H) * (Q : ℝ) ^ 30 := by
    rw [Fintype.card_coe]
    exact_mod_cast lowerTestFamily_card hQpos lowerHeight near
  have h := scalarExpandedIndex_card_bound hN homega homegaSmall
    (by positivity : 0 ≤ 12 * (Fintype.card Label : ℝ) * H) Q hQ hcard
  convert h using 1
  congr 1
  ring

end
end GelfondSarnak.Transfer.PolynomialRows
