module

public import GelfondSarnak.Transfer.PolynomialRows.ScaleParameters

@[expose] public section

/-! The original stopping-set union has the full polynomial-transfer exceptional saving. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The complete original integer frequency box retains an explicit
constant when its real cutoff is rounded down. -/
theorem frequency_count_power {κ : Type*} [Fintype κ] {B : ℕ}
    (hcard : Fintype.card κ ≤ B) {N F : ℝ} (hN : 1 ≤ N) (hF : 0 ≤ F) :
    (((2 * ⌊N ^ F⌋₊ + 1) ^ Fintype.card κ : ℕ) : ℝ) ≤
      (3 : ℝ) ^ B * N ^ ((B : ℝ) * F) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hp : 1 ≤ N ^ F := Real.one_le_rpow hN hF
  have hfloor := Nat.floor_le (Real.rpow_nonneg hNpos.le F)
  have hbase : (2 * ⌊N ^ F⌋₊ + 1 : ℝ) ≤ 3 * N ^ F := by linarith
  calc
    _ = (2 * (⌊N ^ F⌋₊ : ℝ) + 1) ^ Fintype.card κ := by push_cast; rfl
    _ ≤ (3 * N ^ F) ^ Fintype.card κ := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (3 * N ^ F) ^ B := pow_le_pow_right₀ (by linarith : 1 ≤ 3 * N ^ F) hcard
    _ = _ := by rw [mul_pow, rpow_nat_power hNpos.le]; congr 2; ring

/-- Paper: b:sp-rows.
The union is counted on the original sample, with the original frequency
budget and exact threshold; neither normalization nor later draws enter. -/
theorem originalBadSet_count_power {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (active : Finset κ) (sample : Finset ℤ)
    {B : ℕ} (hcard : Fintype.card κ ≤ B) {Y N F K₁ eta : ℝ}
    (hY : 0 ≤ Y) (hN : 1 ≤ N) (hF : 0 ≤ F)
    (hstop : StoppingScale rows active sample ⌊N ^ F⌋₊ eta (N ^ (-K₁) * Y)) :
    ((originalBadSet rows active sample ⌊N ^ F⌋₊ eta).card : ℝ) ≤
      (3 : ℝ) ^ B * Y * N ^ ((B : ℝ) * F - K₁) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  calc
    _ ≤ (((2 * ⌊N ^ F⌋₊ + 1) ^ Fintype.card κ : ℕ) : ℝ) * (N ^ (-K₁) * Y) :=
      originalBadSet_card_le rows active sample ⌊N ^ F⌋₊ eta (by positivity) hstop
    _ ≤ ((3 : ℝ) ^ B * N ^ ((B : ℝ) * F)) * (N ^ (-K₁) * Y) :=
      mul_le_mul_of_nonneg_right (frequency_count_power hcard hN hF) (by positivity)
    _ = (3 : ℝ) ^ B * Y * (N ^ ((B : ℝ) * F) * N ^ (-K₁)) := by ring
    _ = _ := by rw [← Real.rpow_add hNpos]; rfl

/-- Paper: b:sp-adm, b:sp-rows.
The paper's exact `K₁` reserves the common weight calculation's required
`N^(-10 G₀)` original exceptional-set saving. -/
theorem originalBadSet_count_paper {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (active : Finset κ) (sample : Finset ℤ)
    (degree B : ℕ) (hcard : Fintype.card κ ≤ B) {Y N eta : ℝ}
    (hY : 0 ≤ Y) (hN : 1 ≤ N)
    (hstop : StoppingScale rows active sample ⌊N ^ (weightF degree B : ℝ)⌋₊ eta
      (N ^ (-(rowDensityExponent degree B : ℝ)) * Y)) :
    ((originalBadSet rows active sample ⌊N ^ (weightF degree B : ℝ)⌋₊ eta).card : ℝ) ≤
      (3 : ℝ) ^ B * Y * N ^ (-10 * (weightG degree B : ℝ)) := by
  have hexp : (B : ℝ) * weightF degree B - rowDensityExponent degree B ≤ -10 * weightG degree B := by
    unfold rowDensityExponent
    push_cast
    have hBF := mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg (weightF degree B) : (0 : ℝ) ≤ _)
    have hG := Nat.cast_nonneg (weightG degree B) (α := ℝ)
    linarith
  exact (originalBadSet_count_power rows active sample hcard hY hN (Nat.cast_nonneg _) hstop).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hexp) (by positivity))

end
end GelfondSarnak.Transfer.PolynomialRows
