module

public import GelfondSarnak.Transfer.RowMeans

@[expose] public section

/-! The exact integer parameter margins in the common weight calculation. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section

/-- Paper: b:sp-small. The common local complexity constant. -/
def weightC (r : ℕ) : ℕ := 10 ^ 6 * r ^ 3 * 2 ^ r
/-- Paper: b:sp-small. The exponent bounding all original weights. -/
def weightG (r B : ℕ) : ℕ := 10 ^ 5 * B ^ 3 * weightC r
/-- Paper: b:sp-small. The Weyl differencing exponent. -/
def weightJ (r B : ℕ) : ℕ := 10 ^ 3 * weightG r B * 2 ^ r
/-- Paper: b:sp-small. The original integer row-test range exponent. -/
def weightF (r B : ℕ) : ℕ := 10 * B * weightJ r B
/-- Paper: b:sp-small. The reciprocal-radius exponent per local order. -/
def weightH (r : ℕ) : ℕ := 1000 * weightC r
/-- The lower exponent for `Y^tau` supplied by the paper's smallness condition. -/
def weightK (r B : ℕ) : ℕ := 1000 * B * weightF r B
/-- A common power denominator dominating all Weyl exponents. -/
def weightModePower (r B : ℕ) : ℕ := 12 * weightG r B * 2 ^ r

/-- The exact paper parameters are positive whenever the local degree is positive. -/
theorem weight_parameters_pos {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    0 < weightC r ∧ 0 < weightG r B ∧ 0 < weightJ r B ∧ 0 < weightF r B ∧
      0 < weightH r ∧ 0 < weightK r B := by
  have hr0 : 0 < r := by omega
  have hB0 : 0 < B := by omega
  simp only [weightC, weightG, weightJ, weightF, weightH, weightK]
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- The radius product is absorbed in the original weight exponent. -/
theorem weight_radius_margin {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    weightH r * r * B ≤ weightG r B := by
  have hBB : 1 ≤ B := by omega
  have hrB : r ≤ B := by omega
  have hpoly : r * B ≤ B ^ 3 := by
    calc
      r * B ≤ B * B := Nat.mul_le_mul_right _ hrB
      _ = B ^ 2 := by ring
      _ ≤ B ^ 3 := Nat.pow_le_pow_right hBB (by omega)
  unfold weightH weightG
  norm_num only [Nat.reducePow]
  calc
    1000 * weightC r * r * B = (1000 * weightC r) * (r * B) := by ring
    _ ≤ (1000 * weightC r) * B ^ 3 := Nat.mul_le_mul_left _ hpoly
    _ = 1000 * (B ^ 3 * weightC r) := by ring
    _ ≤ 100000 * (B ^ 3 * weightC r) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The reciprocal radius for a single coordinate has ample Fourier tail room. -/
theorem weight_tail_margin {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    weightH r * r + 11 * weightG r B + 1 ≤ 40 * weightG r B := by
  have hp := weight_parameters_pos hr hB
  have hrad := weight_radius_margin hr hB
  have hB1 : 1 ≤ B := by omega
  have hsingle : weightH r * r ≤ weightH r * r * B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (weightH r * r) hB1
  omega

/-- Weyl differencing leaves two full powers beyond the common mode denominator. -/
theorem weight_differencing_margin {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    weightModePower r B + 2 ≤ weightJ r B := by
  have hp := weight_parameters_pos hr hB
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow' r 1
  unfold weightModePower weightJ
  norm_num only [Nat.reducePow]
  nlinarith [Nat.mul_pos hp.2.1 (by positivity : 0 < 2 ^ r)]

/-- The original row range contains all factorial and differencing multipliers,
with one spare power to absorb the fixed factorial. -/
theorem weight_frequency_margin {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    r * weightJ r B + 40 * weightG r B + (weightC r + 3) * r + 1 ≤ weightF r B := by
  have hp := weight_parameters_pos hr hB
  have hrB : r ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hrB3 : r ≤ B ^ 3 := hrB.trans (Nat.le_self_pow (by omega) B)
  have hCr : (weightC r + 3) * r ≤ 4 * weightC r * B ^ 3 := by
    have hC : weightC r + 3 ≤ 4 * weightC r := by omega
    calc
      _ ≤ (4 * weightC r) * B ^ 3 := Nat.mul_le_mul hC hrB3
      _ = _ := by ring
  have hCG : (weightC r + 3) * r ≤ weightG r B := by
    unfold weightG
    norm_num only [Nat.reducePow]
    nlinarith
  have hJG : 1000 * weightG r B ≤ weightJ r B := by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow' r 1
    unfold weightJ
    norm_num only [Nat.reducePow]
    nlinarith [Nat.mul_le_mul_left (1000 * weightG r B) hpow]
  have hrJ : r * weightJ r B ≤ B * weightJ r B := Nat.mul_le_mul_right _ hrB
  unfold weightF
  nlinarith [Nat.mul_pos (by omega : 0 < B) hp.2.2.1]

/-- The original long interval leaves room for both the Weyl endpoint term
and the shifted linear geometric term. -/
theorem weight_length_margin {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    weightJ r B + weightModePower r B + 2 ≤ 2 * weightK r B ∧
      weightModePower r B + 1 ≤ weightK r B := by
  have hd := weight_differencing_margin hr hB
  have hp := weight_parameters_pos hr hB
  have hB1 : 1 ≤ B := by omega
  have hJF : weightJ r B ≤ weightF r B := by
    unfold weightF
    nlinarith [Nat.mul_le_mul_right (weightJ r B) hB1]
  have hFK : weightF r B ≤ weightK r B := by
    unfold weightK
    nlinarith [Nat.mul_le_mul_right (weightF r B) hB1]
  omega

end
end GelfondSarnak.Transfer
