module

public import GelfondSarnak.Drawing.Upper.Polynomial
public import GelfondSarnak.Geometry.UpperBudgets
public import GelfondSarnak.Parameters.Exponents

@[expose] public section

/-! # The prescribed leaf exponents pay the upper-law Fourier costs -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Filter
open scoped BigOperators

/-- Paper: b:sp-upperdraw. The exact normalization exponent of the upper tensor tent. -/
def upperLossPower (m s E : ℕ) : ℕ := m * (2 + (s - 1) * E)

/-- Paper: b:sp-upperdraw. At the actual next-variable scale, normalization is precisely a fixed
power of the common radix. -/
theorem upperRadius_loss_power {Q : ℕ} (hQ : 0 < Q) (m s E : ℕ) :
    (upperRadius Q ((Q : ℝ) ^ E) (s - 1) ^ m)⁻¹ = (Q : ℝ) ^ upperLossPower m s E := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold upperRadius upperLossPower
  rw [← mul_inv, inv_pow, inv_inv, ← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  ring

/-- Paper: b:sp-inherit. The large backward multiplier pays the complete tent normalization and the
target Fourier saving. -/
theorem leaf_weyl_loss_margin {s m : ℕ} (hs : 2 ≤ s) (K e : ℕ)
    (hm : m ≤ (K + s + 5) ^ s) :
    ((upperLossPower m s (Parameters.leafExponent s K (e + 1)) : ℝ) + 20) *
      ((2 ^ (s - 1) : ℕ) : ℝ) <
      (Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s) := by
  let M : ℝ := ((K + s + 5) ^ s : ℕ)
  let E : ℝ := Parameters.leafExponent s K (e + 1)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := by linarith
  have hM : 1 ≤ M := by
    dsimp only [M]
    exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ K + s + 5) (n := s))
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hmR : (m : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hm
  have hsub : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  have hloss : (upperLossPower m s (Parameters.leafExponent s K (e + 1)) : ℝ) + 20 ≤
      2 * s * M * (E + 10) := by
    have hfirst := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub hE) (Nat.cast_nonneg m)
    have hsecond := mul_le_mul_of_nonneg_right hmR (show 0 ≤ 2 + (s : ℝ) * E by positivity)
    dsimp only [upperLossPower]
    push_cast
    change (m : ℝ) * (2 + ((s - 1 : ℕ) : ℝ) * E) + 20 ≤ 2 * s * M * (E + 10)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (mul_nonneg (zero_le_one.trans hM) hE)]
  have hpow : (((2 ^ (s - 1) : ℕ) : ℝ)) ≤ ((2 ^ s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le s 1))
  have hpowpos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
  apply (lt_div_iff₀ (by positivity : 0 < 100 * (s : ℝ))).mpr
  have hleft := mul_le_mul hloss hpow (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * (s : ℝ) * M * (E + 10))
  have hscaled := mul_le_mul_of_nonneg_right hleft (by positivity : 0 ≤ 100 * (s : ℝ))
  have heq : (Parameters.leafDifferenceExponent s K e : ℝ) =
      1000000 * (s : ℝ) ^ 2 * ((2 ^ s : ℕ) : ℝ) * M * (E + 10) := by
    simp only [Parameters.leafDifferenceExponent, Parameters.leafMultiplier, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_pow, M, E]
  rw [heq]
  have hpositive : 0 < (s : ℝ) ^ 2 * ((2 ^ s : ℕ) : ℝ) * M * (E + 10) := by positivity
  nlinarith only [hscaled, hpositive]

/-- Paper: b:sp-inherit. Every prescribed leaf exponent is at least one thousand. -/
theorem leafDifferenceExponent_ge_thousand {s : ℕ} (hs : 2 ≤ s) (K e : ℕ) :
    1000 ≤ Parameters.leafDifferenceExponent s K e := by
  have hs1 : 1 ≤ s ^ 2 := one_le_pow₀ (by omega)
  have htwo : 1 ≤ 2 ^ s := one_le_pow₀ (by decide)
  have hM : 1 ≤ (K + s + 5) ^ s := one_le_pow₀ (by omega)
  have hE : 1 ≤ Parameters.leafExponent s K (e + 1) + 10 := by omega
  have hprod := one_le_mul (one_le_mul (one_le_mul hs1 htwo) hM) hE
  have hh := Nat.mul_le_mul_left 1000000 hprod
  unfold Parameters.leafDifferenceExponent Parameters.leafMultiplier
  nlinarith only [hh]

/-- Paper: b:sp-inherit. The frequency-eight test and every differencing multiplier stay strictly
inside the inherited index range. -/
theorem leaf_frequency_exponent_margin {s : ℕ} (hs : 2 ≤ s) (K e : ℕ) :
    8 + ((s - 1 : ℕ) : ℝ) * ((Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s)) <
      (Parameters.leafDifferenceExponent s K e : ℝ) / 10 := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hF : (1000 : ℝ) ≤ Parameters.leafDifferenceExponent s K e := by
    exact_mod_cast leafDifferenceExponent_ge_thousand hs K e
  have hsub : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  have hmult := mul_le_mul_of_nonneg_right hsub
    (show 0 ≤ (Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s) by positivity)
  have heq : (s : ℝ) * ((Parameters.leafDifferenceExponent s K e : ℝ) / (100 * s)) =
      (Parameters.leafDifferenceExponent s K e : ℝ) / 100 := by field_simp
  rw [heq] at hmult
  linarith

end GelfondSarnak.Drawing
