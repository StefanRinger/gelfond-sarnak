module

public import GelfondSarnak.Geometry.RationalLower
public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # Exact coefficient bounds for both types of upper mixed tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-upper. A mixed rational frequency has the elementary upper bound from its two
denominators. -/
theorem mixed_rational_upper {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    {k l : ℤ} {B V : ℝ} (hB : 0 ≤ B) (hV : 0 < V)
    (hVP : V ≤ P) (hVT : V ≤ T) (hkB : |(k : ℝ)| ≤ B) (hlB : |(l : ℝ)| ≤ B) :
    |(k : ℝ) / P + (l : ℝ) / T| ≤ 2 * B / V := by
  have hPreal : (0 : ℝ) < P := by exact_mod_cast hP
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have htri : |(k : ℝ) / P + (l : ℝ) / T| ≤ |(k : ℝ) / P| + |(l : ℝ) / T| := by
    simpa only [sub_neg_eq_add, sub_zero, zero_sub, abs_neg, zero_add] using
      abs_sub_le ((k : ℝ) / P) 0 (-((l : ℝ) / T))
  rw [abs_div, abs_of_pos hPreal, abs_div, abs_of_pos hTreal] at htri
  have hk : |(k : ℝ)| / P ≤ B / V :=
    (div_le_div_of_nonneg_right hkB hPreal.le).trans (div_le_div_of_nonneg_left hB hV hVP)
  have hl : |(l : ℝ)| / T ≤ B / V :=
    (div_le_div_of_nonneg_right hlB hTreal.le).trans (div_le_div_of_nonneg_left hB hV hVT)
  calc
    _ ≤ B / V + B / V := htri.trans (add_le_add hk hl)
    _ = _ := by ring

/-- Paper: b:mb-upper, b:mb-moderatecoefficient. The scaled mixed coefficient has simultaneous exact
upper and lower bounds. -/
theorem scaled_mixed_rational_bounds {P T R : ℕ} (hP : 0 < P) (hT : 0 < T)
    (s : ℕ) {coefficient B V : ℝ} (hcoefficient : 0 ≤ coefficient) (hB : 1 ≤ B) (hV : 0 < V)
    (hVP : V ≤ P) (hVT : V ≤ T) {k l : ℤ} (hl : l ≠ 0)
    (hkB : |(k : ℝ)| ≤ B) (hlB : |(l : ℝ)| ≤ B)
    (hne : k * (T : ℤ) + l * (P : ℤ) ≠ 0) :
    coefficient * (R : ℝ) ^ s / (2 * B * (T : ℝ) ^ 2) ≤
        |coefficient * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ∧
      |coefficient * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ≤
        2 * coefficient * (R : ℝ) ^ s * B / V := by
  have hscale : 0 ≤ coefficient * (R : ℝ) ^ s := mul_nonneg hcoefficient (pow_nonneg (Nat.cast_nonneg _) _)
  rw [abs_mul, abs_of_nonneg hscale]
  constructor
  · have h := mul_le_mul_of_nonneg_left (mixed_rational_lower hP hT hl hB hkB hne) hscale
    convert h using 1 <;> ring
  · have h := mul_le_mul_of_nonneg_left
      (mixed_rational_upper hP hT (zero_le_one.trans hB) hV hVP hVT hkB hlB) hscale
    convert h using 1 <;> ring

/-- Paper: b:mb-upper. The lower coefficient expression has precisely the exponent shown in the
paper. -/
theorem coefficient_lower_rpow_identity {N p : ℝ} (hN : 0 < N) (hp : 0 < p)
    (s : ℕ) (A rho nu target : ℝ) :
    A * (N ^ rho / p) ^ s / (2 * N ^ nu * (N ^ target) ^ 2) =
      A / (2 * p ^ s) * N ^ ((s : ℝ) * rho - nu - 2 * target) := by
  rw [div_pow, Parameters.rpow_nat_power hN.le, Parameters.rpow_nat_power hN.le]
  rw [Real.rpow_sub hN, Real.rpow_sub hN]
  have hp0 : p ^ s ≠ 0 := (pow_pos hp _).ne'
  have hpow : N ^ (rho * (s : ℝ)) = N ^ ((s : ℝ) * rho) := by rw [mul_comm]
  rw [hpow]
  norm_num
  field_simp

/-- Paper: b:mb-upper. The upper coefficient expression has precisely the exponent shown in the
paper. -/
theorem coefficient_upper_rpow_identity {N : ℝ} (hN : 0 < N)
    (s : ℕ) (coefficientPower rho nu minimum : ℝ) :
    2 * N ^ coefficientPower * (N ^ rho) ^ s * N ^ nu / N ^ minimum =
      2 * N ^ (coefficientPower + (s : ℝ) * rho + nu - minimum) := by
  rw [Parameters.rpow_nat_power hN.le, Real.rpow_sub hN, Real.rpow_add hN, Real.rpow_add hN]
  have heq : N ^ (rho * (s : ℝ)) = N ^ ((s : ℝ) * rho) := by rw [mul_comm]
  rw [heq]
  ring

/-- Paper: b:mb-upper, b:mb-moderatecoefficient. All coefficient and modulus size hypotheses are
propagated without losing powers. -/
theorem scaled_mixed_rpow_bounds {P T R : ℕ} (hP : 0 < P) (hT : 0 < T) (s : ℕ)
    {N p A coefficient coefficientPower rho nu target minimum : ℝ}
    (hN : 1 ≤ N) (hp : 0 < p) (hA : 0 < A) (hnu : 0 ≤ nu)
    (hAcoefficient : A ≤ coefficient) (hcoefficient : coefficient ≤ N ^ coefficientPower)
    (hRlower : N ^ rho / p ≤ (R : ℝ)) (hRupper : (R : ℝ) ≤ N ^ rho)
    (hTupper : (T : ℝ) ≤ N ^ target)
    (hPminimum : N ^ minimum ≤ P) (hTminimum : N ^ minimum ≤ T)
    {k l : ℤ} (hl : l ≠ 0) (hkB : |(k : ℝ)| ≤ N ^ nu) (hlB : |(l : ℝ)| ≤ N ^ nu)
    (hne : k * (T : ℤ) + l * (P : ℤ) ≠ 0) :
    A / (2 * p ^ s) * N ^ ((s : ℝ) * rho - nu - 2 * target) ≤
        |coefficient * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ∧
      |coefficient * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ≤
        2 * N ^ (coefficientPower + (s : ℝ) * rho + nu - minimum) := by
  have hNpos := zero_lt_one.trans_le hN
  have hcoefficient0 : 0 ≤ coefficient := (hA.trans_le hAcoefficient).le
  have hTone : (0 : ℝ) < T := by exact_mod_cast hT
  have hB : 1 ≤ N ^ nu := Real.one_le_rpow hN hnu
  obtain ⟨hlow, hupp⟩ := scaled_mixed_rational_bounds (R := R) hP hT s hcoefficient0 hB
    (Real.rpow_pos_of_pos hNpos minimum) hPminimum hTminimum hl hkB hlB hne
  constructor
  · rw [← coefficient_lower_rpow_identity hNpos hp]
    apply le_trans ?_ hlow
    have hRpow := pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hNpos.le rho) hp.le) hRlower s
    have hnum := mul_le_mul hAcoefficient hRpow
      (pow_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le rho) hp.le) s) hcoefficient0
    have hTpow := pow_le_pow_left₀ hTone.le hTupper 2
    have hden := mul_le_mul_of_nonneg_left hTpow (by positivity : 0 ≤ 2 * N ^ nu)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  · apply hupp.trans
    rw [← coefficient_upper_rpow_identity hNpos]
    have hRpow := pow_le_pow_left₀ (Nat.cast_nonneg R) hRupper s
    have hnum := mul_le_mul hcoefficient hRpow (pow_nonneg (Nat.cast_nonneg R) s)
      (Real.rpow_nonneg hNpos.le coefficientPower)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 2))
      (Real.rpow_nonneg hNpos.le nu)
    apply div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le minimum)
    nlinarith only [h]

end GelfondSarnak.TestGeometry
