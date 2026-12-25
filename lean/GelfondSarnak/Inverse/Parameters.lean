module

public import GelfondSarnak.Foundation.CharactersCore

@[expose] public section

/-! # The prescribed power budgets in the simultaneous inverse estimate -/

set_option autoImplicit false

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. The prescribed exponent `C_d=100^(d+1)`. -/
def inverseExponent (d : ℕ) : ℕ := 100 ^ (d + 1)

/-- Paper: a:weyl-inverse. One degree step multiplies the exponent by one hundred. -/
theorem inverseExponent_succ (d : ℕ) : inverseExponent (d + 1) = 100 * inverseExponent d := by
  unfold inverseExponent
  rw [pow_succ]
  omega

/-- Paper: a:weyl-inverse. Every prescribed budget is at least one hundred. -/
theorem inverseExponent_ge (d : ℕ) : 100 ≤ inverseExponent d := by
  unfold inverseExponent
  exact Nat.le_self_pow (by omega) _

/-- Paper: a:weyl-inverse. The previous-degree budget already exceeds the next degree. -/
theorem degree_le_inverseExponent (d : ℕ) : d + 1 ≤ inverseExponent d := by
  unfold inverseExponent
  exact ((d + 1).lt_pow_self (by norm_num : 1 < 100)).le

/-- Paper: a:weyl-inverse. Multiplying two positive power budgets adds their exponents. -/
theorem power_budget_mul {T : ℝ} (hT : 1 ≤ T) {a b c : ℕ} (h : a + b ≤ c) :
    T ^ a * T ^ b ≤ T ^ c := by
  rw [← pow_add]
  exact pow_le_pow_right₀ hT h

/-- Paper: a:weyl-inverse. Consuming a power budget leaves a prescribed reciprocal margin. -/
theorem reciprocal_power_budget {T : ℝ} (hT : 1 ≤ T) {a b c : ℕ} (h : b + c ≤ a) :
    (T ^ a)⁻¹ * T ^ b ≤ (T ^ c)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hh : T ^ b / T ^ a ≤ 1 / T ^ c :=
    (div_le_div_iff₀ (pow_pos hT0 a) (pow_pos hT0 c)).2 (by
      simpa only [one_mul] using power_budget_mul hT h)
  calc
    (T ^ a)⁻¹ * T ^ b = T ^ b / T ^ a := by ring
    _ ≤ 1 / T ^ c := hh
    _ = (T ^ c)⁻¹ := one_div _

/-- Paper: a:weyl-inverse. A small input error remains small after multiplying by a permitted power.
-/
theorem scaled_noise_budget {T eta : ℝ} (hT : 1 ≤ T) {a b c : ℕ}
    (heta : eta ≤ (T ^ a)⁻¹) (h : b + c ≤ a) :
    eta * T ^ b ≤ (T ^ c)⁻¹ := by
  have hT0 : 0 ≤ T := by linarith
  exact (mul_le_mul_of_nonneg_right heta (pow_nonneg hT0 b)).trans (reciprocal_power_budget hT h)

/-- Paper: a:weyl-inverse. Every positive power of a scale at least eight is still at least eight.
-/
theorem eight_le_scale_pow {T : ℝ} (hT : 8 ≤ T) {C : ℕ} (hC : 1 ≤ C) : 8 ≤ T ^ C := by
  exact hT.trans (le_self_pow₀ (by linarith) (by omega))

/-- Paper: a:weyl-inverse. Both the degree factor and the binomial growth fit the previous exponent
budget. -/
theorem degree_factors_le_budget {T : ℝ} (hT : 8 ≤ T) (d : ℕ) :
    ((d + 1 : ℕ) : ℝ) ≤ T ^ inverseExponent d ∧ (2 : ℝ) ^ (d + 1) ≤ T ^ inverseExponent d := by
  have h2 : (2 : ℝ) ^ (d + 1) ≤ T ^ inverseExponent d :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ T) (d + 1)).trans
      (pow_le_pow_right₀ (by linarith) (degree_le_inverseExponent d))
  have hd : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast (d + 1).lt_two_pow_self.le
  exact ⟨hd.trans h2, h2⟩

/-- Paper: a:weyl-inverse. A common-multiplier fiber keeps density at least `T^(-5C)`. -/
theorem common_fiber_density_budget {T Y : ℝ} (hT : 1 ≤ T) (hY : 0 ≤ Y)
    {C : ℕ} (hC : 4 ≤ C) :
    T ^ (4 * C) * (Y / T ^ (5 * C)) ≤ Y / T ^ 4 := by
  have hT0 : 0 < T := by linarith
  have he : T ^ (4 * C) * (Y / T ^ (5 * C)) = Y / T ^ C := by
    rw [show 5 * C = 4 * C + C by omega, pow_add]
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_left hY (pow_pos hT0 4) (pow_le_pow_right₀ hT hC)

end GelfondSarnak
