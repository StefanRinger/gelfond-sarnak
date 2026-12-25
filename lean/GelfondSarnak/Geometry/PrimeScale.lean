module

public import GelfondSarnak.Geometry.PrimeProportions

@[expose] public section

/-! # Exact prime-power scales and logarithmic prime-part bounds -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-commonmodulus. The exponent in the distinguished prime-power scale. -/
def primeScaleHeight (p : ℕ) (N rho : ℝ) : ℕ := ⌊rho * Real.logb (p : ℝ) N⌋₊

/-- Paper: b:mb-commonmodulus. The floor loses strictly less than one prime exponent. -/
theorem primeScaleHeight_bounds {p : ℕ} (hp : 2 ≤ p) {N rho : ℝ}
    (hN : 1 ≤ N) (hrho : 0 ≤ rho) :
    (primeScaleHeight p N rho : ℝ) ≤ rho * Real.logb (p : ℝ) N ∧
      rho * Real.logb (p : ℝ) N < (primeScaleHeight p N rho : ℝ) + 1 := by
  have hnonneg : 0 ≤ rho * Real.logb (p : ℝ) N :=
    mul_nonneg hrho (Real.logb_nonneg (by exact_mod_cast hp) hN)
  exact ⟨Nat.floor_le hnonneg, Nat.lt_floor_add_one _⟩

/-- Paper: b:mb-commonmodulus. The distinguished prime scale differs from the intended real power by
at most one factor of the prime. -/
theorem primeScale_bounds {p : ℕ} (hp : 2 ≤ p) {N rho : ℝ}
    (hN : 1 ≤ N) (hrho : 0 ≤ rho) :
    N ^ rho / p ≤ ((p ^ primeScaleHeight p N rho : ℕ) : ℝ) ∧
      ((p ^ primeScaleHeight p N rho : ℕ) : ℝ) ≤ N ^ rho := by
  have hpreal : 1 < (p : ℝ) := by exact_mod_cast hp
  obtain ⟨hupper, hlower⟩ := primeScaleHeight_bounds hp hN hrho
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  constructor
  · calc
      N ^ rho / p = (p : ℝ) ^ (rho * Real.logb (p : ℝ) N - 1) := by
        rw [Real.rpow_sub_one (by positivity), rpow_logarithmic_scale hp (by linarith)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hpreal.le (by linarith)
  · calc
      (p : ℝ) ^ (primeScaleHeight p N rho : ℝ) ≤
          (p : ℝ) ^ (rho * Real.logb (p : ℝ) N) :=
        Real.rpow_le_rpow_of_exponent_le hpreal.le hupper
      _ = _ := rpow_logarithmic_scale hp (by linarith) rho

/-- Paper: b:mb-commonmodulus. The prime exponent multiplied by its logarithm never exceeds the
intended logarithmic scale. -/
theorem primeScale_log_upper {p : ℕ} (hp : 2 ≤ p) {N rho : ℝ}
    (hN : 1 ≤ N) (hrho : 0 ≤ rho) :
    (primeScaleHeight p N rho : ℝ) * Real.log p ≤ rho * Real.log N := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have h := mul_le_mul_of_nonneg_right (primeScaleHeight_bounds hp hN hrho).1 hlog.le
  have heq : rho * Real.logb (p : ℝ) N * Real.log p = rho * Real.log N := by
    unfold Real.logb
    field_simp
  rwa [heq] at h

/-- Paper: b:mb-commonmodulus. The prime part of a rounded lower modulus retains the full intended
lower scale. -/
theorem rounded_prime_part_lower {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k)
    {N a : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ a) (p : ℕ) :
    a * Real.log N * primeProportion q p ≤
      (((q ^ k) ^ ceilingHeight (q ^ k) N a).factorization p : ℝ) * Real.log p := by
  have hQ : 2 ≤ q ^ k := (le_trans hq (Nat.le_self_pow hk.ne' q))
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hsize := (ceiling_modulus_bounds hQ hN ha).1
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos a) hsize
  rw [Real.log_rpow hNpos] at hlog
  have h := mul_le_mul_of_nonneg_right hlog (primeProportion_bounds hq p).1
  calc
    a * Real.log N * primeProportion q p ≤
        Real.log ((((q ^ k) ^ ceilingHeight (q ^ k) N a : ℕ)) : ℝ) * primeProportion q p := h
    _ = _ := by
      rw [← primeProportion_pow hq hk p]
      exact log_power_mul_primeProportion hQ _ p

/-- Paper: b:mb-commonmodulus. Every prime part of a foreign rounded modulus is at most the grid
rounding factor times the prescribed scale. -/
theorem rounded_prime_part_upper {Q p : ℕ} (hQ : 2 ≤ Q) (hp : p.Prime)
    {N a : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ a) :
    ((Q ^ ceilingHeight Q N a).factorization p : ℝ) * Real.log p ≤
      Real.log (Q : ℝ) + a * Real.log N := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hM : 0 < Q ^ ceilingHeight Q N a := pow_pos (by omega) _
  calc
    ((Q ^ ceilingHeight Q N a).factorization p : ℝ) * Real.log p ≤
        Real.log ((Q ^ ceilingHeight Q N a : ℕ) : ℝ) := factorization_log_le hM hp
    _ ≤ Real.log ((Q : ℝ) * N ^ a) :=
      Real.log_le_log (by exact_mod_cast hM) (ceiling_modulus_bounds hQ hN ha).2
    _ = _ := by rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hNpos a).ne',
      Real.log_rpow hNpos]

end GelfondSarnak.TestGeometry
