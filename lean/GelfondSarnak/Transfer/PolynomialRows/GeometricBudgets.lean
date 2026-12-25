module

public import GelfondSarnak.Transfer.PolynomialRows.PowerSchedule

@[expose] public section

/-! Geometric separation of successive row-selection scales pays all earlier original errors. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Earlier scale exponents have a bounded geometric prefix sum. -/
theorem prefix_scale_sum_le (zeta : ℕ → ℝ) {rho : ℝ}
    (hrho : 0 ≤ rho) (hrhoHalf : rho ≤ 1 / 2) (stage : ℕ)
    (hzeta : ∀ t ≤ stage, 0 ≤ zeta t)
    (hstep : ∀ t < stage, zeta t = rho * zeta (t + 1)) :
    ∑ t ∈ Finset.range stage, zeta t ≤ 2 * rho * zeta stage := by
  induction stage with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) hrho) (hzeta 0 le_rfl)
  | succ stage ih =>
    have hprevious := ih (fun t ht => hzeta t (by omega)) (fun t ht => hstep t (by omega))
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2 * rho * zeta stage + zeta stage := add_le_add hprevious le_rfl
      _ ≤ 2 * zeta stage := by nlinarith [hzeta stage (by omega)]
      _ = 2 * rho * zeta (stage + 1) := by rw [hstep stage (by omega)]; ring

/-- The exact paper geometric ratio is small enough to reserve half of
the final common denominator exponent. -/
theorem prefix_height_exponent_le (zeta : ℕ → ℝ) {omega K : ℝ}
    (homega : 0 < omega) (homegaOne : omega ≤ 1) (hK : 1 ≤ K) (stage : ℕ)
    (hzeta : ∀ t ≤ stage, 0 ≤ zeta t)
    (hstep : ∀ t < stage, zeta t = (omega ^ 5 / (100 * K)) * zeta (t + 1)) :
    K * (∑ t ∈ Finset.range stage, zeta t) ≤ zeta stage * omega ^ 4 / 2 := by
  have hKpos : 0 < K := by linarith
  have hpow : omega ^ 5 ≤ omega ^ 4 := by
    calc
      omega ^ 5 = omega ^ 4 * omega := by ring
      _ ≤ omega ^ 4 * 1 := mul_le_mul_of_nonneg_left homegaOne (by positivity)
      _ = _ := mul_one _
  have hpowOne : omega ^ 5 ≤ 1 := pow_le_one₀ homega.le homegaOne
  have hratio : omega ^ 5 / (100 * K) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * K)).mpr
    nlinarith
  have hsum := prefix_scale_sum_le zeta (by positivity : 0 ≤ omega ^ 5 / (100 * K))
    hratio stage hzeta hstep
  calc
    _ ≤ K * (2 * (omega ^ 5 / (100 * K)) * zeta stage) := mul_le_mul_of_nonneg_left hsum hKpos.le
    _ = zeta stage * omega ^ 5 / 50 := by field_simp; ring
    _ ≤ zeta stage * omega ^ 4 / 2 := by
      have hh := mul_le_mul_of_nonneg_left hpow (hzeta stage le_rfl)
      nlinarith [mul_nonneg (hzeta stage le_rfl) (by positivity : 0 ≤ omega ^ 4)]

/-- Successive tolerances separated by the prescribed factor are decreasing. -/
theorem row_tau_antitone (tau : ℕ → ℝ) {factor : ℝ} (hfactor : 1 ≤ factor)
    (htau : ∀ t, 0 ≤ tau t) (hstep : ∀ t, tau t = factor * tau (t + 1)) : Antitone tau := by
  apply antitone_nat_of_succ_le
  intro t
  rw [hstep t]
  exact le_mul_of_one_le_left (htau (t + 1)) hfactor

/-- Every earlier tolerance has the full one-step separation from the
current scale, regardless of how many original rows have been removed. -/
theorem previous_tau_le (tau : ℕ → ℝ) {factor : ℝ} (hfactor : 1 ≤ factor)
    (htau : ∀ t, 0 ≤ tau t) (hstep : ∀ t, tau t = factor * tau (t + 1))
    {i stage : ℕ} (hi : i < stage) : factor * tau stage ≤ tau i := by
  rw [hstep i]
  exact mul_le_mul_of_nonneg_left ((row_tau_antitone tau hfactor htau hstep) (by omega))
    (by linarith)

/-- The common amplification has an exact power expression. -/
theorem eliminationHeight_power {Y : ℝ} (hY : 0 < Y) (zeta : ℕ → ℝ) (K : ℝ) (stage : ℕ) :
    eliminationHeight (fun t => Y ^ (zeta t * K)) stage =
      2 ^ stage * Y ^ (K * ∑ t ∈ Finset.range stage, zeta t) := by
  induction stage with
  | zero => simp [eliminationHeight]
  | succ stage ih =>
    rw [eliminationHeight_succ, ih, Finset.sum_range_succ, pow_succ]
    calc
      _ = (2 ^ stage * 2) * (Y ^ (zeta stage * K) * Y ^ (K * ∑ t ∈ Finset.range stage, zeta t)) := by ring
      _ = _ := by rw [← Real.rpow_add hY]; congr 2; ring

/-- The complete original error sum is bounded by the most recent
earlier tolerance and the number of actual removals. -/
theorem eliminationError_power_le {Y : ℝ} (hY : 1 ≤ Y)
    (zeta tau : ℕ → ℝ) (K : ℝ) (stage : ℕ) {factor : ℝ}
    (hfactor : 1 ≤ factor) (htau : ∀ t, 0 ≤ tau t)
    (hstep : ∀ t, tau t = factor * tau (t + 1)) :
    eliminationError (fun t => Y ^ (zeta t * K))
      (fun t => Y ^ (-(99 / 100) * tau t)) stage ≤
        (stage : ℝ) * 2 ^ stage *
          Y ^ (K * (∑ t ∈ Finset.range stage, zeta t) - (99 / 100) * factor * tau stage) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hsum : (∑ t ∈ Finset.range stage, Y ^ (-(99 / 100) * tau t)) ≤
      (stage : ℝ) * Y ^ (-(99 / 100) * factor * tau stage) := by
    calc
      _ ≤ ∑ _t ∈ Finset.range stage, Y ^ (-(99 / 100) * factor * tau stage) := by
        apply Finset.sum_le_sum
        intro t ht
        apply Real.rpow_le_rpow_of_exponent_le hY
        have hh := previous_tau_le tau hfactor htau hstep (Finset.mem_range.mp ht)
        linarith
      _ = _ := by simp
  unfold eliminationError
  rw [eliminationHeight_power hYpos]
  calc
    _ ≤ (2 ^ stage * Y ^ (K * ∑ t ∈ Finset.range stage, zeta t)) *
        ((stage : ℝ) * Y ^ (-(99 / 100) * factor * tau stage)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (stage : ℝ) * 2 ^ stage *
        (Y ^ (K * ∑ t ∈ Finset.range stage, zeta t) * Y ^ (-(99 / 100) * factor * tau stage)) := by ring
    _ = _ := by rw [← Real.rpow_add hYpos]; congr 2; ring

end
end GelfondSarnak.Transfer.PolynomialRows
