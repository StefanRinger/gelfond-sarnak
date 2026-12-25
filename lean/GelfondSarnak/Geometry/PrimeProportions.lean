module

public import GelfondSarnak.Geometry.TargetRange
public import GelfondSarnak.Foundation.MultiplicativeBases

@[expose] public section

/-! # Prime-proportion vectors distinguish independent integer bases -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open scoped BigOperators

/-- Paper: b:mb-parameters, b:mb-nonzero. The logarithmic proportion carried by one prime. -/
def primeProportion (q p : ℕ) : ℝ := (q.factorization p : ℝ) * Real.log p / Real.log q

/-- Paper: b:mb-parameters. A prime part never exceeds the whole positive integer. -/
theorem factorization_log_le {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  have hdiv : p ^ n.factorization p ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hle : ((p ^ n.factorization p : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn hdiv
  have hpow : 0 < ((p ^ n.factorization p : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos _
  have h := Real.log_le_log hpow hle
  simpa only [Nat.cast_pow, Real.log_pow] using h

/-- Paper: b:mb-parameters. Every prime proportion lies in the unit interval. -/
theorem primeProportion_bounds {q : ℕ} (hq : 2 ≤ q) (p : ℕ) :
    0 ≤ primeProportion q p ∧ primeProportion q p ≤ 1 := by
  have hqlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  by_cases hp : p.Prime
  · have hplog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hplog.le) hqlog.le
    · exact (div_le_one hqlog).mpr (factorization_log_le (by omega) hp)
  · simp [primeProportion, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Paper: b:mb-parameters. A prime dividing the selected base has a positive proportion. -/
theorem primeProportion_pos {q p : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (hdiv : p ∣ q) :
    0 < primeProportion q p := by
  unfold primeProportion
  exact div_pos
    (mul_pos (by exact_mod_cast hp.factorization_pos_of_dvd (by omega : q ≠ 0) hdiv)
      (Real.log_pos (by exact_mod_cast hp.one_lt)))
    (Real.log_pos (by exact_mod_cast hq))

/-- Paper: b:mb-nonzero. Cancelling the prime logarithm converts equality of proportions into an
exact cross relation. -/
theorem primeProportion_eq_iff {q r p : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (hp : p.Prime) :
    primeProportion q p = primeProportion r p ↔
      (q.factorization p : ℝ) * Real.log r = (r.factorization p : ℝ) * Real.log q := by
  have hqlog : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have hrlog : Real.log (r : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hr)).ne'
  have hplog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  unfold primeProportion
  rw [div_eq_div_iff hqlog hrlog]
  constructor
  · intro h
    apply mul_right_cancel₀ hplog
    linear_combination h
  · intro h
    linear_combination Real.log (p : ℝ) * h

/-- Paper: b:mb-parameters. Equal prime-proportion vectors imply multiplicative dependence. -/
theorem dependent_of_primeProportions_eq {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (heq : ∀ p : ℕ, p.Prime → primeProportion q p = primeProportion r p) :
    MultiplicativelyDependent q r := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hqp : 0 < q.factorization p := hp.factorization_pos_of_dvd (by omega) hpdvd
  have hcross := (primeProportion_eq_iff hq hr hp).mp (heq p hp)
  have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hrlog : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr)
  have hrp : 0 < r.factorization p := by
    by_contra h
    have hz : r.factorization p = 0 := by omega
    have hpos : 0 < (q.factorization p : ℝ) * Real.log r :=
      mul_pos (by exact_mod_cast hqp) hrlog
    simp only [hz, Nat.cast_zero, zero_mul] at hcross
    linarith
  refine ⟨r.factorization p, q.factorization p, hrp, hqp, ?_⟩
  apply Nat.eq_of_factorization_eq (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))
  intro ell
  rw [Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hell : ell.Prime
  · have hcrossEll := (primeProportion_eq_iff hq hr hell).mp (heq ell hell)
    have hreal : (r.factorization p : ℝ) * q.factorization ell =
        (q.factorization p : ℝ) * r.factorization ell := by
      apply mul_right_cancel₀ hqlog.ne'
      linear_combination (q.factorization p : ℝ) * hcrossEll -
        (q.factorization ell : ℝ) * hcross
    exact_mod_cast hreal
  · simp [Nat.factorization_eq_zero_of_not_prime _ hell]

/-- Paper: b:mb-parameters. Independent bases differ at a prime coordinate. -/
theorem exists_primeProportion_ne {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hindep : ¬ MultiplicativelyDependent q r) :
    ∃ p : ℕ, p.Prime ∧ primeProportion q p ≠ primeProportion r p := by
  by_contra h
  push_neg at h
  exact hindep (dependent_of_primeProportions_eq hq hr h)

/-- Paper: b:mb-nonzero. Passing to positive grid powers does not change prime proportions. -/
theorem primeProportion_pow {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (p : ℕ) :
    primeProportion (q ^ k) p = primeProportion q p := by
  have hqlog : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have hkreal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold primeProportion
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Real.log_pow]
  field_simp

/-- Paper: b:mb-nonzero. The prime part of a grid power is its logarithmic height times the fixed
proportion. -/
theorem log_power_mul_primeProportion {q : ℕ} (hq : 2 ≤ q) (k p : ℕ) :
    Real.log ((q ^ k : ℕ) : ℝ) * primeProportion q p =
      ((q ^ k).factorization p : ℝ) * Real.log p := by
  have hqlog : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  unfold primeProportion
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Real.log_pow]
  field_simp

end GelfondSarnak.TestGeometry
