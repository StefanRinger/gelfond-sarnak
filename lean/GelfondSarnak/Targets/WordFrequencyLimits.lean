import GelfondSarnak.Targets.WordFrequencies
import GelfondSarnak.Arithmetic.PrimeBounds

/-! # Power errors and finite initial changes in word frequencies

Prime normalization uses only the proved elementary Chebyshev lower bound.
The finite initial error is controlled by log N / N and hence by a fixed
negative half power. No prime number theorem or GRH is used.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.Targets

private theorem nat_rpow_neg_tendsto_zero (saving : ℝ) (hsaving : 0 < saving) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-saving)) atTop (𝓝 (0 : ℝ)) :=
  (tendsto_rpow_neg_atTop hsaving).comp tendsto_natCast_atTop_atTop

/-- Paper: def:words, a:glob-prime-bounds, b:def-words.
Both original normalization denominators are positive from N = 3. -/
theorem wordSamplingCount_pos (N : ℕ) (hN : 3 ≤ N) (primeStarts : Bool) :
    (0 : ℝ) < wordSamplingCount N primeStarts := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  cases primeStarts with
  | false => simpa only [wordSamplingCount, Bool.false_eq_true, ite_false] using hNpos
  | true =>
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hsmall : 0 < (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by positivity
      simpa only [wordSamplingCount, ite_true] using
        hsmall.trans_le (Arithmetic.primeCount_lower N hN)

/-- Paper: def:words, a:glob-prime-bounds, b:def-words.
The inverse number of integer or prime starts is controlled by a fixed
negative half power, including the actual prime-count denominator. -/
theorem wordSamplingCount_inverse_bound (N : ℕ) (hN : 3 ≤ N) (primeStarts : Bool) :
    1 / (wordSamplingCount N primeStarts : ℝ) ≤
      (1 + 6 / Real.log 2) * (N : ℝ) ^ (-1 / 2 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpower : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
  cases primeStarts with
  | false =>
      simp only [wordSamplingCount, Bool.false_eq_true, ite_false]
      calc
        _ = (N : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ (N : ℝ) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNone (by norm_num)
        _ ≤ _ := by
          have hcoef : (1 : ℝ) ≤ 1 + 6 / Real.log 2 := by
            have : (0 : ℝ) ≤ 6 / Real.log 2 := by positivity
            linarith
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hpower
  | true =>
      simp only [wordSamplingCount, ite_true]
      have hlog : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hsmall : 0 < (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by positivity
      have hlogBound : Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
            Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num)
          _ = _ := by ring
      have hhalf : (N : ℝ) ^ (-1 / 2 : ℝ) =
          (N : ℝ) ^ (1 / 2 : ℝ) / N := by
        rw [show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by ring,
          Real.rpow_sub hNpos, Real.rpow_one]
      calc
        _ ≤ 1 / ((Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ)) :=
          one_div_le_one_div_of_le hsmall (Arithmetic.primeCount_lower N hN)
        _ = (3 / Real.log 2) * (Real.log (N : ℝ) / N) := by
          field_simp [hNpos.ne', hlogTwo.ne', hlog.ne']
          <;> ring
        _ ≤ (3 / Real.log 2) * ((2 * (N : ℝ) ^ (1 / 2 : ℝ)) / N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogBound hNpos.le)
            (by positivity)
        _ = (6 / Real.log 2) * (N : ℝ) ^ (-1 / 2 : ℝ) := by rw [hhalf]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hpower

/-- Paper: def:words, b:def-words.
A bounded number of exceptional starts has vanishing relative mass for
both the integer and the actual prime sampling convention. -/
theorem wordSamplingCount_inverse_tendsto_zero (primeStarts : Bool) :
    Tendsto (fun N : ℕ => 1 / (wordSamplingCount N primeStarts : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have hlimit : Tendsto (fun N : ℕ =>
      (1 + 6 / Real.log 2) * (N : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, neg_div] using
      (nat_rpow_neg_tendsto_zero (1 / 2) (by norm_num)).const_mul (1 + 6 / Real.log 2)
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg zero_le_one (Nat.cast_nonneg _))) _ hlimit
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  exact wordSamplingCount_inverse_bound N hN primeStarts

/-- Paper: def:words, b:def-words.
Counts whose absolute difference is bounded have the same normalized
limit under either unchanged starting-index convention. -/
theorem normalizedCount_difference_tendsto_zero
    (first second : ℕ → ℕ) (bound : ℝ)
    (hbound : ∀ N, |(first N : ℝ) - second N| ≤ bound) (primeStarts : Bool) :
    Tendsto (fun N => (first N : ℝ) / wordSamplingCount N primeStarts -
      (second N : ℝ) / wordSamplingCount N primeStarts) atTop (𝓝 (0 : ℝ)) := by
  have hlimit : Tendsto (fun N : ℕ =>
      bound * (1 / (wordSamplingCount N primeStarts : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (wordSamplingCount_inverse_tendsto_zero primeStarts).const_mul bound
  apply squeeze_zero_norm' _ hlimit
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  rw [Real.norm_eq_abs, ← sub_div, abs_div,
    abs_of_pos (wordSamplingCount_pos N hN primeStarts)]
  calc
    _ ≤ bound / wordSamplingCount N primeStarts :=
      div_le_div_of_nonneg_right (hbound N) (wordSamplingCount_pos N hN primeStarts).le
    _ = _ := by ring

/-- Paper: def:words, b:def-words.
An initial change of a total sequence preserves every existing word limit. -/
theorem wordFrequency_tendsto_of_agree_from {alphabet : Type*}
    (first second : ℕ → alphabet) (start : ℕ)
    (hagree : ∀ n, start ≤ n → first n = second n)
    {length : ℕ} (word : Fin length → alphabet) (primeStarts : Bool) (density : ℝ)
    (hsecond : Tendsto (fun N => wordFrequency second word N primeStarts) atTop (𝓝 density)) :
    Tendsto (fun N => wordFrequency first word N primeStarts) atTop (𝓝 density) := by
  have hdifference := normalizedCount_difference_tendsto_zero
    (fun N => wordCount first word N primeStarts)
    (fun N => wordCount second word N primeStarts) start
    (fun N => wordCount_sub_le_of_agree_from first second start hagree word N primeStarts)
    primeStarts
  simpa only [wordFrequency, sub_add_cancel, zero_add] using hdifference.add hsecond

/-- Paper: def:words, b:def-words.
Integer-start normality survives every finite initial change. -/
theorem WordNormal.of_agree_from {alphabet : Type*} [Fintype alphabet]
    {first second : ℕ → alphabet} (hsecond : WordNormal second)
    (start : ℕ) (hagree : ∀ n, start ≤ n → first n = second n) : WordNormal first := by
  intro length hlength word
  exact wordFrequency_tendsto_of_agree_from first second start hagree word false _
    (hsecond length hlength word)

/-- Paper: def:words, b:def-words.
Prime-start normality survives every finite initial change. -/
theorem PrimeWordNormal.of_agree_from {alphabet : Type*} [Fintype alphabet]
    {first second : ℕ → alphabet} (hsecond : PrimeWordNormal second)
    (start : ℕ) (hagree : ∀ n, start ≤ n → first n = second n) : PrimeWordNormal first := by
  intro length hlength word
  exact wordFrequency_tendsto_of_agree_from first second start hagree word true _
    (hsecond length hlength word)

/-- Paper: master:B, b:cor-digit-normality, b:main-integers. A positive power error
in the exact integer count implies the stated relative frequency. -/
theorem integer_count_frequency_tendsto (count : ℕ → ℕ) (density C saving : ℝ)
    (hsaving : 0 < saving)
    (herror : ∀ᶠ N : ℕ in atTop,
      |(count N : ℝ) - (N : ℝ) * density| ≤ C * (N : ℝ) ^ (1 - saving)) :
    Tendsto (fun N => (count N : ℝ) / N) atTop (𝓝 density) := by
  have hlimit : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-saving)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (nat_rpow_neg_tendsto_zero saving hsaving).const_mul C
  have hcenter : Tendsto (fun N : ℕ => (count N : ℝ) / N - density)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm' _ hlimit
    filter_upwards [herror, eventually_ge_atTop (1 : ℕ)] with N herror hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hidentity : (count N : ℝ) / N - density =
        ((count N : ℝ) - (N : ℝ) * density) / N := by
      field_simp [hNpos.ne']
    rw [hidentity, Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
    calc
      _ ≤ (C * (N : ℝ) ^ (1 - saving)) / N :=
        div_le_div_of_nonneg_right herror hNpos.le
      _ = C * (N : ℝ) ^ (-saving) := by
        rw [show 1 - saving = -saving + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
        field_simp [hNpos.ne']
        <;> ring
  simpa only [sub_add_cancel, zero_add] using
    hcenter.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => density) atTop (𝓝 density))

/-- Paper: master:B, b:cor-digit-normality, a:glob-prime-bounds, b:main-primes. The exact
prime-count main term and the sharp prime error imply the relative word frequency using only the
elementary prime-count lower bound.
-/
theorem prime_count_frequency_tendsto (count : ℕ → ℕ) (density C saving : ℝ)
    (hC : 0 ≤ C) (hsaving : 0 < saving)
    (herror : ∀ᶠ N : ℕ in atTop,
      |(count N : ℝ) - (primeCount N : ℝ) * density| ≤
        C * (N : ℝ) ^ (1 - saving) / Real.log (N : ℝ)) :
    Tendsto (fun N => (count N : ℝ) / primeCount N) atTop (𝓝 density) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlimit : Tendsto (fun N : ℕ => (3 * C / Real.log 2) * (N : ℝ) ^ (-saving))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (nat_rpow_neg_tendsto_zero saving hsaving).const_mul (3 * C / Real.log 2)
  have hcenter : Tendsto (fun N : ℕ => (count N : ℝ) / primeCount N - density)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm' _ hlimit
    filter_upwards [herror, eventually_ge_atTop (3 : ℕ)] with N herror hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hprime : (0 : ℝ) < primeCount N := by
      simpa only [wordSamplingCount, ite_true] using wordSamplingCount_pos N hN true
    have hsmall : 0 < (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by positivity
    have hidentity : (count N : ℝ) / primeCount N - density =
        ((count N : ℝ) - (primeCount N : ℝ) * density) / primeCount N := by
      field_simp [hprime.ne']
    rw [hidentity, Real.norm_eq_abs, abs_div, abs_of_pos hprime]
    calc
      _ ≤ (C * (N : ℝ) ^ (1 - saving) / Real.log (N : ℝ)) / primeCount N :=
        div_le_div_of_nonneg_right herror hprime.le
      _ ≤ (C * (N : ℝ) ^ (1 - saving) / Real.log (N : ℝ)) /
          ((Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hsmall (Arithmetic.primeCount_lower N hN)
      _ = (3 * C / Real.log 2) * (N : ℝ) ^ (-saving) := by
        rw [show 1 - saving = -saving + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
        field_simp [hNpos.ne', hlogTwo.ne', hlog.ne']
        <;> ring
  simpa only [sub_add_cancel, zero_add] using
    hcenter.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => density) atTop (𝓝 density))

end GelfondSarnak.Targets
