module

public import GelfondSarnak.Transfer.PolynomialRows.CircleBounds

@[expose] public section

/-! Every binomial shift term is paid by an existing original constraint of the appropriate higher
order. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The integer coefficient in a binomial shift has the exact common power bound. -/
theorem shift_binomial_coefficient_bound (l i : ℕ) (hi : i ≤ l) (x t : ℤ)
    {V : ℝ} (hV : 0 ≤ V) (hx : |(x : ℝ)| ≤ V) (ht : |(t : ℝ)| ≤ V) :
    |(((l.choose i : ℤ) * x ^ (l - i) * t ^ i : ℤ) : ℝ)| ≤ (2 : ℝ) ^ l * V ^ l := by
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (l.choose i) : (0 : ℝ) ≤ _)]
  have hc : (l.choose i : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.choose_le_two_pow l i
  calc
    _ ≤ (2 : ℝ) ^ l * V ^ (l - i) * V ^ i :=
      mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

/-- Paper: b:sp-move.
The binomial expansion of the actual integer shift uses only the listed
returns and retains the exact degree-dependent loss. -/
theorem shifted_return_bound (linear value : ℝ) (d l : ℕ) (x t : ℤ)
    {V delta : ℝ} (hV : 0 ≤ V) (hdelta : 0 ≤ delta)
    (hx : |(x : ℝ)| ≤ V) (ht : |(t : ℝ)| ≤ V)
    (hreturns : ∀ i ≤ l, circleNorm (linear * (d : ℝ) ^ i * value) ≤ delta) :
    circleNorm (linear * ((x : ℝ) + (d : ℝ) * t) ^ l * value) ≤
      ((l : ℝ) + 1) * (2 : ℝ) ^ l * V ^ l * delta := by
  have he : linear * ((x : ℝ) + (d : ℝ) * t) ^ l * value =
      ∑ i ∈ Finset.range (l + 1),
        ((((l.choose i : ℤ) * x ^ (l - i) * t ^ i : ℤ) : ℝ)) * (linear * (d : ℝ) ^ i * value) := by
    rw [add_comm (x : ℝ), add_pow, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rw [mul_pow]
    ring
  rw [he]
  apply (circleNorm_sum_le (Finset.range (l + 1)) _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (l + 1), (2 : ℝ) ^ l * V ^ l * delta := by
      apply Finset.sum_le_sum
      intro i hi
      have hil : i ≤ l := by have := Finset.mem_range.mp hi; omega
      have hmul := GelfondSarnak.circleNorm_int_mul_le
        ((l.choose i : ℤ) * x ^ (l - i) * t ^ i) (linear * (d : ℝ) ^ i * value)
      have hmul' : circleNorm ((((l.choose i : ℤ) * x ^ (l - i) * t ^ i : ℤ) : ℝ) *
          (linear * (d : ℝ) ^ i * value)) ≤
          |(((l.choose i : ℤ) * x ^ (l - i) * t ^ i : ℤ) : ℝ)| *
            circleNorm (linear * (d : ℝ) ^ i * value) := by
        simpa only [Nat.cast_natAbs, Int.cast_abs] using hmul
      exact hmul'.trans (mul_le_mul (shift_binomial_coefficient_bound l i hil x t hV hx ht)
        (hreturns i hil) (circleNorm_nonneg _) (by positivity))
    _ = _ := by simp; ring

/-- Paper: b:sp-move.
A higher coordinate and a degree-`l` shift need only the already listed
coordinate orders `k` through `k+l`. -/
theorem ConstraintReturns.higher_shift {κ : Type*} (order : κ → ℕ) (linear d M : ℕ)
    (value radius : κ → ℝ) (returns : ConstraintReturns order linear d M value radius)
    (a : κ) (k l : ℕ) (hk : 2 ≤ k) (horder : k + l ≤ order a)
    (x t : ℤ) {V : ℝ} (hV : 0 ≤ V) (hx : |(x : ℝ)| ≤ V) (ht : |(t : ℝ)| ≤ V) :
    circleNorm (((d : ℝ) ^ k / M) * ((x : ℝ) + (d : ℝ) * t) ^ l * value a) ≤
      ((l : ℝ) + 1) * (2 : ℝ) ^ l * V ^ l * radius a := by
  have hradius : 0 ≤ radius a := (circleNorm_nonneg _).trans (returns.1 a)
  apply shifted_return_bound _ _ d l x t hV hradius hx ht
  intro i hi
  have hh := returns.2 a (k + i) (by omega) (by omega)
  convert hh using 1
  congr 1
  rw [pow_add]
  ring

/-- The geometric divisibility identity transfers a positive shift power
from the first coordinate to an existing higher coordinate. -/
theorem linear_shift_factor (linear d M R₀ i : ℕ)
    (hM : 1 ≤ M) (hrelation : linear * M = R₀ * d) :
    (linear : ℝ) * (d : ℝ) ^ i = (R₀ : ℝ) * (d : ℝ) ^ (i + 1) / M := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hr : (linear : ℝ) * M = (R₀ : ℝ) * d := by exact_mod_cast hrelation
  rw [pow_succ]
  apply (eq_div_iff hm).mpr
  nlinarith [congrArg (fun z : ℝ => z * (d : ℝ) ^ i) hr]

/-- Paper: b:sp-move.
The first coordinate uses its own return at degree zero and the higher
returns for positive shift degrees, with precisely the additional `R₀` factor. -/
theorem ConstraintReturns.linear_shift {κ : Type*} (order : κ → ℕ) (linear d M : ℕ)
    (value radius : κ → ℝ) (returns : ConstraintReturns order linear d M value radius)
    (R₀ : ℕ) (hR₀ : 1 ≤ R₀) (hM : 1 ≤ M) (hrelation : linear * M = R₀ * d)
    (a : κ) (l : ℕ) (horder : l + 1 ≤ order a)
    (x t : ℤ) {V : ℝ} (hV : 0 ≤ V) (hx : |(x : ℝ)| ≤ V) (ht : |(t : ℝ)| ≤ V) :
    circleNorm ((linear : ℝ) * ((x : ℝ) + (d : ℝ) * t) ^ l * value a) ≤
      ((l : ℝ) + 1) * (2 : ℝ) ^ l * V ^ l * ((R₀ : ℝ) * radius a) := by
  have hradius : 0 ≤ radius a := (circleNorm_nonneg _).trans (returns.1 a)
  apply shifted_return_bound _ _ d l x t hV (mul_nonneg (Nat.cast_nonneg _) hradius) hx ht
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    simp only [pow_zero, mul_one]
    exact (returns.1 a).trans (by
      have hr : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
      nlinarith)
  · rw [linear_shift_factor linear d M R₀ i hM hrelation]
    have he : ((R₀ : ℝ) * (d : ℝ) ^ (i + 1) / M) * value a =
        (R₀ : ℝ) * ((d : ℝ) ^ (i + 1) * value a / M) := by ring
    rw [he]
    exact (circleNorm_nat_mul_le R₀ _).trans
      (mul_le_mul_of_nonneg_left (returns.2 a (i + 1) (by omega) (by omega)) (Nat.cast_nonneg _))

end
end GelfondSarnak.Transfer.PolynomialRows
