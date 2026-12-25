module

public import GelfondSarnak.Recurrence.NaturalReturn
public import GelfondSarnak.Recurrence.TentMean

@[expose] public section

/-! # The simultaneous return and the positive tent mean

The statements use the paper's exact recursive exponent and real scales.
The thresholds are uniform over all coefficient tuples and interval lengths.
-/

set_option autoImplicit false

noncomputable section

open Filter Finset
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. For all sufficiently large real scales,
every real coefficient tuple has a simultaneous monomial return by `U^R`. -/
theorem simultaneous_return_real (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    ∀ᶠ U : ℝ in atTop, ∀ α : Fin m → ℝ,
      ∃ z : ℕ, 1 ≤ z ∧ (z : ℝ) ≤ U ^ returnExponent m k ∧
        ∀ i, circleNorm (α i * (z : ℝ) ^ k) ≤ 1 / (2 * U) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (simultaneous_return_nat k hk m)
  have hR : 0 < returnExponent m k := returnExponent_pos m k (by omega)
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop ((2 : ℝ) ^ (returnExponent m k - 1))] with U hUN hUtwo hUlarge
  intro α
  have hUpos : 0 < U := by linarith
  let V := ⌈U⌉₊
  have hVU : U ≤ (V : ℝ) := Nat.le_ceil U
  have hVN : N ≤ V := by exact_mod_cast hUN.trans hVU
  have hVupper : (V : ℝ) ≤ 2 * U := by
    have hceil := Nat.ceil_lt_add_one hUpos.le
    dsimp [V]
    linarith
  obtain ⟨z, hzpos, hzbound, hzerror⟩ := hN V hVN α
  refine ⟨z, hzpos, ?_, ?_⟩
  · have hzr : (z : ℝ) ≤ (V : ℝ) ^ (returnExponent m k - 1) := by exact_mod_cast hzbound
    apply hzr.trans
    calc
      _ ≤ (2 * U) ^ (returnExponent m k - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg V) hVupper _
      _ = (2 : ℝ) ^ (returnExponent m k - 1) * U ^ (returnExponent m k - 1) := mul_pow _ _ _
      _ ≤ U * U ^ (returnExponent m k - 1) :=
        mul_le_mul_of_nonneg_right hUlarge (by positivity)
      _ = U ^ returnExponent m k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ returnExponent m k)]
  · intro i
    apply (hzerror i).trans
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hVU (by norm_num))

/-- Paper: a:weyl-inverse. The complete quantitative lower bound for
the product of the actual periodic tents, with the exact factor `2^(-m-1)`
and the paper's exponent `R`, uniformly in all coefficients and all `L`. -/
theorem simultaneous_tent_mean (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    ∀ᶠ U : ℝ in atTop, ∀ (α : Fin m → ℝ) (L : ℕ),
      2 * U ^ returnExponent m k ≤ (L : ℝ) →
        (1 / 2 : ℝ) ^ (m + 1) / U ^ (2 * returnExponent m k) ≤
          (∑ l ∈ Finset.Icc 1 L,
            ∏ i, periodicTent (1 / U) (α i * (l : ℝ) ^ k)) / L := by
  filter_upwards [simultaneous_return_real k hk m, eventually_ge_atTop (2 : ℝ)]
    with U hreturn hUtwo
  intro α L hL
  have hUpos : 0 < U := by linarith
  let M := ⌊U ^ returnExponent m k⌋₊
  have hUpow : 1 ≤ U ^ returnExponent m k := one_le_pow₀ (by linarith)
  have hM : 0 < M := by
    have hfloor : 1 ≤ M := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hUpow)
    omega
  have hMU : (M : ℝ) ≤ U ^ returnExponent m k := Nat.floor_le (by positivity)
  have hML : M ≤ L := by
    have h : (M : ℝ) ≤ L := by linarith
    exact_mod_cast h
  apply periodicTent_mean_power_lower hUpos hM hML hMU α
  intro β
  obtain ⟨z, hzpos, hzbound, hzerror⟩ := hreturn β
  exact ⟨z, hzpos, (Nat.le_floor_iff (by positivity)).mpr hzbound, hzerror⟩

end GelfondSarnak.Recurrence
