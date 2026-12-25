import GelfondSarnak.Arithmetic.PrimeBounds
import Mathlib.Data.ZMod.Basic

/-!
# The elementary Mangoldt contribution on nonunit classes

The higher-prime-power error applies to every bounded mask. Every remaining prime divides the
modulus, so the prime contribution is bounded by the modulus times one logarithm. No GRH is used
here.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. A finite set consisting only of nonunits
has an elementary Mangoldt bound, with the full higher-prime-power error. -/
theorem mangoldt_nonunit_sum_le (indices : Finset ℕ) {N modulus : ℕ}
    (hN : 1 ≤ N) (hmodulus : 0 < modulus)
    (hsupport : indices ⊆ Finset.Icc 1 N)
    (hnonunit : ∀ n ∈ indices, ¬ Nat.Coprime n modulus) :
    ‖∑ n ∈ indices, (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      ((modulus : ℝ) + 2 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := by
  let mask : ℕ → ℂ := fun n => if n ∈ indices then 1 else 0
  have hmask : ∀ n : ℕ, ‖mask n‖ ≤ 1 := by
    intro n
    dsimp [mask]
    split_ifs <;> norm_num
  have hfilter : (Finset.Icc 1 N).filter (fun n => n ∈ indices) = indices := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun hn => hn.2, fun hn => ⟨hsupport hn, hn⟩⟩
  have hmangoldt : Arithmetic.mangoldtSum mask N =
      ∑ n ∈ indices, (ArithmeticFunction.vonMangoldt n : ℂ) := by
    unfold Arithmetic.mangoldtSum
    simp only [mask, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hfilter]
  have hprimefilter : ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun n => n ∈ indices) = indices.filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun hn => ⟨hn.2, hn.1.2⟩,
      fun hn => ⟨⟨hsupport hn.1, hn.2⟩, hn.1⟩⟩
  have hprime : Arithmetic.primeLogSum mask N =
      ∑ p ∈ indices.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) := by
    unfold Arithmetic.primeLogSum
    simp only [mask, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hprimefilter]
  have hsmall : indices.filter Nat.Prime ⊆ Finset.Icc 1 modulus := by
    intro p hp
    obtain ⟨hindex, hprimep⟩ := Finset.mem_filter.mp hp
    have hdivides : p ∣ modulus := by
      by_contra hnot
      exact hnonunit p hindex (hprimep.coprime_iff_not_dvd.mpr hnot)
    exact Finset.mem_Icc.mpr ⟨hprimep.one_lt.le, Nat.le_of_dvd hmodulus hdivides⟩
  have hcard : (indices.filter Nat.Prime).card ≤ modulus := by
    simpa using Finset.card_le_card hsmall
  have hprimeBound : ‖Arithmetic.primeLogSum mask N‖ ≤
      (modulus : ℝ) * Real.log (N : ℝ) := by
    rw [hprime]
    calc
      _ ≤ ∑ p ∈ indices.filter Nat.Prime, ‖(Real.log (p : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ indices.filter Nat.Prime, Real.log (N : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hindex, hprimep⟩ := Finset.mem_filter.mp hp
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_natCast_nonneg p)]
        exact Real.log_le_log (by exact_mod_cast hprimep.pos)
          (by exact_mod_cast (Finset.mem_Icc.mp (hsupport hindex)).2)
      _ ≤ (modulus : ℝ) * Real.log (N : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (Real.log_natCast_nonneg N)
  have herror := Arithmetic.higherPrimePowers_error mask N hN hmask
  rw [← hmangoldt]
  calc
    _ = ‖(Arithmetic.mangoldtSum mask N - Arithmetic.primeLogSum mask N) +
        Arithmetic.primeLogSum mask N‖ := by rw [sub_add_cancel]
    _ ≤ ‖Arithmetic.mangoldtSum mask N - Arithmetic.primeLogSum mask N‖ +
        ‖Arithmetic.primeLogSum mask N‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
        (modulus : ℝ) * Real.log (N : ℝ) := add_le_add herror hprimeBound
    _ = _ := by ring

/-- Paper: a:grh-progression. The previous elementary estimate applies
to the actual two-endpoint Mangoldt sum in every nonunit residue class. -/
theorem mangoldt_nonunit_interval_le {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) (hresidue : ¬ IsUnit residue)
    {lower upper N : ℕ} (hN : 1 ≤ N) (hlower : 1 ≤ lower) (hupper : upper ≤ N) :
    ‖∑ n ∈ (Finset.Icc lower upper).filter
      (fun n : ℕ => (n : ZMod modulus) = residue),
        (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      ((modulus : ℝ) + 2 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := by
  apply mangoldt_nonunit_sum_le _ hN (Nat.pos_of_ne_zero (NeZero.ne modulus))
  · intro n hn
    obtain ⟨hnlower, hnupper⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨hlower.trans hnlower, hnupper.trans hupper⟩
  · intro n hn hcoprime
    have hunit := (ZMod.isUnit_iff_coprime n modulus).mpr hcoprime
    rw [(Finset.mem_filter.mp hn).2] at hunit
    exact hresidue hunit

end

end GelfondSarnak.GRH
