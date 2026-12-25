import GelfondSarnak.Automata.ScaledPolynomialPullback
import GelfondSarnak.Automata.PrefixLimits

/-!
# Exact complete periods after clearing a denominator

The scaled polynomial predicate has the original base-power period.
Counting an integer number of these periods on the positive indices
keeps the endpoints exactly. This removes a spurious fixed-density
remainder from the complete denominator period.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:z1-pull. An integer number of actual complete
periods has exactly its original density even in the positive-prefix
convention; both boundary values cancel by periodicity. -/
theorem periodic_predicate_complete_positive_card (predicate : ℕ → Prop)
    (period : ℕ) (hpredicate : Function.Periodic predicate period) (copies : ℕ) :
    ((Finset.Icc 1 (period * copies)).filter predicate).card =
      copies * ((Finset.range period).filter predicate).card := by
  let indicator : ℕ → ℂ := fun n => if predicate n then 1 else 0
  have hblock (m : ℕ) : (∑ n ∈ Finset.range period, indicator (period * m + n)) =
      (((Finset.range period).filter predicate).card : ℂ) := by
    calc
      _ = ∑ n ∈ Finset.range period, indicator n := by
        apply Finset.sum_congr rfl
        intro n hn
        have hperiod : predicate (period * m + n) = predicate n := by
          simpa only [Nat.add_comm, Nat.mul_comm, Nat.cast_id] using hpredicate.nat_mul m n
        simp only [indicator, hperiod]
      _ = _ := by simp only [indicator, Finset.sum_boole]
  have hfull : (∑ n ∈ Finset.range (period * copies), indicator n) =
      (copies : ℂ) * (((Finset.range period).filter predicate).card : ℂ) := by
    rw [sum_range_block_decomposition]
    simp_rw [hblock]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hendpoint : indicator (period * copies) = indicator 0 := by
    have hperiod : predicate (period * copies) = predicate 0 := by
      simpa only [Nat.add_zero, Nat.zero_add, Nat.mul_comm, Nat.cast_id] using hpredicate.nat_mul copies 0
    simp only [indicator, hperiod]
  have hpositive : (∑ n ∈ Finset.Icc 1 (period * copies), indicator n) =
      (copies : ℂ) * (((Finset.range period).filter predicate).card : ℂ) := by
    rw [sum_positive_prefix_eq, hfull, hendpoint]
    ring
  simp only [indicator, Finset.sum_boole] at hpositive
  exact_mod_cast hpositive

/-- Paper: b:z1-pull. The original integer-valued target in
one full denominator period has at most the true integer-polynomial
pullback density. No endpoint allowance survives in this density. -/
theorem scaled_polynomial_complete_density_le (polynomial : Polynomial ℤ)
    (base length denominator : ℕ) (hbase : 0 < base) (hdenominator : 0 < denominator)
    (values : ℕ → ℤ) (shift : ℤ)
    (hscaled : ∀ n : ℕ, 1 ≤ n → (denominator : ℤ) * values n = polynomial.eval (n : ℤ))
    (target : ZMod (base ^ length) → Prop) :
    (((Finset.Icc 1 (denominator * base ^ length)).filter (fun n =>
      target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) /
        (denominator * base ^ length : ℕ) ≤
      polynomialPreimageDensity polynomial base length (fun value =>
        denominatorImageTarget (base ^ length) denominator target
          (value + (((denominator : ℤ) * shift : ℤ) : ZMod (base ^ length)))) := by
  let predicate : ℕ → Prop := fun n => denominatorImageTarget (base ^ length) denominator target
    (polynomialResidueAt polynomial (base ^ length) n +
      (((denominator : ℤ) * shift : ℤ) : ZMod (base ^ length)))
  have hperiod : Function.Periodic predicate (base ^ length) :=
    polynomial_residue_predicate_periodic polynomial _ _ _
  have hcomplete : ((Finset.Icc 1 (denominator * base ^ length)).filter predicate).card =
      denominator * ((Finset.range (base ^ length)).filter predicate).card := by
    simpa only [Nat.mul_comm (base ^ length) denominator] using
      periodic_predicate_complete_positive_card predicate (base ^ length) hperiod denominator
  have hcount : (((Finset.Icc 1 (denominator * base ^ length)).filter (fun n =>
      target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
      (denominator : ℝ) * (((Finset.range (base ^ length)).filter predicate).card : ℝ) := by
    have h := shifted_scaled_positive_card_le polynomial denominator (base ^ length)
      (denominator * base ^ length) values shift hscaled target
    change _ ≤ ((Finset.Icc 1 (denominator * base ^ length)).filter predicate).card at h
    rw [hcomplete] at h
    exact_mod_cast h
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast hdenominator.ne'
  calc
    _ ≤ ((denominator : ℝ) * (((Finset.range (base ^ length)).filter predicate).card : ℝ)) /
        (denominator * base ^ length : ℕ) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = (((Finset.range (base ^ length)).filter predicate).card : ℝ) / (base : ℝ) ^ length := by
      rw [Nat.cast_mul, Nat.cast_pow, mul_div_mul_left _ _ hd]
    _ = _ := by
      rw [← polynomial_preimage_density_eq_predicate]
      simp only [predicateDensity, Nat.cast_pow]
      rfl

/-- Paper: b:z1-pull. The original positive integer-value sequence is periodic modulo the
denominator times the given modulus. This is proved from the exact scaled polynomial, not assumed.
-/
theorem scaled_positive_residue_periodic (polynomial : Polynomial ℤ)
    (denominator modulus : ℕ) (hdenominator : 0 < denominator)
    (values : ℕ → ℤ)
    (hscaled : ∀ n : ℕ, 1 ≤ n → (denominator : ℤ) * values n = polynomial.eval (n : ℤ))
    (shift : ℤ) (target : ZMod modulus → Prop) :
    Function.Periodic (fun n : ℕ => target ((values (n + 1) + shift : ℤ) : ZMod modulus))
      (denominator * modulus) := by
  intro n
  have hpoly : ((polynomial.eval ((n + denominator * modulus + 1 : ℕ) : ℤ) : ℤ) :
        ZMod (denominator * modulus)) =
      ((polynomial.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod (denominator * modulus)) := by
    rw [← polynomialResidueAt_eq_intCast, ← polynomialResidueAt_eq_intCast]
    simp only [polynomialResidueAt, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← hscaled (n + denominator * modulus + 1) (by omega), ← hscaled (n + 1) (by omega)] at hpoly
  have hdivides : (denominator : ℤ) * (modulus : ℤ) ∣
      (denominator : ℤ) * (values (n + denominator * modulus + 1) - values (n + 1)) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((denominator : ℤ) * (values (n + denominator * modulus + 1) - values (n + 1)))
      (denominator * modulus)).mp (by
        simpa only [Int.cast_mul, Int.cast_sub, mul_sub] using sub_eq_zero.mpr hpoly)
    simpa only [Nat.cast_mul] using h
  obtain ⟨multiple, hmultiple⟩ := hdivides
  have hvalueDivides : (modulus : ℤ) ∣ values (n + denominator * modulus + 1) - values (n + 1) := by
    refine ⟨multiple, ?_⟩
    apply mul_left_cancel₀ (show (denominator : ℤ) ≠ 0 by exact_mod_cast hdenominator.ne')
    simpa only [mul_assoc] using hmultiple
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (values (n + denominator * modulus + 1) - values (n + 1)) modulus).mpr hvalueDivides
  have hequal : (values (n + denominator * modulus + 1) : ZMod modulus) =
      (values (n + 1) : ZMod modulus) := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub] using hzero
  simp only [Int.cast_add, hequal]

/-- Paper: b:z1-pull. One common positive saving controls both
the original complete denominator period and every original positive
prefix, uniformly over actual denominator presentations and shifts. -/
theorem scaled_polynomial_shifted_pullback (polynomial : Polynomial ℤ)
    (hdegree : 1 ≤ polynomial.natDegree) (base : ℕ) (hbase : 2 ≤ base)
    (targetSaving : ℝ) (htargetSaving : 0 < targetSaving) :
    ∃ saving constant : ℝ, ∃ cutoff : ℕ, 0 < saving ∧ 0 < constant ∧
      ∀ (denominator : ℕ), 0 < denominator → ∀ values : ℕ → ℤ,
        (∀ n : ℕ, 1 ≤ n → (denominator : ℤ) * values n = polynomial.eval (n : ℤ)) →
      ∀ length : ℕ, cutoff ≤ length → ∀ targetConstant : ℝ, 0 ≤ targetConstant →
        ∀ (shift : ℤ) (target : ZMod (base ^ length) → Prop),
          (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) ≤
            targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) →
          ((((Finset.Icc 1 (denominator * base ^ length)).filter (fun n =>
              target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) /
              (denominator * base ^ length : ℕ) ≤
            constant * (targetConstant + 1) * ((base : ℝ) ^ length) ^ (-saving)) ∧
          (∀ N : ℕ,
            (((Finset.Icc 1 N).filter (fun n =>
              target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
              constant * (targetConstant + 1) * (N : ℝ) * ((base : ℝ) ^ length) ^ (-saving) +
                2 * (base : ℝ) ^ length) := by
  obtain ⟨saving, constant, cutoff, hsaving, hconstant, hbound⟩ :=
    polynomial_shifted_pullback_power polynomial hdegree base hbase targetSaving htargetSaving
  refine ⟨saving, constant, cutoff, hsaving, hconstant, ?_⟩
  intro denominator hdenominator values hscaled length hlength targetConstant htargetConstant shift target hcard
  letI : NeZero (base ^ length) := ⟨pow_ne_zero _ (by omega)⟩
  have himageCard :
      (Nat.card {image : ZMod (base ^ length) //
        denominatorImageTarget (base ^ length) denominator target image} : ℝ) ≤
        targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) := by
    apply le_trans _ hcard
    exact_mod_cast denominatorImageTarget_card_le (base ^ length) denominator target
  have hdensity := hbound length hlength targetConstant htargetConstant ((denominator : ℤ) * shift)
    (denominatorImageTarget (base ^ length) denominator target) himageCard
  refine ⟨(scaled_polynomial_complete_density_le polynomial base length denominator (by omega)
    hdenominator values shift hscaled target).trans hdensity, ?_⟩
  intro N
  have hcount : (((Finset.Icc 1 N).filter (fun n =>
      target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => denominatorImageTarget (base ^ length) denominator target
        (polynomialResidueAt polynomial (base ^ length) n +
          (((denominator : ℤ) * shift : ℤ) : ZMod (base ^ length))))).card : ℝ) := by
    exact_mod_cast shifted_scaled_positive_card_le polynomial denominator (base ^ length) N values shift hscaled target
  have hprefix := polynomial_shifted_preimage_prefix_bound polynomial base length N (by omega)
    ((denominator : ℤ) * shift) (denominatorImageTarget (base ^ length) denominator target)
  apply (hcount.trans hprefix).trans
  have h := add_le_add (mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg N))
    (le_refl (2 * (base : ℝ) ^ length))
  convert h using 1 <;> ring

end
end GelfondSarnak.Automata
