import GelfondSarnak.Automata.PolynomialPullbackPower
import GelfondSarnak.Automata.PeriodicDensity

/-!
# Finite positive prefixes of the uniform shifted low pullback

The actual periodic predicate is counted on complete original blocks and
one remaining block. Both original prefix endpoints are retained. The
polynomial result is uniform over all integer shifts and target sets.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:z1-pull. An original periodic predicate has a
finite prefix count with exactly one full-period remainder allowance. -/
theorem periodic_predicate_prefix_card_bound (predicate : ℕ → Prop)
    (period : ℕ) (hperiod : 0 < period) (hpredicate : Function.Periodic predicate period)
    (N : ℕ) :
    (((Finset.range N).filter predicate).card : ℝ) ≤
      (N : ℝ) * predicateDensity predicate period + period := by
  let indicator : ℕ → ℂ := fun n => if predicate n then 1 else 0
  have hnonnegative : 0 ≤ predicateDensity predicate period := by
    unfold predicateDensity
    positivity
  have hbounded (n : ℕ) : ‖indicator n‖ ≤ 1 := by
    dsimp only [indicator]
    split_ifs <;> norm_num
  have hblock (m : ℕ) : (∑ n ∈ Finset.range period, indicator (period * m + n)) =
      (((Finset.range period).filter predicate).card : ℂ) := by
    calc
      _ = ∑ n ∈ Finset.range period, indicator n := by
        apply Finset.sum_congr rfl
        intro n hn
        have h := hpredicate.nat_mul m n
        have hequal : predicate (period * m + n) = predicate n := by
          simpa only [Nat.add_comm, Nat.mul_comm, Nat.cast_id] using h
        simp only [indicator, hequal]
      _ = _ := by simp only [indicator, Finset.sum_boole]
  have hestimate := norm_sum_le_of_uniform_blocks indicator 1
    (predicateDensity predicate period) (by norm_num) hnonnegative hbounded period hperiod
    (by
      intro m
      rw [hblock, Complex.norm_natCast, predicateDensity]
      have hp : (period : ℝ) ≠ 0 := by exact_mod_cast hperiod.ne'
      rw [mul_div_cancel₀ _ hp]) N
  simpa only [indicator, Finset.sum_boole, Complex.norm_natCast, mul_one] using hestimate

/-- Paper: b:z1-pull. The original positive-prefix convention
has a uniform remainder of two full periods, with the actual density of
the unchanged predicate. -/
theorem periodic_predicate_positive_card_bound (predicate : ℕ → Prop)
    (period : ℕ) (hperiod : 0 < period) (hpredicate : Function.Periodic predicate period)
    (N : ℕ) :
    (((Finset.Icc 1 N).filter predicate).card : ℝ) ≤
      (N : ℝ) * predicateDensity predicate period + 2 * period := by
  have hsub : (Finset.Icc 1 N).filter predicate ⊆ (Finset.range (N + 1)).filter predicate := by
    intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have h := (Finset.mem_Icc.mp hn).2; omega), hp⟩
  have hcard : (((Finset.Icc 1 N).filter predicate).card : ℝ) ≤
      (((Finset.range (N + 1)).filter predicate).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdensity : predicateDensity predicate period ≤ 1 := by
    unfold predicateDensity
    apply (div_le_one (by exact_mod_cast hperiod : (0 : ℝ) < period)).mpr
    exact_mod_cast (Finset.card_filter_le (Finset.range period) predicate).trans_eq (Finset.card_range period)
  have hp : (1 : ℝ) ≤ period := by exact_mod_cast hperiod
  have h := periodic_predicate_prefix_card_bound predicate period hperiod hpredicate (N + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h
  nlinarith

/-- The actual reduction of the original integer polynomial on a natural input. -/
def polynomialResidueAt (polynomial : Polynomial ℤ) (modulus n : ℕ) : ZMod modulus :=
  (polynomial.map (Int.castRingHom (ZMod modulus))).eval (n : ZMod modulus)

/-- Paper: b:z1-pull. The original shifted polynomial residue
predicate has its actual base-power period. -/
theorem polynomial_residue_predicate_periodic (polynomial : Polynomial ℤ)
    (modulus : ℕ) (shift : ZMod modulus) (target : ZMod modulus → Prop) :
    Function.Periodic (fun n => target (polynomialResidueAt polynomial modulus n + shift)) modulus := by
  intro n
  simp only [polynomialResidueAt, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Paper: b:z1-pull. Counting the actual shifted predicate in
one full period equals the unchanged finite polynomial pullback density. -/
theorem polynomial_preimage_density_eq_predicate (polynomial : Polynomial ℤ)
    (base length : ℕ) (shift : ZMod (base ^ length))
    (target : ZMod (base ^ length) → Prop) :
    predicateDensity (fun n => target (polynomialResidueAt polynomial (base ^ length) n + shift))
        (base ^ length) =
      polynomialPreimageDensity polynomial base length (fun value => target (value + shift)) := by
  let predicate : ℕ → Prop := fun n => target (polynomialResidueAt polynomial (base ^ length) n + shift)
  have hcard : Fintype.card {n : Fin (base ^ length) // predicate n.val} =
      ((Finset.range (base ^ length)).filter predicate).card := by
    let equivalence : {n : Fin (base ^ length) // predicate n.val} ≃
        {n : ℕ // n ∈ (Finset.range (base ^ length)).filter predicate} :=
      { toFun := fun n => ⟨n.val.val, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr n.val.isLt, n.property⟩⟩
        invFun := fun n => ⟨⟨n.val, Finset.mem_range.mp (Finset.mem_filter.mp n.property).1⟩,
          (Finset.mem_filter.mp n.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr equivalence
  change predicateDensity predicate (base ^ length) = _
  unfold predicateDensity
  rw [← hcard, Nat.cast_pow]
  rfl

/-- Paper: b:z1-pull. The unchanged positive input prefix has
the actual full-period pullback density and at most two full-period
endpoint costs, uniformly in its shift. -/
theorem polynomial_shifted_preimage_prefix_bound (polynomial : Polynomial ℤ)
    (base length N : ℕ) (hbase : 0 < base) (shift : ℤ)
    (target : ZMod (base ^ length) → Prop) :
    (((Finset.Icc 1 N).filter (fun n =>
      target (polynomialResidueAt polynomial (base ^ length) n + (shift : ZMod (base ^ length))))).card : ℝ) ≤
      (N : ℝ) * polynomialPreimageDensity polynomial base length
        (fun value => target (value + (shift : ZMod (base ^ length)))) + 2 * (base : ℝ) ^ length := by
  have h := periodic_predicate_positive_card_bound
    (fun n => target (polynomialResidueAt polynomial (base ^ length) n + (shift : ZMod (base ^ length))))
    (base ^ length) (pow_pos hbase length)
    (polynomial_residue_predicate_periodic polynomial _ _ target) N
  simpa only [polynomial_preimage_density_eq_predicate, Nat.cast_pow] using h

/-- Paper: b:z1-pull. For every fixed nonconstant integer
polynomial, every original small target set has the stated uniform
shifted finite-prefix power bound. All constants precede the shift,
target set, prefix scale and window length. -/
theorem polynomial_shifted_pullback_interval_power (polynomial : Polynomial ℤ)
    (hdegree : 1 ≤ polynomial.natDegree) (base : ℕ) (hbase : 2 ≤ base)
    (targetSaving : ℝ) (htargetSaving : 0 < targetSaving) :
    ∃ saving constant : ℝ, ∃ cutoff : ℕ, 0 < saving ∧ 0 < constant ∧
      ∀ length : ℕ, cutoff ≤ length → ∀ targetConstant : ℝ, 0 ≤ targetConstant →
        ∀ (shift : ℤ) (target : ZMod (base ^ length) → Prop),
          (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) ≤
            targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) →
          ∀ N : ℕ,
            (((Finset.Icc 1 N).filter (fun n =>
              target (polynomialResidueAt polynomial (base ^ length) n +
                (shift : ZMod (base ^ length))))).card : ℝ) ≤
              constant * (targetConstant + 1) * (N : ℝ) * ((base : ℝ) ^ length) ^ (-saving) +
                2 * (base : ℝ) ^ length := by
  obtain ⟨saving, constant, cutoff, hsaving, hconstant, hbound⟩ :=
    polynomial_shifted_pullback_power polynomial hdegree base hbase targetSaving htargetSaving
  refine ⟨saving, constant, cutoff, hsaving, hconstant, ?_⟩
  intro length hlength targetConstant htargetConstant shift target hcard N
  have hfinite := polynomial_shifted_preimage_prefix_bound polynomial base length N (by omega) shift target
  have hdensity := hbound length hlength targetConstant htargetConstant shift target hcard
  apply hfinite.trans
  have h := add_le_add
    (mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg N))
    (le_refl (2 * (base : ℝ) ^ length))
  convert h using 1 <;> ring

end
end GelfondSarnak.Automata
