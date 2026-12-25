import GelfondSarnak.Automata.PrimePowerRoots
import GelfondSarnak.Automata.PolynomialReset
import Mathlib.Data.Nat.Cast.Field

/-!
# Finite counts of exceptional derivative inputs

The prime-power root bound is counted on a full collection of residue
blocks. The exact divisibility of the interval length removes the endpoint
error. A finite union then gives the bad-derivative term for a digit base.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

open scoped Classical BigOperators

/-- Paper: thm:automatic-prime. A finite union costs at most the sum
of the individual cardinalities, without disjointness assumptions. -/
theorem finite_exists_card_le_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (indices : Finset β) (relation : β → α → Prop) :
    Fintype.card {x : α // ∃ i ∈ indices, relation i x} ≤
      ∑ i ∈ indices, Fintype.card {x : α // relation i x} := by
  let e : {x : α // ∃ i ∈ indices, relation i x} →
      (Σ i : indices, {x : α // relation i x}) :=
    fun x => ⟨⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩,
      ⟨x.1, (Classical.choose_spec x.2).2⟩⟩
  have hinjective : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : (Σ i : indices, {x : α // relation i x}) => z.2.1) hxy
  have hcount := Fintype.card_le_of_injective e hinjective
  rw [Fintype.card_sigma] at hcount
  exact hcount.trans_eq (Finset.sum_coe_sort indices
    (fun i : β => Fintype.card {x : α // relation i x}))

/-- Paper: thm:automatic-prime. On an integer number of complete
residue blocks, the derivative root count has no endpoint error. -/
theorem prime_power_root_interval_card_le_of_dvd (polynomial : Polynomial ℤ)
    (prime height precision length : ℕ) (hprime : prime.Prime) (hprecision : 1 ≤ precision)
    (hdivides : prime ^ precision ∣ length)
    (hthreshold : (prime : ℚ) ^ (-(height : ℤ)) /
        ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ polynomial.natDegree <
      padicNorm prime (polynomial.leadingCoeff : ℚ)) :
    Fintype.card {n : Fin length // (prime : ℤ) ^ height ∣ polynomial.eval (n.val : ℤ)} ≤
      polynomial.natDegree * (length / prime ^ precision) := by
  letI : NeZero (prime ^ precision) := ⟨pow_ne_zero _ hprime.ne_zero⟩
  let rootClasses := {r : ZMod (prime ^ precision) //
    PrimePowerRootClass polynomial prime height precision r}
  let e : {n : Fin length // (prime : ℤ) ^ height ∣ polynomial.eval (n.val : ℤ)} →
      rootClasses × Fin (length / prime ^ precision) :=
    fun n => (⟨(n.1.val : ZMod (prime ^ precision)),
        ⟨(n.1.val : ℤ), by simp, n.2⟩⟩,
      ⟨n.1.val / prime ^ precision, by
        apply (Nat.div_lt_iff_lt_mul (pow_pos hprime.pos _)).mpr
        rw [Nat.div_mul_cancel hdivides]
        exact n.1.isLt⟩)
  have hinjective : Function.Injective e := by
    intro x y hxy
    have hr := congrArg (fun z : rootClasses × Fin (length / prime ^ precision) => z.1.1) hxy
    have hq := congrArg (fun z : rootClasses × Fin (length / prime ^ precision) => z.2.val) hxy
    change (x.1.val : ZMod (prime ^ precision)) =
      (y.1.val : ZMod (prime ^ precision)) at hr
    change x.1.val / prime ^ precision = y.1.val / prime ^ precision at hq
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hr
    have hx := Nat.mod_add_div x.1.val (prime ^ precision)
    have hy := Nat.mod_add_div y.1.val (prime ^ precision)
    rw [hmod, hq] at hx
    apply Subtype.ext
    apply Fin.ext
    omega
  have hcount := Fintype.card_le_of_injective e hinjective
  rw [Fintype.card_prod, Fintype.card_fin] at hcount
  have hclasses : Fintype.card rootClasses ≤ polynomial.natDegree := by
    simpa only [rootClasses, Nat.card_eq_fintype_card] using
      prime_power_root_classes_card_le polynomial prime height precision hprime hprecision hthreshold
  exact hcount.trans (Nat.mul_le_mul_right _ hclasses)

/-- Paper: thm:automatic-prime. The exact cardinality of bad derivative
inputs is bounded by the prime-power root counts over all prime divisors. -/
theorem bad_derivative_card_le (polynomial : Polynomial ℤ)
    (base height precision length : ℕ) (hprecision : 1 ≤ precision)
    (hlength : precision ≤ length)
    (hthreshold : ∀ prime ∈ base.primeFactors,
      (prime : ℚ) ^ (-(height : ℤ)) /
          ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ polynomial.derivative.natDegree <
        padicNorm prime (polynomial.derivative.leadingCoeff : ℚ)) :
    Fintype.card {n : Fin (base ^ length) //
      ¬ HasGoodDerivative polynomial base height (n.val : ℤ)} ≤
      ∑ prime ∈ base.primeFactors,
        polynomial.derivative.natDegree * (base ^ length / prime ^ precision) := by
  have hcount := finite_exists_card_le_sum base.primeFactors
    (fun prime (n : Fin (base ^ length)) =>
      (prime : ℤ) ^ height ∣ polynomial.derivative.eval (n.val : ℤ))
  have hequivalent : ∀ n : Fin (base ^ length),
      (¬ HasGoodDerivative polynomial base height (n.val : ℤ)) ↔
        ∃ prime ∈ base.primeFactors,
          (prime : ℤ) ^ height ∣ polynomial.derivative.eval (n.val : ℤ) := by
    intro n
    simp only [HasGoodDerivative, not_forall, not_not, exists_prop]
  have hsplit : Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base height (n.val : ℤ)} ≤
      ∑ prime ∈ base.primeFactors, Fintype.card {n : Fin (base ^ length) //
        (prime : ℤ) ^ height ∣ polynomial.derivative.eval (n.val : ℤ)} := by
    have hcard : Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base height (n.val : ℤ)} =
        Fintype.card {n : Fin (base ^ length) // ∃ prime ∈ base.primeFactors,
          (prime : ℤ) ^ height ∣ polynomial.derivative.eval (n.val : ℤ)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hequivalent)
    rw [hcard]
    simpa only [← Nat.card_eq_fintype_card] using hcount
  apply hsplit.trans
  apply Finset.sum_le_sum
  intro prime hprime
  obtain ⟨hp, hdivides, _⟩ := Nat.mem_primeFactors.mp hprime
  apply prime_power_root_interval_card_le_of_dvd polynomial.derivative prime height precision
    (base ^ length) hp hprecision
  · exact (pow_dvd_pow_of_dvd hdivides precision).trans (pow_dvd_pow base hlength)
  · exact hthreshold prime hprime

end

end GelfondSarnak.Automata
