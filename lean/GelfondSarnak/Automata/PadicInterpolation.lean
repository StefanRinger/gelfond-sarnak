import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# The interpolation obstruction for many prime-power roots

Lagrange interpolation controls a coefficient by the values at separated
nodes. The nonarchimedean triangle inequality removes any dependence on
the number of summands. Integer nodes in different classes modulo `p^s`
are separated by at least `p^(-(s-1))` in the `p`-adic norm.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

open Polynomial
open scoped BigOperators

/-- Paper: thm:automatic-prime. Distinct integer residue classes give
the sharp discrete lower bound for their `p`-adic distance. -/
theorem padicNorm_lower_of_not_dvd (prime precision : ℕ) (hprime : prime.Prime)
    (hprecision : 1 ≤ precision) (value : ℤ)
    (hvalue : ¬ (prime : ℤ) ^ precision ∣ value) :
    (prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ)) ≤ padicNorm prime (value : ℚ) := by
  letI : Fact prime.Prime := ⟨hprime⟩
  have hnonzero : value ≠ 0 := by
    intro h
    apply hvalue
    rw [h]
    exact dvd_zero _
  have hrational : (value : ℚ) ≠ 0 := by exact_mod_cast hnonzero
  have hlarge : (prime : ℚ) ^ (-(precision : ℤ)) < padicNorm prime (value : ℚ) := by
    apply lt_of_not_ge
    intro h
    apply hvalue
    simpa only [Nat.cast_pow] using (padicNorm.dvd_iff_norm_le (p := prime)).mpr h
  obtain ⟨valuation, hnorm⟩ := padicNorm.values_discrete (p := prime) hrational
  rw [hnorm] at hlarge ⊢
  have hprimeReal : (1 : ℚ) < prime := by exact_mod_cast hprime.one_lt
  have hvaluation : -(precision : ℤ) < -valuation :=
    (zpow_lt_zpow_iff_right₀ hprimeReal).mp hlarge
  apply zpow_le_zpow_right₀ hprimeReal.le
  have hcast : ((precision - 1 : ℕ) : ℤ) = (precision : ℤ) - 1 := by omega
  rw [hcast]
  omega

/-- Paper: thm:automatic-prime. Lagrange interpolation over the
rationals bounds the top coefficient from uniformly small values at
uniformly separated nodes. -/
theorem padic_lagrange_coefficient_bound {ι : Type*} [DecidableEq ι]
    (prime : ℕ) (hprime : prime.Prime) (nodes : Finset ι) (value : ι → ℚ)
    (polynomial : Polynomial ℚ) (hinjective : Set.InjOn value nodes)
    (hdegree : polynomial.degree < nodes.card)
    (upper separation : ℚ) (hupper : 0 ≤ upper) (hseparation : 0 < separation)
    (hvalues : ∀ i ∈ nodes, padicNorm prime (polynomial.eval (value i)) ≤ upper)
    (hdistance : ∀ i ∈ nodes, ∀ j ∈ nodes, j ≠ i →
      separation ≤ padicNorm prime (value i - value j)) :
    padicNorm prime (polynomial.coeff (nodes.card - 1)) ≤
      upper / separation ^ (nodes.card - 1) := by
  letI : Fact prime.Prime := ⟨hprime⟩
  rw [Lagrange.coeff_eq_sum hinjective hdegree]
  apply padicNorm.sum_le' (p := prime)
  · intro i hi
    rw [padicNorm.div]
    have hdenominator : separation ^ (nodes.card - 1) ≤
        padicNorm prime (∏ j ∈ nodes.erase i, (value i - value j)) := by
      rw [IsAbsoluteValue.map_prod (padicNorm prime)]
      have hproduct : (∏ _j ∈ nodes.erase i, separation) ≤
          ∏ j ∈ nodes.erase i, padicNorm prime (value i - value j) := by
        apply Finset.prod_le_prod₀
        · intro j hj; exact hseparation.le
        · intro j hj
          exact hdistance i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      simpa only [Finset.prod_const, Finset.card_erase_of_mem hi] using hproduct
    have hdenominatorPos := lt_of_lt_of_le (pow_pos hseparation _) hdenominator
    calc
      _ ≤ upper / padicNorm prime (∏ j ∈ nodes.erase i, (value i - value j)) :=
        div_le_div_of_nonneg_right (hvalues i hi) hdenominatorPos.le
      _ ≤ _ := div_le_div_of_nonneg_left hupper (pow_pos hseparation _) hdenominator
  · exact div_nonneg hupper (pow_nonneg hseparation.le _)

/-- Paper: thm:automatic-prime. An integer polynomial cannot have a
full interpolation family of very divisible values in pairwise distinct
residue classes if its leading coefficient violates the resulting bound. -/
theorem prime_power_root_interpolation_obstruction (polynomial : Polynomial ℤ)
    (prime height precision : ℕ) (hprime : prime.Prime) (hprecision : 1 ≤ precision)
    (nodes : Finset ℤ) (hcard : nodes.card = polynomial.natDegree + 1)
    (hroots : ∀ x ∈ nodes, (prime : ℤ) ^ height ∣ polynomial.eval x)
    (hseparated : ∀ x ∈ nodes, ∀ y ∈ nodes, y ≠ x → ¬ (prime : ℤ) ^ precision ∣ x - y) :
    padicNorm prime (polynomial.leadingCoeff : ℚ) ≤
      (prime : ℚ) ^ (-(height : ℤ)) /
        ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ polynomial.natDegree := by
  letI : Fact prime.Prime := ⟨hprime⟩
  let rationalPolynomial := polynomial.map (Int.castRingHom ℚ)
  have hprimePositive : (0 : ℚ) < prime := by exact_mod_cast hprime.pos
  have hdegree : rationalPolynomial.degree < nodes.card := by
    change (polynomial.map (Int.castRingHom ℚ)).degree < (nodes.card : WithBot ℕ)
    apply lt_of_le_of_lt (Polynomial.degree_map_le.trans Polynomial.degree_le_natDegree)
    rw [hcard]
    exact_mod_cast Nat.lt_succ_self polynomial.natDegree
  have hinjective : Set.InjOn (fun x : ℤ => (x : ℚ)) nodes :=
    (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℚ))).injOn
  have hbound := padic_lagrange_coefficient_bound prime hprime nodes (fun x : ℤ => (x : ℚ))
    rationalPolynomial hinjective hdegree
    ((prime : ℚ) ^ (-(height : ℤ))) ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ)))
    (zpow_pos hprimePositive _).le (zpow_pos hprimePositive _) ?_ ?_
  · simpa only [hcard, Nat.add_sub_cancel, rationalPolynomial, Polynomial.coeff_map,
      Int.coe_castRingHom, Polynomial.leadingCoeff] using hbound
  · intro x hx
    have hvalue : (prime ^ height : ℕ) ∣ (polynomial.eval x).natAbs := by
      rw [← Int.natCast_dvd, Nat.cast_pow]
      exact hroots x hx
    have hnorm := (padicNorm.dvd_iff_norm_le (p := prime)).mp
      ((Int.natCast_dvd).mpr hvalue)
    change padicNorm prime
      ((polynomial.map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) x)) ≤ _
    rw [Polynomial.eval_map_apply]
    simpa only [Int.coe_castRingHom] using hnorm
  · intro x hx y hy hxy
    have h := padicNorm_lower_of_not_dvd prime precision hprime hprecision (x - y)
      (hseparated x hx y hy hxy)
    simpa only [Int.cast_sub] using h

/-- Paper: thm:automatic-prime. Every fixed residue precision admits
an eventual height threshold for a nonzero leading coefficient. -/
theorem prime_power_interpolation_threshold_eventually (prime degree precision : ℕ)
    (hprime : prime.Prime) (coefficient : ℤ) (hcoefficient : coefficient ≠ 0) :
    ∃ threshold : ℕ, ∀ height : ℕ, threshold ≤ height →
      (prime : ℚ) ^ (-(height : ℤ)) /
          ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ degree <
        padicNorm prime (coefficient : ℚ) := by
  letI : Fact prime.Prime := ⟨hprime⟩
  have hprimeOne : (1 : ℚ) < prime := by exact_mod_cast hprime.one_lt
  have hprimePositive : (0 : ℚ) < prime := by exact_mod_cast hprime.pos
  have hcoefficientRat : (coefficient : ℚ) ≠ 0 := by exact_mod_cast hcoefficient
  have hnormPositive : 0 < padicNorm prime (coefficient : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hcoefficientRat))
  let denominator : ℚ := ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ degree
  have hdenominator : 0 < denominator := pow_pos (zpow_pos hprimePositive _) degree
  have hinverse : (prime : ℚ)⁻¹ < 1 := (inv_lt_one₀ hprimePositive).mpr hprimeOne
  obtain ⟨threshold, hthreshold⟩ :=
    exists_pow_lt_of_lt_one (mul_pos hnormPositive hdenominator) hinverse
  refine ⟨threshold, ?_⟩
  intro height hheight
  apply (div_lt_iff₀ hdenominator).mpr
  have hmonotone : (prime : ℚ) ^ (-(height : ℤ)) ≤
      (prime : ℚ) ^ (-(threshold : ℤ)) := by
    apply zpow_le_zpow_right₀ hprimeOne.le
    exact neg_le_neg (by exact_mod_cast hheight)
  apply hmonotone.trans_lt
  simpa only [zpow_neg, zpow_natCast, inv_pow, denominator] using hthreshold

end

end GelfondSarnak.Automata
