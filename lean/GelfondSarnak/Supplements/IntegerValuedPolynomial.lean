import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Integer-valued real polynomials

Paper: `b:cor-growing-moduli`, last sentence, and `sections/integer-residue-density.tex`
(`D P = Q` with `Q ∈ ℤ[x]`). A real polynomial that takes integer values at all nonnegative
integers is `Q / D` with `Q ∈ ℤ[x]` and `D = (deg P)!` (Gregory–Newton expansion). Consequently
it takes integer values at all integers, and its values modulo `d` are periodic with period
`D d`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.Supplements

/-- The iterated forward differences at `0` of an integer-valued polynomial are integers. -/
theorem fwdDiff_iter_zero_integer (P : ℝ[X]) (hP : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℝ) = z)
    (j : ℕ) : ∃ z : ℤ, (fwdDiff (1 : ℝ))^[j] P.eval 0 = z := by
  choose f hf using hP
  refine ⟨∑ k ∈ Finset.range (j + 1), (-1) ^ (j - k) * (j.choose k : ℤ) * f k, ?_⟩
  rw [fwdDiff_iter_eq_sum_shift]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add, nsmul_eq_mul, mul_one, hf k, zsmul_eq_mul]
  push_cast
  ring

/-- Gregory–Newton expansion of a polynomial at a natural number, truncated at its degree. -/
theorem eval_nat_eq_newton (P : ℝ[X]) (n : ℕ) :
    P.eval (n : ℝ) = ∑ j ∈ Finset.range (P.natDegree + 1),
      (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] P.eval 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℝ) P.eval n 0
  rw [zero_add, nsmul_eq_mul, mul_one] at h
  rw [h]
  simp only [nsmul_eq_mul]
  have hvan : ∀ j, P.natDegree < j → (fwdDiff (1 : ℝ))^[j] P.eval 0 = 0 := fun j hj => by
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hj]
    rfl
  have h1 := Finset.sum_subset (Finset.range_subset_range.mpr
      (le_max_left (n + 1) (P.natDegree + 1)))
    (f := fun j => (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] P.eval 0) (by
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp)
  have h2 := Finset.sum_subset (Finset.range_subset_range.mpr
      (le_max_right (n + 1) (P.natDegree + 1)))
    (f := fun j => (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] P.eval 0) (by
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [hvan j (by omega), mul_zero])
  exact h1.trans h2.symm

/-- An integer-valued real polynomial is `Q / D` with `Q ∈ ℤ[x]` and `D > 0`. -/
theorem exists_int_polynomial_multiple (P : ℝ[X])
    (hP : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℝ) = z) :
    ∃ D : ℕ, 0 < D ∧ ∃ Q : ℤ[X], ∀ x : ℝ,
      (D : ℝ) * P.eval x = (Q.map (Int.castRingHom ℝ)).eval x := by
  set k := P.natDegree with hk
  choose z hz using fwdDiff_iter_zero_integer P hP
  refine ⟨k.factorial, Nat.factorial_pos k, ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (z j * ((k.factorial / j.factorial : ℕ) : ℤ)) * descPochhammer ℤ j, ?_⟩
  have hpoly : Polynomial.C (k.factorial : ℝ) * P = (∑ j ∈ Finset.range (k + 1),
      Polynomial.C (z j * ((k.factorial / j.factorial : ℕ) : ℤ)) *
        descPochhammer ℤ j).map (Int.castRingHom ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective
    intro n
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_C, descPochhammer_map,
      descPochhammer_eval_eq_descFactorial]
    rw [eval_nat_eq_newton P n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hz j, Nat.descFactorial_eq_factorial_mul_choose]
    have hdiv : (k.factorial / j.factorial) * j.factorial = k.factorial :=
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hjk)
    have hdiv' : ((k.factorial / j.factorial : ℕ) : ℝ) * (j.factorial : ℝ) = k.factorial := by
      exact_mod_cast hdiv
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    linear_combination (-(z j : ℝ) * (n.choose j : ℝ)) * hdiv'
  intro x
  have := congrArg (Polynomial.eval x) hpoly
  simpa using this

/-- An integer-valued real polynomial takes integer values at all integers, and its values
modulo `d` are periodic with period `D d` for one `D > 0` independent of `d`. -/
theorem integerValued_periodic (P : ℝ[X]) (hP : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℝ) = z) :
    ∃ D : ℕ, 0 < D ∧ (∀ a : ℤ, ∃ w : ℤ, P.eval (a : ℝ) = w) ∧
      ∀ (d : ℕ) (a b : ℤ), a ≡ b [ZMOD ((D * d : ℕ) : ℤ)] →
        (⌊P.eval (a : ℝ)⌋ : ℤ) ≡ ⌊P.eval (b : ℝ)⌋ [ZMOD (d : ℤ)] := by
  obtain ⟨D, hD, Q, hQ⟩ := exists_int_polynomial_multiple P hP
  have hQint : ∀ a : ℤ, (D : ℝ) * P.eval (a : ℝ) = ((Q.eval a : ℤ) : ℝ) := fun a => by
    rw [hQ, Polynomial.eval_intCast_map, eq_intCast, Int.cast_id]
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  -- `D` divides every value `Q(a)`.
  have hdvd : ∀ a : ℤ, (D : ℤ) ∣ Q.eval a := by
    intro a
    obtain ⟨w, hw⟩ := hP (a + (D : ℤ) * a.natAbs).toNat
    have hnonneg : 0 ≤ a + (D : ℤ) * a.natAbs := by
      have : (1 : ℤ) ≤ D := by exact_mod_cast hD
      have habs : -a ≤ (a.natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact neg_le_abs a
      nlinarith [Int.natCast_nonneg a.natAbs]
    have hcast : (((a + (D : ℤ) * a.natAbs).toNat : ℕ) : ℝ) = ((a + (D : ℤ) * a.natAbs : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    rw [hcast] at hw
    have hshift : Q.eval (a + (D : ℤ) * a.natAbs) = (D : ℤ) * w := by
      have h := hQint (a + (D : ℤ) * a.natAbs)
      rw [hw] at h
      exact_mod_cast h.symm
    have hsub := Polynomial.sub_dvd_eval_sub (a + (D : ℤ) * a.natAbs) a Q
    rw [show a + (D : ℤ) * a.natAbs - a = (D : ℤ) * a.natAbs by ring] at hsub
    have h2 : (D : ℤ) ∣ Q.eval (a + (D : ℤ) * a.natAbs) - Q.eval a :=
      (dvd_mul_right _ _).trans hsub
    have h3 : (D : ℤ) ∣ Q.eval (a + (D : ℤ) * a.natAbs) := ⟨w, hshift⟩
    have := dvd_sub h3 h2
    simpa using this
  have hint : ∀ a : ℤ, ∃ w : ℤ, Q.eval a = (D : ℤ) * w ∧ P.eval (a : ℝ) = w := by
    intro a
    obtain ⟨w, hw⟩ := hdvd a
    refine ⟨w, hw, ?_⟩
    have h := hQint a
    rw [hw] at h
    push_cast at h
    exact mul_left_cancel₀ hDR h
  refine ⟨D, hD, fun a => (hint a).imp fun w hw => hw.2, ?_⟩
  intro d a b hab
  obtain ⟨wa, hQa, hPa⟩ := hint a
  obtain ⟨wb, hQb, hPb⟩ := hint b
  rw [hPa, hPb, Int.floor_intCast, Int.floor_intCast]
  have hsub := Polynomial.sub_dvd_eval_sub b a Q
  have hTd : ((D * d : ℕ) : ℤ) ∣ b - a := (Int.ModEq.dvd hab)
  have h1 : ((D * d : ℕ) : ℤ) ∣ Q.eval b - Q.eval a := hTd.trans hsub
  rw [hQa, hQb, ← mul_sub] at h1
  push_cast at h1
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  exact (Int.modEq_iff_dvd).mpr ((mul_dvd_mul_iff_left hDz).mp h1)

end GelfondSarnak.Supplements
