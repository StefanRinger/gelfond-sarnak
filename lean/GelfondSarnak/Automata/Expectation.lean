import GelfondSarnak.Automata.DigitKernel
import GelfondSarnak.Automata.Markov
import Mathlib.Basic.Complex.BigOperators

/-!
# Actual digit expectations and complete numerical blocks

The finite Markov expectation is identified with the average over the
actual fixed-length words, and then with the corresponding complete
numerical block in the automatic sequence.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace Automaton

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:aut-primitive-means. Matrix expectation is exactly
uniform averaging over the actual fixed-length words. -/
theorem digitKernel_expectation (n : ℕ) (f : S → ℂ) (s : S) :
    markovApply (M.digitKernel ^ n) f s =
      (q : ℂ)⁻¹ ^ n * ∑ w : Fin n → Fin q, f (M.run (List.ofFn w) s) := by
  simp only [markovApply, M.digitKernel_pow, wordKernel, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp

/-- Paper: b:aut-primitive-means. A complete numerical block has
the Markov expectation from its actual prefix state. -/
theorem complete_block_mean (hq : 2 ≤ q)
    (hzero : ∀ d : Fin q, d.val = 0 → M.step d M.initial = M.initial)
    (o : S → ℂ) (m n : ℕ) :
    (∑ d ∈ Finset.range (q ^ n), M.msdOutput hq o (q ^ n * m + d)) /
        (q ^ n : ℕ) =
      markovApply (M.digitKernel ^ n) o (M.msdState hq m) := by
  have hsum : (∑ d ∈ Finset.range (q ^ n), M.msdOutput hq o (q ^ n * m + d)) =
      ∑ w : Fin n → Fin q, o (M.run (List.ofFn w) (M.msdState hq m)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [msdOutput, M.msdState_base_block hq hzero]
    exact Equiv.sum_comp (wordValueEquiv q n).symm
      (fun w : Fin n → Fin q => o (M.run (List.ofFn w) (M.msdState hq m)))
  rw [hsum, M.digitKernel_expectation]
  push_cast
  rw [div_eq_mul_inv, inv_pow, mul_comm]

/-- Paper: b:aut-primitive-means. Uniform Markov error gives the
same error for every complete block, with its exact number of terms. -/
theorem complete_block_centered_bound (hq : 2 ≤ q)
    (hzero : ∀ d : Fin q, d.val = 0 → M.step d M.initial = M.initial)
    (o : S → ℂ) (c : ℂ) (ε : ℝ) (n : ℕ)
    (hmean : ∀ s : S, ‖markovApply (M.digitKernel ^ n) o s - c‖ ≤ ε)
    (m : ℕ) :
    ‖∑ d ∈ Finset.range (q ^ n), (M.msdOutput hq o (q ^ n * m + d) - c)‖ ≤
      (q ^ n : ℕ) * ε := by
  have hqpos : 0 < q := by omega
  have hQ : ((q ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hqpos n).ne'
  have hsum := (div_eq_iff hQ).mp (M.complete_block_mean hq hzero o m n)
  have hcenter : (∑ d ∈ Finset.range (q ^ n),
      (M.msdOutput hq o (q ^ n * m + d) - c)) =
      ((q ^ n : ℕ) : ℂ) * (markovApply (M.digitKernel ^ n) o (M.msdState hq m) - c) := by
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hcenter, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hmean _) (Nat.cast_nonneg _)

end
end Automaton
end GelfondSarnak.Automata
