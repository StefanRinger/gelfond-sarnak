import GelfondSarnak.LocalLaws.MixedLargeLocalZ

/-!
# Zeckendorf digits as Ostrowski digits

Paper, Appendix `pisot-laws.tex`, Section `cllt:fibonacci-interface`: the Zeckendorf system is
the Ostrowski system of `α = 1/φ = [0; 1, 1, 1, …]` (`mixedZeckA`, `a ≡ 1`). Here:

* `mixedZeckA_q`: the convergent denominators are Fibonacci numbers, `q_j = F_{j+1}`;
* `mixedZeckA_z`: the Ostrowski digit sum `z_α(n)` is the Zeckendorf digit sum
  `zeckSum n = |zeckendorf n|`;
* `mixedZeckA_score`: the completed versions agree, `costsScore mixedZeckA v = zeckZ v`.

The proof is by strong induction with the greedy step of both expansions: the top Zeckendorf
place `F_g ≤ n < F_{g+1}` is the Ostrowski place `h = g − 1` with digit `n / q_h = 1` and
remainder `n − F_g`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The convergent denominators of `a ≡ 1` are the Fibonacci numbers `q_j = F_{j+1}`. -/
theorem mixedZeckA_q : ∀ j : ℕ, q mixedZeckA j = Nat.fib (j + 1)
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [q_add_two, mixedZeckA_q (j + 1), mixedZeckA_q j]
    show 1 * Nat.fib (j + 1 + 1) + Nat.fib (j + 1) = Nat.fib (j + 2 + 1)
    rw [one_mul, show j + 2 + 1 = (j + 1) + 2 by ring, Nat.fib_add_two (n := j + 1), add_comm]

/-- Paper: `cllt:fibonacci-interface`. The Ostrowski digit sum of `a ≡ 1` is the Zeckendorf
digit sum. -/
theorem mixedZeckA_z (n : ℕ) : z mixedZeckA n = zeckSum n := by
  have hb := mixedZeckA_bounded
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (0 : ℕ) < q mixedZeckA 0 := by rw [mixedZeckA_q]; decide
      rw [cost_z_eq hb h0]
      simp [zeckSum]
    · set g := Nat.greatestFib n with hg
      have hg2 : 2 ≤ g := by
        rw [hg, Nat.le_greatestFib, Nat.fib_two]
        exact hn
      have hfg : Nat.fib g ≤ n := Nat.fib_greatestFib_le n
      have hlt : n < Nat.fib (g + 1) := Nat.lt_fib_greatestFib_add_one n
      set m := n - Nat.fib g with hm
      have hfg1 : 1 ≤ Nat.fib g := Nat.fib_pos.mpr (by omega)
      have hmn : m < n := by omega
      -- the Zeckendorf side
      have hZ : zeckSum n = zeckSum m + 1 := by
        unfold zeckSum
        rw [Nat.zeckendorf_of_pos hn, List.length_cons]
      -- the Ostrowski side
      set h := g - 1 with hh
      have hqh : q mixedZeckA h = Nat.fib g := by
        rw [mixedZeckA_q]; congr 1; omega
      have hqh1 : q mixedZeckA (h + 1) = Nat.fib (g + 1) := by
        rw [mixedZeckA_q]; congr 1; omega
      have hfib : Nat.fib (g + 1) = Nat.fib g + Nat.fib (g - 1) := by
        have := Nat.fib_add_two (n := g - 1)
        rw [show g - 1 + 2 = g + 1 by omega, show g - 1 + 1 = g by omega] at this
        rw [this]; ring
      have hfle : Nat.fib (g - 1) ≤ Nat.fib g := Nat.fib_mono (by omega)
      have hdiv : n / q mixedZeckA h = 1 := by
        rw [hqh]
        refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · omega
      have hmod : n % q mixedZeckA h = m := by
        rw [hqh, Nat.mod_eq_sub_mod hfg, Nat.mod_eq_of_lt (by omega)]
      have hmlt : m < q mixedZeckA h := by rw [hqh]; omega
      have hnlt : n < q mixedZeckA (h + 1) := by rw [hqh1]; exact hlt
      have hz : z mixedZeckA n = z mixedZeckA m + 1 := by
        rw [cost_z_eq hb hnlt, cost_z_eq hb hmlt, sum_range_succ]
        have e1 : ∀ j ∈ range h, digit mixedZeckA j n = digit mixedZeckA j m := by
          intro j hj
          rw [cost_digit_eq hb hnlt, cost_digit_eq hb hmlt, cost_dBelow_succ, hmod,
            Function.update_of_ne (by have := mem_range.mp hj; omega)]
        rw [sum_congr rfl e1, cost_digit_eq hb hnlt, cost_dBelow_succ,
          Function.update_self, hdiv]
      rw [hz, hZ, ih m hmn]

/-- The completed digit sums agree: `costsScore mixedZeckA v = zeckZ v`. -/
theorem mixedZeckA_score (v : ℤ) : costsScore mixedZeckA v = zeckZ v := by
  unfold costsScore zeckZ
  exact mixedZeckA_z _

end GelfondSarnak.LocalLaws
