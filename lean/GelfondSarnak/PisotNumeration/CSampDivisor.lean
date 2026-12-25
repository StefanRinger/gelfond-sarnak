import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The divisor bound for Type II bad grid boxes

Paper, proof of Proposition `c:arithmetic-sampling` (paragraph on bad grid boxes): "In
Type II, the number of representations of `w = m_i y` is `O_ξ(X^ξ)` for every `ξ > 0`. This
divisor bound follows by using `e + 1 ≤ p^{eξ}` for `p ≥ 2^{1/ξ}` and a fixed factor for each
of the finitely many smaller primes." The affected pairs `(m_i, y)` are then counted by the
number of bad integers `w` times this bound.

* `csamp_divisor_bound`: `d(n) ≤ C_ξ n^ξ` for every `n ≥ 1`;
* `csamp_pairs_count`: `#{(m, y) ∈ 𝓜 × 𝓨 : m y ∈ E} ≤ ∑_{w ∈ E} d(w)` for a set `E` of
  positive integers;
* `csamp_typeII_pairs`: `#{(m, y) ∈ 𝓜 × 𝓨 : m y ∈ E} ≤ |E| · C_ξ X^ξ` if `E ⊆ [1, X]`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- One prime power, small primes: `e + 1 ≤ C₀ p^{eξ}` with `C₀ = 1 + 1/(ξ log 2)`. -/
theorem csamp_succ_le_small {ξ : ℝ} (hξ : 0 < ξ) {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    ((e : ℝ) + 1) ≤ (1 + 1 / (ξ * Real.log 2)) * (p : ℝ) ^ ((e : ℝ) * ξ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hξl : 0 < ξ * Real.log 2 := mul_pos hξ hl
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (2 : ℝ) ^ ((e : ℝ) * ξ) ≤ (p : ℝ) ^ ((e : ℝ) * ξ) :=
    Real.rpow_le_rpow (by norm_num) hp' (by positivity)
  have hexp : 1 + (e : ℝ) * ξ * Real.log 2 ≤ (2 : ℝ) ^ ((e : ℝ) * ξ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.add_one_le_exp (Real.log 2 * ((e : ℝ) * ξ))
    nlinarith
  have hC : 1 ≤ 1 + 1 / (ξ * Real.log 2) := by
    have : 0 < 1 / (ξ * Real.log 2) := by positivity
    linarith
  calc ((e : ℝ) + 1) ≤ (1 + 1 / (ξ * Real.log 2)) * (1 + (e : ℝ) * ξ * Real.log 2) := by
        have h1 : (1 / (ξ * Real.log 2)) * ((e : ℝ) * ξ * Real.log 2) = e := by
          field_simp
        have he : (0 : ℝ) ≤ (e : ℝ) * ξ * Real.log 2 := by positivity
        nlinarith
    _ ≤ (1 + 1 / (ξ * Real.log 2)) * (p : ℝ) ^ ((e : ℝ) * ξ) := by
        apply mul_le_mul_of_nonneg_left (hexp.trans h2) (by linarith)

/-- One prime power, large primes: if `p^ξ ≥ 2` then `e + 1 ≤ p^{eξ}`. -/
theorem csamp_succ_le_large {ξ : ℝ} {p : ℕ} (hpξ : 2 ≤ (p : ℝ) ^ ξ) (e : ℕ) :
    ((e : ℝ) + 1) ≤ (p : ℝ) ^ ((e : ℝ) * ξ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [mul_comm, Real.rpow_mul hp0, Real.rpow_natCast]
  calc ((e : ℝ) + 1) ≤ (2 : ℝ) ^ e := by exact_mod_cast Nat.lt_two_pow_self
    _ ≤ ((p : ℝ) ^ ξ) ^ e := pow_le_pow_left₀ (by norm_num) hpξ e

/-- Paper: c:arithmetic-sampling (divisor bound for Type II). For every `ξ > 0` there is
`C` with `d(n) ≤ C n^ξ` for all `n ≥ 1`. -/
theorem csamp_divisor_bound {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ξ := by
  set C₀ : ℝ := 1 + 1 / (ξ * Real.log 2) with hC₀
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 < 1 / (ξ * Real.log 2) := by positivity
    linarith
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / ξ)⌉₊ with hB
  refine ⟨C₀ ^ B, one_le_pow₀ hC₀1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  set s := n.primeFactors
  let small : ℕ → Prop := fun p => (p : ℝ) ^ ξ < 2
  let cp : ℕ → ℝ := fun p => if small p then C₀ else 1
  have hfac : ∀ p ∈ s, ((n.factorization p : ℝ) + 1) ≤
      cp p * (p : ℝ) ^ ((n.factorization p : ℝ) * ξ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsm : small p
    · simp only [cp, if_pos hsm]
      exact csamp_succ_le_small hξ hp2 _
    · simp only [cp, if_neg hsm, one_mul]
      exact csamp_succ_le_large (not_lt.mp hsm) _
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ s, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  have hprod : (n : ℝ) ^ ξ = ∏ p ∈ s, (p : ℝ) ^ ((n.factorization p : ℝ) * ξ) := by
    have hn' : (n : ℝ) = ∏ p ∈ s, (p : ℝ) ^ (n.factorization p) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn0
    rw [hn']
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  have hcp : ∏ p ∈ s, cp p ≤ C₀ ^ B := by
    have heq : ∏ p ∈ s, cp p = C₀ ^ (s.filter small).card := by
      simp only [cp]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [heq]
    apply pow_le_pow_right₀ hC₀1
    have hsub : s.filter small ⊆ Finset.range B := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hlt : (p : ℝ) < (2 : ℝ) ^ (1 / ξ) := by
        have h1 : (p : ℝ) = ((p : ℝ) ^ ξ) ^ (1 / ξ) := by
          rw [← Real.rpow_mul hp0, mul_one_div_cancel hξ.ne', Real.rpow_one]
        rw [h1]
        exact Real.rpow_lt_rpow (by positivity) hp.2 (by positivity)
      have := Nat.le_ceil ((2 : ℝ) ^ (1 / ξ))
      exact_mod_cast hlt.trans_le this
    exact (Finset.card_le_card hsub).trans (by simp)
  rw [hcard, hprod]
  calc ∏ p ∈ s, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ s, (cp p * (p : ℝ) ^ ((n.factorization p : ℝ) * ξ)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (∏ p ∈ s, cp p) * ∏ p ∈ s, (p : ℝ) ^ ((n.factorization p : ℝ) * ξ) :=
        Finset.prod_mul_distrib
    _ ≤ C₀ ^ B * ∏ p ∈ s, (p : ℝ) ^ ((n.factorization p : ℝ) * ξ) :=
        mul_le_mul_of_nonneg_right hcp (Finset.prod_nonneg fun p _ => by positivity)

/-- The pairs `(m, y)` with `m y ∈ E`, for a set `E` of positive integers, number at most
`∑_{w ∈ E} d(w)`: `m` is a divisor of `w` and determines `y`. -/
theorem csamp_pairs_count (Ms Ys E : Finset ℕ) (hE : ∀ w ∈ E, 1 ≤ w) :
    ((Ms ×ˢ Ys).filter (fun q => q.1 * q.2 ∈ E)).card ≤ ∑ w ∈ E, w.divisors.card := by
  classical
  have hsplit : (Ms ×ˢ Ys).filter (fun q => q.1 * q.2 ∈ E) =
      E.biUnion (fun w => (Ms ×ˢ Ys).filter (fun q => q.1 * q.2 = w)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, h1, rfl⟩
    · rintro ⟨w, hw, h1, rfl⟩
      exact ⟨h1, hw⟩
  rw [hsplit]
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun w hw => ?_)
  have hw1 := hE w hw
  refine Finset.card_le_card_of_injOn (fun q => q.1) (fun q hq => ?_) (fun q hq q' hq' h => ?_)
  · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hq
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨⟨q.2, hq.2.symm⟩, by omega⟩
  · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hq hq'
    have hm : q.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      omega
    have h' : q.1 * q.2 = q.1 * q'.2 := by rw [hq.2]; simp only at h; rw [h, hq'.2]
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h')

/-- Paper: c:arithmetic-sampling (affected Type II pairs). With the divisor constant `C`
of `csamp_divisor_bound` for `ξ`, a set `E ⊆ [1, X]` of bad integers `w = m y` affects at
most `|E| · C X^ξ` pairs `(m, y)`. -/
theorem csamp_typeII_pairs {ξ C X : ℝ} (hξ : 0 < ξ)
    (hC : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ξ)
    (Ms Ys E : Finset ℕ) (hE : ∀ w ∈ E, 1 ≤ w ∧ (w : ℝ) ≤ X) :
    (((Ms ×ˢ Ys).filter (fun q => q.1 * q.2 ∈ E)).card : ℝ) ≤ E.card * (C * X ^ ξ) := by
  have h := csamp_pairs_count Ms Ys E (fun w hw => (hE w hw).1)
  calc (((Ms ×ˢ Ys).filter (fun q => q.1 * q.2 ∈ E)).card : ℝ)
      ≤ ∑ w ∈ E, (w.divisors.card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ _w ∈ E, C * X ^ ξ := by
        refine Finset.sum_le_sum fun w hw => (hC w (hE w hw).1).trans ?_
        have hC0 : 0 ≤ C := by
          have := hC 1 le_rfl
          simp at this
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hE w hw).2 hξ.le) hC0
    _ = E.card * (C * X ^ ξ) := by rw [Finset.sum_const, nsmul_eq_mul]

end GelfondSarnak.PisotNumeration
