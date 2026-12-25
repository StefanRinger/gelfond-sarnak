import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary Mertens bounds

Used in the proof of OAI Lemma 11.2 (`OAIDivisorIntervalMass`, file `OAIMassProof.lean`).
Chebyshev's and Mertens' elementary estimates via Legendre's formula for `n!`:

* `sum_log_div_le`: `∑_{p ≤ n} log p / p ≤ log n + log 4`;
* `log_sub_one_le_sum`: `log n − 1 ≤ ∑_{p ≤ n} log p / (p − 1)` for `n ≥ 1`;
* `sum_inv_le_of_log_le`: `∑_{p ∈ s} 1/p ≤ 4 (log B / log 2 + 1)` for primes with
  `1 ≤ log p ≤ B` (dyadic decomposition in `log p`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open Finset
open scoped BigOperators Nat

/-- The primes `p ≤ n`. -/
def primesUpTo' (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

lemma mem_primesUpTo' {n p : ℕ} : p ∈ primesUpTo' n ↔ p.Prime ∧ p ≤ n := by
  simp [primesUpTo', Nat.lt_succ_iff, and_comm]

/-- Legendre's formula in logarithmic form: `log n! = ∑_{p ≤ n} v_p(n!) log p`. -/
lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ p ∈ primesUpTo' n, (padicValNat p n ! : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset _ (s := primesUpTo' n)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_def _ (mem_primesUpTo'.1 hp).1]
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine mem_primesUpTo'.2 ⟨hpp, ?_⟩
    exact (Nat.Prime.dvd_factorial hpp).1 (Nat.dvd_of_mem_primeFactors hp)
  · intro p _; simp

/-- Chebyshev: `∑_{p ≤ n} log p ≤ n log 4`. -/
lemma sum_log_le (n : ℕ) : ∑ p ∈ primesUpTo' n, Real.log p ≤ n * Real.log 4 := by
  have h1 : ∑ p ∈ primesUpTo' n, Real.log p = Real.log (primorial n : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    · rfl
    · intro p hp
      have := (Finset.mem_filter.1 hp).2.pos
      exact_mod_cast this.ne'
  rw [h1]
  have h2 : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) :=
        Real.log_le_log (by exact_mod_cast primorial_pos n) h2
    _ = n * Real.log 4 := by rw [Real.log_pow]

/-- Legendre: `⌊n/p⌋ ≤ v_p(n!)`. -/
lemma div_le_padicValNat_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ padicValNat p n ! := by
  haveI := Fact.mk hp
  rw [padicValNat_factorial (b := Nat.log p n + 2) (by omega)]
  have h1 : (1 : ℕ) ∈ Finset.Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

/-- Legendre: `(p − 1) v_p(n!) ≤ n`. -/
lemma sub_one_mul_padicValNat_factorial_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℝ) - 1) * (padicValNat p n ! : ℝ) ≤ n := by
  haveI := Fact.mk hp
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have h' : (p - 1) * padicValNat p n ! ≤ n := by rw [h]; exact Nat.sub_le _ _
  have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  rw [← hc]; exact_mod_cast h'

/-- Mertens' first theorem, upper half: `∑_{p ≤ n} log p / p ≤ log n + log 4`. -/
theorem sum_log_div_le (n : ℕ) :
    ∑ p ∈ primesUpTo' n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : primesUpTo' 0 = ∅ := by decide
    rw [this, Finset.sum_empty]; simp only [Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- `n ∑ log p / p ≤ ∑ (⌊n/p⌋ + 1) log p ≤ log n! + θ(n) ≤ n log n + n log 4`
  have key : ∀ p ∈ primesUpTo' n,
      (n : ℝ) * (Real.log p / p) ≤ (padicValNat p n ! : ℝ) * Real.log p + Real.log p := by
    intro p hp
    have hpp := (mem_primesUpTo'.1 hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have h1 : (n : ℝ) / p ≤ (n / p : ℕ) + 1 := by
      have := Nat.lt_div_mul_add (a := n) hpp.pos
      rw [div_le_iff₀ hp0]
      have : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
      nlinarith
    have h2 : ((n / p : ℕ) : ℝ) ≤ padicValNat p n ! := by
      exact_mod_cast div_le_padicValNat_factorial hpp n
    calc (n : ℝ) * (Real.log p / p) = (n / p) * Real.log p := by ring
      _ ≤ ((padicValNat p n ! : ℝ) + 1) * Real.log p :=
          mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := by ring
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← log_factorial_eq_sum] at hsum
  have hfac : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    have : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) this
      _ = n * Real.log n := by rw [Real.log_pow]
  have hth := sum_log_le n
  have : (n : ℝ) * ∑ p ∈ primesUpTo' n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left this hn'

/-- Mertens' first theorem, lower half: `log n − 1 ≤ ∑_{p ≤ n} log p / (p − 1)`. -/
theorem log_sub_one_le_sum {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - 1 ≤ ∑ p ∈ primesUpTo' n, Real.log p / ((p : ℝ) - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- `n log n − n ≤ log n!`
  have hlow : (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn'.le n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    have h2 : (n : ℝ) ^ n ≤ Real.exp n * n ! := by
      rw [div_le_iff₀ hf] at h; exact h
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h3
    linarith
  -- `log n! ≤ n ∑ log p / (p − 1)`
  have hup : Real.log (n ! : ℝ) ≤ n * ∑ p ∈ primesUpTo' n, Real.log p / ((p : ℝ) - 1) := by
    rw [log_factorial_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (mem_primesUpTo'.1 hp).1
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    have hv := sub_one_mul_padicValNat_factorial_le hpp n
    have hv' : (padicValNat p n ! : ℝ) ≤ n / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc (padicValNat p n ! : ℝ) * Real.log p ≤ n / ((p : ℝ) - 1) * Real.log p :=
          mul_le_mul_of_nonneg_right hv' hlog
      _ = _ := by ring
  have : (n : ℝ) * (Real.log n - 1) ≤
      n * ∑ p ∈ primesUpTo' n, Real.log p / ((p : ℝ) - 1) := by linarith
  exact le_of_mul_le_mul_left this hn'

/-- Mertens for real `x ≥ 1` and any set of primes `≤ x`:
`∑_{p ∈ s} log p / p ≤ log x + log 4`. -/
theorem sum_log_div_le_of_le {x : ℝ} (hx : 1 ≤ x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ x) :
    ∑ p ∈ s, Real.log p / p ≤ Real.log x + Real.log 4 := by
  have hsub : s ⊆ primesUpTo' ⌊x⌋₊ := fun p hp =>
    mem_primesUpTo'.2 ⟨(hs p hp).1, Nat.le_floor (hs p hp).2⟩
  have hnn : ∀ p ∈ primesUpTo' ⌊x⌋₊, p ∉ s → 0 ≤ Real.log p / p := fun p _ _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hfl : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 hx
  calc ∑ p ∈ s, Real.log p / p ≤ ∑ p ∈ primesUpTo' ⌊x⌋₊, Real.log p / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ ≤ Real.log ⌊x⌋₊ + Real.log 4 := sum_log_div_le _
    _ ≤ Real.log x + Real.log 4 := by
        gcongr
        exact Nat.floor_le (by linarith)

lemma log_four_lt : Real.log 4 < 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; linarith

/-- Mertens' second theorem, crude upper half (dyadic decomposition in `log p`): for primes with
`1 ≤ log p ≤ B`, `∑ 1/p ≤ 4 (log B / log 2 + 1)`. -/
theorem sum_inv_le_of_log_le {B : ℝ} (hB : 1 ≤ B) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 1 ≤ Real.log p ∧ Real.log p ≤ B) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 * (Real.log B / Real.log 2 + 1) := by
  set K := Nat.log 2 ⌊B⌋₊ + 1 with hK
  let k : ℕ → ℕ := fun p => Nat.log 2 ⌊Real.log p⌋₊
  have hmaps : ∀ p ∈ s, k p ∈ Finset.range K := by
    intro p hp
    rw [Finset.mem_range, hK, Nat.lt_succ_iff]
    exact Nat.log_mono_right (Nat.floor_le_floor (hs p hp).2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j ∈ Finset.range K, ∑ p ∈ s with k p = j, (1 : ℝ) / p ≤ 4 := by
    intro j _
    set m := ⌊Real.exp ((2 : ℝ) ^ (j + 1))⌋₊ with hm
    have hpt : ∀ p ∈ s.filter (fun p => k p = j),
        (1 : ℝ) / p ≤ (Real.log p / p) / (2 : ℝ) ^ j ∧ p.Prime ∧
          (p : ℝ) ≤ Real.exp ((2 : ℝ) ^ (j + 1)) := by
      intro p hp
      obtain ⟨hps, hkj⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hl1, _⟩ := hs p hps
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hfl0 : ⌊Real.log p⌋₊ ≠ 0 := by
        have : 1 ≤ ⌊Real.log p⌋₊ := Nat.one_le_floor_iff _ |>.2 hl1
        omega
      have hlo : ((2 : ℕ) ^ j : ℝ) ≤ Real.log p := by
        have h1 : 2 ^ j ≤ ⌊Real.log p⌋₊ := by
          rw [← hkj]; exact Nat.pow_log_le_self 2 hfl0
        calc ((2 : ℕ) ^ j : ℝ) ≤ (⌊Real.log p⌋₊ : ℝ) := by exact_mod_cast h1
          _ ≤ Real.log p := Nat.floor_le (by linarith)
      have hhi : Real.log p ≤ (2 : ℝ) ^ (j + 1) := by
        have h1 : ⌊Real.log p⌋₊ < 2 ^ (j + 1) := by
          rw [← hkj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
        have h2 : Real.log p < (⌊Real.log p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (⌊Real.log p⌋₊ : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h3; linarith
      push_cast at hlo
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      refine ⟨?_, hpp, ?_⟩
      · rw [div_div, le_div_iff₀ (by positivity)]
        have e : (1 : ℝ) / p * (p * 2 ^ j) = 2 ^ j := by field_simp
        rw [e]; exact hlo
      · calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
          _ ≤ Real.exp ((2 : ℝ) ^ (j + 1)) := Real.exp_le_exp.2 hhi
    have hsum1 : ∑ p ∈ s with k p = j, (1 : ℝ) / p ≤
        (∑ p ∈ s with k p = j, Real.log p / p) / (2 : ℝ) ^ j := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun p hp => (hpt p hp).1
    have hexp1 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) ^ (j + 1)) := Real.one_le_exp (by positivity)
    have hsum2 := sum_log_div_le_of_le hexp1 (s.filter fun p => k p = j)
      (fun p hp => (hpt p hp).2)
    rw [Real.log_exp] at hsum2
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have h2j1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    calc ∑ p ∈ s with k p = j, (1 : ℝ) / p
        ≤ (∑ p ∈ s with k p = j, Real.log p / p) / (2 : ℝ) ^ j := hsum1
      _ ≤ ((2 : ℝ) ^ (j + 1) + Real.log 4) / (2 : ℝ) ^ j :=
          div_le_div_of_nonneg_right hsum2 h2j.le
      _ = 2 + Real.log 4 / (2 : ℝ) ^ j := by rw [pow_succ]; field_simp
      _ ≤ 2 + Real.log 4 := by
          have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have : Real.log 4 / (2 : ℝ) ^ j ≤ Real.log 4 := div_le_self h4 h2j1
          linarith
      _ ≤ 4 := by linarith [log_four_lt]
  calc ∑ j ∈ Finset.range K, ∑ p ∈ s with k p = j, (1 : ℝ) / p
      ≤ ∑ j ∈ Finset.range K, (4 : ℝ) := Finset.sum_le_sum hfib
    _ = 4 * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 4 * (Real.log B / Real.log 2 + 1) := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hfl : 1 ≤ ⌊B⌋₊ := Nat.one_le_floor_iff _ |>.2 hB
        have h1 : ((2 : ℕ) ^ Nat.log 2 ⌊B⌋₊ : ℝ) ≤ B := by
          calc ((2 : ℕ) ^ Nat.log 2 ⌊B⌋₊ : ℝ) ≤ (⌊B⌋₊ : ℝ) := by
                exact_mod_cast Nat.pow_log_le_self 2 (by omega)
            _ ≤ B := Nat.floor_le (by linarith)
        push_cast at h1
        have h2 : (Nat.log 2 ⌊B⌋₊ : ℝ) * Real.log 2 ≤ Real.log B := by
          have := Real.log_le_log (by positivity) h1
          rwa [Real.log_pow] at this
        have h3 : (Nat.log 2 ⌊B⌋₊ : ℝ) ≤ Real.log B / Real.log 2 := by
          rw [le_div_iff₀ hlog2]; exact h2
        rw [hK]; push_cast; linarith

end

end GelfondSarnak.MorphicInputs
