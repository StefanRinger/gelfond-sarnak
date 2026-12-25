import GelfondSarnak.AutomaticOrbits.PrimeBasic
import GelfondSarnak.Unconditional.GRHProved

/-!
# From von Mangoldt sums to sums over primes

Paper, end of the proof of `thm:automatic-prime` / `cor:automatic-prime-rate`: "Finally remove
prime powers at cost `O(√X log²(2X))`. For the quantitative result subtract `c_x` times the
corresponding weighted prime count, using Lemma `a:grh-progression` at `R = 1`. ... Partial
summation with `1/log t` gives the stated conclusion."

* `psi_Icc_le`: Chebyshev's bound `∑_{n ≤ X} Λ(n) ≤ (log 4 + 4) X`.
* `primeCount_floor_le`: `π(⌊X⌋) ≤ C_π X / log X` for `X ≥ 2`.
* `primeSum_of_mangoldt`: a von Mangoldt rate `K X^{1−η}` gives the unweighted prime rate
  `K' X^{1−η'}/log X`, with `η', K'` depending only on `A, K, η` (uniform in the function and the
  constant). The partial summation and the prime-power removal are
  `PisotNumeration.cfprm_primeAvg_of`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped BigOperators

/-- Chebyshev's upper bound for `ψ`, in the convention `1 ≤ n ≤ X`. -/
theorem psi_Icc_le {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n ≤ (Real.log 4 + 4) * X := by
  have h := Chebyshev.psi_le_const_mul_self hX
  have hset : Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  exact h

/-- A von Mangoldt sum of a function bounded by `A` is at most `A (log 4 + 4) X`. -/
theorem norm_mangoldt_sum_le_psi (g : ℕ → ℂ) {A : ℝ} (hg : ∀ n, ‖g n‖ ≤ A) {X : ℝ}
    (hX : 0 ≤ X) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤
      A * ((Real.log 4 + 4) * X) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hg 0)
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, A * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg n) ArithmeticFunction.vonMangoldt_nonneg
    _ = A * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n := by
        rw [Finset.mul_sum]
    _ ≤ A * ((Real.log 4 + 4) * X) := mul_le_mul_of_nonneg_left (psi_Icc_le hX) hA

/-- The constant of the Chebyshev upper bound for `π(⌊X⌋)`. -/
def primeCountConst : ℝ := 2 * (2 * Real.log 4 + 2) + 1

theorem primeCountConst_pos : 0 < primeCountConst := by
  unfold primeCountConst
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  positivity

/-- Chebyshev's upper bound `π(⌊X⌋) ≤ C_π X / log X` for `X ≥ 2`. -/
theorem primeCount_floor_le {X : ℝ} (hX : 2 ≤ X) :
    (primeCount ⌊X⌋₊ : ℝ) ≤ primeCountConst * X / Real.log X := by
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hX0 : 0 < X := by linarith
  have hN2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hlogltX : Real.log X < X := by
    have := Real.log_le_sub_one_of_pos hX0
    linarith
  have hXlog : 1 ≤ X / Real.log X := by
    rw [le_div_iff₀ hlogX]; linarith
  have hc4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge ⌊X⌋₊ 3 with h3 | h3
  · have hN : ⌊X⌋₊ = 2 := by omega
    rw [hN]
    have hp : primeCount 2 = 1 := by decide
    rw [hp, Nat.cast_one, mul_div_assoc]
    have : 1 ≤ primeCountConst := by unfold primeCountConst; linarith
    nlinarith
  · have hup := Arithmetic.primeCount_upper ⌊X⌋₊ h3
    set N := ⌊X⌋₊ with hNdef
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hXN : X ≤ (N : ℝ) ^ 2 := by
      have h1 : X < N + 1 := Nat.lt_floor_add_one X
      have h2 : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ N := by exact_mod_cast h3
        nlinarith
      linarith
    have hlog2 : Real.log X ≤ 2 * Real.log N := by
      have := Real.log_le_log hX0 hXN
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hratio : (N : ℝ) / Real.log N ≤ 2 * (X / Real.log X) := by
      rw [div_le_iff₀ hlogN]
      calc (N : ℝ) ≤ X := hNX
        _ = 2 * (X / Real.log X) * (Real.log X / 2) := by field_simp
        _ ≤ 2 * (X / Real.log X) * Real.log N := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    calc (primeCount N : ℝ) ≤ (2 * Real.log 4 + 2) * N / Real.log N := hup
      _ = (2 * Real.log 4 + 2) * (N / Real.log N) := by ring
      _ ≤ (2 * Real.log 4 + 2) * (2 * (X / Real.log X)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ primeCountConst * (X / Real.log X) := by
          have ht : 0 ≤ X / Real.log X := by positivity
          unfold primeCountConst; nlinarith
      _ = primeCountConst * X / Real.log X := by ring

/-- At least one prime up to `X ≥ 2` (copied from `PisotNumeration.cfprm_primeCount_pos`). -/
theorem primeCount_floor_pos {X : ℝ} (hX : 2 ≤ X) :
    0 < ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card := by
  refine Finset.card_pos.2 ⟨2, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by norm_num, ?_⟩,
    Nat.prime_two⟩⟩
  exact Nat.le_floor (by exact_mod_cast hX)

/-- The constant of a von Mangoldt rate is bounded by `A + K` (evaluate the rate at `X = 2`). -/
theorem const_norm_le_of_mangoldt {g : ℕ → ℂ} {c : ℂ} {A K η : ℝ} (hη : 0 < η)
    (hg : ∀ n, ‖g n‖ ≤ A)
    (hrate : ∀ X : ℝ, 2 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n - (X : ℂ) * c‖ ≤
        K * X ^ (1 - η)) :
    ‖c‖ ≤ A + K := by
  have h := hrate 2 le_rfl
  have hA : 0 ≤ A := (norm_nonneg _).trans (hg 0)
  have hS := norm_mangoldt_sum_le g hg ⌊(2 : ℝ)⌋₊
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl] at hS
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS' : ‖∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤
      2 * A := by
    rw [hfl]
    refine hS.trans ?_
    push_cast
    nlinarith
  have hpow : (2 : ℝ) ^ (1 - η) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - η) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hK : 0 ≤ K := by
    have : 0 ≤ K * (2 : ℝ) ^ (1 - η) := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h2c : ‖((2 : ℝ) : ℂ) * c‖ ≤ 2 * A + 2 * K := by
    calc ‖((2 : ℝ) : ℂ) * c‖ =
        ‖∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n -
          (∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n -
            ((2 : ℝ) : ℂ) * c)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * A + K * (2 : ℝ) ^ (1 - η) := add_le_add hS' h
      _ ≤ 2 * A + 2 * K := by nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2c
  linarith

/-- Paper: end of the proof of `cor:automatic-prime-rate` (removal of prime powers, partial
summation with `1/log t`, modulus-one prime number theorem). A von Mangoldt rate `K X^{1−η}` for a
function bounded by `A` gives the unweighted prime rate `K' X^{1−η'} / log X` with the main term
`π(X) c`; `η', K'` depend only on `A, K, η`. -/
theorem primeSum_of_mangoldt (A K η : ℝ) (hη : 0 < η) :
    ∃ η' K' : ℝ, 0 < η' ∧ ∀ (g : ℕ → ℂ) (c : ℂ), (∀ n, ‖g n‖ ≤ A) →
      (∀ X : ℝ, 2 ≤ X →
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n - (X : ℂ) * c‖ ≤
          K * X ^ (1 - η)) →
      ∀ X : ℝ, 2 ≤ X →
        ‖∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, g p - (primeCount ⌊X⌋₊ : ℂ) * c‖ ≤
          K' * X ^ (1 - η') / Real.log X := by
  obtain ⟨η', K₁, hη', havg⟩ := cfprm_primeAvg_of Unconditional.grhDirichlet η (max K 0) hη
  set D : ℝ := max A 0 + max K 0 + 1 with hD
  have hD1 : 1 ≤ D := by
    have := le_max_right A 0; have := le_max_right K 0; linarith
  have hD0 : 0 < D := by linarith
  refine ⟨η', primeCountConst * (D * max K₁ 0), hη', fun g c hg hrate X hX => ?_⟩
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hA : A ≤ max A 0 := le_max_left _ _
  have hK : K ≤ max K 0 := le_max_left _ _
  have hA0 : 0 ≤ max A 0 := le_max_right _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hcnorm := const_norm_le_of_mangoldt hη hg hrate
  -- the normalized data
  set g' : ℕ → ℂ := fun n => g n / D with hg'
  set c' : ℂ := c / D with hc'
  have hg'1 : ∀ n, ‖g' n‖ ≤ 1 := by
    intro n
    simp only [g', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0]
    rw [div_le_one hD0]
    have := hg n; linarith
  have hc'1 : ‖c'‖ ≤ 1 := by
    simp only [c', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0]
    rw [div_le_one hD0]
    linarith
  have hrate' : ∀ N : ℕ, 2 ≤ N →
      ‖Arithmetic.mangoldtSum g' N - (N : ℂ) * c'‖ ≤ max K 0 * (N : ℝ) ^ (1 - η) := by
    intro N hN
    have h := hrate N (by exact_mod_cast hN)
    rw [Nat.floor_natCast] at h
    have heq : Arithmetic.mangoldtSum g' N - (N : ℂ) * c' =
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * g n -
          ((N : ℝ) : ℂ) * c) / D := by
      unfold Arithmetic.mangoldtSum
      simp only [g', c']
      rw [sub_div, Finset.sum_div]
      push_cast
      congr 1
      · refine Finset.sum_congr rfl fun n _ => by ring
      · ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0, div_le_iff₀ hD0]
    have hNpow : 0 ≤ (N : ℝ) ^ (1 - η) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc _ ≤ K * (N : ℝ) ^ (1 - η) := h
      _ ≤ max K 0 * (N : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_right hK hNpow
      _ ≤ max K 0 * (N : ℝ) ^ (1 - η) * D := by
          have : 0 ≤ max K 0 * (N : ℝ) ^ (1 - η) := mul_nonneg (le_max_right _ _) hNpow
          nlinarith
  have h := havg g' c' hg'1 hc'1 hrate' X hX
  -- back to `g`
  set π := primeCount ⌊X⌋₊ with hπ
  have hπpos : 0 < π := primeCount_floor_pos hX
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπpos.ne'
  have hsum : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, g p - (π : ℂ) * c =
      (π : ℂ) * D * (cfprmPrimeAvg g' X - c') := by
    unfold cfprmPrimeAvg
    simp only [g', c']
    have hcard : (((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℂ) = (π : ℂ) := rfl
    rw [hcard, ← Finset.sum_div]
    field_simp
  rw [hsum, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hD0]
  have hπle := primeCount_floor_le hX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hK₁ : K₁ ≤ max K₁ 0 := le_max_left _ _
  have hpow0 : 0 ≤ X ^ (-η') := Real.rpow_nonneg hX0.le _
  have heq : primeCountConst * X / Real.log X * D * (max K₁ 0 * X ^ (-η')) =
      primeCountConst * (D * max K₁ 0) * X ^ (1 - η') / Real.log X := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    ring
  calc (π : ℝ) * D * ‖cfprmPrimeAvg g' X - c'‖
      ≤ (π : ℝ) * D * (max K₁ 0 * X ^ (-η')) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h.trans (mul_le_mul_of_nonneg_right hK₁ hpow0)
    _ ≤ primeCountConst * X / Real.log X * D * (max K₁ 0 * X ^ (-η')) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_max_right _ _) hpow0)
        exact mul_le_mul_of_nonneg_right hπle hD0.le
    _ = primeCountConst * (D * max K₁ 0) * X ^ (1 - η') / Real.log X := heq

end GelfondSarnak.AutomaticOrbits
