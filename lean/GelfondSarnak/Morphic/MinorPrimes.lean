import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Prime counts for the minor-arc estimate

Paper, proof of Lemma d:short-projected, display (d:minor-short): the counts of primes and of
congruent partners used in the pair sum (d:minor-pair-sum).

* `RVPrimeCount`: the count of primes in `(A, A+B]` in a reduced class modulo `d`;
* `two_mul_totient_sq_ge`: `q ≤ 2 φ(q)²`, the bound `φ(q) ≫ √q` of the paper;
* `card_Ioc_filter_mod_le`: integers of `(a, b]` in one class modulo `q` number at most
  `b/q + 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

/-- `q ≤ 2 φ(q)²` and, for odd `q`, `q ≤ φ(q)²`. -/
theorem totient_sq_bounds (q : ℕ) :
    (q % 2 = 1 → q ≤ Nat.totient q ^ 2) ∧ q ≤ 2 * Nat.totient q ^ 2 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    rw [Nat.totient_prime_pow hp hn]
    have hp2 := hp.two_le
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
    have e1 : (p ^ k * (p - 1)) ^ 2 = p ^ k * (p ^ k * (p - 1) ^ 2) := by ring
    have e2 : p ^ (k + 1) = p ^ k * p := pow_succ p k
    rw [e1, e2]
    constructor
    · intro hodd
      have hp3 : 3 ≤ p := by
        rcases Nat.lt_or_ge p 3 with h | h
        · have : p = 2 := by omega
          subst this
          rw [Nat.mul_mod, show 2 % 2 = 0 from rfl, mul_zero] at hodd
          simp at hodd
        · exact h
      apply Nat.mul_le_mul_left
      have h1 : p ≤ (p - 1) ^ 2 := by
        have : (p - 1) ^ 2 = (p - 1) * (p - 1) := sq _
        rw [this]
        have h2 : 2 ≤ p - 1 := by omega
        calc p ≤ 2 * (p - 1) := by omega
          _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ h2
      calc p ≤ (p - 1) ^ 2 := h1
        _ = 1 * (p - 1) ^ 2 := (one_mul _).symm
        _ ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hpk
    · have h1 : 1 ≤ (p - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc p ^ k * p ≤ p ^ k * (2 * (p ^ k * (p - 1) ^ 2)) := by
            apply Nat.mul_le_mul_left
            rcases Nat.lt_or_ge p 3 with h | h
            · have : p = 2 := by omega
              subst this
              simp only [show (2 : ℕ) - 1 = 1 from rfl, one_pow, mul_one]
              omega
            · have h2 : p ≤ (p - 1) ^ 2 := by
                have : (p - 1) ^ 2 = (p - 1) * (p - 1) := sq _
                rw [this]
                have h3 : 2 ≤ p - 1 := by omega
                calc p ≤ 2 * (p - 1) := by omega
                  _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ h3
              calc p ≤ (p - 1) ^ 2 := h2
                _ ≤ 2 * (p ^ k * (p - 1) ^ 2) := by
                  have : (p - 1) ^ 2 ≤ p ^ k * (p - 1) ^ 2 := by
                    calc (p - 1) ^ 2 = 1 * (p - 1) ^ 2 := (one_mul _).symm
                      _ ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hpk
                  omega
        _ = 2 * (p ^ k * (p ^ k * (p - 1) ^ 2)) := by ring
  | zero => simp
  | one => simp
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab]
    have e : (Nat.totient a * Nat.totient b) ^ 2 = Nat.totient a ^ 2 * Nat.totient b ^ 2 := by ring
    rw [e]
    constructor
    · intro hodd
      have hao : a % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h
        · rw [Nat.mul_mod, h, zero_mul] at hodd; simp at hodd
        · exact h
      have hbo : b % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · rw [Nat.mul_mod, h, mul_zero] at hodd; simp at hodd
        · exact h
      exact Nat.mul_le_mul (ha.1 hao) (hb.1 hbo)
    · rcases Nat.mod_two_eq_zero_or_one a with h | h
      · -- `a` is even, so `b` is odd
        have hbo : b % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h' | h'
          · exfalso
            have h2 : 2 ∣ Nat.gcd a b :=
              Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero h')
            rw [hab.gcd_eq_one] at h2
            exact absurd (Nat.le_of_dvd one_pos h2) (by norm_num)
          · exact h'
        calc a * b ≤ (2 * Nat.totient a ^ 2) * Nat.totient b ^ 2 := Nat.mul_le_mul ha.2 (hb.1 hbo)
          _ = 2 * (Nat.totient a ^ 2 * Nat.totient b ^ 2) := by ring
      · calc a * b ≤ Nat.totient a ^ 2 * (2 * Nat.totient b ^ 2) := Nat.mul_le_mul (ha.1 h) hb.2
          _ = 2 * (Nat.totient a ^ 2 * Nat.totient b ^ 2) := by ring

/-- Paper: d:short-projected (d:minor-short). `φ(q) ≥ √(q/2)`, used as `φ(q) ≫ √q`. -/
theorem sqrt_le_totient (q : ℕ) : Real.sqrt ((q : ℝ) / 2) ≤ Nat.totient q := by
  have h := (totient_sq_bounds q).2
  have h' : (q : ℝ) / 2 ≤ (Nat.totient q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  calc Real.sqrt ((q : ℝ) / 2) ≤ Real.sqrt ((Nat.totient q : ℝ) ^ 2) := Real.sqrt_le_sqrt h'
    _ = Nat.totient q := Real.sqrt_sq (Nat.cast_nonneg _)

/-- Integers of `(a, b]` in one class modulo `q ≥ 1` number at most `b/q + 1`. -/
theorem card_Ioc_filter_mod_le (a b q r : ℕ) :
    ((Finset.Ioc a b).filter (fun m => m % q = r)).card ≤ b / q + 1 := by
  have hinj : Set.InjOn (fun m => m / q)
      ((Finset.Ioc a b).filter (fun m => m % q = r) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have h1 := Nat.div_add_mod x q
    have h2 := Nat.div_add_mod y q
    simp only at hxy
    rw [hxy, hx.2] at h1
    rw [hy.2] at h2
    omega
  have hsub : ((Finset.Ioc a b).filter (fun m => m % q = r)).image (fun m => m / q) ⊆
      Finset.Icc 0 (b / q) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' := (Finset.mem_filter.mp hx).1
    rw [Finset.mem_Ioc] at hx'
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hx'.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  omega

/-- Paper, proof of Lemma d:short-projected, display (d:minor-short): the count of
primes in an interval and a reduced class, with the constant `2` of RV Lemma 14 replaced by `2s`.
Only this count of primes (no prime powers) enters the minor-arc estimate. RV Lemma 14 gives it
with `s = 1`; `exists_rvPrimeCount` proves it with some `s ≥ 1` from `progression_prime_upper` of
`LambertDigits`. -/
def RVPrimeCount (s : ℝ) : Prop :=
  ∀ (d a : ℕ) (A B : ℝ), 1 ≤ d → Nat.Coprime a d → (d : ℝ) < B → B ≤ A →
    ((((Finset.Ioc ⌊A⌋₊ ⌊A + B⌋₊).filter (fun m => m.Prime ∧ m % d = a % d)).card : ℕ) : ℝ) ≤
      s * (2 * B / ((Nat.totient d : ℝ) * Real.log (B / d)))

end

end GelfondSarnak.Morphic
