import GelfondSarnak.Morphic.Statements
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Pointwise

/-!
# Prime caps of a bounded multiplicative function (`d:weight-spectrum`, general bound)

Paper, proof of Theorem `d:weight-spectrum`, last paragraph: "For a general bound `C ≥ 1`,
define `c_{j,p} = max(1, sup_{l≥1} |u_j(p^l)|)` and the multiplicative one-bounded `u'_j` by
`u'_j(p^l) = u_j(p^l)/c_{j,p}` for `l ≥ 1`. Products of the `c_{j,p}` over finite prime sets
are at most `C`, by choosing one prime power at each and using multiplicativity; hence
`∑_p (c_{j,p} − 1) ≤ C − 1`. [...] truncating to `p ≤ R` has mean error at most
`C ∑_{p>R} (c_{j,p} − 1)/p ≤ C(C − 1)/R`, by telescoping and counting multiples."

This file contains the arithmetic of that paragraph for one function `u`: the caps
`primeCap u p` (we take the supremum over `l ≥ 0`, which changes nothing since `|u(1)| ≤ 1`),
the reduced weight `reducedWeight u`, the product bound, and the mean error of the truncated
periodic multiplier `capMultiplier u R`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open scoped BigOperators

/-- The cap `c_p = max(1, sup_l |u(p^l)|)`. -/
def primeCap (u : ℕ → ℂ) (p : ℕ) : ℝ := max 1 (⨆ l : ℕ, ‖u (p ^ l)‖)

theorem one_le_primeCap (u : ℕ → ℂ) (p : ℕ) : 1 ≤ primeCap u p := le_max_left _ _

theorem primeCap_pos (u : ℕ → ℂ) (p : ℕ) : 0 < primeCap u p :=
  lt_of_lt_of_le one_pos (one_le_primeCap u p)

theorem norm_le_primeCap {u : ℕ → ℂ} {C : ℝ} (hb : ∀ n, ‖u n‖ ≤ C) (p l : ℕ) :
    ‖u (p ^ l)‖ ≤ primeCap u p :=
  (le_ciSup (f := fun l : ℕ => ‖u (p ^ l)‖) ⟨C, by rintro _ ⟨l, rfl⟩; exact hb _⟩ l).trans
    (le_max_right _ _)

theorem CoprimeMultiplicative.map_one_eq {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) :
    u 1 = 0 ∨ u 1 = 1 := by
  have h := hu 1 1 one_pos one_pos (Nat.coprime_one_left 1)
  rw [mul_one] at h
  have h' : u 1 * (u 1 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem CoprimeMultiplicative.eq_zero_of_one {u : ℕ → ℂ} (hu : CoprimeMultiplicative u)
    (h1 : u 1 = 0) {n : ℕ} (hn : 0 < n) : u n = 0 := by
  have h := hu n 1 hn one_pos (Nat.coprime_one_right n)
  rw [mul_one, h1, mul_zero] at h
  exact h

/-- "Products of the `c_p` over finite prime sets are at most `C`, by choosing one prime power
at each and using multiplicativity", in the form `|u(m)| ∏_{p ∈ S} c_p ≤ C` for `m` prime to
`S`. -/
theorem norm_mul_prod_primeCap_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ m, 0 < m → (∀ p ∈ S, ¬ p ∣ m) → ‖u m‖ * ∏ p ∈ S, primeCap u p ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty => intro m _ _; simpa using hb m
  | insert a S ha ih =>
    intro m hm hdiv
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    set P := ∏ p ∈ S, primeCap u p with hP
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun p _ => (primeCap_pos u p).le
    have hm' : ∀ p ∈ S, ¬ p ∣ m := fun p hp => hdiv p (Finset.mem_insert_of_mem hp)
    have h1 : ‖u m‖ * P ≤ C := ih hS' m hm hm'
    have h2 : ∀ l, ‖u (a ^ l)‖ * (‖u m‖ * P) ≤ C := by
      intro l
      have hcop : m.Coprime (a ^ l) := Nat.Coprime.pow_right l
        (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpa).mpr
          (hdiv a (Finset.mem_insert_self a S))))
      have hal : 0 < a ^ l := pow_pos hpa.pos l
      have hdiv' : ∀ p ∈ S, ¬ p ∣ m * a ^ l := by
        intro p hp hd
        rcases (Nat.Prime.dvd_mul (hS' p hp)).mp hd with h | h
        · exact hm' p hp h
        · have := (Nat.prime_dvd_prime_iff_eq (hS' p hp) hpa).mp ((hS' p hp).dvd_of_dvd_pow h)
          exact ha (this ▸ hp)
      have := ih hS' (m * a ^ l) (Nat.mul_pos hm hal) hdiv'
      rw [hu m (a ^ l) hm hal hcop, norm_mul] at this
      calc ‖u (a ^ l)‖ * (‖u m‖ * P) = ‖u m‖ * ‖u (a ^ l)‖ * P := by ring
        _ ≤ C := this
    have h3 : (⨆ l : ℕ, ‖u (a ^ l)‖) * (‖u m‖ * P) ≤ C := by
      rw [mul_comm, Real.mul_iSup_of_nonneg (by positivity)]
      exact ciSup_le fun l => by rw [mul_comm]; exact h2 l
    calc ‖u m‖ * (primeCap u a * P) = primeCap u a * (‖u m‖ * P) := by ring
      _ ≤ C := by
        unfold primeCap
        rcases le_total 1 (⨆ l : ℕ, ‖u (a ^ l)‖) with h | h
        · rw [max_eq_right h]; exact h3
        · rw [max_eq_left h, one_mul]; exact h1

/-- Products of caps over finite prime sets are at most `max C 1`. -/
theorem prod_primeCap_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, primeCap u p ≤ max C 1 := by
  rcases hu.map_one_eq with h0 | h1
  · have hc : ∀ p ∈ S, primeCap u p = 1 := by
      intro p hp
      have hz : ∀ l : ℕ, u (p ^ l) = 0 := fun l =>
        hu.eq_zero_of_one h0 (pow_pos (hS p hp).pos l)
      unfold primeCap
      simp only [hz, norm_zero, ciSup_const]
      norm_num
    rw [Finset.prod_congr rfl hc, Finset.prod_const_one]
    exact le_max_right _ _
  · have := norm_mul_prod_primeCap_le hu hb S hS 1 one_pos
      (fun p hp hd => (hS p hp).one_lt.ne' (Nat.dvd_one.mp hd))
    rw [h1, norm_one, one_mul] at this
    exact this.trans (le_max_left _ _)

/-- `|u(n)| ≤ ∏_{p ∣ n} c_p` for `n ≥ 1`. -/
theorem norm_le_prod_primeCap {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) : ∀ n, 0 < n → ‖u n‖ ≤ ∏ p ∈ n.primeFactors, primeCap u p := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton]
    exact norm_le_primeCap hb p k
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _
    rw [Nat.primeFactors_one, Finset.prod_empty]
    rcases hu.map_one_eq with h | h <;> simp [h]
  | coprime a b ha hb' hab iha ihb =>
    intro _
    rw [hu a b (by omega) (by omega) hab, norm_mul, Nat.Coprime.primeFactors_mul hab,
      Finset.prod_union hab.disjoint_primeFactors]
    exact mul_le_mul (iha (by omega)) (ihb (by omega)) (norm_nonneg _)
      (Finset.prod_nonneg fun p _ => (primeCap_pos u p).le)

/-- The reduced weight `u'(n) = u(n) / ∏_{p ∣ n} c_p` (and `u'(0) = 0`). -/
def reducedWeight (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else u n / ((∏ p ∈ n.primeFactors, primeCap u p : ℝ) : ℂ)

theorem prod_primeCap_pos (u : ℕ → ℂ) (S : Finset ℕ) : 0 < ∏ p ∈ S, primeCap u p :=
  Finset.prod_pos fun p _ => primeCap_pos u p

theorem reducedWeight_mul_prod (u : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    reducedWeight u n * ((∏ p ∈ n.primeFactors, primeCap u p : ℝ) : ℂ) = u n := by
  rw [reducedWeight, if_neg hn.ne']
  exact div_mul_cancel₀ _ (by exact_mod_cast (prod_primeCap_pos u _).ne')

/-- The reduced weight is one-bounded. -/
theorem norm_reducedWeight_le_one {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) (n : ℕ) : ‖reducedWeight u n‖ ≤ 1 := by
  rw [reducedWeight]
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (prod_primeCap_pos u _).le,
      div_le_one (prod_primeCap_pos u _)]
    exact norm_le_prod_primeCap hu hb n (Nat.pos_of_ne_zero h)

/-- The reduced weight is multiplicative. -/
theorem coprimeMultiplicative_reducedWeight {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) :
    CoprimeMultiplicative (reducedWeight u) := by
  intro m n hm hn hmn
  have hmn0 : m * n ≠ 0 := (Nat.mul_pos hm hn).ne'
  rw [reducedWeight, reducedWeight, reducedWeight, if_neg hmn0, if_neg hm.ne', if_neg hn.ne',
    hu m n hm hn hmn, Nat.Coprime.primeFactors_mul hmn,
    Finset.prod_union hmn.disjoint_primeFactors]
  push_cast
  exact mul_div_mul_comm _ _ _ _

/-! ### The truncated multiplier -/

/-- `g_R(n) = ∏_{p ≤ R, p ∣ n} c_p` (all primes `p ≤ R` for `n = 0`). -/
def capMultiplier (u : ℕ → ℂ) (R n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (R + 1)).filter (fun p => p.Prime ∧ p ∣ n), primeCap u p

theorem capMultiplier_pos (u : ℕ → ℂ) (R n : ℕ) : 0 < capMultiplier u R n :=
  prod_primeCap_pos u _

theorem capMultiplier_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) (R n : ℕ) : capMultiplier u R n ≤ max C 1 :=
  prod_primeCap_le hu hb _ fun p hp => (Finset.mem_filter.mp hp).2.1

/-- The multiplier is periodic modulo any multiple `Q` of all primes `p ≤ R`. -/
theorem capMultiplier_mod (u : ℕ → ℂ) {R Q : ℕ} (hQ : ∀ p, p.Prime → p ≤ R → p ∣ Q) (n : ℕ) :
    capMultiplier u R (n % Q) = capMultiplier u R n := by
  unfold capMultiplier
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (Nat.dvd_mod_iff (hQ p h2 (by omega))).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (Nat.dvd_mod_iff (hQ p h2 (by omega))).mpr h3⟩

theorem prod_sub_one_le {S : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ p ∈ S, 1 ≤ x p) :
    ∏ p ∈ S, x p - 1 ≤ (∏ p ∈ S, x p) * ∑ p ∈ S, (x p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hxa := hx a (Finset.mem_insert_self a S)
    have hx' : ∀ p ∈ S, 1 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have ih' := ih hx'
    have hP : 1 ≤ ∏ p ∈ S, x p := Finset.one_le_prod₀ hx'
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ p ∈ S, x p
    set T := ∑ p ∈ S, (x p - 1)
    have hT : 0 ≤ T := Finset.sum_nonneg fun p hp => by linarith [hx' p hp]
    have h1 := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ x a)
    have hxP : 1 ≤ x a * P := one_le_mul_of_one_le_of_one_le hxa hP
    have h2 := mul_nonneg (by linarith : 0 ≤ x a * P - 1) (by linarith : 0 ≤ x a - 1)
    nlinarith

theorem sum_sub_one_le {S : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ p ∈ S, 1 ≤ x p) :
    ∑ p ∈ S, (x p - 1) ≤ ∏ p ∈ S, x p - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hxa := hx a (Finset.mem_insert_self a S)
    have hx' : ∀ p ∈ S, 1 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have ih' := ih hx'
    have hP : 1 ≤ ∏ p ∈ S, x p := Finset.one_le_prod₀ hx'
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith

/-- Pointwise error of the truncation: `|u(n) − u'(n) g_R(n)| ≤ C ∑_{p ∣ n, p > R} (c_p − 1)`. -/
theorem norm_sub_capMultiplier_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) {n : ℕ} (hn : 0 < n) (R : ℕ) :
    ‖u n - reducedWeight u n * (capMultiplier u R n : ℂ)‖ ≤
      max C 1 * ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ R), (primeCap u p - 1) := by
  classical
  have hA : (Finset.range (R + 1)).filter (fun p => p.Prime ∧ p ∣ n) =
      n.primeFactors.filter (fun p => p ≤ R) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h3, hn.ne'⟩, by omega⟩
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨by omega, h1, h2⟩
  set PA := ∏ p ∈ n.primeFactors.filter (fun p => p ≤ R), primeCap u p with hPA
  set PB := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ R), primeCap u p with hPB
  have hsplit : ∏ p ∈ n.primeFactors, primeCap u p = PA * PB :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hg : capMultiplier u R n = PA := by rw [capMultiplier, hA]
  have hun := reducedWeight_mul_prod u hn
  rw [hsplit] at hun
  have hPA1 : 1 ≤ PA := Finset.one_le_prod₀ fun p _ => one_le_primeCap u p
  have hPB1 : 1 ≤ PB := Finset.one_le_prod₀ fun p _ => one_le_primeCap u p
  have hprod : PA * PB ≤ max C 1 := by
    rw [← hsplit]
    exact prod_primeCap_le hu hb _ fun p hp => Nat.prime_of_mem_primeFactors hp
  have hB := prod_sub_one_le (S := n.primeFactors.filter (fun p => ¬ p ≤ R))
    (x := primeCap u) fun p _ => one_le_primeCap u p
  rw [← hPB] at hB
  set T := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ R), (primeCap u p - 1)
  have hT : 0 ≤ T := Finset.sum_nonneg fun p _ => by linarith [one_le_primeCap u p]
  have hexpr : u n - reducedWeight u n * (capMultiplier u R n : ℂ) =
      reducedWeight u n * ((PA * (PB - 1) : ℝ) : ℂ) := by
    rw [← hun, hg]; push_cast; ring
  rw [hexpr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have h1 := norm_reducedWeight_le_one hu hb n
  calc ‖reducedWeight u n‖ * (PA * (PB - 1)) ≤ 1 * (PA * (PB - 1)) := by
        gcongr
    _ ≤ PA * (PB * T) := by nlinarith
    _ = (PA * PB) * T := by ring
    _ ≤ max C 1 * T := by gcongr

/-- Mean error of the truncation: `∑_{n ≤ N} |u(n) − u'(n) g_R(n)| ≤ C (C − 1) N / R`. -/
theorem sum_norm_sub_capMultiplier_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ C) {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖u n - reducedWeight u n * (capMultiplier u R n : ℂ)‖ ≤
      max C 1 * (max C 1 - 1) * ((N : ℝ) / R) := by
  classical
  set f : ℕ → ℝ := fun p => primeCap u p - 1 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by simp only [hf]; linarith [one_le_primeCap u p]
  set T := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ ¬ p ≤ R) with hT
  have hset : ∀ n ∈ Finset.Icc 1 N, n.primeFactors.filter (fun p => ¬ p ≤ R) =
      T.filter (fun p => p ∣ n) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    ext p
    simp only [hT, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩
      exact ⟨⟨by have := Nat.le_of_dvd (by omega) h2; omega, h1, h3⟩, h2⟩
    · rintro ⟨⟨_, h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2, by omega⟩, h3⟩
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, ‖u n - reducedWeight u n * (capMultiplier u R n : ℂ)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, max C 1 * ∑ p ∈ T, if p ∣ n then f p else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    refine (norm_sub_capMultiplier_le hu hb hn1 R).trans (le_of_eq ?_)
    rw [hset n hn, Finset.sum_filter]
  have hstep2 : ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ T, if p ∣ n then f p else 0) =
      ∑ p ∈ T, f p * ((N / p : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [← Nat.Ioc_filter_dvd_card_eq_div N p]
    rfl
  have hstep3 : ∑ p ∈ T, f p * ((N / p : ℕ) : ℝ) ≤ (∑ p ∈ T, f p) * ((N : ℝ) / R) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    have hRp : (R : ℝ) ≤ p := by exact_mod_cast (by omega : R ≤ p)
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    gcongr
    · exact hf0 p
    · exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hRp)
  have hstep4 : ∑ p ∈ T, f p ≤ max C 1 - 1 := by
    have h1 := sum_sub_one_le (S := T) (x := primeCap u) fun p _ => one_le_primeCap u p
    have h2 := prod_primeCap_le hu hb T fun p hp => (Finset.mem_filter.mp hp).2.1
    simp only [hf]
    linarith
  have hC1 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have hNR : 0 ≤ (N : ℝ) / R := by positivity
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, max C 1 * ∑ p ∈ T, (if p ∣ n then f p else 0) := hstep1
    _ = max C 1 * ∑ p ∈ T, f p * ((N / p : ℕ) : ℝ) := by rw [← Finset.mul_sum, hstep2]
    _ ≤ max C 1 * ((∑ p ∈ T, f p) * ((N : ℝ) / R)) := by gcongr
    _ ≤ max C 1 * ((max C 1 - 1) * ((N : ℝ) / R)) := by gcongr
    _ = max C 1 * (max C 1 - 1) * ((N : ℝ) / R) := by ring

end
end GelfondSarnak.Morphic
