import GelfondSarnak.PisotNumeration.CFCmQPrime

/-!
# The von Mangoldt decomposition in the prime-pair transfer

Paper, proof of Lemma `ccost:pair-transfer`: "Multiply the sum by `log X` and replace this
factor by `log n` at cost `O_C(X)`. Expand `log n = ∑_{p^j ∣ n} log p`. Terms with `j ≥ 2` cost
`O_C(X)` … The same estimate permits replacing `u(py)` by `u(p)u(y)`; the discrepancy is
supported on `p ∣ y`. Primes `p ≤ X^b` contribute `O_C(bX log X + X)`. For `p > X^{1−b}`, sum
first over `y ≤ 2X^b` …; this has the same bound."

Here, for a finite set `I ⊂ [1, N]`:

* `cfcmq_log_sum_eq`: `∑_{n∈I} log n f(n) = ∑_{d,y ≤ N} Λ(d) [dy ∈ I] f(dy)` (exact);
* `cfcmq_bad_le`: the divisors `d` outside the middle primes `X^b < p ≤ X^{1−b}` contribute at most
  `C N ∑_{d ∉ 𝒫} Λ(d)/d`, which `cfcmq_bad_split` splits into small `d`, large `d` and prime powers;
* `cfcmq_disc_le`: replacing `u(py)` by `u(p)u(y)` costs at most `4 C² N log N/(A+1)`;
* `cfcmq_decomp`: the combination.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset Real ArithmeticFunction

/-- `∑_{n∈I} log n f(n) = ∑_{d ≤ N} ∑_{y ≤ N} Λ(d) [dy ∈ I] f(dy)` for `I ⊂ [1, N]`. -/
theorem cfcmq_log_sum_eq (I : Finset ℕ) (N : ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ I, (Real.log n : ℂ) * f n =
      ∑ d ∈ Icc 1 N, ∑ y ∈ Icc 1 N, (Λ d : ℂ) * (if d * y ∈ I then f (d * y) else 0) := by
  rw [← sum_product (s := Icc 1 N) (t := Icc 1 N)
    (f := fun x : ℕ × ℕ => (Λ x.1 : ℂ) * (if x.1 * x.2 ∈ I then f (x.1 * x.2) else 0))]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) (t := I)
    (fun x hx => (mem_filter.mp hx).2)]
  refine sum_congr rfl fun n hn => ?_
  have hn1 := (hI n hn).1
  have hnN := (hI n hn).2
  have hfib : ((Icc 1 N ×ˢ Icc 1 N).filter (fun x : ℕ × ℕ => x.1 * x.2 ∈ I)).filter
      (fun x : ℕ × ℕ => x.1 * x.2 = n) = n.divisorsAntidiagonal := by
    ext ⟨d, y⟩
    simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      have hd : d ∣ n := ⟨y, h.symm⟩
      have hy : y ∣ n := ⟨d, by rw [← h, mul_comm]⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos hy (by omega)
      have hdn := Nat.le_of_dvd (by omega) hd
      have hyn := Nat.le_of_dvd (by omega) hy
      exact ⟨⟨⟨⟨hd1, by omega⟩, ⟨hy1, by omega⟩⟩, by rw [h]; exact hn⟩, h⟩
  rw [hfib]
  have hcongr : ∑ x ∈ n.divisorsAntidiagonal, (Λ x.1 : ℂ) * f (x.1 * x.2) =
      ∑ x ∈ n.divisorsAntidiagonal, (Λ x.1 : ℂ) * f n :=
    sum_congr rfl fun x hx => by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
  rw [hcongr, ← sum_mul, Nat.sum_divisorsAntidiagonal (fun i _ => (Λ i : ℂ))]
  congr 1
  rw [← vonMangoldt_sum]
  push_cast
  rfl

/-- The number of `y ≤ N` with `dy ≤ N` is `⌊N/d⌋`. -/
theorem cfcmq_card_mul_le (d N : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (fun y => d * y ≤ N)).card = N / d := by
  have : (Icc 1 N).filter (fun y => d * y ≤ N) = Icc 1 (N / d) := by
    ext y
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      nlinarith
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- The number of `y ≤ N` with `p ∣ y` and `py ≤ N` is at most `N/p²`. -/
theorem cfcmq_card_dvd_mul_le (p N : ℕ) (hp : 1 ≤ p) :
    (((Icc 1 N).filter (fun y => p ∣ y ∧ p * y ≤ N)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
  have hset : (Icc 1 N).filter (fun y => p ∣ y ∧ p * y ≤ N) =
      (Ioc 0 (N / p)).filter (fun y => p ∣ y) := by
    ext y
    simp only [mem_filter, mem_Icc, mem_Ioc]
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm y p]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨by omega, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨by omega, ?_⟩, h2, h3⟩
      nlinarith
  rw [hset, Nat.Ioc_filter_dvd_card_eq_div, Nat.div_div_eq_div_mul]
  have := Nat.cast_div_le (α := ℝ) (m := N) (n := p * p)
  push_cast at this
  rwa [sq]

/-- The divisors outside `𝒫` contribute at most `C N ∑_{d∉𝒫} Λ(d)/d`. -/
theorem cfcmq_bad_le (I : Finset ℕ) (N : ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ N) (Ps : Finset ℕ)
    (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) :
    ‖∑ d ∈ (Icc 1 N).filter (fun d => d ∉ Ps), ∑ y ∈ Icc 1 N,
        (Λ d : ℂ) * (if d * y ∈ I then f (d * y) else 0)‖ ≤
      C * N * ∑ d ∈ (Icc 1 N).filter (fun d => d ∉ Ps), Λ d / d := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  calc ‖∑ y ∈ Icc 1 N, (Λ d : ℂ) * (if d * y ∈ I then f (d * y) else 0)‖
      ≤ ∑ y ∈ Icc 1 N, Λ d * (if d * y ≤ N then C else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
        refine mul_le_mul_of_nonneg_left ?_ hΛ
        split_ifs with h1 h2 h2
        · exact hf _
        · exact absurd (hI _ h1).2 h2
        · simp [hC]
        · simp
    _ = Λ d * (C * (N / d : ℕ)) := by
        rw [← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
          cfcmq_card_mul_le d N hd1, mul_comm (((N / d : ℕ) : ℝ))]
    _ ≤ Λ d * (C * ((N : ℝ) / d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le hC) hΛ
    _ = C * N * (Λ d / d) := by ring

/-- A pointwise indicator inequality. -/
theorem cfcmq_ite_le3 {x : ℝ} (hx : 0 ≤ x) (P Q1 Q2 Q3 : Prop) [Decidable P] [Decidable Q1]
    [Decidable Q2] [Decidable Q3] (h : P → Q1 ∨ Q2 ∨ Q3) :
    (if P then x else 0) ≤ (if Q1 then x else 0) + (if Q2 then x else 0) + (if Q3 then x else 0) := by
  by_cases hP : P <;> by_cases h1 : Q1 <;> by_cases h2 : Q2 <;> by_cases h3 : Q3 <;>
    simp only [hP, h1, h2, h3, ite_true, ite_false] <;> first | linarith | (exfalso; tauto)

/-- The divisors outside the middle primes `A < p ≤ B` split into `d ≤ A`, `d > B` and the
nonprime `d > A`. -/
theorem cfcmq_bad_split (N A B : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => d ∉ (Icc 1 N).filter (fun d => d.Prime ∧ A < d ∧ d ≤ B)),
        Λ d / d ≤
      ∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
        ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d := by
  have hh : ∀ d : ℕ, 0 ≤ Λ d / d := fun d => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [sum_filter]
  calc ∑ d ∈ Icc 1 N,
        (if d ∉ (Icc 1 N).filter (fun d => d.Prime ∧ A < d ∧ d ≤ B) then Λ d / d else 0)
      ≤ ∑ d ∈ Icc 1 N, ((if d ∈ Ioc 0 A then Λ d / d else 0) +
          (if d ∈ Ioc B N then Λ d / d else 0) +
          (if d ∈ (Ioc A N).filter (fun d => ¬ d.Prime) then Λ d / d else 0)) := by
        refine sum_le_sum fun d hd => cfcmq_ite_le3 (hh d) _ _ _ _ fun hP => ?_
        have hd' := mem_Icc.mp hd
        simp only [mem_filter, hd, true_and, not_and, not_le] at hP
        simp only [mem_Ioc, mem_filter]
        by_cases h1 : d.Prime
        · by_cases h2 : A < d
          · have := hP h1 h2; omega
          · omega
        · by_cases h2 : A < d
          · exact Or.inr (Or.inr ⟨⟨h2, hd'.2⟩, h1⟩)
          · omega
    _ = ∑ d ∈ (Icc 1 N).filter (· ∈ Ioc 0 A), Λ d / d +
          ∑ d ∈ (Icc 1 N).filter (· ∈ Ioc B N), Λ d / d +
          ∑ d ∈ (Icc 1 N).filter (· ∈ (Ioc A N).filter (fun d => ¬ d.Prime)), Λ d / d := by
        rw [sum_add_distrib, sum_add_distrib, sum_filter, sum_filter, sum_filter]
    _ ≤ ∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
          ∑ d ∈ (Ioc A N).filter (fun d => ¬ d.Prime), Λ d / d := by
        gcongr ?_ + ?_ + ?_
        · exact sum_le_sum_of_subset_of_nonneg (fun d hd => (mem_filter.mp hd).2)
            (fun d _ _ => hh d)
        · exact sum_le_sum_of_subset_of_nonneg (fun d hd => (mem_filter.mp hd).2)
            (fun d _ _ => hh d)
        · exact sum_le_sum_of_subset_of_nonneg (fun d hd => (mem_filter.mp hd).2)
            (fun d _ _ => hh d)
    _ = _ := by
        rw [sum_filter]
        congr 1
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> simp

/-- The middle primes `A < p ≤ B` (inside `[1, N]`). -/
def cfcmqPs (N A B : ℕ) : Finset ℕ := (Icc 1 N).filter (fun d => d.Prime ∧ A < d ∧ d ≤ B)

/-- The main bilinear term `∑_{p ∈ 𝒫} ∑_{y ≤ N} log p · u(p) u(y) F(py) [py ∈ I]`. -/
def cfcmqMain (I : Finset ℕ) (N A B : ℕ) (u F : ℕ → ℂ) : ℂ :=
  ∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N,
    (Real.log p : ℂ) * (if p * y ∈ I then u p * u y * F (p * y) else 0)

/-- Replacing `u(py)` by `u(p)u(y)` costs at most `2C² N log N · 2/(A+1)`: the discrepancy is
supported on `p ∣ y`. -/
theorem cfcmq_disc_le (I : Finset ℕ) (N A B : ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ N) (u F : ℕ → ℂ)
    {C : ℝ} (hC : 1 ≤ C) (huC : ∀ n, ‖u n‖ ≤ C) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y) :
    ‖∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N,
        (Λ p : ℂ) * (if p * y ∈ I then u (p * y) * F (p * y) else 0) - cfcmqMain I N A B u F‖ ≤
      2 * C ^ 2 * N * Real.log N * (2 / ((A : ℝ) + 1)) := by
  have hC0 : 0 ≤ C := by linarith
  unfold cfcmqMain
  rw [← sum_sub_distrib]
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ‖∑ p ∈ cfcmqPs N A B, (∑ y ∈ Icc 1 N,
          (Λ p : ℂ) * (if p * y ∈ I then u (p * y) * F (p * y) else 0) -
        ∑ y ∈ Icc 1 N, (Real.log p : ℂ) * (if p * y ∈ I then u p * u y * F (p * y) else 0))‖
      ≤ ∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N,
          Real.log p * (if p ∣ y ∧ p * y ≤ N then 2 * C ^ 2 else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have hpP : p.Prime := (mem_filter.mp hp).2.1
        rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
        have hy0 : 0 < y := (mem_Icc.mp hy).1
        rw [vonMangoldt_apply_prime hpP, ← mul_sub]
        have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp]
        refine mul_le_mul_of_nonneg_left ?_ hlogp
        by_cases hI' : p * y ∈ I
        · simp only [hI', ite_true]
          rw [← sub_mul]
          by_cases hdvd : p ∣ y
          · simp only [hdvd, (hI _ hI').2, and_self, ite_true]
            rw [norm_mul]
            have h1 : ‖u (p * y) - u p * u y‖ ≤ 2 * C ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul]
              have := huC (p * y); have := huC p; have := huC y
              nlinarith [norm_nonneg (u p), norm_nonneg (u y)]
            calc ‖u (p * y) - u p * u y‖ * ‖F (p * y)‖ ≤ 2 * C ^ 2 * 1 :=
                  mul_le_mul h1 (hF _) (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
          · rw [hu p y hpP hy0 hdvd, sub_self, zero_mul, norm_zero]
            split_ifs <;> positivity
        · simp only [hI', ite_false, sub_self, norm_zero]
          split_ifs <;> positivity
    _ ≤ ∑ p ∈ cfcmqPs N A B, Real.log N * (2 * C ^ 2) * ((N : ℝ) * (1 / (p : ℝ) ^ 2)) := by
        refine sum_le_sum fun p hp => ?_
        have hp' := mem_filter.mp hp
        have hp1 : 1 ≤ p := (mem_Icc.mp hp'.1).1
        have hpN : (p : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hp'.1).2
        have hlogp : Real.log p ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hp1) hpN
        have hlogp0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
        have hcard := cfcmq_card_dvd_mul_le p N hp1
        have hcard0 : (0 : ℝ) ≤ (((Icc 1 N).filter (fun y => p ∣ y ∧ p * y ≤ N)).card : ℝ) :=
          Nat.cast_nonneg _
        rw [mul_one_div]
        calc Real.log p * ((((Icc 1 N).filter (fun y => p ∣ y ∧ p * y ≤ N)).card : ℝ) *
              (2 * C ^ 2))
            ≤ Real.log N * (((N : ℝ) / (p : ℝ) ^ 2) * (2 * C ^ 2)) :=
              mul_le_mul hlogp (mul_le_mul_of_nonneg_right hcard (by positivity))
                (by positivity) hlogN
          _ = _ := by ring
    _ = 2 * C ^ 2 * N * Real.log N * ∑ p ∈ cfcmqPs N A B, 1 / (p : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
    _ ≤ 2 * C ^ 2 * N * Real.log N * ∑ d ∈ Ioc A N, 1 / (d : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          (fun d _ _ => by positivity)) (by positivity)
        intro d hd
        have hd' := mem_filter.mp hd
        exact mem_Ioc.mpr ⟨hd'.2.2.1, (mem_Icc.mp hd'.1).2⟩
    _ ≤ _ := mul_le_mul_of_nonneg_left (cfcmq_inv_sq_le A N) (by positivity)

/-- Paper, proof of `ccost:pair-transfer` (the von Mangoldt decomposition): for `I ⊂ [1,N]`,
`|∑_{n∈I} log n · u(n)F(n) − (main bilinear term over the middle primes)|` is at most
`C N (∑_{d≤A} Λ(d)/d + ∑_{B<d≤N} Λ(d)/d + ∑_{A<d≤N, d not prime} Λ(d)/d) + 4C² N log N/(A+1)`. -/
theorem cfcmq_decomp (I : Finset ℕ) (N A B : ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ N) (u F : ℕ → ℂ)
    {C : ℝ} (hC : 1 ≤ C) (huC : ∀ n, ‖u n‖ ≤ C) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y) :
    ‖∑ n ∈ I, (Real.log n : ℂ) * (u n * F n) - cfcmqMain I N A B u F‖ ≤
      C * N * (∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
        ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d) +
      2 * C ^ 2 * N * Real.log N * (2 / ((A : ℝ) + 1)) := by
  have hC0 : 0 ≤ C := by linarith
  rw [cfcmq_log_sum_eq I N hI, ← sum_filter_add_sum_filter_not (Icc 1 N)
    (fun d => d ∈ cfcmqPs N A B)]
  have hPs : (Icc 1 N).filter (fun d => d ∈ cfcmqPs N A B) = cfcmqPs N A B := by
    ext d; simp only [mem_filter, cfcmqPs]; tauto
  rw [hPs, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · have hbad := cfcmq_bad_le I N hI (cfcmqPs N A B) (fun n => u n * F n) (C := C) hC0
      (fun n => by
        rw [norm_mul]
        calc ‖u n‖ * ‖F n‖ ≤ C * 1 := mul_le_mul (huC n) (hF n) (norm_nonneg _) hC0
          _ = C := mul_one C)
    refine hbad.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact cfcmq_bad_split N A B
  · exact cfcmq_disc_le I N A B hI u F hC huC hF hu

end GelfondSarnak.PisotNumeration
