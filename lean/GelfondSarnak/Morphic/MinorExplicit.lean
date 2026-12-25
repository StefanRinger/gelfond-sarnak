import GelfondSarnak.Morphic.MinorDecomp
import GelfondSarnak.Morphic.MinorDual
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.PSeries

/-!
# (d:minor-short) with explicit parameters

Paper, proof of Lemma d:short-projected, display (d:minor-short), carried out with explicit
parameters: sieving primes in `(4^{j₀}, 4^{j₁}]`, dyadic bands `(2^k, 2^{k+1}]` for
`2j₀ ≤ k < 2j₁`, Dirichlet approximation `|α − a/q| ≤ 1/((Q+1)q)`, `q ≤ Q`. "Take square roots
and sum `1/log P` over the dyadic bands."

The bound for one band is `‖T_P‖ ≤ Y (√70/(W^{1/4} log P) + √6/P^{1/4})`, and the averaged short sum
is at most
  `exp(−(log(j₁+1) − 1 − log j₀)/8) + (∏p + H)/Y + 2/4^{j₀}
   + √70 W^{−1/4} (2/log 2)(1 + log 2j₁) + 2 j₁ √6 / 2^{j₀/2}`,
with the constant of the prime count in front (`PrimeWindowCount.lean`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Finset

/-- One dyadic band: square root of `norm_band_sq_le` and `pair_sum_le_s`. -/
theorem band_norm_le_s {s : ℝ} (hs : 1 ≤ s) (hRV : RVPrimeCount s) (α : ℝ) (a : ℤ) (q Q H Y P : ℕ) (W : ℝ)
    (θ f c : ℕ → ℂ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hH : 1 ≤ H) (hHY : H ≤ Y) (hW : 9 ≤ W)
    (hcop : IsCoprime (q : ℤ) a) (hdir : |α - a / q| ≤ 1 / ((Q + 1) * q))
    (hPQ : 2 * P ≤ Q + 1) (hP : 3 ≤ P) (hWP : W ≤ P) (hPQH : (P : ℝ) * Q * Real.sqrt W ≤ H)
    (hminor : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ W → ∀ a' : ℤ, W / H < |α - a' / q'|)
    (hθ : ∀ n, ‖θ n‖ ≤ 1) (hv : ∀ n, ‖θ (n + 1) - θ n‖ ≤ 2 / H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ∀ n, ‖c n‖ ≤ 1) :
    ‖∑ p ∈ bandPrimes P, f p * ∑ m ∈ Icc 1 (Y / p), c m * phaseWeight α θ (p * m)‖ ≤
      Y * (s * (Real.sqrt 70 / (Real.sqrt (Real.sqrt W) * Real.log P) +
        Real.sqrt 6 / Real.sqrt (Real.sqrt P))) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 := norm_band_sq_le α θ f c H Y P (bandPrimes P) hH hHY (by omega)
    (fun p hp => ⟨(mem_bandPrimes hp).1, (mem_bandPrimes hp).2.1⟩) hθ hv hf hc
  have h2 := pair_sum_le_s hs hRV α a q Q P H W hq hqQ hH hW hcop hdir hPQ hP hWP hminor
  have hL : 0 < Real.log P := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hsW : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith)
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  set A := Real.sqrt 70 / (Real.sqrt (Real.sqrt W) * Real.log P) with hA
  set B := Real.sqrt 6 / Real.sqrt (Real.sqrt P) with hB
  have hA2 : A ^ 2 = 70 / (Real.sqrt W * Real.log P ^ 2) := by
    rw [hA, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsW.le]
  have hB2 : B ^ 2 = 6 / Real.sqrt P := by
    rw [hB, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsP.le]
  have hPQ' : (P : ℝ) * Q / H ≤ 1 / Real.sqrt W := by
    rw [div_le_div_iff₀ hH0 hsW]; linarith
  set E := (36 * ((P : ℝ) * Q / H) + 34 / Real.sqrt W) / Real.log P ^ 2 + 6 / Real.sqrt P
    with hEdef
  have hE : E ≤ A ^ 2 + B ^ 2 := by
    rw [hA2, hB2, hEdef]
    have h3 : 36 * ((P : ℝ) * Q / H) + 34 / Real.sqrt W ≤ 70 / Real.sqrt W := by
      have h4 := mul_le_mul_of_nonneg_left hPQ' (by norm_num : (0 : ℝ) ≤ 36)
      have e : 70 / Real.sqrt W = 36 * (1 / Real.sqrt W) + 34 / Real.sqrt W := by ring
      linarith
    have hl2 : 0 < Real.log P ^ 2 := by positivity
    calc (36 * ((P : ℝ) * Q / H) + 34 / Real.sqrt W) / Real.log P ^ 2 + 6 / Real.sqrt P
        ≤ 70 / Real.sqrt W / Real.log P ^ 2 + 6 / Real.sqrt P := by gcongr
      _ = _ := by rw [div_div]
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set T := ‖∑ p ∈ bandPrimes P, f p * ∑ m ∈ Icc 1 (Y / p), c m * phaseWeight α θ (p * m)‖
    with hT
  have hsq : T ^ 2 ≤ ((Y : ℝ) * (s * (A + B))) ^ 2 := by
    calc T ^ 2 ≤ ((Y : ℝ) / P) ^ 2 * ∑ p ∈ bandPrimes P, ∑ p' ∈ bandPrimes P,
          pairRatio α H P p p' := h1
      _ ≤ ((Y : ℝ) / P) ^ 2 * (s ^ 2 * ((P : ℝ) ^ 2 * E)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((Y : ℝ) * s) ^ 2 * E := by
          first
          | (field_simp; ring)
          | field_simp
      _ ≤ ((Y : ℝ) * s) ^ 2 * (A ^ 2 + B ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ ((Y : ℝ) * (s * (A + B))) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg ((Y : ℝ) * s)) (mul_nonneg hA0 hB0)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs0 (add_nonneg hA0 hB0))) two_ne_zero).mp hsq

/-- The harmonic bound used for the band sum. -/
theorem sum_band_inv_le (j₀ j₁ : ℕ) :
    ∑ k ∈ Ico (2 * j₀) (2 * j₁), 1 / ((k : ℝ) + 1) ≤ 1 + Real.log (2 * j₁) := by
  have h1 : ∑ k ∈ Ico (2 * j₀) (2 * j₁), 1 / ((k : ℝ) + 1) ≤
      ∑ k ∈ range (2 * j₁), 1 / ((k : ℝ) + 1) :=
    sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
      (fun k _ _ => by positivity)
  have h2 := harmonic_le_one_add_log (2 * j₁)
  have h3 : ((harmonic (2 * j₁) : ℚ) : ℝ) = ∑ k ∈ range (2 * j₁), 1 / ((k : ℝ) + 1) := by
    simp only [harmonic, one_div]; push_cast; rfl
  push_cast at h2
  linarith

/-- (d:minor-short) with explicit parameters. -/
theorem minor_explicit_s {κ : ℝ} (hκ : 1 ≤ κ) (hRV : RVPrimeCount κ) (α : ℝ) (H Y Q j₀ j₁ : ℕ) (W : ℝ) (f : ℕ → ℂ)
    (hf : CoprimeMultiplicative f) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hH : 1 ≤ H) (hHY : H ≤ Y) (hQ : 1 ≤ Q) (hW : 9 ≤ W) (hj : 7 ≤ j₀) (hjj : j₀ ≤ j₁)
    (hWP : W ≤ (4 : ℝ) ^ j₀) (hPQ : 2 * 4 ^ j₁ ≤ Q + 1)
    (hPQH : (4 : ℝ) ^ j₁ * Q * Real.sqrt W ≤ H)
    (hminor : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ W → ∀ a' : ℤ, W / H < |α - a' / q'|) :
    (Y : ℝ)⁻¹ * ∑ x ∈ Icc 1 Y,
        ‖(H : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖ ≤
      Real.exp (-((Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀) / 8)) +
      (∏ p ∈ (Ioc (4 ^ j₀) (4 ^ j₁)).filter Nat.Prime, (p : ℝ) + H) / Y +
      2 / (4 : ℝ) ^ j₀ +
      κ * (Real.sqrt 70 / Real.sqrt (Real.sqrt W) * (2 / Real.log 2) * (1 + Real.log (2 * j₁)) +
      2 * j₁ * Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀)) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hY : 1 ≤ Y := le_trans hH hHY
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- dualization
  obtain ⟨θ, hθ, hv, hdual⟩ := exists_dual_weight H Y hH (fun n => f n * ephase (α * n))
    (fun n => norm_mul_le_one (hf1 n) (by rw [norm_ephase]))
  beta_reduce at hdual
  -- Dirichlet approximation of `α` with denominator at most `Q`
  obtain ⟨r, hr, hrQ⟩ := Real.exists_rat_abs_sub_le_and_den_le α (n := Q) (by omega)
  have hq : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  have hcop : IsCoprime (r.den : ℤ) r.num := (Rat.isCoprime_num_den r).symm
  have hdir : |α - r.num / r.den| ≤ 1 / ((Q + 1) * r.den) := by
    rw [Rat.cast_def] at hr; exact hr
  -- the sieve set
  set s := (Ioc (4 ^ j₀) (4 ^ j₁)).filter Nat.Prime with hs
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hdec := norm_sum_le_sieve α θ f s Y hsp hf hf1 hθ
  have hsum : ∑ n ∈ Icc 1 Y, f n * ephase (α * n) * θ n =
      ∑ n ∈ Icc 1 Y, f n * phaseWeight α θ n := by
    refine sum_congr rfl (fun n _ => ?_); rw [phaseWeight]; ring
  -- exceptional integers
  have hexc : (((Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)).card : ℝ) ≤
      Y * Real.exp (-((Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀) / 8)) +
        ∏ p ∈ s, (p : ℝ) := by
    have h1 := card_sieved_le s hsp Y
    have h2 := prod_one_sub_inv_le_exp s (fun p hp => (hsp p hp).one_lt.le)
    have h3 := sum_inv_sieve_ge j₀ j₁ hj hjj
    have h4 : Real.exp (-∑ p ∈ s, 1 / (p : ℝ)) ≤
        Real.exp (-((Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀) / 8)) :=
      Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left (h2.trans h4) hY0.le
    linarith
  -- squares of primes
  have hsq : ∑ p ∈ s, (Y : ℝ) / (p : ℝ) ^ 2 ≤ Y / (4 : ℝ) ^ j₀ := by
    have h1 : ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ ≤
        ∑ i ∈ Ioc (4 ^ j₀ : ℕ) (4 ^ j₁), (((i : ℕ) : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by positivity)
    have h2 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 4 ^ j₀) (n := 4 ^ j₁) (by positivity)
      (Nat.pow_le_pow_right (by norm_num) hjj)
    have h3 : (0 : ℝ) ≤ ((4 ^ j₁ : ℕ) : ℝ)⁻¹ := by positivity
    have e : ∑ p ∈ s, (Y : ℝ) / (p : ℝ) ^ 2 = Y * ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]; exact sum_congr rfl (fun p _ => div_eq_mul_inv _ _)
    rw [e, div_eq_mul_inv]
    push_cast at h2 h3
    exact mul_le_mul_of_nonneg_left (by linarith) hY0.le
  -- splitting into dyadic bands
  have h4pow : ∀ j : ℕ, (4 : ℕ) ^ j = 2 ^ (2 * j) := fun j => by rw [pow_mul]; norm_num
  have hsplit : ∀ F : ℕ → ℂ, ∑ p ∈ s, F p =
      ∑ k ∈ Ico (2 * j₀) (2 * j₁), ∑ p ∈ bandPrimes (2 ^ k), F p := by
    intro F
    rw [hs, h4pow, h4pow, sum_primes_Ioc_pow F 2 _ _ (by norm_num) (by omega)]
    refine sum_congr rfl (fun k _ => ?_)
    rw [bandPrimes, pow_succ']
  set c70 := Real.sqrt 70 / Real.sqrt (Real.sqrt W) with hc70def
  have hc70 : 0 ≤ c70 := by positivity
  have hband : ∀ k ∈ Ico (2 * j₀) (2 * j₁),
      ‖∑ p ∈ bandPrimes (2 ^ k), f p *
          ∑ m ∈ Icc 1 (Y / p), sieveCoef s f m * phaseWeight α θ (p * m)‖ ≤
        Y * (κ * (c70 * (2 / Real.log 2) * (1 / ((k : ℝ) + 1)) +
          Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀))) := by
    intro k hk
    have hk0 : 2 * j₀ ≤ k := (mem_Ico.mp hk).1
    have hk1 : k < 2 * j₁ := (mem_Ico.mp hk).2
    have hpow1 : 2 ^ (2 * j₀) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk0
    have hpow2 : 2 * 2 ^ k ≤ 2 ^ (2 * j₁) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hk1
    have hpow3 : 2 ^ 14 ≤ 2 ^ (2 * j₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hPQk : 2 * 2 ^ k ≤ Q + 1 := by rw [h4pow] at hPQ; omega
    have hPk : 3 ≤ 2 ^ k := by norm_num at hpow3; omega
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    have hWk : W ≤ ((2 ^ k : ℕ) : ℝ) := by
      have : ((2 ^ (2 * j₀) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow1
      rw [← h4pow] at this; push_cast at this ⊢; linarith
    have hPQHk : ((2 ^ k : ℕ) : ℝ) * Q * Real.sqrt W ≤ H := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (4 : ℝ) ^ j₁ := by
        have : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ (2 * j₁) : ℕ) : ℝ) := by
          exact_mod_cast le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hpow2
        rw [← h4pow] at this; push_cast at this ⊢; exact this
      have h2 : ((2 ^ k : ℕ) : ℝ) * Q * Real.sqrt W ≤ (4 : ℝ) ^ j₁ * Q * Real.sqrt W := by
        gcongr
      linarith
    have hb := band_norm_le_s hκ hRV α r.num r.den Q H Y (2 ^ k) W θ f (sieveCoef s f) hq hrQ hH hHY
      hW hcop hdir hPQk hPk hWk hPQHk hminor hθ hv hf1 (norm_sieveCoef_le s f hf1)
    refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hκ0)
      hY0.le)
    · -- the logarithmic term
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [show Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 by rw [hcast, Real.log_pow]]
      have hkk : 1 / (k : ℝ) ≤ 2 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc Real.sqrt 70 / (Real.sqrt (Real.sqrt W) * (k * Real.log 2))
          = c70 * (1 / Real.log 2) * (1 / (k : ℝ)) := by
            rw [hc70def]; field_simp
        _ ≤ c70 * (1 / Real.log 2) * (2 / ((k : ℝ) + 1)) := by gcongr
        _ = c70 * (2 / Real.log 2) * (1 / ((k : ℝ) + 1)) := by ring
    · -- the `P^{-1/4}` term
      have h1 : ((2 : ℝ) ^ j₀) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
        rw [hcast, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ j₀ ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ) :=
        (le_abs_self _).trans (Real.abs_le_sqrt h1)
      have h3 : Real.sqrt ((2 : ℝ) ^ j₀) ≤ Real.sqrt (Real.sqrt ((2 ^ k : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt h2
      have h4 : 0 < Real.sqrt ((2 : ℝ) ^ j₀) := Real.sqrt_pos.mpr (by positivity)
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 6) h4 h3
  -- the band sum
  have hbands : ‖∑ p ∈ s, f p * ∑ m ∈ Icc 1 (Y / p), sieveCoef s f m * phaseWeight α θ (p * m)‖ ≤
      Y * (κ * (c70 * (2 / Real.log 2) * (1 + Real.log (2 * j₁)) +
        2 * j₁ * Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀))) := by
    rw [hsplit]
    refine (norm_sum_le _ _).trans ((sum_le_sum hband).trans ?_)
    rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hH1 := sum_band_inv_le j₀ j₁
    have hcard : (((2 * j₁ - 2 * j₀ : ℕ) : ℝ)) ≤ 2 * j₁ := by
      have : ((2 * j₁ - 2 * j₀ : ℕ) : ℝ) ≤ ((2 * j₁ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      push_cast at this; exact this
    have hc6 : 0 ≤ Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀) := by positivity
    have hc2 : 0 ≤ c70 * (2 / Real.log 2) := by positivity
    have e : 2 * (j₁ : ℝ) * Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀) =
        2 * j₁ * (Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hκ0) hY0.le
    · exact mul_le_mul_of_nonneg_left hH1 hc2
    · exact mul_le_mul_of_nonneg_right hcard hc6
  -- assembly
  have hfinal : ∑ x ∈ Icc 1 Y, ‖(H : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, f (x + h) * ephase (α * ↑(x + h))‖ ≤
      Y * Real.exp (-((Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀) / 8)) + ∏ p ∈ s, (p : ℝ) +
        2 * (Y / (4 : ℝ) ^ j₀) +
        Y * (κ * (c70 * (2 / Real.log 2) * (1 + Real.log (2 * j₁)) +
          2 * j₁ * Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ j₀))) + H := by
    rw [hsum] at hdual
    linarith
  change (Y : ℝ)⁻¹ * ∑ x ∈ Icc 1 Y,
      ‖(H : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, f (x + h) * ephase (α * ↑(x + h))‖ ≤ _
  rw [inv_mul_le_iff₀ hY0]
  refine hfinal.trans (le_of_eq ?_)
  field_simp
  ring

end

end GelfondSarnak.Morphic
