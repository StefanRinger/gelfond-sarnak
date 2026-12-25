import GelfondSarnak.Morphic.MinorPairs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The pair sum (d:minor-pair-sum): counting partners

Paper, proof of Lemma d:short-projected, display (d:minor-short), the three partner counts:
Brun–Titchmarsh at modulus `q` (`q > W`, `q ≤ √P`), the trivial count `1 + P/q` (`q > √P`) and
Brun–Titchmarsh at modulus one on an interval of length `2P/√W` (`q ≤ W`).

The result has the form `∑_{p,p'} r(p,p') ≤ P²((36PQ/H + 34/√W)/log²P + 6/√P)`, with a constant that
depends on the prime count `RVPrimeCount`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Classical

theorem modEq_of_dvd_sub {q p p' : ℕ} (h : (q : ℤ) ∣ (p : ℤ) - p') : p' % q = p % q :=
  Nat.modEq_iff_dvd.mpr h

/-- Partners `p' ≡ p (mod q)` for `q² ≤ P` (`RVPrimeCount s` at modulus `q`). -/
theorem card_partners_dvd_le_s {s : ℝ} (hRV : RVPrimeCount s) (q P p : ℕ) (hq : 2 ≤ q) (hqP : q * q ≤ P)
    (hp : p ∈ bandPrimes P) :
    (((bandPrimes P).filter (fun p' : ℕ => (q : ℤ) ∣ (p : ℤ) - (p' : ℤ))).card : ℝ) ≤
      s * (2 * P / ((Nat.totient q : ℝ) * Real.log (P / q))) := by
  obtain ⟨hp1, hp2, hpp⟩ := mem_bandPrimes hp
  have hqP' : q < P := by nlinarith
  have hcop : Nat.Coprime p q := by
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h := hRV q p P P (by omega) hcop (by exact_mod_cast hqP') le_rfl
  obtain ⟨h1, h2⟩ := floor_band P
  rw [h1, h2] at h
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p' hp'
  rw [Finset.mem_filter] at hp'
  obtain ⟨hb1, hb2, hbp⟩ := mem_bandPrimes hp'.1
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨hb1, hb2⟩, hbp, modEq_of_dvd_sub hp'.2⟩

/-- Partners `p' ≡ p (mod q)`: at most `2P/q + 1` integers. -/
theorem card_partners_mod_le (q P p : ℕ) :
    (((bandPrimes P).filter (fun p' : ℕ => (q : ℤ) ∣ (p : ℤ) - (p' : ℤ))).card : ℝ) ≤ 2 * P / q + 1 := by
  have h := card_Ioc_filter_mod_le P (2 * P) q (p % q)
  have h2 : ((bandPrimes P).filter (fun p' : ℕ => (q : ℤ) ∣ (p : ℤ) - (p' : ℤ))).card ≤
      ((Finset.Ioc P (2 * P)).filter (fun m => m % q = p % q)).card := by
    apply Finset.card_le_card
    intro p' hp'
    rw [Finset.mem_filter] at hp'
    obtain ⟨hb1, hb2, _⟩ := mem_bandPrimes hp'.1
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hb1, hb2⟩, modEq_of_dvd_sub hp'.2⟩
  have h3 : (((2 * P) / q : ℕ) : ℝ) ≤ 2 * P / q := by
    have := Nat.cast_div_le (m := 2 * P) (n := q) (α := ℝ)
    push_cast at this
    exact this
  have : (((bandPrimes P).filter (fun p' : ℕ => (q : ℤ) ∣ (p : ℤ) - (p' : ℤ))).card : ℝ) ≤
      (((2 * P) / q : ℕ) : ℝ) + 1 := by exact_mod_cast h2.trans h
  linarith

/-- Close partners `|p − p'| < P/√W` (`RVPrimeCount s` at modulus one). -/
theorem card_partners_close_le_s {s : ℝ} (hRV : RVPrimeCount s) (P p : ℕ) (W : ℝ) (hW : 9 ≤ W)
    (hWP : W ≤ P) (hp : p ∈ bandPrimes P) :
    (((bandPrimes P).filter (fun p' : ℕ => |(p : ℝ) - (p' : ℝ)| < P / Real.sqrt W)).card : ℝ) ≤
      s * (2 * (2 * P / Real.sqrt W) / Real.log (2 * P / Real.sqrt W)) := by
  obtain ⟨hp1, hp2, _⟩ := mem_bandPrimes hp
  have hsW : 3 ≤ Real.sqrt W := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hW
  have hsW0 : 0 < Real.sqrt W := by linarith
  have hP0 : (0 : ℝ) < P := by linarith
  have hpP : (P : ℝ) < p := by exact_mod_cast hp1
  set A : ℝ := p - P / Real.sqrt W with hA
  set B : ℝ := 2 * P / Real.sqrt W with hB
  have hWs : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt (by linarith)
  have hB1 : (1 : ℝ) < B := by
    rw [hB, lt_div_iff₀ hsW0]
    have : Real.sqrt W ≤ W := by nlinarith
    linarith
  have hBA : B ≤ A := by
    rw [hB, hA]
    have h3 : 3 * (P : ℝ) / Real.sqrt W ≤ P := by
      rw [div_le_iff₀ hsW0]; nlinarith
    have e : 2 * (P : ℝ) / Real.sqrt W + P / Real.sqrt W = 3 * P / Real.sqrt W := by ring
    linarith
  have h := hRV 1 0 A B le_rfl (Nat.coprime_zero_left 1 |>.mpr rfl)
    (by push_cast; exact hB1) hBA
  simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at h
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p' hp'
  rw [Finset.mem_filter] at hp'
  obtain ⟨_, _, hbp⟩ := mem_bandPrimes hp'.1
  have habs := abs_lt.mp hp'.2
  have hA0 : 0 ≤ A := by linarith
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hbp, by simp [Nat.mod_one]⟩
  · have : A < p' := by rw [hA]; linarith
    exact (Nat.floor_lt hA0).mpr this
  · apply Nat.le_floor
    rw [hA, hB]
    have e : (p : ℝ) - P / Real.sqrt W + 2 * P / Real.sqrt W = p + P / Real.sqrt W := by ring
    rw [e]
    linarith

set_option maxHeartbeats 1000000 in
/-- Paper: d:short-projected (d:minor-pair-sum). The pair sum of one band, from the prime
count `RVPrimeCount s`. -/
theorem pair_sum_le_s {s : ℝ} (hs : 1 ≤ s) (hRV : RVPrimeCount s) (α : ℝ) (a : ℤ) (q Q P H : ℕ) (W : ℝ) (hq : 1 ≤ q)
    (hqQ : q ≤ Q) (hH : 1 ≤ H) (hW : 9 ≤ W) (hcop : IsCoprime (q : ℤ) a)
    (hdir : |α - a / q| ≤ 1 / ((Q + 1) * q)) (hPQ : 2 * P ≤ Q + 1) (hP : 3 ≤ P)
    (hWP : W ≤ P)
    (hminor : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ W → ∀ a' : ℤ, W / H < |α - a' / q'|) :
    ∑ p ∈ bandPrimes P, ∑ p' ∈ bandPrimes P, pairRatio α H P p p' ≤
      s ^ 2 * ((P : ℝ) ^ 2 * ((36 * (P * Q / H) + 34 / Real.sqrt W) / Real.log P ^ 2 +
        6 / Real.sqrt P)) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hW1 : (1 : ℝ) ≤ W := by linarith
  have hsW0 : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith)
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hL1 : 1 ≤ Real.log P := by
    have : Real.exp 1 ≤ (P : ℝ) := by
      have := Real.exp_one_lt_d9
      have h3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log P := Real.log_le_log (Real.exp_pos 1) this
  set L := Real.log P with hLdef
  have hL0 : 0 < L := by linarith
  set N : ℝ := ((bandPrimes P).card : ℝ) with hNdef
  have hN : N ≤ s * (2 * P / L) := card_bandPrimes_le_s hRV P (by omega)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set T : ℝ := 9 * P * Q / H + 9 / (2 * Real.sqrt W) with hT
  have hT0 : 0 ≤ T := by positivity
  -- per-pair split
  have hsplit : ∑ p ∈ bandPrimes P, ∑ p' ∈ bandPrimes P, pairRatio α H P p p' ≤
      N * N * T + ∑ p ∈ bandPrimes P,
        (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) := by
    calc ∑ p ∈ bandPrimes P, ∑ p' ∈ bandPrimes P, pairRatio α H P p p'
        ≤ ∑ p ∈ bandPrimes P, ∑ p' ∈ bandPrimes P,
            (T + if badPair q P W p p' then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun p' hp' => ?_))
          obtain ⟨h1, h2, _⟩ := mem_bandPrimes hp
          obtain ⟨h1', h2', _⟩ := mem_bandPrimes hp'
          exact pairRatio_le_split α a q Q P H W hq hqQ hH hW1 hcop hdir hPQ (by omega) hminor
            p p' ⟨h1, h2⟩ ⟨h1', h2'⟩
      _ = N * N * T + ∑ p ∈ bandPrimes P,
            (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
          rw [hNdef]
          ring
  -- the bad partners of one prime
  have hK : ∀ p ∈ bandPrimes P,
      (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) ≤
        s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P) := by
    intro p hp
    have hX0 : 0 ≤ 16 * (P : ℝ) / (Real.sqrt W * L ^ 2) * (L / 2) := by positivity
    have h3P : 0 ≤ 3 * Real.sqrt P := by positivity
    suffices hsuff : (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) ≤
        s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2)) + 3 * Real.sqrt P by
      have h1 := mul_le_mul_of_nonneg_right hs h3P
      have e : s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P) =
          s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2)) + s * (3 * Real.sqrt P) := by ring
      rw [e]; linarith
    by_cases hqW : W < q
    · have hsub : (bandPrimes P).filter (fun p' => badPair q P W p p') ⊆
          (bandPrimes P).filter (fun p' : ℕ => (q : ℤ) ∣ (p : ℤ) - (p' : ℤ)) := by
        intro p' hp'
        rw [Finset.mem_filter] at hp' ⊢
        exact ⟨hp'.1, hp'.2.1⟩
      have hc := Finset.card_le_card hsub
      have hc' : (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) ≤
          (((bandPrimes P).filter (fun p' : ℕ => (q : ℤ) ∣ (p : ℤ) - (p' : ℤ))).card : ℝ) := by
        exact_mod_cast hc
      have hq2 : 2 ≤ q := by
        have : (1 : ℝ) < q := by linarith
        exact_mod_cast this
      by_cases hqq : q * q ≤ P
      · have h := card_partners_dvd_le_s hRV q P p hq2 hqq hp
        -- `φ(q) ≥ √(W/2)` and `log(P/q) ≥ L/2`
        have hphi : Real.sqrt (W / 2) ≤ Nat.totient q := by
          refine le_trans ?_ (sqrt_le_totient q)
          exact Real.sqrt_le_sqrt (by linarith)
        have hq0 : (0 : ℝ) < q := by positivity
        have hlogq : Real.log q ≤ L / 2 := by
          have : (q : ℝ) * q ≤ P := by exact_mod_cast hqq
          have h2 : Real.log ((q : ℝ) * q) ≤ L := Real.log_le_log (by positivity) this
          rw [Real.log_mul hq0.ne' hq0.ne'] at h2
          linarith
        have hlogPq : L / 2 ≤ Real.log (P / q) := by
          rw [Real.log_div hP0.ne' hq0.ne']
          linarith
        have hsW2 : 0 < Real.sqrt (W / 2) := Real.sqrt_pos.mpr (by linarith)
        have hrel : Real.sqrt W ≤ 2 * Real.sqrt (W / 2) := by
          have : Real.sqrt W = Real.sqrt 2 * Real.sqrt (W / 2) := by
            rw [← Real.sqrt_mul (by norm_num)]
            congr 1; ring
          rw [this]
          have : Real.sqrt 2 ≤ 2 := by
            rw [show (2 : ℝ) = Real.sqrt 4 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            · exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith
        calc (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ)
            ≤ s * (2 * P / ((Nat.totient q : ℝ) * Real.log (P / q))) := hc'.trans h
          _ ≤ s * (2 * P / (Real.sqrt (W / 2) * (L / 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ hs0
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              exact mul_le_mul hphi hlogPq (by positivity) (Nat.cast_nonneg _)
          _ ≤ s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ hs0
              rw [div_le_iff₀ (by positivity)]
              have e : 16 * (P : ℝ) / (Real.sqrt W * L ^ 2) * (L / 2) *
                  (Real.sqrt (W / 2) * (L / 2)) = 4 * P * (Real.sqrt (W / 2) / Real.sqrt W) := by
                field_simp
                norm_num
              rw [e]
              have : 1 / 2 ≤ Real.sqrt (W / 2) / Real.sqrt W := by
                rw [le_div_iff₀ hsW0]; linarith
              nlinarith
          _ ≤ _ := by have := Real.sqrt_nonneg (P : ℝ); linarith
      · have h := card_partners_mod_le q P p
        have hqs : Real.sqrt P < q := by
          rw [Real.sqrt_lt' (by positivity)]
          have : P < q * q := by omega
          have : (P : ℝ) < q * q := by exact_mod_cast this
          nlinarith
        have hq0 : (0 : ℝ) < q := by positivity
        have h2 : 2 * (P : ℝ) / q ≤ 2 * Real.sqrt P := by
          rw [div_le_iff₀ hq0]
          have : (P : ℝ) = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt hP0.le).symm
          nlinarith
        have h1 : 1 ≤ Real.sqrt P := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by linarith)
        have h0 : 0 ≤ s * (16 * (P : ℝ) / (Real.sqrt W * L ^ 2) * (L / 2)) :=
          mul_nonneg hs0 hX0
        linarith
    · have hqW' : (q : ℝ) ≤ W := le_of_not_gt hqW
      have hsub : (bandPrimes P).filter (fun p' => badPair q P W p p') ⊆
          (bandPrimes P).filter (fun p' : ℕ => |(p : ℝ) - (p' : ℝ)| < P / Real.sqrt W) := by
        intro p' hp'
        rw [Finset.mem_filter] at hp' ⊢
        refine ⟨hp'.1, ?_⟩
        rcases hp'.2.2 with h | h
        · exact absurd h hqW
        · exact h
      have hc : (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) ≤
          (((bandPrimes P).filter (fun p' : ℕ => |(p : ℝ) - (p' : ℝ)| < P / Real.sqrt W)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h := card_partners_close_le_s hRV P p W hW hWP hp
      have hlog : L / 2 ≤ Real.log (2 * P / Real.sqrt W) := by
        have hge : Real.sqrt P ≤ 2 * P / Real.sqrt W := by
          rw [le_div_iff₀ hsW0]
          have h1 : Real.sqrt W ≤ Real.sqrt P := Real.sqrt_le_sqrt hWP
          have h2 : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP0.le
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (P : ℝ))
          linarith
        have := Real.log_le_log hsP0 hge
        rw [Real.log_sqrt hP0.le] at this
        linarith
      have hB0 : 0 < 2 * (P : ℝ) / Real.sqrt W := by positivity
      calc (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ)
          ≤ s * (2 * (2 * P / Real.sqrt W) / Real.log (2 * P / Real.sqrt W)) := hc.trans h
        _ ≤ s * (2 * (2 * P / Real.sqrt W) / (L / 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog) hs0
        _ = s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2)) := by field_simp; ring
        _ ≤ _ := by have := Real.sqrt_nonneg (P : ℝ); linarith
  -- assembling
  have hbad : ∑ p ∈ bandPrimes P,
      (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ) ≤
        N * (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P)) := by
    calc ∑ p ∈ bandPrimes P,
          (((bandPrimes P).filter (fun p' => badPair q P W p p')).card : ℝ)
        ≤ ∑ p ∈ bandPrimes P, (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) +
            3 * Real.sqrt P)) := Finset.sum_le_sum hK
      _ = N * (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine hsplit.trans ((add_le_add le_rfl hbad).trans ?_)
  have hK0 : 0 ≤ 16 * (P : ℝ) / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P := by
    positivity
  have hNN : N * N * T ≤ (s * (2 * P / L)) * (s * (2 * P / L)) * T := by
    apply mul_le_mul_of_nonneg_right _ hT0
    exact mul_le_mul hN hN hN0 (mul_nonneg hs0 (by positivity))
  have hNK : N * (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P)) ≤
      (s * (2 * P / L)) * (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P)) :=
    mul_le_mul_of_nonneg_right hN (mul_nonneg hs0 hK0)
  have hfin : (2 * P / L) * (2 * P / L) * T +
      (2 * P / L) * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P) ≤
      (P : ℝ) ^ 2 * ((36 * (P * Q / H) + 34 / Real.sqrt W) / L ^ 2 + 6 / Real.sqrt P) := by
    have hsPP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP0.le
    have e1 : (2 * P / L) * (2 * P / L) * T + (2 * P / L) * (16 * P / (Real.sqrt W * L ^ 2) *
        (L / 2)) = (P : ℝ) ^ 2 * ((36 * (P * Q / H) + 34 / Real.sqrt W) / L ^ 2) := by
      rw [hT]; field_simp; ring
    have e2 : (2 * P / L) * (3 * Real.sqrt P) ≤ (P : ℝ) ^ 2 * (6 / Real.sqrt P) := by
      have : (P : ℝ) ^ 2 * (6 / Real.sqrt P) = 6 * P * Real.sqrt P := by
        field_simp
        nlinarith [hsPP]
      rw [this]
      rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
      have : 0 ≤ (P : ℝ) * Real.sqrt P := by positivity
      nlinarith
    nlinarith [e1, e2]
  calc N * N * T + N * (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P))
      ≤ (s * (2 * P / L)) * (s * (2 * P / L)) * T +
          (s * (2 * P / L)) * (s * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) +
            3 * Real.sqrt P)) := add_le_add hNN hNK
    _ = s ^ 2 * ((2 * P / L) * (2 * P / L) * T +
          (2 * P / L) * (16 * P / (Real.sqrt W * L ^ 2) * (L / 2) + 3 * Real.sqrt P)) := by ring
    _ ≤ s ^ 2 * ((P : ℝ) ^ 2 * ((36 * (P * Q / H) + 34 / Real.sqrt W) / L ^ 2 +
          6 / Real.sqrt P)) := mul_le_mul_of_nonneg_left hfin (sq_nonneg s)

end

end GelfondSarnak.Morphic
