import GelfondSarnak.Morphic.MinorSieve
import GelfondSarnak.Morphic.Statements

/-!
# The prime-divisor identity of (d:minor-short)

Paper, proof of Lemma d:short-projected, display (d:minor-short): "Write each `n` with a prime
divisor `p` in the band ... and split off the integers with no such prime divisor." With
`ω_s(n) = #{p ∈ s : p ∣ n}` one has `∑_{p ∈ s, p ∣ n} 1/ω_s(n) = 1` whenever `ω_s(n) ≥ 1`; for
`n = pm`, `p ∤ m`, multiplicativity gives `f(pm)/ω_s(pm) = f(p) · f(m)/(1 + ω_s(m))`, and the
pairs with `p ∣ m` cost `2 ∑_{p ∈ s} Y/p²`.

* `norm_sum_le_sieve`: `‖∑_{n ≤ Y} f(n) e(αn) θ(n)‖ ≤ #{unsieved} + 2 ∑_p Y/p² +
  ‖∑_{p ∈ s} f(p) ∑_{m ≤ Y/p} c(m) e(αpm) θ(pm)‖`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Finset

/-- `ω_s(n)`: the number of primes of `s` dividing `n`. -/
def sieveCount (s : Finset ℕ) (n : ℕ) : ℕ := (s.filter (· ∣ n)).card

/-- The coefficient `f(m)/(1 + ω_s(m))`. -/
def sieveCoef (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ := f m / ((sieveCount s m : ℂ) + 1)

theorem norm_phaseWeight_le (α : ℝ) (θ : ℕ → ℂ) (hθ : ∀ n, ‖θ n‖ ≤ 1) (n : ℕ) :
    ‖phaseWeight α θ n‖ ≤ 1 := by
  rw [phaseWeight, norm_mul, norm_ephase, one_mul]; exact hθ n

theorem norm_mul_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z * w‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖z‖ * ‖w‖ ≤ 1 * 1 := mul_le_mul hz hw (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_sieveCoef_le (s : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (m : ℕ) :
    ‖sieveCoef s f m‖ ≤ 1 := by
  rw [sieveCoef, norm_div]
  have h1 : (1 : ℝ) ≤ ‖(sieveCount s m : ℂ) + 1‖ := by
    rw [show ((sieveCount s m : ℂ) + 1) = ((sieveCount s m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    exact_mod_cast Nat.le_add_left 1 _
  rw [div_le_one (by linarith)]; linarith [hf m]

theorem norm_div_natCast_le (z : ℂ) (hz : ‖z‖ ≤ 1) (c : ℕ) : ‖z / (c : ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ c := by exact_mod_cast h
    rw [norm_div, Complex.norm_natCast, div_le_one (by linarith)]
    linarith

theorem sieveCount_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (p m : ℕ) (hp : p ∈ s)
    (hpm : ¬ p ∣ m) : sieveCount s (p * m) = sieveCount s m + 1 := by
  have h : s.filter (· ∣ p * m) = insert p (s.filter (· ∣ m)) := by
    ext q
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hq, hdvd⟩
      rcases (Nat.Prime.dvd_mul (hs q hq)).mp hdvd with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq (hs q hq) (hs p hp)).mp h
      · right; exact ⟨hq, h⟩
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨hp, dvd_mul_right q m⟩
      · exact ⟨hq, dvd_mul_of_dvd_right h p⟩
  rw [sieveCount, h, card_insert_of_notMem (by simp [hpm])]
  rfl

theorem split_term (s : Finset ℕ) (b : ℕ → ℂ) (n : ℕ) :
    b n = (if ∀ p ∈ s, ¬ p ∣ n then b n else 0) +
      ∑ p ∈ s.filter (· ∣ n), b n / (sieveCount s n : ℂ) := by
  by_cases h : ∀ p ∈ s, ¬ p ∣ n
  · rw [if_pos h, filter_false_of_mem (fun p hp => h p hp), sum_empty, add_zero]
  · rw [if_neg h, zero_add, sum_const, nsmul_eq_mul]
    have hpos : (s.filter (· ∣ n)).card ≠ 0 := by
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      exact card_ne_zero.mpr ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩
    have hne : ((s.filter (· ∣ n)).card : ℂ) ≠ 0 := by exact_mod_cast hpos
    rw [sieveCount]
    field_simp

theorem sum_split (s : Finset ℕ) (b : ℕ → ℂ) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, b n = ∑ n ∈ Icc 1 Y, (if ∀ p ∈ s, ¬ p ∣ n then b n else 0) +
      ∑ p ∈ s, ∑ n ∈ (Icc 1 Y).filter (p ∣ ·), b n / (sieveCount s n : ℂ) := by
  calc ∑ n ∈ Icc 1 Y, b n = ∑ n ∈ Icc 1 Y, ((if ∀ p ∈ s, ¬ p ∣ n then b n else 0) +
        ∑ p ∈ s, if p ∣ n then b n / (sieveCount s n : ℂ) else 0) := by
        refine sum_congr rfl (fun n _ => ?_)
        rw [← sum_filter]; exact split_term s b n
    _ = _ := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        refine sum_congr rfl (fun p _ => ?_)
        rw [sum_filter]

theorem sum_filter_dvd (p Y : ℕ) (hp : 1 ≤ p) (g : ℕ → ℂ) :
    ∑ n ∈ (Icc 1 Y).filter (p ∣ ·), g n = ∑ m ∈ Icc 1 (Y / p), g (p * m) := by
  have himg : (Icc 1 Y).filter (p ∣ ·) = (Icc 1 (Y / p)).image (p * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc p * m ≤ p * (Y / p) := Nat.mul_le_mul_left p h2
          _ ≤ Y := Nat.mul_div_le Y p
  rw [himg, sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left (by omega) hxy

theorem card_dvd_Icc (p M : ℕ) : ((Icc 1 M).filter (p ∣ ·)).card = M / p := by
  have h : Icc 1 M = Ioc 0 M := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [h]; exact Nat.Ioc_filter_dvd_card_eq_div M p

/-- The prime-divisor identity with its two error terms. -/
theorem norm_sum_le_sieve (α : ℝ) (θ f : ℕ → ℂ) (s : Finset ℕ) (Y : ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hf : CoprimeMultiplicative f) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hθ : ∀ n, ‖θ n‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 Y, f n * phaseWeight α θ n‖ ≤
      (((Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)).card : ℝ) +
      2 * ∑ p ∈ s, (Y : ℝ) / (p : ℝ) ^ 2 +
      ‖∑ p ∈ s, f p * ∑ m ∈ Icc 1 (Y / p), sieveCoef s f m * phaseWeight α θ (p * m)‖ := by
  have hb1 : ∀ n, ‖f n * phaseWeight α θ n‖ ≤ 1 :=
    fun n => norm_mul_le_one (hf1 n) (norm_phaseWeight_le α θ hθ n)
  have hsplit := sum_split s (fun n => f n * phaseWeight α θ n) Y
  beta_reduce at hsplit
  rw [hsplit]
  set E := ∑ n ∈ Icc 1 Y, (if ∀ p ∈ s, ¬ p ∣ n then f n * phaseWeight α θ n else 0) with hEdef
  have hE : ‖E‖ ≤ (((Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)).card : ℝ) := by
    calc ‖E‖ ≤ ∑ n ∈ Icc 1 Y,
          ‖if ∀ p ∈ s, ¬ p ∣ n then f n * phaseWeight α θ n else 0‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 Y, (if ∀ p ∈ s, ¬ p ∣ n then (1 : ℝ) else 0) := by
          refine sum_le_sum (fun n _ => ?_)
          split_ifs
          · exact hb1 n
          · simp
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  set err : ℕ → ℕ → ℂ := fun p m => f (p * m) * phaseWeight α θ (p * m) /
    (sieveCount s (p * m) : ℂ) - f p * (sieveCoef s f m * phaseWeight α θ (p * m)) with herr
  have hP : ∀ p ∈ s, ∑ n ∈ (Icc 1 Y).filter (p ∣ ·),
      f n * phaseWeight α θ n / (sieveCount s n : ℂ) =
      f p * ∑ m ∈ Icc 1 (Y / p), sieveCoef s f m * phaseWeight α θ (p * m) +
      ∑ m ∈ Icc 1 (Y / p), err p m := by
    intro p hp
    rw [sum_filter_dvd p Y (hs p hp).one_lt.le, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun m _ => ?_)
    simp only [herr]; ring
  have herrb : ∀ p ∈ s, ‖∑ m ∈ Icc 1 (Y / p), err p m‖ ≤ 2 * ((Y : ℝ) / (p : ℝ) ^ 2) := by
    intro p hp
    have hp1 : 1 ≤ p := (hs p hp).one_lt.le
    calc ‖∑ m ∈ Icc 1 (Y / p), err p m‖ ≤ ∑ m ∈ Icc 1 (Y / p), ‖err p m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Icc 1 (Y / p), (if p ∣ m then (2 : ℝ) else 0) := by
          refine sum_le_sum (fun m hm => ?_)
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          split_ifs with hpm
          · refine (norm_sub_le _ _).trans ?_
            have h1 := norm_div_natCast_le _ (hb1 (p * m)) (sieveCount s (p * m))
            have h2 : ‖f p * (sieveCoef s f m * phaseWeight α θ (p * m))‖ ≤ 1 :=
              norm_mul_le_one (hf1 p)
                (norm_mul_le_one (norm_sieveCoef_le s f hf1 m) (norm_phaseWeight_le α θ hθ _))
            linarith
          · have hmul := sieveCount_mul s hs p m hp hpm
            have hfm : f (p * m) = f p * f m :=
              hf p m (by omega) (by omega) ((Nat.Prime.coprime_iff_not_dvd (hs p hp)).mpr hpm)
            have heq : err p m = 0 := by
              simp only [herr]
              rw [hmul, hfm, sieveCoef]
              push_cast
              have hne : ((sieveCount s m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
              field_simp
              ring
            rw [heq, norm_zero]
      _ = 2 * ((((Icc 1 (Y / p)).filter (p ∣ ·)).card : ℕ) : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * ((Y : ℝ) / (p : ℝ) ^ 2) := by
          rw [card_dvd_Icc]
          have h1 : (((Y / p) / p : ℕ) : ℝ) ≤ ((Y / p : ℕ) : ℝ) / p := Nat.cast_div_le
          have h2 : ((Y / p : ℕ) : ℝ) ≤ (Y : ℝ) / p := Nat.cast_div_le
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
          have h3 : ((Y / p : ℕ) : ℝ) / p ≤ (Y : ℝ) / p / p := div_le_div_of_nonneg_right h2 hp0.le
          rw [div_div, ← sq] at h3
          linarith
  rw [sum_congr rfl hP, sum_add_distrib]
  have hErr : ‖∑ p ∈ s, ∑ m ∈ Icc 1 (Y / p), err p m‖ ≤ 2 * ∑ p ∈ s, (Y : ℝ) / (p : ℝ) ^ 2 := by
    calc ‖∑ p ∈ s, ∑ m ∈ Icc 1 (Y / p), err p m‖ ≤ ∑ p ∈ s, ‖∑ m ∈ Icc 1 (Y / p), err p m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ s, 2 * ((Y : ℝ) / (p : ℝ) ^ 2) := sum_le_sum herrb
      _ = _ := by rw [mul_sum]
  calc ‖E + (∑ p ∈ s, f p * ∑ m ∈ Icc 1 (Y / p), sieveCoef s f m * phaseWeight α θ (p * m) +
        ∑ p ∈ s, ∑ m ∈ Icc 1 (Y / p), err p m)‖
      ≤ ‖E‖ + (‖∑ p ∈ s, f p * ∑ m ∈ Icc 1 (Y / p), sieveCoef s f m * phaseWeight α θ (p * m)‖ +
        ‖∑ p ∈ s, ∑ m ∈ Icc 1 (Y / p), err p m‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

end

end GelfondSarnak.Morphic
