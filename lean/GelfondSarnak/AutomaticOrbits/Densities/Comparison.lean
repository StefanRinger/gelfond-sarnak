import GelfondSarnak.AutomaticOrbits.Densities.StructuredCells
import GelfondSarnak.AutomaticOrbits.Densities.PowerSampling
import GelfondSarnak.AutomaticOrbits.Densities.NaturalTransfer
import GelfondSarnak.AutomaticOrbits.Densities.LogTransfer
import GelfondSarnak.Automata.AutomaticProgressions
import GelfondSarnak.Automata.AutomaticWordCounts
import GelfondSarnak.AutomataComparison.PowerComparison
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Densities of the output of an automaton along regular samplings

For `cor:adm-densities`. The indicator of a letter in the output of an automaton and the
structured mass of this letter have the same means

* over the positive integers (`b:aut-progressions`),
* along `⌊λ n ^ c⌋` and along `⌊λ p_n ^ c⌋` (`b:aut-comparison`, with weight one and with the
  primes).

Together with the transfer theorems for the structured mass this gives the corollary for output
that is read from the least significant digit and is invariant under high zero padding.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open GelfondSarnak.Targets GelfondSarnak.Automata
open scoped BigOperators

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (M : Automaton q S)

/-- The indicator of the letter `α` in the output minus the structured mass of `α`. -/
def letterDefect (hq : 2 ≤ q) (output : S → A) (letter : A) (y : ℕ) : ℝ :=
  (if M.lsdOutput hq output y = letter then 1 else 0) -
    structuredMass (M.resetFrame (by omega)) hq output letter y

theorem abs_letterDefect_le_one (hq : 2 ≤ q) (output : S → A) (letter : A) (y : ℕ) :
    |letterDefect M hq output letter y| ≤ 1 := by
  have h := structuredMass_mem (M.resetFrame (by omega)) hq output letter y
  unfold letterDefect
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [h.1, h.2]

/-- `b:aut-progressions` on the initial segments of the positive integers. -/
theorem letterDefect_mean_zero_integers (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, letterDefect M hq output letter (n + 1)) / (N : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨s, C, hs, hC, hbound⟩ := M.automatic_progressions hq output
    (fun b => if b = letter then (1 : ℂ) else 0) (fun b => by split_ifs <;> simp) hzero
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hterm : ∀ y, ((letterDefect M hq output letter y : ℝ) : ℂ) =
      (if M.lsdOutput hq output y = letter then (1 : ℂ) else 0) -
        ((M.resetFrame (by omega)).paddedWordLaw hq ⟨0, by omega⟩ output
          (lsdDigits hq y)).expectation (fun b => if b = letter then 1 else 0) := by
    intro y
    rw [← OutputLaw.mass_eq_indicator_expectation]
    unfold letterDefect structuredMass
    push_cast
    split_ifs <;> simp
  -- a saving larger than one is replaced by one
  set t := min s 1 with ht
  have ht0 : 0 < t := lt_min hs one_pos
  have hts : t ≤ s := min_le_left _ _
  have ht1 : t ≤ 1 := min_le_right _ _
  have hlim : Tendsto (fun N : ℕ => C * (2 * q) ^ (1 - t) * (N : ℝ) ^ (-t)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop ht0).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul (C * (2 * q : ℝ) ^ (1 - t))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set W := Nat.clog q (N + 1) with hW
  have h1 : N + 1 ≤ q ^ W := Nat.le_pow_clog (by omega) _
  have h2 : ((q : ℝ) ^ W) ≤ 2 * q * N := by
    have h3 : q ^ W.pred < N + 1 := Nat.pow_pred_clog_lt_self (by omega) (by omega)
    have h4 : 0 < W := Nat.clog_pos (by omega) (by omega)
    have h5 : q ^ W = q * q ^ W.pred := by
      rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h4]
    have h6 : q ^ W ≤ q * (2 * N) := by
      rw [h5]; exact Nat.mul_le_mul_left q (by omega)
    have h7 : ((q ^ W : ℕ) : ℝ) ≤ ((q * (2 * N) : ℕ) : ℝ) := by exact_mod_cast h6
    push_cast at h7
    linarith
  have h3 := hbound W 1 1 N one_pos (fun n hn => by omega)
  have h4 : ‖∑ n ∈ range N, letterDefect M hq output letter (n + 1)‖ ≤
      C * ((q : ℝ) ^ W) ^ (1 - s) := by
    refine le_trans (le_of_eq ?_) h3
    rw [← Complex.norm_real]
    congr 1
    push_cast
    refine sum_congr rfl fun n _ => ?_
    rw [show 1 + 1 * n = n + 1 by ring]
    exact hterm (n + 1)
  have hW1 : (1 : ℝ) ≤ (q : ℝ) ^ W := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  rw [norm_div, Real.norm_of_nonneg hNr.le, div_le_iff₀ hNr]
  refine h4.trans ?_
  calc C * ((q : ℝ) ^ W) ^ (1 - s) ≤ C * ((q : ℝ) ^ W) ^ (1 - t) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)) hC.le
    _ ≤ C * (2 * q * N) ^ (1 - t) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by linarith)) hC.le
    _ = C * ((2 * q) ^ (1 - t) * (N : ℝ) ^ (1 - t)) := by
        rw [Real.mul_rpow (by positivity) hNr.le]
    _ = C * (2 * q) ^ (1 - t) * (N : ℝ) ^ (-t) * N := by
        rw [show (1 : ℝ) - t = -t + 1 by ring, Real.rpow_add hNr, Real.rpow_one]; ring

/-- `b:aut-comparison` for one letter, position `0` and no twist: the defect along `⌊λ n ^ c⌋` is
summable with a power saving over the integers and over the primes. -/
theorem letterDefect_power_bound (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) {scale c : ℝ}
    (hs : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    ∃ (s C : ℝ) (N₀ : ℕ), 0 < s ∧ 0 < C ∧ 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Icc 1 N, letterDefect M hq output letter ⌊scale * (n : ℝ) ^ c⌋₊| ≤
        C * (N : ℝ) ^ (1 - s) ∧
      |∑ n ∈ Icc 1 N with Nat.Prime n, letterDefect M hq output letter ⌊scale * (n : ℝ) ^ c⌋₊| ≤
        C * (N : ℝ) ^ (1 - s) / Real.log N := by
  set F := M.resetFrame (by omega) with hF
  set input := AdmissibleInput.power scale c hs hc hnot with hinput
  obtain ⟨s, C, N₀, hs0, hC, hN₀, hbound⟩ :=
    AutomataComparison.allInputs_automaticComparisonConclusion
      (S := fun _ : Fin 1 => S) (fun _ => F) hq input (fun _ => 0)
      (fun a b _ => Subsingleton.elim a b) (fun _ => letterIndicator output letter)
      (fun _ state => norm_letterIndicator_le_one output letter state)
      (fun _ state => by unfold letterIndicator; rw [hzero]) 0
  refine ⟨s, C, N₀, hs0, hC, hN₀, fun N hN => ?_⟩
  have hterm : ∀ n : ℕ, 2 * automaticComparisonSequence (S := fun _ : Fin 1 => S) (fun _ => F) hq
      input (fun _ => 0) (fun _ => letterIndicator output letter) n =
      ((letterDefect M hq output letter ⌊scale * (n : ℝ) ^ c⌋₊ : ℝ) : ℂ) := by
    intro n
    have heval : input.eval (n : ℝ) = scale * (n : ℝ) ^ c := rfl
    have hnonneg : 0 ≤ scale * (n : ℝ) ^ c := by positivity
    rw [twice_automaticComparisonSequence _ _ _ _ _ _ fun _ => by
      rw [Nat.add_zero, heval]; exact Int.floor_nonneg.mpr hnonneg]
    simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one,
      Nat.add_zero, heval, Int.floor_toNat]
    rw [stateLaw_letterIndicator]
    unfold letterDefect structuredMass letterIndicator Automaton.lsdOutput
    push_cast
    split_ifs <;> simp [hF]
  have hcut : (fullProgressionCut N).indices N = Icc 1 N := by
    unfold ProgressionCut.indices fullProgressionCut
    refine filter_true_of_mem fun n hn => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have h4 : (n : ℝ) ≤ N := by exact_mod_cast h2
    exact ⟨h3, h4, by simp [Int.modEq_one]⟩
  have hmain : ∀ weight : ArithmeticWeight,
      |∑ n ∈ Icc 1 N, weight.value n * letterDefect M hq output letter ⌊scale * (n : ℝ) ^ c⌋₊| ≤
        C * (N : ℝ) ^ (1 - s) / (if weight = .prime then Real.log N else 1) := by
    intro weight
    have h1 := hbound N hN 0 (by simp) (fullProgressionCut N) weight
    rw [hcut] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    refine sum_congr rfl fun n _ => ?_
    rw [hterm n]
    simp [e]
  constructor
  · have h1 := hmain .unit
    simp only [reduceCtorEq, ite_false, div_one] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have h2 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [ArithmeticWeight.value, h2]
  · have h1 := hmain .prime
    simp only [ite_true] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [ArithmeticWeight.value]
    split_ifs <;> simp

/-- The defect has mean zero along `⌊λ n ^ c⌋`, `n ≥ 1`. -/
theorem letterDefect_mean_zero_powers (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) {scale c : ℝ}
    (hs : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      letterDefect M hq output letter (powerValue scale c (fun n => 0 < n) n)) / (N : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨s, C, N₀, hs0, hC, hN₀, hbound⟩ :=
    letterDefect_power_bound M hq output hzero letter hs hc hnot
  refine (mean_nth_tendsto_iff positive_infinite
    (fun n => letterDefect M hq output letter ⌊scale * (n : ℝ) ^ c⌋₊) 0).mpr ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs0).comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hset : (range (N + 1)).filter (fun n => 0 < n) = Icc 1 N := by
    ext n; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hset, count_positive, norm_div, Real.norm_of_nonneg hNr.le, div_le_iff₀ hNr]
  refine (hbound N hN).1.trans (le_of_eq ?_)
  rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hNr, Real.rpow_one]; ring

/-- The defect has mean zero along `⌊λ p_ℓ ^ c⌋`. -/
theorem letterDefect_mean_zero_prime_powers (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) {scale c : ℝ}
    (hs : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      letterDefect M hq output letter (powerValue scale c Nat.Prime n)) / (N : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨s, C, N₀, hs0, hC, hN₀, hbound⟩ :=
    letterDefect_power_bound M hq output hzero letter hs hc hnot
  refine (mean_nth_tendsto_iff Nat.infinite_setOfPred_prime
    (fun n => letterDefect M hq output letter ⌊scale * (n : ℝ) ^ c⌋₊) 0).mpr ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun N : ℕ => 8 * C * (N : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs0).comp tendsto_natCast_atTop_atTop).const_mul (8 * C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop N₀, half_div_log_le_count_prime, eventually_ge_atTop 4]
    with N hN hcount hN4
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hset : (range (N + 1)).filter Nat.Prime = (Icc 1 N).filter Nat.Prime := by
    ext n; simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
  have hcount' : (N : ℝ) / (8 * Real.log N) ≤ Nat.count Nat.Prime (N + 1) := by
    have h1 : (Nat.count Nat.Prime N : ℝ) ≤ Nat.count Nat.Prime (N + 1) := by
      exact_mod_cast Nat.count_monotone _ (Nat.le_succ N)
    have h2 : (N : ℝ) / 2 / Real.log N ≤ N / 2 / Real.log (N / 2) :=
      div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) (by linarith))
    have h3 : (N : ℝ) / (8 * Real.log N) = N / 2 / Real.log N / 4 := by field_simp; norm_num
    rw [h3]; linarith
  have hpos : (0 : ℝ) < Nat.count Nat.Prime (N + 1) := lt_of_lt_of_le (by positivity) hcount'
  rw [hset, norm_div, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
  refine (hbound N hN).2.trans ?_
  calc C * (N : ℝ) ^ (1 - s) / Real.log N = 8 * C * (N : ℝ) ^ (-s) * (N / (8 * Real.log N)) := by
        rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount' (by positivity)

/-! ### Densities along regular samplings -/

/-- A mean-zero bounded sequence has logarithmic mean zero. -/
theorem log_mean_zero_of_mean_zero {v : ℕ → ℝ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, v n) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, 1 / ((n : ℝ) + 1) * v n) / Real.log N) atTop
      (𝓝 0) := by
  have hharm : ∀ N : ℕ, ∑ n ∈ range N, 1 / ((n : ℝ) + 1) = (harmonic N : ℝ) := by
    intro N; simp [harmonic]
  have hlogTop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hG : Tendsto (fun N : ℕ => ∑ n ∈ range N, (1 : ℝ) * (1 / ((n : ℝ) + 1))) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hlogTop
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [one_mul]
    rw [hharm]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact (Real.log_le_log hNr (by push_cast; linarith)).trans (log_add_one_le_harmonic N)
  have h1 := weighted_mean_zero_of_antitone (v := v) (f := fun _ => 1)
    (r := fun n => 1 / ((n : ℝ) + 1)) (fun _ => one_pos) (fun n => by positivity)
    (fun a b hab => by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith) hG (by simpa using h)
  have h2 := (h1.norm.const_mul 2)
  rw [norm_zero, mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hlogTop.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with N hN hN1
  simp only [one_mul]
  have h3 : ∑ n ∈ range N, v n * (1 / ((n : ℝ) + 1)) = ∑ n ∈ range N, 1 / ((n : ℝ) + 1) * v n :=
    sum_congr rfl fun n _ => mul_comm _ _
  have h4 : ∑ n ∈ range N, 1 / ((n : ℝ) + 1) ≤ 2 * Real.log N := by
    rw [hharm]
    have := harmonic_le_one_add_log N
    linarith
  have h5 : 0 < ∑ n ∈ range N, 1 / ((n : ℝ) + 1) :=
    sum_pos (fun n _ => by positivity) (nonempty_range_iff.mpr (by omega))
  rw [h3, norm_div, norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log N),
    Real.norm_of_nonneg h5.le, div_le_iff₀ (by linarith)]
  set X := ‖∑ n ∈ range N, 1 / ((n : ℝ) + 1) * v n‖
  set H := ∑ n ∈ range N, 1 / ((n : ℝ) + 1)
  calc X = X / H * H := by field_simp
    _ ≤ X / H * (2 * Real.log N) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 * (X / H) * Real.log N := by ring

/-- For `cor:adm-densities` (ii), (iii): along a regular sampling of index at most one with
mean-zero defect, the density of a letter exists exactly when the mean of its structured mass
exists, and the two agree. -/
theorem letter_density_iff (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) {y Q : ℕ → ℕ} {γ : ℝ}
    (hy : IsRegularSampling y Q γ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hdefect : Tendsto (fun N : ℕ => (∑ n ∈ range N, letterDefect M hq output letter (y n)) /
      (N : ℝ)) atTop (𝓝 0)) (d : ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      if M.lsdOutput hq output (y n) = letter then (1 : ℝ) else 0) / (N : ℝ)) atTop (𝓝 d) ↔
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      structuredMass (M.resetFrame (by omega)) hq output letter n) / (N : ℝ)) atTop (𝓝 d) := by
  rw [← natural_transfer hq (structuredMass_mem _ hq output letter)
    (structuredMass_digitCellApproximable _ hq output hzero letter) hy hγ hγ1 d]
  have hsplit : ∀ N : ℕ, (∑ n ∈ range N, letterDefect M hq output letter (y n)) / (N : ℝ) =
      (∑ n ∈ range N, if M.lsdOutput hq output (y n) = letter then (1 : ℝ) else 0) / (N : ℝ) -
      (∑ n ∈ range N, structuredMass (M.resetFrame (by omega)) hq output letter (y n)) /
        (N : ℝ) := by
    intro N
    unfold letterDefect
    rw [sum_sub_distrib, sub_div]
  simp only [hsplit] at hdefect
  constructor
  · intro h; simpa using h.sub hdefect
  · intro h; simpa using hdefect.add h

/-- For `cor:adm-densities` (i): the logarithmic density of a letter exists and has the same value
along all regular samplings of positive index with mean-zero defect. -/
theorem exists_letter_log_density (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) :
    ∃ d : ℝ, ∀ (y Q : ℕ → ℕ) (γ : ℝ), IsRegularSampling y Q γ → 0 < γ →
      Tendsto (fun N : ℕ => (∑ n ∈ range N, letterDefect M hq output letter (y n)) / (N : ℝ))
        atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (∑ n ∈ range N, 1 / ((n : ℝ) + 1) *
        if M.lsdOutput hq output (y n) = letter then (1 : ℝ) else 0) / Real.log N) atTop
        (𝓝 d) := by
  obtain ⟨d, hd⟩ := log_transfer hq ((M.resetFrame (by omega)).zeroOrder_pos hq)
    (structuredMass_mem _ hq output letter)
    (structuredMass_digitCellApproximable (M.resetFrame (by omega)) hq output hzero letter)
  refine ⟨d, fun y Q γ hy hγ hdefect => ?_⟩
  have h := (log_mean_zero_of_mean_zero hdefect).add (hd y Q γ hy hγ)
  rw [zero_add] at h
  refine h.congr fun N => ?_
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold letterDefect
  ring

end GelfondSarnak.AutomaticOrbits.Densities
