import GelfondSarnak.PisotResidues.Statements
import GelfondSarnak.PisotNumeration.COstMain
import GelfondSarnak.PisotNumeration.COstUniform
import GelfondSarnak.PisotNumeration.COstUMain

/-!
# Proposition `c:ostrowski-resonance`, complete

Paper, Proposition `c:ostrowski-resonance` ("The exact Ostrowski resonance"). All components
except the last sentence are proved in `PisotNumeration/COst*.lean`. Here:

* `cost_divisible_holds`: "If all partial quotients are divisible by `d_α`, take `j₀ = 0`,
  `r_* = s_* = 1`", and then the word law is uniform for `|S| ≤ s`;
* `cost_periodic_holds`: purely periodic bounded partial quotients are all divisible by `d_α`,
  and (c:ostrowski-density) holds for them;
* `costResonanceFull_holds : COstResonanceFullStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- Paper: c:ostrowski-resonance, last sentence (divisible case). -/
theorem cost_divisible_holds : COstResonanceDivisibleStatement := by
  intro a A hb hdiv
  have hchoice : ResChoice a (dAlpha a A) 0 1 1 := by
    refine ⟨fun j _ => by exact_mod_cast hdiv (j + 1) (by omega), ?_, ?_⟩
    · simp [q, p]
    · simp only [q, p, Nat.cast_one, one_mul]
      rw [Int.modEq_iff_dvd]
      have h1 : ((dAlpha a A : ℕ) : ℤ) ∣ (a 1 : ℤ) := by exact_mod_cast hdiv 1 le_rfl
      have : (1 : ℤ) - ((a 1 : ℕ) + 1) = -(a 1 : ℤ) := by ring
      rw [this, dvd_neg]
      exact h1
  refine ⟨hchoice, fun P hPint hP1 hlead S hS b m hm c w => ?_⟩
  exact cost_resonance_uniform_coprime a A hb P hPint hP1 hlead S hS b m 0 1 1 hm hchoice
    isCoprime_one_left c w

/-- Purely periodic partial quotients repeat along the progression `i + kp`. -/
theorem cost_periodic_iter {a : ℕ → ℕ} {p : ℕ} (hper : ∀ i, 1 ≤ i → a (i + p) = a i)
    {i : ℕ} (hi : 1 ≤ i) (k : ℕ) : a (i + k * p) = a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) * p = (i + k * p) + p by ring, hper _ (by omega), ih]

open Classical in
/-- For purely periodic partial quotients, every value occurring infinitely often has positive
lower density. -/
theorem cost_periodic_density {a : ℕ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, 1 ≤ i → a (i + p) = a i) {x : ℕ} (hx : ∀ N, ∃ i, N ≤ i ∧ a i = x) :
    PosLowerDensity {i | a i = x} := by
  obtain ⟨i, hi, hai⟩ := hx 1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨1 / (4 * p), by positivity, 2 * i + 4 * p, fun N hN => ?_⟩
  set K := N / (2 * p) with hK
  have hinj : Set.InjOn (fun k => i + k * p) (range K : Set ℕ) := by
    intro k₁ _ k₂ _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hp (by omega)
  have hsub : (range K).image (fun k => i + k * p) ⊆ (range N).filter (· ∈ {i | a i = x}) := by
    intro n hn
    rw [mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [mem_range] at hk
    rw [mem_filter, mem_range, Set.mem_ofPred_eq, cost_periodic_iter hper hi k, hai]
    refine ⟨?_, rfl⟩
    have h1 : (k + 1) * (2 * p) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hk
    nlinarith
  have hcard : K ≤ ((range N).filter (· ∈ {i | a i = x})).card := by
    calc K = ((range K).image (fun k => i + k * p)).card := by
          rw [card_image_of_injOn hinj, card_range]
      _ ≤ _ := card_le_card hsub
  have hKR : (N : ℝ) / (2 * p) - 1 ≤ K := by
    have h1 : N < (K + 1) * (2 * p) := by
      have := Nat.lt_div_mul_add (a := N) (b := 2 * p) (by omega)
      rw [← hK] at this
      calc N < K * (2 * p) + 2 * p := this
        _ = (K + 1) * (2 * p) := by ring
    have h2 : (N : ℝ) < ((K : ℝ) + 1) * (2 * p) := by exact_mod_cast h1
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have hN4 : (4 * p : ℝ) ≤ N := by
    have : 4 * p ≤ N := by omega
    exact_mod_cast this
  calc 1 / (4 * (p : ℝ)) * N ≤ (N : ℝ) / (2 * p) - 1 := by
        rw [div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, div_add_one (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ K := hKR
    _ ≤ _ := by
        have := (Nat.cast_le (α := ℝ)).2 hcard
        convert this using 3
        ext n
        simp

open Classical in
/-- A value with positive lower density occurs infinitely often. -/
theorem cost_density_infinite {a : ℕ → ℕ} {x : ℕ} (h : PosLowerDensity {i | a i = x}) :
    ∀ N, ∃ i, N ≤ i ∧ a i = x := by
  obtain ⟨c, hc, N₀, hN₀⟩ := h
  intro N
  by_contra hno
  push Not at hno
  set M := N₀ + ⌈((N : ℝ) + 1) / c⌉₊ with hM
  have h1 := hN₀ M (by omega)
  have hsub : (range M).filter (· ∈ {i | a i = x}) ⊆ range N := by
    intro n hn
    rw [mem_filter, Set.mem_ofPred_eq] at hn
    rw [mem_range]
    by_contra hn'
    exact hno n (by omega) hn.2
  have h2 : (((range M).filter (· ∈ {i | a i = x})).card : ℝ) ≤ N := by
    have := card_le_card hsub
    rw [card_range] at this
    exact_mod_cast this
  have h3 : ((N : ℝ) + 1) / c ≤ M := by
    rw [hM]
    push_cast
    have := Nat.le_ceil (((N : ℝ) + 1) / c)
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  have h4 : (N : ℝ) + 1 ≤ c * M := by
    rw [div_le_iff₀ hc] at h3
    linarith
  have h5 : c * M ≤ N := h1.trans (by
    convert h2 using 3
    ext n
    simp)
  linarith

/-- Paper: c:ostrowski-resonance, "including purely periodic expansions", and
c:ostrowski-density for purely periodic expansions. -/
theorem cost_periodic_holds : COstPeriodicDivisibleStatement := by
  intro a A hb ⟨p, hp, hper⟩
  classical
  have hinf : ∀ i, 1 ≤ i → ∀ N, ∃ j, N ≤ j ∧ a j = a i := fun i hi N =>
    ⟨i + N * p, by nlinarith, cost_periodic_iter hper hi N⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold dAlpha
    exact Finset.gcd_dvd (s := (Finset.Icc 1 A).filter (fun x => ∀ N, ∃ i, N ≤ i ∧ a i = x))
      (f := id) (mem_filter.2 ⟨mem_Icc.2 ⟨hb.pos i hi, hb.le i hi⟩, hinf i hi⟩)
  · unfold DensityCondition dAlpha
    congr 1
    refine Finset.filter_congr fun x _ => ⟨cost_density_infinite, ?_⟩
    exact cost_periodic_density hp hper

/-- Paper: Proposition `c:ostrowski-resonance`, complete. -/
theorem costResonanceFull_holds : COstResonanceFullStatement :=
  ⟨cost_residue_choice_thm, cost_residue_arcs_thm, cost_residue_identity_thm,
    costr_resonance_holds, cost_resonance_uniform_one, cost_resonance_uniform_coprime,
    costr_uniform_law_holds, cost_divisible_holds, cost_periodic_holds⟩

end GelfondSarnak.PisotResidues
