import GelfondSarnak.AutomaticOrbits.Densities.Comparison
import GelfondSarnak.AutomaticOrbits.OrbitNormalForm

/-!
# Automatic sequences along `⌊λ n ^ c⌋`

Corollary `cor:adm-densities`. Let `a` be an automatic sequence on a finite alphabet, `α` a letter,
`λ > 0` and `c > 1` not an integer; `p_ℓ` is the `ℓ`th prime.

* (i) The logarithmic densities of `α` in `a ⌊λ ℓ ^ c⌋` and in `a ⌊λ p_ℓ ^ c⌋` exist and are equal
  to that in `a`.
* (ii) The density of `α` in `a ⌊λ ℓ ^ c⌋` exists if and only if that in `a` exists, and then the
  two are equal.
* (iii) The density of `α` in `a ⌊λ p_ℓ ^ c⌋`, that is, the limit of
  `#{p ≤ x : a ⌊λ p ^ c⌋ = α} / π(x)`, exists if and only if the density of `α` in `a` exists, and
  then the two are equal.

Part (iv), the counts of `α` in terms of a weighted count of `α` in `a`, and the theorem with all
four parts are in `WeightedCounts.lean`.

`automatic_power_densities` is this statement with the two notions of density as definitions;
`automatic_power_densities_explicit` spells them out. In both, "automatic" means: the output of a
finite deterministic automaton that reads the usual base-`q` digits of `n` (`Nat.digits q n`, no
leading zeros, empty for `n = 0`), either from the least significant or from the most
significant digit. In all limits `x` runs through the real numbers. There is no hypothesis on
zeros of `L`-functions.

The proof compares the indicator of `α` with its structured mass (`b:adm-samplings` (c)) and then
transfers means of the structured mass between regular samplings (`b:adm-transfer`). Ordinary
means and means with the weights `(j + 1) ^ γ - j ^ γ`, `0 < γ ≤ 1`, determine each other by
partial summation (`b:adm-weights`). The logarithmic densities in (i), including that of `a`, are
obtained from the sums over the levels `q ^ W ≤ y < q ^ (W + 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open GelfondSarnak.Targets GelfondSarnak.Automata GelfondSarnak.PisotNumeration
open scoped BigOperators

/-! ### The two densities -/

/-- The density `lim #{1 ≤ ℓ ≤ x : E ℓ} / x` exists and is `d`. -/
def HasDensity (E : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter E).card : ℝ) / x) atTop (𝓝 d)

/-- The logarithmic density `lim (∑_{1 ≤ ℓ ≤ x, E ℓ} 1 / ℓ) / log x` exists and is `d`. -/
def HasLogDensity (E : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => (∑ ℓ ∈ (Icc 1 ⌊x⌋₊).filter E, 1 / (ℓ : ℝ)) / Real.log x) atTop (𝓝 d)

/-- Passage from integers `N` to real numbers `x` in a quotient. -/
theorem tendsto_floor_quotient_iff {F : ℕ → ℝ} {G : ℝ → ℝ} {d : ℝ}
    (hG : Tendsto (fun x : ℝ => G (⌊x⌋₊ : ℝ) / G x) atTop (𝓝 1))
    (hG0 : ∀ᶠ x : ℝ in atTop, G x ≠ 0) :
    Tendsto (fun x : ℝ => F ⌊x⌋₊ / G x) atTop (𝓝 d) ↔
      Tendsto (fun N : ℕ => F N / G N) atTop (𝓝 d) := by
  constructor
  · intro h
    refine (h.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp only [Function.comp_apply, Nat.floor_natCast]
  · intro h
    have h1 := (h.comp tendsto_nat_floor_atTop).mul hG
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hG0, (tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop (α := ℝ))).eventually hG0] with x h2 h3
    simp only [Function.comp_apply] at h3 ⊢
    field_simp

theorem log_floor_div_log_tendsto_one :
    Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
  have h1 := (tendsto_nat_floor_div_atTop (R := ℝ)).log one_ne_zero
  have h2 := h1.mul Real.tendsto_log_atTop.inv_tendsto_atTop
  have h3 := h2.add_const 1
  rw [Real.log_one, zero_mul, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hfloor : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx.le
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_div hfloor.ne' (by linarith)]
  simp only [Pi.inv_apply]
  field_simp
  ring

/-- Sums over `1 ≤ ℓ ≤ N` with a condition, with the index shifted to `0 ≤ n < N`. -/
theorem sum_filter_Icc_eq_sum_range (E : ℕ → Prop) (w : ℕ → ℝ) (N : ℕ) :
    ∑ ℓ ∈ (Icc 1 N).filter E, w ℓ =
      ∑ n ∈ range N, w (n + 1) * if E (n + 1) then (1 : ℝ) else 0 := by
  rw [sum_filter, show Icc 1 N = Ico 1 (N + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.add_comm 1 n]
  split_ifs <;> simp

theorem hasDensity_iff (E : ℕ → Prop) (d : ℝ) :
    HasDensity E d ↔ Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, if E (n + 1) then (1 : ℝ) else 0) / (N : ℝ)) atTop (𝓝 d) := by
  unfold HasDensity
  rw [tendsto_floor_quotient_iff (F := fun N => (((Icc 1 N).filter E).card : ℝ)) (G := fun x => x)
    tendsto_nat_floor_div_atTop (eventually_ne_atTop 0)]
  refine tendsto_congr fun N => ?_
  have h := sum_filter_Icc_eq_sum_range E (fun _ => 1) N
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]

theorem hasLogDensity_iff (E : ℕ → Prop) (d : ℝ) :
    HasLogDensity E d ↔ Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, 1 / ((n : ℝ) + 1) * if E (n + 1) then (1 : ℝ) else 0) / Real.log N) atTop
        (𝓝 d) := by
  unfold HasLogDensity
  rw [tendsto_floor_quotient_iff (F := fun N => ∑ ℓ ∈ (Icc 1 N).filter E, 1 / (ℓ : ℝ))
    (G := Real.log) log_floor_div_log_tendsto_one
    ((eventually_gt_atTop 1).mono fun x hx => (Real.log_pos hx).ne')]
  refine tendsto_congr fun N => ?_
  rw [sum_filter_Icc_eq_sum_range]
  push_cast
  rfl

/-- The density along the primes as a quotient by `π(x)`. -/
theorem hasDensity_prime_iff (E : ℕ → Prop) (d : ℝ) :
    HasDensity (fun ℓ => E (Nat.nth Nat.Prime (ℓ - 1))) d ↔
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun p => Nat.Prime p ∧ E p).card : ℝ) /
        Nat.primeCounting ⌊x⌋₊) atTop (𝓝 d) := by
  rw [hasDensity_iff]
  simp only [Nat.add_sub_cancel]
  rw [mean_nth_tendsto_iff Nat.infinite_setOfPred_prime (fun p => if E p then (1 : ℝ) else 0) d,
    ← tendsto_add_atTop_iff_nat 1]
  have hterm : ∀ N : ℕ, (∑ p ∈ range (N + 1) with Nat.Prime p, if E p then (1 : ℝ) else 0) /
      (Nat.count Nat.Prime (N + 1) : ℝ) =
      (((Icc 1 N).filter fun p => Nat.Prime p ∧ E p).card : ℝ) / Nat.primeCounting N := by
    intro N
    rw [sum_boole, filter_filter]
    have hset : (range (N + 1)).filter (fun p => Nat.Prime p ∧ E p) =
        (Icc 1 N).filter fun p => Nat.Prime p ∧ E p := by
      ext p
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.one_le, by omega⟩, h2, h3⟩
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
    rw [hset]
    rfl
  simp only [hterm]
  constructor
  · intro h; exact h.comp tendsto_nat_floor_atTop
  · intro h
    refine (h.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp only [Function.comp_apply, Nat.floor_natCast]

/-! ### The corollary for presentations -/

/-- The set `{y : a y = α}` is recognized by an automaton that reads the least significant digit
first and has output invariant under high zero padding (§`b:automatic-structure`). -/
theorem exists_letter_automaton (p : AutPres) (α : ℂ) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (M : Automaton p.q S) (output : S → Bool),
      (∀ s, output (M.step ⟨0, by have := p.q_ge_two; omega⟩ s) = output s) ∧
      ∀ y, M.lsdOutput p.q_ge_two output y = true ↔ p.seq y = α := by
  obtain ⟨S, hS, hdec, M, o, -, hinv, hseq⟩ := autNormalForm_holds p
  refine ⟨S, hS, hdec, M, fun s => decide (o s = α), fun s => ?_, fun y => ?_⟩
  · have h : o (M.step ⟨0, by have := p.q_ge_two; omega⟩ s) = o s := hinv s
    simp only [h]
  · rw [← hseq y]
    simp only [Automaton.lsdOutput, decide_eq_true_eq]

/-- `cor:adm-densities` for the presentations of automatic sequences used in the library, with
complex output. -/
theorem autPres_power_densities (p : AutPres) (α : ℂ) {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c)
    (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    (∃ d : ℝ, HasLogDensity (fun n => p.seq n = α) d ∧
      HasLogDensity (fun ℓ => p.seq ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α) d ∧
      HasLogDensity (fun ℓ => p.seq
        ⌊scale * ((Nat.nth Nat.Prime (ℓ - 1) : ℕ) : ℝ) ^ c⌋₊ = α) d) ∧
    (∀ d : ℝ, HasDensity (fun ℓ => p.seq ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α) d ↔
      HasDensity (fun n => p.seq n = α) d) ∧
    (∀ d : ℝ, HasDensity (fun ℓ => p.seq
        ⌊scale * ((Nat.nth Nat.Prime (ℓ - 1) : ℕ) : ℝ) ^ c⌋₊ = α) d ↔
      HasDensity (fun n => p.seq n = α) d) := by
  have hq := p.q_ge_two
  obtain ⟨S, _, _, M, output, hzero, hout⟩ := exists_letter_automaton p α
  -- the three samplings
  have hγ : 0 < c⁻¹ := by positivity
  have hγ1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc.le
  have hsamp₁ := isRegularSampling_succ
  have hsamp₂ := integer_powers_regular hs hc hnot
  have hsamp₃ := prime_powers_regular hs hc hnot
  have hdef₁ := letterDefect_mean_zero_integers M hq output hzero true
  have hdef₂ := letterDefect_mean_zero_powers M hq output hzero true hs hc hnot
  have hdef₃ := letterDefect_mean_zero_prime_powers M hq output hzero true hs hc hnot
  have hval₂ : ∀ n : ℕ, powerValue scale c (fun n => 0 < n) n =
      ⌊scale * ((n + 1 : ℕ) : ℝ) ^ c⌋₊ := by
    intro n; rw [powerValue, nth_positive]
  have hval₃ : ∀ n : ℕ, powerValue scale c Nat.Prime n =
      ⌊scale * ((Nat.nth Nat.Prime (n + 1 - 1) : ℕ) : ℝ) ^ c⌋₊ := by
    intro n; rw [powerValue, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := exists_letter_log_density M hq output hzero true
    refine ⟨d, ?_, ?_, ?_⟩
    · rw [hasLogDensity_iff]
      have h := hd _ _ 1 hsamp₁ one_pos hdef₁
      simp only [hout] at h
      exact h
    · rw [hasLogDensity_iff]
      have h := hd _ _ _ hsamp₂ hγ hdef₂
      simp only [hout, hval₂] at h
      exact h
    · rw [hasLogDensity_iff]
      have h := hd _ _ _ hsamp₃ hγ hdef₃
      simp only [hout, hval₃] at h
      exact h
  all_goals
    intro d
    rw [hasDensity_iff, hasDensity_iff]
    have h1 := letter_density_iff M hq output hzero true hsamp₁ one_pos le_rfl hdef₁ d
  · have h2 := letter_density_iff M hq output hzero true hsamp₂ hγ hγ1 hdef₂ d
    simp only [hout, hval₂] at h1 h2
    exact h2.trans h1.symm
  · have h2 := letter_density_iff M hq output hzero true hsamp₃ hγ hγ1 hdef₃ d
    simp only [hout, hval₃] at h1 h2
    exact h2.trans h1.symm

/-! ### Automata reading the usual digits -/

/-- The library's digit list is the usual one. -/
theorem lsdDigits_map_val {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (lsdDigits hq n).map Fin.val = Nat.digits q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn), lsdDigits, dite_eq_right hn,
        List.map_cons, ih (n / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]

/-- Reading a word is a left fold. -/
theorem run_eq_foldl {q : ℕ} {S : Type*} (M : Automaton q S) (step : S → ℕ → S)
    (hstep : ∀ d s, M.step d s = step s d.val) (w : List (Fin q)) (s : S) :
    M.run w s = (w.map Fin.val).foldl step s := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => rw [M.run_cons, ih, List.map_cons, List.foldl_cons, hstep]

/-- The state reached after reading the digits from the most significant end is a left fold over
the reversed digit list. -/
theorem msdState_eq_foldl {q : ℕ} (hq : 2 ≤ q) {S : Type*} (M : Automaton q S) (step : S → ℕ → S)
    (hstep : ∀ d s, M.step d s = step s d.val) (n : ℕ) :
    M.msdState hq n = (Nat.digits q n).reverse.foldl step M.initial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [M.msdState_of_ne_zero hq hn, ih (n / q)
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)), hstep,
        Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn), List.reverse_cons, List.foldl_append]
      rfl

/-- For a sequence `a` given by an automaton on the usual digits and a letter `α`, the set
`{n : a n = α}` has a presentation of the kind used in the library. -/
theorem exists_autPres_letter_iff {A S : Type*} [Finite S] {q : ℕ} (hq : 2 ≤ q) (start : S)
    (step : S → ℕ → S) (out : S → A) (a : ℕ → A)
    (ha : (∀ n, a n = out ((Nat.digits q n).foldl step start)) ∨
      (∀ n, a n = out ((Nat.digits q n).reverse.foldl step start)))
    (α : A) : ∃ p : AutPres, ∀ n, p.seq n = 1 ↔ a n = α := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  -- transport to the states `Fin k`
  let step' : Fin k → ℕ → Fin k := fun s d => e (step (e.symm s) d)
  let machine : Automaton q (Fin k) := ⟨e start, fun d s => step' s d.val⟩
  let output : Fin k → ℂ := fun s => if out (e.symm s) = α then 1 else 0
  have hfold : ∀ (w : List ℕ) (s : S), w.foldl step' (e s) = e (w.foldl step s) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons d w ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      simp only [step', Equiv.symm_apply_apply]
  have houtput : ∀ s : S, output (e s) = 1 ↔ out s = α := by
    intro s
    simp only [output, Equiv.symm_apply_apply]
    split_ifs with h <;> simp [h]
  rcases ha with ha | ha
  · refine ⟨⟨q, hq, Fin k, machine, .lowFirst, output⟩, fun n => ?_⟩
    change output (machine.run (lsdDigits hq n) machine.initial) = 1 ↔ _
    rw [run_eq_foldl machine step' (fun _ _ => rfl), lsdDigits_map_val, ha n]
    change output ((Nat.digits q n).foldl step' (e start)) = 1 ↔ _
    rw [hfold, houtput]
  · refine ⟨⟨q, hq, Fin k, machine, .highFirst, output⟩, fun n => ?_⟩
    change output (machine.msdState hq n) = 1 ↔ _
    rw [msdState_eq_foldl hq machine step' (fun _ _ => rfl), ha n]
    change output ((Nat.digits q n).reverse.foldl step' (e start)) = 1 ↔ _
    rw [hfold, houtput]

/-- **Corollary `cor:adm-densities`, (i) to (iii).**
Let `a` be the output of a finite automaton (states `S`,
initial state `start`, transition `step`, output `out`) on the usual base-`q` digits of `n`, read
from the least significant or from the most significant end. Let `α` be a letter, `λ > 0`, `c > 1`
not an integer, and `p_ℓ = Nat.nth Nat.Prime (ℓ - 1)` the `ℓ`th prime. -/
theorem automatic_power_densities {A S : Type*} [Finite S] {q : ℕ} (hq : 2 ≤ q) (start : S)
    (step : S → ℕ → S) (out : S → A) (a : ℕ → A)
    (ha : (∀ n, a n = out ((Nat.digits q n).foldl step start)) ∨
      (∀ n, a n = out ((Nat.digits q n).reverse.foldl step start)))
    (α : A) {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    (∃ d : ℝ, HasLogDensity (fun n => a n = α) d ∧
      HasLogDensity (fun ℓ => a ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α) d ∧
      HasLogDensity (fun ℓ => a ⌊scale * ((Nat.nth Nat.Prime (ℓ - 1) : ℕ) : ℝ) ^ c⌋₊ = α) d) ∧
    (∀ d : ℝ, HasDensity (fun ℓ => a ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α) d ↔
      HasDensity (fun n => a n = α) d) ∧
    (∀ d : ℝ, HasDensity (fun ℓ => a ⌊scale * ((Nat.nth Nat.Prime (ℓ - 1) : ℕ) : ℝ) ^ c⌋₊ = α) d ↔
      HasDensity (fun n => a n = α) d) := by
  obtain ⟨p, hp⟩ := exists_autPres_letter_iff hq start step out a ha α
  have h := autPres_power_densities p 1 hs hc hnot
  simp only [hp] at h
  exact h

/-- **Corollary `cor:adm-densities`, (i) to (iii), spelled out.** The hypotheses are those of
`automatic_power_densities`. The four statements are (i), (ii), and (iii) in the two forms given
there: as a density with respect to `ℓ`, and as the limit of
`#{p ≤ x : a ⌊λ p ^ c⌋ = α} / π(x)`. -/
theorem automatic_power_densities_explicit {A S : Type*} [Finite S] {q : ℕ} (hq : 2 ≤ q)
    (start : S) (step : S → ℕ → S) (out : S → A) (a : ℕ → A)
    (ha : (∀ n, a n = out ((Nat.digits q n).foldl step start)) ∨
      (∀ n, a n = out ((Nat.digits q n).reverse.foldl step start)))
    (α : A) {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    (∃ d : ℝ,
      Tendsto (fun x : ℝ => (∑ n ∈ (Icc 1 ⌊x⌋₊).filter fun n : ℕ => a n = α,
        1 / (n : ℝ)) / Real.log x) atTop (𝓝 d) ∧
      Tendsto (fun x : ℝ => (∑ ℓ ∈ (Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α,
        1 / (ℓ : ℝ)) / Real.log x) atTop (𝓝 d) ∧
      Tendsto (fun x : ℝ => (∑ ℓ ∈ (Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ c⌋₊ = α,
        1 / (ℓ : ℝ)) / Real.log x) atTop (𝓝 d)) ∧
    (∀ d : ℝ,
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α).card : ℝ) / x) atTop (𝓝 d) ↔
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          a n = α).card : ℝ) / x) atTop (𝓝 d)) ∧
    (∀ d : ℝ,
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ c⌋₊ = α).card : ℝ) / x) atTop (𝓝 d) ↔
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          a n = α).card : ℝ) / x) atTop (𝓝 d)) ∧
    (∀ d : ℝ,
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun p : ℕ =>
          Nat.Prime p ∧ a ⌊scale * (p : ℝ) ^ c⌋₊ = α).card : ℝ) /
        Nat.primeCounting ⌊x⌋₊) atTop (𝓝 d) ↔
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          a n = α).card : ℝ) / x) atTop (𝓝 d)) := by
  obtain ⟨h1, h2, h3⟩ := automatic_power_densities hq start step out a ha α hs hc hnot
  refine ⟨h1, h2, h3, fun d => ?_⟩
  exact (hasDensity_prime_iff (fun p => a ⌊scale * (p : ℝ) ^ c⌋₊ = α) d).symm.trans (h3 d)

end GelfondSarnak.AutomaticOrbits.Densities
