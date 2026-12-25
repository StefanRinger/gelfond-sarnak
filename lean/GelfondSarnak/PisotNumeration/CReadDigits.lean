import GelfondSarnak.PisotNumeration.CReadMachine
import GelfondSarnak.PisotNumeration.Interface
import GelfondSarnak.Pisot.Tables

/-!
# Reading conventions on the greedy digits of `v/c` (Section `c:frames`)

Paper, Appendix C, Section `c:frames`, and the start of the proof of Theorem
`c:finite-state-orbit`: "A reversed reading and all zero conventions were converted to low-to-high
finite states in Section `c:frames`."

* `creadWord β x`: the genuine high-first word of the nonnegative greedy digits of `x`, i.e. the
  digits `digitAt β x i` at the places `topPlace β x − 1, …, 0` (the convention of
  `PisotNumeration.posDigitSum`, `creadWord_sum`). It has no leading zero (`creadWord_noLeadZero`), and every
  padded greedy word `greedyDigitsAt β x K` is it with high zeros in front (`cread_greedy_pad`).
* `creadSeq β c A o dir z v`: the output of an arbitrary finite automaton `A` (output `o`),
  reading the genuine greedy digits of `v/c` in the direction `dir`, with leading zeros deleted
  and an optional prescribed value `z` at zero (the empty word).
* `cread_frames`: this sequence is the output of the high-first machine `creadHigh A dir`
  ignoring leading zeros on every padded greedy word (the hypothesis form used by
  `Pisot.cyl_eq_finalTable` and), and of the low-first machine
  `creadLow A dir = lowFirst (creadHigh A dir)` on every reversed padded word.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ}

/-- The genuine high-first word of the nonnegative greedy digits of `x`: the digits at the
places `topPlace β x − 1, …, 0`. -/
def creadWord (β x : ℝ) : List ℕ := lowerDigits β x (topPlace β x)

/-- The positive digit sum of `PisotNumeration.Interface` is the sum of the genuine word. -/
theorem creadWord_sum (β x : ℝ) : (creadWord β x).sum = posDigitSum β x := by
  have hl : ∀ (f : ℕ → ℕ) (n : ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro f n; simp [Finset.sum, Finset.range_val, Multiset.range]
  unfold creadWord lowerDigits posDigitSum
  rw [hl]
  exact Finset.sum_range_reflect (fun i => digitAt β x i) (topPlace β x)

theorem cread_topPlace_le {x : ℝ} {K : ℕ} (hK : x < β ^ (K + 1)) : topPlace β x ≤ K + 1 :=
  Nat.sInf_le hK

/-- Above the leading place the digit word consists of zeros. -/
theorem cread_digitsFromTo_zero (hβ : 1 < β) {x : ℝ} {K T : ℕ} (hT : topPlace β x ≤ T) :
    digitsFromTo β x K T = List.replicate (K + 1 - T) 0 := by
  unfold digitsFromTo
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  have := List.mem_range.mp hj
  exact digitAt_eq_zero hβ (by omega)

/-- Every padded greedy word is the genuine word with high zeros in front. -/
theorem cread_greedy_pad (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1)) :
    greedyDigitsAt β x K = List.replicate (K + 1 - topPlace β x) 0 ++ creadWord β x := by
  rw [greedyDigitsAt_split (L := topPlace β x) hβ hx (cread_topPlace_le hK) hK,
    cread_digitsFromTo_zero hβ le_rfl]
  rfl

theorem cread_toLetters_replicate (β : ℝ) (n : ℕ) :
    toLetters β (List.replicate n 0) = List.replicate n 0 := by
  unfold toLetters
  rw [List.map_replicate]
  congr 1

theorem cread_toLetters_append (β : ℝ) (l₁ l₂ : List ℕ) :
    toLetters β (l₁ ++ l₂) = toLetters β l₁ ++ toLetters β l₂ := List.map_append

/-- The genuine word has no leading zero (the leading digit is positive). -/
theorem creadWord_noLeadZero (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) :
    CReadNoLeadZero (toLetters β (creadWord β x)) := by
  intro d hd
  unfold toLetters creadWord lowerDigits at hd
  rcases ht : topPlace β x with _ | n
  · rw [ht] at hd; simp at hd
  · rw [ht, List.range_succ_eq_map] at hd
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hd
    subst hd
    have hpos := digitAt_pos hβ hx (i := n) (by omega)
    have hq : 1 ≤ ⌊β⌋₊ := Nat.le_floor (by simpa using hβ.le)
    intro h0
    have := congrArg Fin.val h0
    simp only [digitLetter, Fin.val_zero] at this
    rw [show n + 1 - 1 - 0 = n by omega] at this
    omega

/-- For `0 < c ≤ 1` the genuine word of `v/c` is empty exactly for `v = 0`. -/
theorem creadWord_eq_nil_iff (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (v : ℕ) :
    creadWord β ((v : ℝ) / c) = [] ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    have hv1 : (1 : ℝ) ≤ (v : ℝ) / c := by
      rw [le_div_iff₀ hc]
      have : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
      linarith
    have htop : topPlace β ((v : ℝ) / c) ≠ 0 := by
      intro h0
      have := lt_pow_topPlace hβ ((v : ℝ) / c)
      rw [h0, pow_zero] at this
      linarith
    have hlen := congrArg List.length h
    simp [creadWord, lowerDigits] at hlen
    exact htop hlen
  · rintro rfl
    have h0 : topPlace β 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      simp
    simp [creadWord, lowerDigits, h0]

section Frames

variable {S : Type}

/-- Paper, `c:finite-state-orbit`: the output `a(v)` of a finite automaton `A` with output
`o`, reading the genuine nonnegative greedy digits of `v/c` (leading zeros deleted) in the
direction `dir`, with the optional prescribed value `z` at zero (the empty word). -/
def creadSeq (β c : ℝ) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) (v : ℕ) : ℂ :=
  creadOutput A o dir z (toLetters β (creadWord β ((v : ℝ) / c)))

/-- For `0 < c ≤ 1` a value prescribed at the input `v = 0` is the value at the empty word. -/
theorem creadSeq_zero_input (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir) (z₀ : ℂ) (v : ℕ) :
    (if v = 0 then z₀ else creadSeq β c A o dir none v) = creadSeq β c A o dir (some z₀) v := by
  unfold creadSeq creadOutput
  have h := creadWord_eq_nil_iff hβ hc hc1 v
  by_cases hv : v = 0
  · have hn : toLetters β (creadWord β ((v : ℝ) / c)) = [] := by
      rw [h.mpr hv]; rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv), ite_eq_left_of_eq_true _ _ (eq_true hn)]
    rfl
  · have hn : toLetters β (creadWord β ((v : ℝ) / c)) ≠ [] := by
      intro hn
      exact hv (h.mp (List.map_eq_nil_iff.mp hn))
    simp [hv, hn]

/-- Paper, `c:frames` (a), on a single input: the original reading of the genuine word of `x`
equals the high-first machine ignoring leading zeros on every padded greedy word of `x`, and the
low-first machine on its reversal. -/
theorem cread_frames_word (hβ : 1 < β) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1)) :
    creadOutput A o dir z (toLetters β (creadWord β x)) =
        creadHighOut A o z ((creadHigh A dir).run (toLetters β (greedyDigitsAt β x K))
          (creadHigh A dir).initial) ∧
      creadOutput A o dir z (toLetters β (creadWord β x)) =
        creadLowOut A o z ((creadLow A dir).run (toLetters β (greedyDigitsAt β x K)).reverse
          (creadLow A dir).initial) := by
  have hw := creadWord_noLeadZero hβ hx
  rw [cread_greedy_pad hβ hx hK, cread_toLetters_append, cread_toLetters_replicate]
  refine ⟨(cread_high_spec A o dir z hw _).symm, ?_⟩
  rw [List.reverse_append, List.reverse_replicate]
  exact (cread_low_spec A o dir z hw _).symm

/-- Paper, `c:frames` (a), and the first step of the proof of `c:finite-state-orbit`: a finite
automaton reading the genuine greedy digits of `v/c` in either direction, with leading zeros
deleted and an optional prescribed value at zero, has the output of the high-first machine
`creadHigh A dir` ignoring leading zeros on every padded greedy word of `v/c`, and of the
low-first machine `creadLow A dir = lowFirst (creadHigh A dir)` (output: evaluation at the added
initial state) on every reversed padded greedy word. -/
theorem cread_frames (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (A : Automaton (⌊β⌋₊ + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ) (u K : ℕ) (hK : (u : ℝ) / c < β ^ (K + 1)) :
    creadSeq β c A o dir z u =
        creadHighOut A o z ((creadHigh A dir).run
          (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)) (creadHigh A dir).initial) ∧
      creadSeq β c A o dir z u =
        creadLowOut A o z ((creadLow A dir).run
          (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)).reverse (creadLow A dir).initial) :=
  cread_frames_word hβ A o dir z (div_nonneg (Nat.cast_nonneg _) hc.le) hK

/-- Paper, `c:frames` (a), existence form: every such reading convention is the output of a
high-first finite automaton (on the digit alphabet) that reads padded greedy words, i.e. ignores
leading zeros, and then of its low-first machine `Pisot.lowFirst`, evaluated at the initial
state. -/
theorem cread_frames_exists [Fintype S] [DecidableEq S] (hβ : 1 < β) {c : ℝ} (hc : 0 < c)
    (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ) :
    ∃ (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (M : Automaton (⌊β⌋₊ + 1) S')
      (o' : S' → ℂ),
      (∀ u K : ℕ, (u : ℝ) / c < β ^ (K + 1) →
        creadSeq β c A o dir z u =
          o' (M.run (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)) M.initial)) ∧
      (∀ u K : ℕ, (u : ℝ) / c < β ^ (K + 1) →
        creadSeq β c A o dir z u =
          o' ((lowFirst M).run (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)).reverse
            (lowFirst M).initial M.initial)) := by
  refine ⟨Option (S → S), inferInstance, inferInstance, creadHigh A dir, creadHighOut A o z,
    fun u K hK => (cread_frames hβ hc A o dir z u K hK).1, fun u K hK => ?_⟩
  rw [(cread_frames hβ hc A o dir z u K hK).1]
  change _ = creadHighOut A o z ((lowFirst (creadHigh A dir)).run _ id (creadHigh A dir).initial)
  rw [lowFirst_run, List.reverse_reverse]
  rfl

end Frames

end

end GelfondSarnak.PisotNumeration
