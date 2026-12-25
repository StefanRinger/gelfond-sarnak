import GelfondSarnak.PisotNumeration.CQuadNeg
import GelfondSarnak.PisotNumeration.CReadDigits

/-!
# The complete finite quadratic-unit expansion and its reading

Paper, Main Theorem `master:C` (ii), (iii) (`sections/pisot.tex`): "a fixed finite-state
output, read in either direction, [...] on a complete finite quadratic-unit expansion. [...]
High zero padding is suppressed, and a value at zero may be prescribed." Appendix `pisot.tex`,
Section `c:quadratic-units` and the paragraph "Quadratic units" of the proof of Theorem
`c:full-automata`.

For a quadratic unit `β` (`CQuadData`, either norm) every integer `v ≥ 0` has a finite two-sided
greedy expansion `v = ∑_{i ∈ ℤ} e_i(v) β^i` (Lemma `c:quadratic-finiteness`, `cquad_finite`);
`e_l(v) = cqDig β v l`. Its *complete word* is
`e_{t−1} ⋯ e_0 . e_{−1} ⋯ e_{−j}`,
from the leading place `t − 1` (`t = topPlace β v`, the genuine word `creadWord β v`, so high
zeros are suppressed) through the lowest nonzero negative digit `e_{−j}` (`j = cxqudDepth q v`,
the terminal depth; bottom zeros are suppressed, the entry state is `0`).

* The alphabet `Fin (2(⌊β⌋ + 1) + 1)` carries the sign of the index and a radix marker:
  `cxqudPosL d` is the digit `d` at a place `i ≥ 0`, `cxqudNegL d` the digit `d` at a place
  `i < 0`, and `cxqudRadix` the radix point.
* `cxqudWord q v`: the complete word (high first), with the radix marker between `e_0` and
  `e_{−1}`.
* `cxqudSeq q A o dir z v`: the output `a(v)` of an arbitrary automaton `A` with output `o`
  reading the complete word of `v` in the direction `dir`, with the optional prescribed value
  `z` at `v = 0`.
* `cxqud_emit_form`: the padded negative word `e_{−1}, …, e_{−H}`, emitted from low to high,
  is the reversed complete negative word behind `H − j` zeros (used by the transducers).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

/-! ### The full-word alphabet -/

section Alphabet

variable {n : ℕ}

/-- The letter of the digit `d` at a place `i ≥ 0`. -/
def cxqudPosL (d : Fin (n + 1)) : Fin (2 * (n + 1) + 1) := ⟨d, by have := d.isLt; omega⟩

/-- The letter of the digit `d` at a place `i < 0`. -/
def cxqudNegL (d : Fin (n + 1)) : Fin (2 * (n + 1) + 1) := ⟨n + 1 + d, by have := d.isLt; omega⟩

/-- The radix marker. -/
def cxqudRadix : Fin (2 * (n + 1) + 1) := ⟨2 * (n + 1), by omega⟩

end Alphabet

/-! ### The negative word -/

namespace CQuadData

variable (q : CQuadData)

/-- The negative digit `e_{−(i+1)}(v)`. -/
def cxqudNegDig (v : ℕ) (i : ℕ) : ℕ := cqDig q.β v (-((i : ℤ) + 1))

/-- Lemma `c:quadratic-finiteness`: only finitely many negative digits are nonzero. -/
theorem cxqud_negDig_eventually (v : ℕ) : ∃ j : ℕ, ∀ i, j ≤ i → q.cxqudNegDig v i = 0 := by
  obtain ⟨m, hm⟩ := q.cquad_finite v
  exact ⟨m, fun i hi => q.cq_dig_zero_of_rem (hm _ (by omega))⟩

open Classical in
/-- Paper: c:quadratic-reflection (terminal depth). The terminal depth `j(v)`: the least `j`
with `e_{−i}(v) = 0` for all `i > j`. -/
def cxqudDepth (v : ℕ) : ℕ := Nat.find (q.cxqud_negDig_eventually v)

/-- The complete negative word `e_{−1}, …, e_{−j(v)}` (high first). -/
def cxqudNegWord (v : ℕ) : List ℕ := (List.range (q.cxqudDepth v)).map (q.cxqudNegDig v)

theorem cxqudDepth_spec (v : ℕ) {i : ℕ} (hi : q.cxqudDepth v ≤ i) : q.cxqudNegDig v i = 0 := by
  classical
  exact Nat.find_spec (q.cxqud_negDig_eventually v) i (by unfold cxqudDepth at hi; convert hi)

theorem cxqudDepth_le (v : ℕ) {H : ℕ} (hH : ∀ i, H ≤ i → q.cxqudNegDig v i = 0) :
    q.cxqudDepth v ≤ H := by
  classical
  unfold cxqudDepth
  convert Nat.find_min' (q.cxqud_negDig_eventually v) hH

/-- The lowest digit of the complete negative word is nonzero. -/
theorem cxqudDepth_last (v : ℕ) {j : ℕ} (hj : q.cxqudDepth v = j + 1) : q.cxqudNegDig v j ≠ 0 := by
  intro h0
  have hle := q.cxqudDepth_le v (H := j) (fun i hi => by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact h0
    · exact q.cxqudDepth_spec v (by omega))
  omega

theorem cxqudNegDig_le (v i : ℕ) : q.cxqudNegDig v i ≤ ⌊q.β⌋₊ :=
  cqDig_le q.one_lt (Nat.cast_nonneg v) _

end CQuadData

/-! ### The complete word and the read sequence -/

/-- Paper: master:C (ii), "a complete finite quadratic-unit expansion". The complete word of
`v`: the positive digits `e_{t−1} ⋯ e_0` (high zeros suppressed), the radix marker, and the
negative digits `e_{−1} ⋯ e_{−j(v)}` (bottom zeros suppressed); every letter carries the sign of
its index. -/
def cxqudWord (q : CQuadData) (v : ℕ) : List (Fin (2 * (⌊q.β⌋₊ + 1) + 1)) :=
  (toLetters q.β (creadWord q.β v)).map cxqudPosL ++ [cxqudRadix] ++
    (toLetters q.β (q.cxqudNegWord v)).map cxqudNegL

/-- Paper: master:C (ii) and c:full-automata ("Quadratic units"). The output `a(v)` of a
finite automaton `A` with output `o`, reading the complete finite quadratic-unit expansion of `v`
(`cxqudWord`) in the direction `dir`, with the optional prescribed value `z` at `v = 0`. -/
def cxqudSeq (q : CQuadData) {S : Type} (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) (v : ℕ) : ℂ :=
  if v = 0 then z.getD (o (A.run (creadOriented dir (cxqudWord q 0)) A.initial))
  else o (A.run (creadOriented dir (cxqudWord q v)) A.initial)

/-! ### List lemmas for the emitted negative word -/

theorem cxqud_map_range_rev {α : Type} (f : ℕ → α) (H : ℕ) :
    (List.range H).map (fun j => f (H - 1 - j)) = ((List.range H).map f).reverse := by
  induction H generalizing f with
  | zero => rfl
  | succ H ih =>
    conv_lhs => rw [List.range_succ, List.map_append, List.map_singleton]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.map_map]
    have e : (List.range H).map (fun j => f (H + 1 - 1 - j)) =
        (List.range H).map (fun j => (f ∘ Nat.succ) (H - 1 - j)) := by
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.1 hj
      simp only [Function.comp]
      congr 1
      omega
    rw [e, ih]
    simp

namespace CQuadData

variable (q : CQuadData)

/-- The complete negative word as letters has no zero at its low end: its reversal has no
leading zero. -/
theorem cxqud_negWord_noLeadZero (v : ℕ) :
    CReadNoLeadZero (toLetters q.β (q.cxqudNegWord v)).reverse := by
  intro d hd
  unfold toLetters cxqudNegWord at hd
  rcases hj : q.cxqudDepth v with _ | j
  · rw [hj] at hd; simp at hd
  · rw [hj, List.range_succ] at hd
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.head?_cons, Option.some.injEq] at hd
    subst hd
    have hne := q.cxqudDepth_last v hj
    have hle := q.cxqudNegDig_le v j
    intro h0
    have := congrArg Fin.val h0
    rw [digitLetter_val hle] at this
    exact hne this

/-- The negative digits `e_{−H}, …, e_{−1}`, emitted from low to high, are `H − j(v)` zeros
followed by the reversed complete negative word, provided `e_{−i} = 0` for `i > H`. -/
theorem cxqud_emit_form (v H : ℕ) (hH : ∀ i, H ≤ i → q.cxqudNegDig v i = 0) :
    (List.range H).map (fun j => digitLetter ⌊q.β⌋₊ (q.cxqudNegDig v (H - 1 - j))) =
      List.replicate (H - q.cxqudDepth v) 0 ++ (toLetters q.β (q.cxqudNegWord v)).reverse := by
  have hle := q.cxqudDepth_le v hH
  rw [cxqud_map_range_rev (fun i => digitLetter ⌊q.β⌋₊ (q.cxqudNegDig v i)) H]
  have hsplit : H = q.cxqudDepth v + (H - q.cxqudDepth v) := by omega
  rw [hsplit, List.range_add, List.map_append, List.reverse_append, List.map_map]
  have hz : (List.range (H - q.cxqudDepth v)).map
      ((fun i => digitLetter ⌊q.β⌋₊ (q.cxqudNegDig v i)) ∘ fun x => q.cxqudDepth v + x) =
      List.replicate (H - q.cxqudDepth v) 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    simp only [Function.comp]
    rw [q.cxqudDepth_spec v (by omega)]
    rfl
  rw [hz, List.reverse_replicate, show q.cxqudDepth v + (H - q.cxqudDepth v) -
    q.cxqudDepth v = H - q.cxqudDepth v by omega]
  congr 2
  unfold toLetters cxqudNegWord
  rw [List.map_map]
  rfl

end CQuadData

end GelfondSarnak.PisotNumeration
