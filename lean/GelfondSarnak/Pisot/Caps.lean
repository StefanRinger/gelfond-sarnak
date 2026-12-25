import GelfondSarnak.Pisot.Greedy
import GelfondSarnak.Automata.Algebra

/-!
# Caps, legal words and types (Appendix C, Sections `c:geometry` and `c:frames`)

Definitions for the machine part of the proof of Theorem `d:pisot-pair`.

* Caps (`c:geometry`): "A greedy word is read from high to low places. If the possible remaining
  fraction belongs to `[0, c)`, the next digit satisfies `0 ≤ j < βc` and the new cap is
  `c' = min(1, βc − j)`. The starting cap is `1`." (`capStep`, `LegalFrom`, `capAfter`,
  `caps`.) A word is legal when it occurs in this procedure (`Legal`).
* Types (`c:frames`): "The type of a low-first word is the subset of caps from which its
  reversal can be read. Initially the type is the full cap set, denoted `a₀`. The next type is
  the inverse image under the partial digit transition." (`typeOf`, `typeStep`, `fullType`.)
* The low-first machine (`c:frames`): "A low-first machine stores the transformation `L` of
  that state set and updates `L ← L ∘ δ_j`; evaluation at the added initial state gives its
  output." (`lowFirst`, state set `S → S`.)

Low-first words are lists read from the lowest place upwards; `w.reverse` is the corresponding
high-first word.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-- The cap after reading the digit `j` at cap `c`: `min(1, βc − j)`. -/
def capStep (β c : ℝ) (j : ℕ) : ℝ := min 1 (β * c - j)

/-- A high-first digit word is legal from the cap `c`: each digit `j` satisfies `j < βc` at the
current cap `c`, and the cap is updated by `capStep`. -/
def LegalFrom (β : ℝ) : ℝ → List ℕ → Prop
  | _, [] => True
  | c, j :: w => (j : ℝ) < β * c ∧ LegalFrom β (capStep β c j) w

/-- The cap after reading a high-first word. -/
def capAfter (β c : ℝ) (w : List ℕ) : ℝ := w.foldl (capStep β) c

/-- Paper, Appendix C, `c:geometry`: a high-first word is legal when it occurs in the greedy
procedure started at cap `1`. -/
def Legal (β : ℝ) (w : List ℕ) : Prop := LegalFrom β 1 w

/-- Paper, Appendix C, `c:geometry`: the reachable caps. -/
def caps (β : ℝ) : Set ℝ := {c | ∃ w : List ℕ, Legal β w ∧ capAfter β 1 w = c}

/-- Paper, Appendix C, `c:frames`: the type of a low-first word, the set of caps from which
its reversal (the high-first word) can be read. -/
def typeOf (β : ℝ) (w : List ℕ) : Set ℝ := {c | c ∈ caps β ∧ LegalFrom β c w.reverse}

/-- The full type `a₀`, the type of the empty word. -/
def fullType (β : ℝ) : Set ℝ := caps β

/-- The next type: inverse image of the type under the partial digit transition. -/
def typeStep (β : ℝ) (a : Set ℝ) (j : ℕ) : Set ℝ :=
  {c | c ∈ caps β ∧ (j : ℝ) < β * c ∧ capStep β c j ∈ a}

/-- A low-first word continues legally a word of type `a` when the resulting type is
nonempty. -/
def typeAfter (β : ℝ) (a : Set ℝ) (w : List ℕ) : Set ℝ := w.foldl (typeStep β) a

theorem typeOf_nil (β : ℝ) : typeOf β [] = fullType β := by
  ext c; simp [typeOf, fullType, LegalFrom]

/-- The low-first machine of a high-first machine (`c:frames`): its state is the composed
high-first transition map `L` of the digits read so far; reading the next higher digit `j` updates
`L ← L ∘ δ_j`. Evaluation at the high-first initial state gives the output. -/
def lowFirst {q : ℕ} {S : Type} (M : Automaton q S) : Automaton q (S → S) where
  initial := id
  step := fun j L => L ∘ M.step j

theorem lowFirst_run {q : ℕ} {S : Type} (M : Automaton q S) (w : List (Fin q))
    (L : S → S) (s : S) : (lowFirst M).run w L s = L (M.run w.reverse s) := by
  induction w generalizing L with
  | nil => rfl
  | cons j w ih =>
    rw [Automaton.run_cons, ih, List.reverse_cons, Automaton.run_append]
    rfl

end

end GelfondSarnak.Pisot
