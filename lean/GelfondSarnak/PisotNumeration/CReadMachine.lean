import GelfondSarnak.Pisot.Caps

/-!
# Reading conventions as machines (Appendix C, Section `c:frames`, part (a))

Paper, Appendix C, Section `c:frames`:

"We allow a finite automaton in either reading direction and any bounded complex output. It can
be represented low first with output invariant under further high zeros. [...] In the resulting
high-first presentation add an initial state ignoring leading zeros. A low-first machine stores
the transformation `L` of that state set and updates `L ← L ∘ δ_j`; evaluation at the added
initial state gives its output. Fixed products of machines are treated by the product state set."

This file is purely combinatorial (an arbitrary alphabet `Fin (q + 1)`, letter `0` the zero
digit). Words are *genuine high-first words*: the most significant letter first, without leading
zeros (`CReadNoLeadZero`).

* `creadOutput A o dir z w`: the output of the original machine `A` (any finite state set) with
  output `o`, reading the genuine word `w` in the direction `dir`; the optional value `z` is a
  prescribed value at zero (the empty word).
* `creadTrans A dir`: a high-first presentation of the original reading. Instead of the subset
  construction for the reversed language we use the transformation monoid: after a high-first
  prefix `p` the state is the transformation of the oriented reading of `p`
  (`creadTrans_run`); for a low-first original this is `Pisot.lowFirst A`.
* `creadSkip B`: the added initial state `none` ignoring leading zeros.
* `creadHigh A dir`, `creadHighOut A o z`: the high-first machine ignoring leading zeros
  (`cread_high_spec`).
* `creadLow A dir = lowFirst (creadHigh A dir)` with output `creadLowOut` (evaluation at the
  added initial state): the low-first machine, invariant under further high zeros
  (`cread_low_spec`).
* `creadPi`, `creadProdOut`: the product machine of a cylinder of width `h`, which runs the lower
  words separately in the low-first machine and then the common high word on the product state
  set (`creadProdOut_eq`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

/-- The reading direction of the original automaton. -/
inductive CReadDir
  | highFirst
  | lowFirst
  deriving DecidableEq

variable {q : ℕ}

/-- The word read by the original automaton, from the genuine high-first word. -/
def creadOriented : CReadDir → List (Fin (q + 1)) → List (Fin (q + 1))
  | .highFirst, w => w
  | .lowFirst, w => w.reverse

/-- A high-first word has no leading zero. -/
def CReadNoLeadZero (w : List (Fin (q + 1))) : Prop := ∀ d, w.head? = some d → d ≠ 0

section Output

variable {S : Type}

/-- Paper, `c:frames`: the output of a finite automaton `A` with output `o`, reading the
genuine word `w` (leading zeros deleted) in the direction `dir`, with an optional prescribed
value `z` at zero (the empty word). -/
def creadOutput (A : Automaton (q + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ)
    (w : List (Fin (q + 1))) : ℂ :=
  if w = [] then z.getD (o A.initial) else o (A.run (creadOriented dir w) A.initial)

/-- The high-first transformation presentation of the oriented reading. -/
def creadTrans (A : Automaton (q + 1) S) : CReadDir → Automaton (q + 1) (S → S)
  | .highFirst => ⟨id, fun d T => A.step d ∘ T⟩
  | .lowFirst => lowFirst A

theorem cread_run_high (A : Automaton (q + 1) S) (w : List (Fin (q + 1))) (T : S → S) :
    (creadTrans A .highFirst).run w T = A.run w ∘ T := by
  induction w generalizing T with
  | nil => rfl
  | cons d w ih =>
    rw [Automaton.run_cons, ih]
    funext s
    rfl

/-- After a high-first prefix the presentation holds the transformation of the oriented
reading of that prefix. -/
theorem creadTrans_run (A : Automaton (q + 1) S) (dir : CReadDir) (w : List (Fin (q + 1))) :
    (creadTrans A dir).run w (creadTrans A dir).initial = A.run (creadOriented dir w) := by
  cases dir with
  | highFirst => exact cread_run_high A w id
  | lowFirst =>
    funext s
    exact lowFirst_run A w id s

end Output

section Skip

variable {T : Type}

/-- The added initial state `none`, which ignores leading zeros. -/
def creadSkip (B : Automaton (q + 1) T) : Automaton (q + 1) (Option T) where
  initial := none
  step d s := match s with
    | none => if d = 0 then none else some (B.step d B.initial)
    | some t => some (B.step d t)

theorem creadSkip_run_some (B : Automaton (q + 1) T) (w : List (Fin (q + 1))) (t : T) :
    (creadSkip B).run w (some t) = some (B.run w t) := by
  induction w generalizing t with
  | nil => rfl
  | cons d w ih => exact ih (B.step d t)

theorem creadSkip_run_zeros (B : Automaton (q + 1) T) (n : ℕ) :
    (creadSkip B).run (List.replicate n 0) none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Automaton.run_cons]
    simpa [creadSkip] using ih

/-- On a padded genuine word the skipping machine is in `none` exactly for the empty word, and
otherwise in the state of `B` after the genuine word. -/
theorem creadSkip_run_pad (B : Automaton (q + 1) T) {w : List (Fin (q + 1))}
    (hw : CReadNoLeadZero w) (n : ℕ) :
    (creadSkip B).run (List.replicate n 0 ++ w) (creadSkip B).initial =
      if w = [] then none else some (B.run w B.initial) := by
  rw [Automaton.run_append]
  change (creadSkip B).run w ((creadSkip B).run (List.replicate n 0) none) = _
  rw [creadSkip_run_zeros]
  cases w with
  | nil => rfl
  | cons d w =>
    have hd : d ≠ 0 := hw d rfl
    rw [Automaton.run_cons]
    change (creadSkip B).run w (if d = 0 then none else some (B.step d B.initial)) = _
    simp only [hd, reduceCtorEq, ↓reduceIte, creadSkip_run_some]
    rfl

end Skip

section Machines

variable {S : Type}

/-- Paper, `c:frames`: the high-first machine ignoring leading zeros. -/
def creadHigh (A : Automaton (q + 1) S) (dir : CReadDir) : Automaton (q + 1) (Option (S → S)) :=
  creadSkip (creadTrans A dir)

/-- Its output: the prescribed value (or the output of the initial state) at the added initial
state, and the output of the transformed initial state otherwise. -/
def creadHighOut (A : Automaton (q + 1) S) (o : S → ℂ) (z : Option ℂ) : Option (S → S) → ℂ
  | none => z.getD (o A.initial)
  | some T => o (T A.initial)

/-- Paper, `c:frames`: the high-first machine ignoring leading zeros has the output of the
original reading convention on every padded genuine word. -/
theorem cread_high_spec (A : Automaton (q + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ)
    {w : List (Fin (q + 1))} (hw : CReadNoLeadZero w) (n : ℕ) :
    creadHighOut A o z ((creadHigh A dir).run (List.replicate n 0 ++ w) (creadHigh A dir).initial)
      = creadOutput A o dir z w := by
  unfold creadHigh
  rw [creadSkip_run_pad _ hw n]
  unfold creadOutput
  by_cases h : w = []
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte, creadTrans_run]; rfl

/-- Paper, `c:frames`: the low-first machine (transformations of the high-first state set). -/
def creadLow (A : Automaton (q + 1) S) (dir : CReadDir) :
    Automaton (q + 1) (Option (S → S) → Option (S → S)) :=
  lowFirst (creadHigh A dir)

/-- Its output: evaluation at the added initial state. -/
def creadLowOut (A : Automaton (q + 1) S) (o : S → ℂ) (z : Option ℂ)
    (L : Option (S → S) → Option (S → S)) : ℂ :=
  creadHighOut A o z (L none)

/-- Paper, `c:frames`: the low-first machine reads the reversed genuine word followed by any
number of high zeros and has the output of the original reading convention. -/
theorem cread_low_spec (A : Automaton (q + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ)
    {w : List (Fin (q + 1))} (hw : CReadNoLeadZero w) (n : ℕ) :
    creadLowOut A o z ((creadLow A dir).run (w.reverse ++ List.replicate n 0)
      (creadLow A dir).initial) = creadOutput A o dir z w := by
  unfold creadLowOut creadLow
  rw [lowFirst_run]
  have : (w.reverse ++ List.replicate n 0).reverse = List.replicate n 0 ++ w := by
    simp
  rw [this]
  exact cread_high_spec A o dir z hw n

end Machines

section Product

variable {T : Type}

/-- The product machine on `h` copies of the state set (componentwise transitions). -/
def creadPi (h : ℕ) (B : Automaton (q + 1) T) : Automaton (q + 1) (Fin h → T) where
  initial := fun _ => B.initial
  step d t := fun j => B.step d (t j)

theorem creadPi_run {h : ℕ} (B : Automaton (q + 1) T) (w : List (Fin (q + 1)))
    (t : Fin h → T) : (creadPi h B).run w t = fun j => B.run w (t j) := by
  induction w generalizing t with
  | nil => rfl
  | cons d w ih => exact ih _

variable {S : Type}

/-- Paper, `c:frames` and `c:terminal`: the product machine of a cylinder of width `h` with
readout `Φ` and letter output `o`. The lower words `lw j` (high first) are run separately in the
low-first machine `lowFirst M` from the identity; then the common upper word `up` (high first) is
read low first on the product state set; finally each component is evaluated at the initial
state of `M`, the outputs `o` are taken, and the cylinder `Φ` is applied. -/
def creadProdOut {h : ℕ} (M : Automaton (q + 1) S) (o : S → ℂ) (Φ : (Fin h → ℂ) → ℂ)
    (lw : Fin h → List (Fin (q + 1))) (up : List (Fin (q + 1))) : ℂ :=
  Φ fun j => o ((creadPi h (lowFirst M)).run up.reverse
    (fun i => (lowFirst M).run (lw i).reverse id) j M.initial)

/-- The product machine computes the high-first readings of the concatenated words
`up ++ lw j`. -/
theorem creadProdOut_eq {h : ℕ} (M : Automaton (q + 1) S) (o : S → ℂ) (Φ : (Fin h → ℂ) → ℂ)
    (lw : Fin h → List (Fin (q + 1))) (up : List (Fin (q + 1))) :
    creadProdOut M o Φ lw up = Φ fun j => o (M.run (up ++ lw j) M.initial) := by
  unfold creadProdOut
  congr 1
  funext j
  rw [creadPi_run]
  simp only []
  rw [lowFirst_run, lowFirst_run, List.reverse_reverse, List.reverse_reverse,
    Automaton.run_append]
  rfl

end Product

end GelfondSarnak.PisotNumeration
