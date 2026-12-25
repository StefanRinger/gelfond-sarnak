import GelfondSarnak.PisotNumeration.CXQudDefs

/-!
# The full-word reader driven by a transducer on genuine digits

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quadratic units":
"Store the first list's finite-state transformation by appending and the reversed second list's
transformation by prepending. Finally insert the radix transition and compose. A finite flag
ignores initial negative-bottom zeros until the first nonzero emission; the leading-zero flag
ignores high padding." Section `c:frames` for the transformation monoid.

Throughout, `A` is an automaton on the full-word alphabet `Fin (2(n + 1) + 1)` and `dir` its
reading direction.

* `cxqudTau A dir w = A.run (oriented w)` and the product `cxqudMul dir`, with
  `cxqudTau_append`: the transformation of a concatenation is the product.
* `cxqudPosAcc`, `cxqudNegAcc`: the appending and prepending accumulators on digit letters.
* A transducer (Mealy machine) on digit letters is an automaton `M` with an emission `em`;
  `cxqudMOut M em w s` is its emitted word.
* `cxqudB A dir M em`: the automaton on genuine digits running `M`, the positive accumulator
  behind the leading-zero flag on the input and the negative accumulator behind the bottom-zero
  flag on the emissions; `cxqudB_spec`: its output `cxqudBOut` is the output of `A` on the full
  word.
* `cxqudPar B`: two copies of `B`, one started after a padding zero, selected by the parity of
  the input length (`cxqudPar_spec`), to pad the input to even length.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

/-! ### The transformation monoid of the oriented reading -/

section Monoid

variable {Q : ℕ} {S : Type}

/-- The transformation of the oriented reading of `w`. -/
def cxqudTau (A : Automaton (Q + 1) S) (dir : CReadDir) (w : List (Fin (Q + 1))) : S → S :=
  A.run (creadOriented dir w)

/-- The product of transformations in the order of the oriented reading. -/
def cxqudMul : CReadDir → (S → S) → (S → S) → S → S
  | .highFirst, f, g => g ∘ f
  | .lowFirst, f, g => f ∘ g

theorem cxqudMul_assoc (dir : CReadDir) (f g k : S → S) :
    cxqudMul dir (cxqudMul dir f g) k = cxqudMul dir f (cxqudMul dir g k) := by
  cases dir <;> rfl

theorem cxqudMul_id_left (dir : CReadDir) (f : S → S) : cxqudMul dir id f = f := by
  cases dir <;> rfl

theorem cxqudMul_id_right (dir : CReadDir) (f : S → S) : cxqudMul dir f id = f := by
  cases dir <;> rfl

theorem cxqudTau_nil (A : Automaton (Q + 1) S) (dir : CReadDir) : cxqudTau A dir [] = id := by
  cases dir <;> rfl

theorem cxqudTau_append (A : Automaton (Q + 1) S) (dir : CReadDir) (x y : List (Fin (Q + 1))) :
    cxqudTau A dir (x ++ y) = cxqudMul dir (cxqudTau A dir x) (cxqudTau A dir y) := by
  cases dir with
  | highFirst => funext s; exact A.run_append x y s
  | lowFirst =>
    funext s
    show A.run (x ++ y).reverse s = A.run x.reverse (A.run y.reverse s)
    rw [List.reverse_append, A.run_append]

end Monoid

/-! ### The two accumulators -/

section Acc

variable {n : ℕ} {S : Type} (A : Automaton (2 * (n + 1) + 1) S) (dir : CReadDir)

/-- The positive accumulator: appends the transformation of each positive letter. -/
def cxqudPosAcc : Automaton (n + 1) (S → S) where
  initial := id
  step d P := cxqudMul dir P (cxqudTau A dir [cxqudPosL d])

/-- The negative accumulator: prepends the transformation of each negative letter. -/
def cxqudNegAcc : Automaton (n + 1) (S → S) where
  initial := id
  step e N := cxqudMul dir (cxqudTau A dir [cxqudNegL e]) N

theorem cxqudPosAcc_run (w : List (Fin (n + 1))) (P : S → S) :
    (cxqudPosAcc A dir).run w P = cxqudMul dir P (cxqudTau A dir (w.map cxqudPosL)) := by
  induction w generalizing P with
  | nil => rw [List.map_nil, cxqudTau_nil, cxqudMul_id_right]; rfl
  | cons d w ih =>
    rw [Automaton.run_cons, ih]
    show cxqudMul dir (cxqudMul dir P (cxqudTau A dir [cxqudPosL d])) _ = _
    rw [cxqudMul_assoc, ← cxqudTau_append]
    rfl

theorem cxqudNegAcc_run (w : List (Fin (n + 1))) (N : S → S) :
    (cxqudNegAcc A dir).run w N =
      cxqudMul dir (cxqudTau A dir (w.reverse.map cxqudNegL)) N := by
  induction w generalizing N with
  | nil => rw [List.reverse_nil, List.map_nil, cxqudTau_nil, cxqudMul_id_left]; rfl
  | cons e w ih =>
    rw [Automaton.run_cons, ih]
    show cxqudMul dir _ (cxqudMul dir (cxqudTau A dir [cxqudNegL e]) N) = _
    rw [← cxqudMul_assoc, ← cxqudTau_append, List.reverse_cons, List.map_append]
    rfl

/-- Behind the leading-zero flag, the positive accumulator holds the transformation of the
genuine word. -/
theorem cxqud_posAcc_skip {w : List (Fin (n + 1))} (hw : CReadNoLeadZero w) (m : ℕ) :
    ((creadSkip (cxqudPosAcc A dir)).run (List.replicate m 0 ++ w) none).getD id =
      cxqudTau A dir (w.map cxqudPosL) := by
  have h := creadSkip_run_pad (cxqudPosAcc A dir) hw m
  change (creadSkip (cxqudPosAcc A dir)).run (List.replicate m 0 ++ w) none = _ at h
  rw [h]
  by_cases hw0 : w = []
  · subst hw0; simp only [↓reduceIte, List.map_nil, cxqudTau_nil]; rfl
  · simp only [hw0, ↓reduceIte, Option.getD_some, cxqudPosAcc_run]
    exact cxqudMul_id_left dir _

/-- Behind the bottom-zero flag, the negative accumulator holds the transformation of the
complete negative word, emitted from low to high. -/
theorem cxqud_negAcc_skip {w : List (Fin (n + 1))} (hw : CReadNoLeadZero w.reverse) (m : ℕ) :
    ((creadSkip (cxqudNegAcc A dir)).run (List.replicate m 0 ++ w.reverse) none).getD id =
      cxqudTau A dir (w.map cxqudNegL) := by
  have h := creadSkip_run_pad (cxqudNegAcc A dir) hw m
  change (creadSkip (cxqudNegAcc A dir)).run (List.replicate m 0 ++ w.reverse) none = _ at h
  rw [h]
  by_cases hw0 : w.reverse = []
  · simp only [List.reverse_eq_nil_iff.1 hw0, List.map_nil, cxqudTau_nil]; rfl
  · simp only [hw0, ↓reduceIte, Option.getD_some, cxqudNegAcc_run, List.reverse_reverse]
    exact cxqudMul_id_right dir _

end Acc

/-! ### Transducers and the full-word reader -/

section Reader

variable {n : ℕ} {U : Type}

/-- The word emitted by the transducer `(M, em)` reading `w` from the state `s`. -/
def cxqudMOut (M : Automaton (n + 1) U) (em : Fin (n + 1) → U → Fin (n + 1)) :
    List (Fin (n + 1)) → U → List (Fin (n + 1))
  | [], _ => []
  | d :: w, s => em d s :: cxqudMOut M em w (M.step d s)

theorem cxqudMOut_append (M : Automaton (n + 1) U) (em : Fin (n + 1) → U → Fin (n + 1))
    (w w' : List (Fin (n + 1))) (s : U) :
    cxqudMOut M em (w ++ w') s = cxqudMOut M em w s ++ cxqudMOut M em w' (M.run w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => exact congrArg (em d s :: ·) (ih _)

variable {S : Type} (A : Automaton (2 * (n + 1) + 1) S) (dir : CReadDir)

/-- Paper: c:full-automata ("Quadratic units"). The automaton on genuine digits: the
transducer `(M, em)`, the positive accumulator behind the leading-zero flag, and the negative
accumulator, fed with the emissions, behind the bottom-zero flag. -/
def cxqudB (M : Automaton (n + 1) U) (em : Fin (n + 1) → U → Fin (n + 1)) :
    Automaton (n + 1) (U × Option (S → S) × Option (S → S)) where
  initial := (M.initial, none, none)
  step d x := (M.step d x.1, (creadSkip (cxqudPosAcc A dir)).step d x.2.1,
    (creadSkip (cxqudNegAcc A dir)).step (em d x.1) x.2.2)

/-- Its output: insert the radix transition between the two stored transformations, compose,
and evaluate at the initial state of `A`. -/
def cxqudBOut (o : S → ℂ) (x : U × Option (S → S) × Option (S → S)) : ℂ :=
  o (cxqudMul dir (cxqudMul dir (x.2.1.getD id) (cxqudTau A dir [cxqudRadix])) (x.2.2.getD id)
    A.initial)

theorem cxqudB_run (M : Automaton (n + 1) U) (em : Fin (n + 1) → U → Fin (n + 1))
    (w : List (Fin (n + 1))) (s : U) (P N : Option (S → S)) :
    (cxqudB A dir M em).run w (s, P, N) =
      (M.run w s, (creadSkip (cxqudPosAcc A dir)).run w P,
        (creadSkip (cxqudNegAcc A dir)).run (cxqudMOut M em w s) N) := by
  induction w generalizing s P N with
  | nil => rfl
  | cons d w ih => exact ih _ _ _

/-- Paper: c:full-automata ("Quadratic units"). If the input is a genuine word `wp` behind
high zeros and the transducer emits a word `wn` (high first, no bottom zero) from low to high
behind bottom zeros, the reader has the output of `A` on `wp . wn`. -/
theorem cxqudB_spec (M : Automaton (n + 1) U) (em : Fin (n + 1) → U → Fin (n + 1))
    (o : S → ℂ) (m₁ m₂ : ℕ) {wp wn : List (Fin (n + 1))} (hp : CReadNoLeadZero wp)
    (hn : CReadNoLeadZero wn.reverse)
    (hem : cxqudMOut M em (List.replicate m₁ 0 ++ wp) M.initial =
      List.replicate m₂ 0 ++ wn.reverse) :
    cxqudBOut A dir o ((cxqudB A dir M em).run (List.replicate m₁ 0 ++ wp)
        (cxqudB A dir M em).initial) =
      o (A.run (creadOriented dir (wp.map cxqudPosL ++ [cxqudRadix] ++ wn.map cxqudNegL))
        A.initial) := by
  change cxqudBOut A dir o ((cxqudB A dir M em).run _ (M.initial, none, none)) = _
  rw [cxqudB_run, hem]
  unfold cxqudBOut
  simp only []
  rw [cxqud_posAcc_skip A dir hp, cxqud_negAcc_skip A dir hn, ← cxqudTau_append,
    ← cxqudTau_append]
  rfl

end Reader

/-! ### Padding to even length by a parity guess -/

section Parity

variable {n : ℕ} {T : Type}

/-- Two copies of `B`, the second started after one padding zero, and the parity of the input
length. -/
def cxqudPar (B : Automaton (n + 1) T) : Automaton (n + 1) (Bool × T × T) where
  initial := (false, B.initial, B.step 0 B.initial)
  step d x := (!x.1, B.step d x.2.1, B.step d x.2.2)

/-- The output selects the copy by the parity of the input length. -/
def cxqudParOut (oB : T → ℂ) (x : Bool × T × T) : ℂ := if x.1 then oB x.2.2 else oB x.2.1

/-- The input padded by one high zero to even length. -/
def cxqudPad (w : List (Fin (n + 1))) : List (Fin (n + 1)) :=
  if w.length % 2 = 0 then w else 0 :: w

theorem cxqudPar_run (B : Automaton (n + 1) T) (w : List (Fin (n + 1))) (p : Bool) (x y : T) :
    (cxqudPar B).run w (p, x, y) =
      (if w.length % 2 = 0 then p else !p, B.run w x, B.run w y) := by
  induction w generalizing p x y with
  | nil => simp
  | cons d w ih =>
    rw [Automaton.run_cons]
    change (cxqudPar B).run w (!p, B.step d x, B.step d y) = _
    rw [ih]
    simp only [List.length_cons, Automaton.run_cons, Prod.mk.injEq, and_true]
    rcases Nat.mod_two_eq_zero_or_one w.length with h | h
    · simp only [h, ↓reduceIte, show ¬ (w.length + 1) % 2 = 0 by omega]
    · simp only [show ¬ w.length % 2 = 0 by omega, ↓reduceIte, show (w.length + 1) % 2 = 0 by omega,
        Bool.not_not]

/-- The parity wrapper computes the output of `B` on the input padded to even length. -/
theorem cxqudPar_spec (B : Automaton (n + 1) T) (oB : T → ℂ) (w : List (Fin (n + 1))) :
    cxqudParOut oB ((cxqudPar B).run w (cxqudPar B).initial) =
      oB (B.run (cxqudPad w) B.initial) := by
  change cxqudParOut oB ((cxqudPar B).run w (false, B.initial, B.step 0 B.initial)) = _
  rw [cxqudPar_run]
  unfold cxqudParOut cxqudPad
  rcases Nat.mod_two_eq_zero_or_one w.length with h | h
  · simp only [h, ↓reduceIte]; rfl
  · simp only [show ¬ w.length % 2 = 0 by omega, ↓reduceIte]; rfl

end Parity

end GelfondSarnak.PisotNumeration
