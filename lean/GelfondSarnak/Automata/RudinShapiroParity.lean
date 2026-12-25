import GelfondSarnak.Automata.RudinShapiroMachine
import GelfondSarnak.Automata.LSDOutput
import Mathlib.Data.Nat.Bits

/-!
# The output really is the parity of overlapping eleven occurrences

The count scans the actual binary digit word with an incoming previous
digit. A new one contributes exactly when the preceding digit was one,
so overlapping occurrences are retained.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.RudinShapiro

/-- Number of overlapping adjacent `11` pairs, with a prescribed incoming digit. -/
def elevenCount : Bool → List (Fin 2) → ℕ
  | _, [] => 0
  | c, d :: w =>
      if d.val = 0 then elevenCount false w
      else (if c then 1 else 0) + elevenCount true w

/-- Paper: b:rudin-shapiro. The first state coordinate is
exactly the incoming parity XOR the parity of the actual overlapping
eleven count, for every finite digit word. -/
theorem run_output_parity (w : List (Fin 2)) (p c : Bool) :
    output (machine.run w (p, c)) = Bool.xor p (elevenCount c w).bodd := by
  induction w generalizing p c with
  | nil => simp [Automaton.run_nil, output, elevenCount]
  | cons d w ih =>
    rw [Automaton.run_cons]
    change output (machine.run w
      (if d.val = 0 then (p, false) else (Bool.xor p c, true))) = _
    by_cases hd : d.val = 0
    · simp only [hd, if_pos, elevenCount]
      exact ih p false
    · simp only [hd, if_neg, elevenCount]
      rw [ih]
      cases p <;> cases c <;> simp [Nat.bodd_add]

/-- The parity of overlapping eleven occurrences in the canonical binary digits. -/
def parity (n : ℕ) : Bool :=
  (elevenCount false (lsdDigits (by decide : 2 ≤ 2) n)).bodd

/-- Paper: b:rudin-shapiro. The actual natural-input output of the certified machine is the
parity sequence of the corollary. -/
theorem natural_output_eq_parity (hq : 2 ≤ 2) (n : ℕ) :
    machine.lsdOutput hq output n = parity n := by
  simpa [Automaton.lsdOutput, parity, machine] using
    run_output_parity (lsdDigits hq n) false false

end GelfondSarnak.Automata.RudinShapiro
