import GelfondSarnak.ArithmeticTools.TwoSlopesGapParams
import GelfondSarnak.ArithmeticTools.TwoSlopesAutomatonBridge

/-!
# Lemma `b:two-slopes` for automaton entries

Paper: `b:two-slopes` (`appendices/integer-window.tex`), "One or two slopes", for automaton
entries: both cases of the lemma.

* `c = d = 1`, `J' = 0`: `twoSlopes_automaton_oneSlope` (`TwoSlopesOne.lean`);
* `c > d ≥ 1` prime to `q`, `(c, d) = 1`, all prime factors of `c` above the threshold `p₀` of
  `exists_tsGapData` (which depends only on `a`, `q`, the automata and the numbers of labels):
  the strict block gap data (`TwoSlopesGap*.lean`) give the conclusion through the iteration and
  the moment estimate (`automatonTwoSlopesBound_of_gapData`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open GelfondSarnak.Automata

universe u v

/-- The profile of the label family is the generic two-slope profile. -/
theorem tsLabelProfile_eq {J J' : ℕ} (selected : Fin J) (c d : ℕ) (hdc : d ≤ c) :
    tsLabelProfile (J' := J') selected c d hdc = tsTwoProfile selected (Fin J') c d hdc := rfl

/-- Paper: `b:two-slopes`, automaton entries (`TwoSlopesAutomatonStatement`): both the one-slope
case `c = d = 1`, `J' = 0` and the two-slope case with the threshold `p₀` on the prime factors of
`c` chosen before `c, d`. -/
theorem twoSlopesAutomatonStatement_holds : TwoSlopesAutomatonStatement.{u, v} := by
  intro n q hq J J' S _ _ M F S' _ _ M' F' selected
  refine ⟨fun hJ' => ?_, ?_⟩
  · subst hJ'
    exact twoSlopes_automaton_oneSlope n q hq J S M F S' M' F' selected
  · obtain ⟨p₀, hp₀⟩ := exists_tsGapData selected (F selected) (tsLabelFrame F F' selected) hq
      (a := n + 1) (by omega)
    refine ⟨p₀, fun c d hadm => ?_⟩
    obtain ⟨hdlt, hd1, hcq, hdq, hcd, hfac⟩ := hadm
    obtain ⟨data⟩ := hp₀ c d hdlt.le hdlt hd1 hcq hdq hcd hfac
    rw [← tsLabelProfile_eq] at data
    exact automatonTwoSlopesBound_of_gapData F F' selected hq n c d hdlt.le hcq hdq data

end GelfondSarnak.ArithmeticTools
