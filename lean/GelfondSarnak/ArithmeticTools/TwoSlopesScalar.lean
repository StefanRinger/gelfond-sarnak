import GelfondSarnak.ArithmeticTools.TwoSlopesScalarData
import GelfondSarnak.ArithmeticTools.TwoSlopesAutomaton

/-!
# Lemma `b:two-slopes` for scalar digit characters, and the complete lemma

Paper: `b:two-slopes` (`appendices/integer-window.tex`), last sentence: "The same result holds
if all entries are scalar digit characters and `F_0` is active."

* `c = d = 1`, `J' = 0`: `twoSlopes_scalar_oneSlope` (`TwoSlopesOne.lean`, the random-offset power
  saving of the paper);
* `c > d ≥ 1` prime to `q`, `(c, d) = 1`, all prime factors of `c` above `p₀ = J'`: the scalar gap
  data of `exists_tsScalarGapData` (carry family only, no reset tests) give the conclusion through
  `scalarTwoSlopesBound_of_gapData`. The threshold is chosen before `c, d` and the weights.

`twoSlopesStatement_holds` combines the automaton case (`TwoSlopesAutomaton.lean`) and the scalar
case.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open GelfondSarnak.Automata

universe u v

/-- Paper: `b:two-slopes`, scalar digit characters (`TwoSlopesScalarStatement`): the one-slope
case `c = d = 1`, `J' = 0` and the two-slope case with the threshold `p₀` on the prime factors of
`c` chosen before `c, d` and the weights. -/
theorem twoSlopesScalarStatement_holds : TwoSlopesScalarStatement.{u, v} := by
  intro n q hq J J' selected
  refine ⟨fun hJ' => ?_, ?_⟩
  · subst hJ'
    intro w w' hw hact
    exact twoSlopes_scalar_oneSlope n q hq J selected w w' hw hact
  · obtain ⟨p₀, hp₀⟩ := exists_tsScalarGapData (O' := Fin J') selected hq (a := n + 1)
      (by omega)
    refine ⟨p₀, fun c d hadm w w' hw hw' hact => ?_⟩
    obtain ⟨hdlt, hd1, hcq, hdq, hcd, hfac⟩ := hadm
    have hwf : ∀ o, (Sum.elim (fun j : {j : Fin J // j ≠ selected} => w j.val) w') o 0 = 0 := by
      rintro (j | j)
      · exact hw j.val
      · exact hw' j
    obtain ⟨data⟩ := hp₀ c d hdlt.le hdlt hd1 hcq hdq hcd hfac (w selected)
      (Sum.elim (fun j => w j.val) w') (hw selected) hwf hact
    exact scalarTwoSlopesBound_of_gapData selected hq n c d hdlt.le w w' hw hw' data

/-- Paper: `b:two-slopes`, the complete lemma (`TwoSlopesStatement`): automaton entries and
scalar digit characters, one slope and two slopes. -/
theorem twoSlopesStatement_holds : TwoSlopesStatement.{u, v} :=
  ⟨twoSlopesAutomatonStatement_holds, twoSlopesScalarStatement_holds⟩

end GelfondSarnak.ArithmeticTools
