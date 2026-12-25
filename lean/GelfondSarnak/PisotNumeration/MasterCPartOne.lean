import GelfondSarnak.PisotNumeration.MasterCRowAssembly
import GelfondSarnak.PisotNumeration.CNegUFinal
import GelfondSarnak.PisotNumeration.CQLowMain
import GelfondSarnak.PisotNumeration.COstXMain

/-!
# Theorem C, part (i): assembly of all rows

Paper, `master:C` (i) (`sections/pisot.tex`), Table `tab:numeration-scores`. The proofs of
part (i) are Theorems `c:pisot-character`, `c:rank-character`, `c:ostrowski-character` and
`c:quadratic-character`. Each row is stated in the common form `CCharScoreBound` (or, for the
first row, `PisotCharacterBound`, which is equivalent by `cchar_pisotCharacterBound_iff`):

* genuine digits of a nonintegral Pisot number (`MasterCRowOne`, Theorem `c:pisot-character`,
  case (P), any `c ∈ ℚ(β)`, `c > 0`);
* the full preperiod score for Pisot numbers of degree at least three or with `N_β > 1`
  (`CCharCaseBStatement`, Theorem `c:pisot-character`, case (B));
* the entire finite expansion of a quadratic unit, both norms (`CQuadCharacterStatement`,
  Theorem `c:quadratic-character`);
* rank digits of a trace-rank language (`CRankStatement`, Theorem `c:rank-character`);
* the canonical Ostrowski digit sum for bounded type with `c:ostrowski-density`
  (`COstCharacterStatement`, Theorem `c:ostrowski-character`).

Hypotheses: Barge's weak finiteness (`WeakFiniteness`) for the Pisot, rank and quadratic
rows, and the small-coefficient lemma `c:small-coefficients` (`CSmallCoefficientsStatement`,
proved in the paper from the fixed-linear-form Subspace Theorem) for the full preperiod row
only. The Ostrowski row uses neither. No GRH is used in part (i).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: master:C (i), all rows of Table `tab:numeration-scores`. -/
def MasterCPartOne : Prop :=
  MasterCRowOne ∧ CCharCaseBStatement ∧ CQuadCharacterStatement ∧ CRankStatement ∧
    COstCharacterStatement

/-- Paper: master:C (i). Under Barge's weak finiteness and `c:small-coefficients` (the latter
only for the full preperiod row), every row of Table `tab:numeration-scores` satisfies the
character estimate (eq:main-pisot-character). -/
theorem masterC_partOne (hW : WeakFiniteness) (hS : CSmallCoefficientsStatement) :
    MasterCPartOne :=
  ⟨masterCRowOne_holds, caseB_holds hW hS, quadraticCharacter_holds, rankCharacter_holds,
    ostrowskiCharacter_holds⟩

/-- Paper: master:C (i) without the full preperiod row: these four rows use only Barge's
weak finiteness (the Ostrowski row not even that). -/
theorem masterC_partOne_withoutPreperiod :
    MasterCRowOne ∧ CQuadCharacterStatement ∧ CRankStatement ∧ COstCharacterStatement :=
  ⟨masterCRowOne_holds, quadraticCharacter_holds, rankCharacter_holds, ostrowskiCharacter_holds⟩

end GelfondSarnak.PisotNumeration
