import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.PisotNumeration.CFPrVFinal
import GelfondSarnak.Barge.Main
import GelfondSarnak.Unconditional.GRHProved
import GelfondSarnak.MainTheorems.SmallCoefficients

/-!
# `master:C` and the morphic prime limits without hypotheses

Paper, Main Theorem `master:C` and Corollary `c:pisot-morphic` (prime limits). The proved
inputs are inserted: weak finiteness (`Barge.weakFiniteness_holds`, Barge, ETDS 2018,
Corollary 17), Dirichlet GRH (`Unconditional.grhDirichlet`) and Lemma `c:small-coefficients`
(`MainTheorems.cSmallCoefficientsStatement_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

/-- Paper: Main Theorem `master:C` ("Numeration, polynomial orbits, and prime means"),
parts (i), (ii), (iii) and the uniform form of (iii), with no premise. -/
theorem masterCStatement_holds : MasterCStatement := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ :=
    masterC_holds Barge.weakFiniteness_holds Unconditional.grhDirichlet
      MainTheorems.cSmallCoefficientsStatement_holds
  exact ⟨⟨h1 Barge.weakFiniteness_holds, h2, h3 Barge.weakFiniteness_holds,
    h4 Barge.weakFiniteness_holds, h5⟩, h6⟩

/-- Paper: `master:C` (i), first row, Theorem `c:pisot-character` (P), with no premise. -/
theorem masterCRowOneStatement_holds : MasterCRowOneStatement :=
  masterCStatement_holds.1.1

/-- Paper: Theorem `c:quadratic-character` (main bound), with no premise. -/
theorem cQuadCharacterUncondStatement_holds : CQuadCharacterUncondStatement :=
  masterCStatement_holds.1.2.2.1

/-- Paper: Theorem `c:rank-character` (main bound), with no premise. -/
theorem cRankCharacterStatement_holds : CRankCharacterStatement :=
  masterCStatement_holds.1.2.2.2.1

/-- Paper: Corollary `c:pisot-morphic` (prime limits, trace form), with the proved inputs
weak finiteness and Dirichlet GRH inserted. -/
theorem cMorphicPrimesStatement_holds : CMorphicPrimesStatement :=
  ⟨masterC_morphicPrimes_holds Barge.weakFiniteness_holds Unconditional.grhDirichlet,
    masterC_morphicPrimesUnif_holds Barge.weakFiniteness_holds Unconditional.grhDirichlet⟩

end GelfondSarnak.PisotOrbits
