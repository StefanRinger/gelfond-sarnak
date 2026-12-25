import GelfondSarnak.PisotOrbits.MorphicIntegral

/-!
# `master:C` (ii), last sentence, integral case, full conclusion

Paper, Main Theorem `master:C` (ii), last sentence ("The same conclusions hold for morphic words
whose reachable output lengths have an exact eventual trace expression in one Pisot number"), for
an integral Pisot number `β = k ≥ 2`. By Theorem `c:trace-address` (integral case, `m = 1`) the
word is the LSD output of a `k`-automaton (`cmorphic_int_isAut`). The conclusion
`CXStmtPartTwoConcl = CXStmtOrbPower ∧ CXStmtOrbQual` then is, for automatic words:

* `CXStmtOrbPower`: `AutomaticOrbits.AutomaticOrbitPowerStatement` (fixed cylinders, `μ, λ`,
  progressions, polynomial twists, power saving);
* `CXStmtOrbQual`: the first part of `AutomaticOrbits.AperiodicOrbitStatement` (Theorem
  `b:aperiodic-orbit` (a): bounded multiplicative weights with mean zero on every
  progression).

Both are hypotheses here. The statement without hypotheses is `masterCMorphicIntegral_holds`
in `AutomaticOrbits/AperiodicHolds.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

/-- Paper: `master:C` (ii), last sentence, integral case `β = k ≥ 2`, full conclusion, from
`AutomaticOrbitPowerStatement` and `AperiodicOrbitStatement` (first part). -/
theorem masterCMorphicIntegral_of (hP : AutomaticOrbits.AutomaticOrbitPowerStatement)
    (hA : AutomaticOrbits.AperiodicOrbitStatement) : MasterCMorphicIntegralStatement := by
  intro P k hk htr
  have h := cmorphic_int_isAut P k hk htr
  exact ⟨hP P.word h, hA.1 P.word h⟩

end GelfondSarnak.PisotOrbits
