import GelfondSarnak.MainTheorems.PaperPisot.Characters
import GelfondSarnak.MainTheorems.PaperPisot.PrimeScaling
import GelfondSarnak.AutomaticOrbits.AperiodicHolds
import GelfondSarnak.PisotNumeration.CXTwoApprox
import GelfondSarnak.PisotNumeration.CXTwoRange
import GelfondSarnak.PisotNumeration.CFPrmAssembly

/-!
# Main Theorem `master:C` as printed

* `MasterCMorphicStatement`: the last system of `master:C` (ii), the morphic words (M) of
  `main:pisot-systems`, "a Pisot number `β`, which may here be an integer `k ≥ 2`", with
  `|πτ^i(b)| = Tr(c_b β^i)` for large `i`, including the two-sided language systems and their
  continuous factors. For a nonintegral Pisot number this is part of `PisotNumeration.MasterCPartTwo`;
  for an integer `k ≥ 2` the one-sided conclusion is `PisotOrbits.masterCMorphicIntegral_holds`,
  and the two-sided and factor clauses follow from it by the transfer `PisotNumeration.cxtwo_concl_of`,
  since a morphic word takes finitely many values.
* `MasterCPartThreePaper`: `master:C` (iii) for fixed cylinders without a normalization of the
  cylinder function (`MainTheorems/PaperPisot/PrimeScaling.lean`), with one modulus constant `M₀`, and
  for continuous observables.
* `MasterCPaperStatement`: parts (i), (ii) and (iii) of `master:C`; `masterCPaper_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.PaperPisot

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotOrbits

/-- Paper: `master:C` (ii) for the morphic words (M): for a morphic word whose reachable output
lengths have an exact eventual trace expression `|πτ^i(b)| = Tr(c_b β^i)` in one Pisot number
`β`, which may be an integer `k ≥ 2`, the power estimate eq:main-pisot-orbit, the qualitative
clause for the general multiplicative weights, and the same assertions on the two-sided
language system and its continuous factors. -/
def MasterCMorphicStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), (IsPisot β ∨ ∃ k : ℕ, 2 ≤ k ∧ β = k) →
    CXStmtMorTrace P β → CXStmtPartTwoConcl P.word ∧ CXStmtTwoSidedConcl P.word

/-- A morphic word takes finitely many values. -/
theorem morphicWord_range_finite (P : Morphic.MorphicPresentation) :
    (Set.range P.word).Finite :=
  cxtwo_range_of_mem P.outputAlphabet.finite_toSet fun v => P.word_mem_outputAlphabet v

theorem masterCMorphic_holds : MasterCMorphicStatement := by
  intro P β hβ htr
  suffices h : CXStmtPartTwoConcl P.word from ⟨h, cxtwo_concl_of (morphicWord_range_finite P) h⟩
  rcases hβ with hP | ⟨k, hk, rfl⟩
  · by_cases hint : ∃ m : ℤ, β = m
    · obtain ⟨m, rfl⟩ := hint
      have h1 : (1 : ℝ) < m := hP.2.1
      have hm : (2 : ℤ) ≤ m := by
        have : (1 : ℤ) < m := by exact_mod_cast h1
        omega
      have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        have : ((m.toNat : ℤ) : ℝ) = (m : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
        exact_mod_cast this
      refine masterCMorphicIntegral_holds P m.toNat (by omega) ?_
      rw [hcast]
      exact htr
    · push Not at hint
      exact masterCStatement_holds.2.1.2.2.2.2.2.2.1 P.word (cfprmNβ β)
        ⟨P, β, hP, fun n h => hint n h.symm, rfl, htr, rfl⟩
  · exact masterCMorphicIntegral_holds P k hk htr

/-- Paper: `master:C` (iii), the conclusion for one sequence: the cylinder clause for every
fixed cylinder (`CPrimeCylStatement`), the clause for continuous observables
(`PisotNumeration.CXStmtPrmCont`) and the existence of the progression means for word-morphism images of
points in primitive substitution subshifts (`PisotNumeration.CXStmtPrmMeans`). -/
def CPrimePartThreeConcl (a : ℕ → ℂ) (N : ℕ) : Prop :=
  CPrimeCylStatement a N ∧ CXStmtPrmCont a ∧ CXStmtPrmMeans a

/-- Paper: `master:C` (iii), for finite-state outputs on (P), (Q), (R), on regular
trace-address systems (which contain (R) by `c:trace-address`), and on (O) with eventually
periodic partial quotients; `N` is `N_β`, and `N = 1` for (O) and (Q). -/
def MasterCPartThreePaper : Prop :=
  (∀ a N, CXStmtIsDigits a N → CPrimePartThreeConcl a N) ∧
    (∀ a N, CXStmtIsAddr a N → CPrimePartThreeConcl a N) ∧
    (∀ a N, CXStmtIsRank a N → CPrimePartThreeConcl a N) ∧
    (∀ a, CXStmtIsOst a → CPrimePartThreeConcl a 1) ∧
    (∀ a, CXStmtIsQuad a → CPrimePartThreeConcl a 1)

theorem cprimePartThree_of_unif {a : ℕ → ℂ} {N : ℕ} (ha : (Set.range a).Finite) (hN : 1 ≤ N)
    (H : CXStmtPartThreeConclUnif a N) : CPrimePartThreeConcl a N :=
  ⟨cprimeCyl_of_unif ha hN H.1, H.2.1, H.2.2⟩

theorem masterCPartThreePaper_holds : MasterCPartThreePaper := by
  obtain ⟨hD, hA, hR, hO, hQ⟩ := masterCStatement_holds.2.2.2
  refine ⟨fun a N h => ?_, fun a N h => ?_, fun a N h => ?_, fun a h => ?_, fun a h => ?_⟩
  · have hfin := cxtwo_range_digits h
    have H := hD a N h
    obtain ⟨β, hP, -, rfl, -⟩ := h
    exact cprimePartThree_of_unif hfin (cfprmNβ_pos hP) H
  · have hfin := cxtwo_range_addr h
    have H := hA a N h
    obtain ⟨β, hP, -, rfl, -⟩ := h
    exact cprimePartThree_of_unif hfin (cfprmNβ_pos hP) H
  · have hfin := cxtwo_range_rank h
    have H := hR a N h
    obtain ⟨β, hP, -, rfl, -⟩ := h
    exact cprimePartThree_of_unif hfin (cfprmNβ_pos hP) H
  · exact cprimePartThree_of_unif (cxtwo_range_ost h) le_rfl (hO a h)
  · exact cprimePartThree_of_unif (cxtwo_range_quad h) le_rfl (hQ a h)

/-- Paper: Main Theorem `master:C` ("Numeration, polynomial orbits, and prime means"):

* part (i), every row of Table `tab:numeration-scores`, a score with negative argument set to
  zero, and an arbitrary integer table `λ` on the entry states (`MasterCPartOnePaper`);
* part (ii) for finite-state outputs on (P), (V), (Q), (R), on regular trace-address systems
  and on (O) with eventually periodic partial quotients, including the two-sided language
  systems and their continuous factors (`PisotNumeration.MasterCPartTwo`), and for the morphic words
  (M) in one Pisot number or an integer `k ≥ 2` (`MasterCMorphicStatement`);
* part (iii) for every fixed cylinder, with one modulus constant `M₀`, and for continuous
  observables (`MasterCPartThreePaper`). -/
def MasterCPaperStatement : Prop :=
  MasterCPartOnePaper ∧ MasterCPartTwo ∧ MasterCMorphicStatement ∧ MasterCPartThreePaper

theorem masterCPaper_holds : MasterCPaperStatement :=
  ⟨masterCPartOnePaper_holds, masterCStatement_holds.2.1, masterCMorphic_holds,
    masterCPartThreePaper_holds⟩

end GelfondSarnak.MainTheorems.PaperPisot
