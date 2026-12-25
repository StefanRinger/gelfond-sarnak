import GelfondSarnak.PisotOrbits.Criterion
import GelfondSarnak.PisotOrbits.MasterC

/-!
# Corollary `c:pisot-morphic` with the matrix criterion

Paper, Corollary `c:pisot-morphic` ("A decidable Pisot-morphic class"):

* the orbit estimate under `M^{i₀}f(M)u = 0` on the reachable letters
  (`cPisotMorphicOrbit_holds`);
* the prime limits for primitive `τ` (`cPisotMorphicPrime_holds`);
* "In particular this applies if `τ` is primitive [...] with characteristic polynomial
  `f(x)x^e`" (`cPisotMorphicSpectral_holds`, by Cayley–Hamilton, "the Cayley–Hamilton theorem
  gives `M^e f(M) = 0`").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Polynomial

/-- The criterion on the reachable letters follows from the criterion on all letters
(`Morphic.MorphicPresentation.LengthRelation`). -/
theorem ccrit_of_lengthRelation (P : Morphic.MorphicPresentation) (f : Polynomial ℤ) (i0 : ℕ)
    (h : P.LengthRelation f i0) : CTraceCriterion P f i0 := by
  refine (ccrit_iff P f i0).2 fun b _ => ?_
  have h1 := congrFun h b
  rw [cmat_pow_aeval_mulVec, Finset.sum_apply, Pi.zero_apply] at h1
  rw [← h1]
  unfold crecSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← Morphic.MorphicPresentation.tileLen_eq_pow_mulVec]

/-- Paper: Corollary `c:pisot-morphic`, orbit estimate: under `M^{i₀}f(M)u = 0` on the
reachable letters for the minimal polynomial `f` of a nonintegral Pisot number, the morphic word
satisfies the orbit estimate of `c:finite-state-orbit` (`CXStmtPartTwoConcl`). -/
theorem cPisotMorphicOrbit_holds : CPisotMorphicOrbitStatement := by
  intro P β hP hn hcrit
  have htr := (cTraceCriterionTrace_holds P β hP).1 hcrit
  exact masterCStatement_holds.2.1.2.2.2.2.2.2.1 P.word (cfprmNβ β)
    ⟨P, β, hP, hn, rfl, htr, rfl⟩

/-- Paper: Corollary `c:pisot-morphic`, prime limits: "If `τ` is primitive [...] it also has
the prime limits in Theorem c:finite-state-primes." -/
theorem cPisotMorphicPrime_holds : CPisotMorphicPrimeStatement := by
  intro P β hP hn hcrit hprim
  have htr := (cTraceCriterionTrace_holds P β hP).1 hcrit
  exact cMorphicPrimesStatement_holds.2 P.word (cfprmNβ β) ⟨P, β, hP, hn, rfl, htr, hprim, rfl⟩

/-- Cayley–Hamilton: if `charpoly M = f · X^e` then `M^e f(M) u = 0` on all letters. -/
theorem clengthRelation_of_charpoly (P : Morphic.MorphicPresentation) (f : Polynomial ℤ)
    (e : ℕ) (hch : P.incidence.charpoly = f * X ^ e) : P.LengthRelation f e := by
  unfold Morphic.MorphicPresentation.LengthRelation
  have h := Matrix.aeval_self_charpoly P.incidence
  rw [hch, mul_comm, map_mul, map_pow, aeval_X] at h
  rw [h, Matrix.zero_mulVec]

/-- Paper: Corollary `c:pisot-morphic`, "In particular this applies if `τ` is primitive, its
Perron root is `β > 1`, and every other nonzero eigenvalue is a conjugate of `β` of modulus
below one, with characteristic polynomial `f(x)x^e`." -/
theorem cPisotMorphicSpectral_holds : CPisotMorphicSpectralStatement := by
  intro P β hP hn hprim e hch
  have hcrit : ∃ i0, CTraceCriterion P (minpoly ℤ β) i0 :=
    ⟨e, ccrit_of_lengthRelation P _ e (clengthRelation_of_charpoly P _ e hch)⟩
  exact ⟨cPisotMorphicOrbit_holds P β hP hn hcrit, cPisotMorphicPrime_holds P β hP hn hcrit hprim⟩

end GelfondSarnak.PisotOrbits
