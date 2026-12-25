import GelfondSarnak.PisotResidues.Statements
import GelfondSarnak.PisotNumeration.CFPrVStmt

/-!
# Corollary `c:zeckendorf-prime-letters`, uniform modulus constant

Paper, Corollary `c:zeckendorf-prime-letters` ("Prime letters in primitive
Zeckendorf-automatic words"), with the fixed-cylinder clause in the uniform form of master:C (iii)
("The finite quotient supplies a fixed positive integer `M₀`", eq:main-pisot-prime-constant): one
modulus constant `M₀` for all cylinders and all polynomials, `CXStmtPartThreeConclUnif a 1`.

This statement is a strengthening of `CZeckendorfPrimeLettersStatement`
(`PisotResidues/Statements.lean`); `czeckendorfPrimeLetters_of_unif` derives the latter from it.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets GelfondSarnak.Automata
open Filter Topology

open Classical in
/-- Paper: c:zeckendorf-prime-letters, uniform form. Let `a` be Zeckendorf-automatic and a
coding of a point in a primitive substitution subshift. Then

1. for every letter `A`, the prime proportion `#{p ≤ X : a(p) = A}/π(X)` converges with a power
   rate to the finite reduced-class average `cfprmCR (1_{a = A}) X M₀ 1 0 0`;
2. every cylinder has all ordinary progression means (c:primitive-means);
3. the fixed-cylinder polynomial prime limits hold uniformly on the orbit closure, with a power
   rate for each fixed cylinder and one modulus constant `M₀` for all cylinders and polynomials
   (`CXStmtPartThreeConclUnif a 1`). -/
def CZeckendorfPrimeLettersUnifStatement : Prop :=
  ∀ a : ℕ → ℂ, IsZeckendorfAutomatic a → IsPrimitiveCoding a →
    (∀ A : ℂ, ∃ M₀ : ℕ, 0 < M₀ ∧
      Tendsto (fun X : ℝ => cfprmPrimeAvg (fun p => if a p = A then (1 : ℂ) else 0) X) atTop
        (𝓝 (cfprmCR (fun v => if a v = A then (1 : ℂ) else 0) Polynomial.X M₀ 1 0 0)) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ‖cfprmPrimeAvg (fun p => if a p = A then (1 : ℂ) else 0) X -
          cfprmCR (fun v => if a v = A then (1 : ℂ) else 0) Polynomial.X M₀ 1 0 0‖ ≤
            K * X ^ (-η)) ∧
    (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl a Φ) M r) ∧
    CXStmtPartThreeConclUnif a 1

/-- The uniform form gives `CZeckendorfPrimeLettersStatement`. -/
theorem czeckendorfPrimeLetters_of_unif (H : CZeckendorfPrimeLettersUnifStatement) :
    CZeckendorfPrimeLettersStatement := by
  intro a hz hp
  obtain ⟨h1, h2, h3⟩ := H a hz hp
  exact ⟨h1, h2, cxstmtPartThreeConcl_of_unif h3⟩

end GelfondSarnak.PisotResidues
