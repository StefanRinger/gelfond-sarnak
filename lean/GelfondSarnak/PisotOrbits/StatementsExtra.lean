import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.AutomaticOrbits.Statements

/-!
# Further statements around `master:C`, second part

Statements in addition to `PisotOrbits/Statements.lean`:

* `c:finite-state-primes` in the literal form: `M₀ = C_{β,c}D₀` with `D₀ = ord Ξ(1)` of a frame
  of the product machine reading the cylinder `F` (`CFinStatePrimesModulusLiteralStatement`);
* `master:C` (ii), last sentence, for an integral Pisot number `β = k` ("exact eventual trace
  expression in one Pisot number"): `MasterCMorphicIntegralStatement`.

This file contains only definitions; the statements are proved in `PisotOrbits/FrameProduct.lean`,
`PisotOrbits/MorphicIntegral.lean` and `AutomaticOrbits/AperiodicHolds.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata GelfondSarnak.Targets
open Filter Topology

/-! ## 1. Theorem `c:finite-state-primes`, literal modulus -/

/-- The `h`-fold product machine of `N`: it reads one input word with `h` copies of `N`
simultaneously (state tuples, componentwise transitions). Paper, proof of
`c:finite-state-orbit`: "form the product machine of its component readings"; the components
read the common high word. -/
def cprodMachine {q : ℕ} {Q : Type} (h : ℕ) (N : Automaton q Q) : Automaton q (Fin h → Q) where
  initial := fun _ => N.initial
  step := fun d s j => N.step d (s j)

/-- The cylinder clause of `c:finite-state-primes` for one cylinder `Φ` of width `h` and a given
modulus constant `M₀` (moduli `M_R = M₀N^R`): the body of `CXStmtPrmCylAt a N M₀` after
`∀ h Φ`. -/
def CXStmtPrmCylOneAt (a : ℕ → ℂ) (N M₀ h : ℕ) (Φ : (Fin h → ℂ) → ℂ) : Prop :=
  (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean (cfprmCyl a Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ C : ℕ → ℂ,
    TendstoUniformly (fun R b => cfprmCR (cfprmCyl a Φ) P M₀ N R b) C atTop ∧
    (N = 1 → ∀ R b : ℕ, cfprmCR (cfprmCyl a Φ) P M₀ N R b = C b) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖cfprmSum (cfprmCyl a Φ) P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤
        K * X ^ (1 - η)) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
      ‖cfprmPrimeAvg (fun p => cfprmCyl a Φ (intEval P p + b).toNat) X - C b‖ ≤
        K * X ^ (-η)) ∧
    (∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure a) ∧
      (∀ b : ℕ, Ψ (cfprmShift b a) = C b) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ x ∈ cfprmClosure a,
          ‖cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
              K * X ^ (-η) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
                cfprmObs Φ (cfprmShift (intEval P n).toNat x) -
              ((Finset.Icc m₁ m₂).card : ℂ) * Ψ x‖ ≤ K * X ^ (1 - η))

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, for the sequences of case 1 of
`c:finite-state-orbit` (genuine digits of `v/c`): "For the product machine reading `F`, take
`D₀` as in Section c:terminal, and put `M_R = C_{β,c}D₀N_β^R`", Section `c:terminal` ("Let
`D₀ = ord(Ξ(1))` for that product machine"), Lemma `c:ray-tori` ("There is a fixed
`C_{β,c} ∈ ℤ_{>0}`"). There is `C_{β,c} > 0` depending only on `β` and `c` such that for every
reading `(A, o, dir, z)`, every cylinder `Φ` of width `h` and every frame `Fr` of the product
machine reading `F` (the `h`-fold product `cprodMachine h` of the low-first reading machine
`lowFirst (creadHigh A dir)`), the cylinder clause holds with `M₀ = C_{β,c} · ord Ξ_Fr(1)`. -/
def CFinStatePrimesModulusLiteralStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∃ Cβc : ℕ, 0 < Cβc ∧
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) (h : ℕ) (Φ : (Fin h → ℂ) → ℂ)
    (Fr : PisotFrame (cprodMachine h (lowFirst (creadHigh A dir))) β),
    CXStmtPrmCylOneAt (creadSeq β (c : ℝ) A o dir z) (cfprmNβ β)
      (Cβc * Fr.D0 (Nat.succ_pos _)) h Φ

/-! ## 2. `master:C` (ii), last sentence, for an integral Pisot number -/

/-- Paper: `master:C` (ii), last sentence: "The same conclusions hold for morphic words whose
reachable output lengths have an exact eventual trace expression in one Pisot number", for an
integral Pisot number `β = k ≥ 2` (the nonintegral case is `PisotNumeration.CXStmtMorTwo`). Conclusion
as in `CXStmtMorTwo`: the power estimate (eq:main-pisot-orbit) with progressions and twists, and
the qualitative clause for general multiplicative weights. -/
def MasterCMorphicIntegralStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (k : ℕ), 2 ≤ k → CXStmtMorTrace P (k : ℝ) →
    CXStmtPartTwoConcl P.word

end GelfondSarnak.PisotOrbits
