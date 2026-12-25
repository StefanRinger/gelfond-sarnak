import GelfondSarnak.PisotNumeration.CFPrmAssembly
import GelfondSarnak.PisotNumeration.CFCmpStatement

/-!
# The terminal part of Theorem `c:finite-state-primes` (statement)

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-primes`, proof. The proof combines the
centred comparison (Proposition `c:finite-state-comparison`, `CFCmpStatement`, applied with
`h = Λ` along `P(n) + b` and with weight one along `P(n) = n`) with the terminal objects of
Section `c:terminal`. This file states the terminal input `CFPrmTerminalHyp` in the form in
which the proof uses it; the reduction of the level estimate `CFPrmLevelHyp` (and hence of
`FiniteStatePrimesCase1`) to `CFPrmTerminalHyp` and `CFCmpStatement` is proved in
`CFPrmCalib.lean` and `CFPrmLevel.lean`.

## The terminal input

For the case-1 data (a nonintegral Pisot `β`, `c ∈ ℚ(β)`, `c > 0`, an automaton read in either
direction, a cylinder `Φ` with `‖Φ‖ ≤ 1`) and `P` of degree `≥ 1`, nonnegative on positive
integers, there are a modulus `M₀` and a fixed low-first product machine `Nm` with a frame `Fr`,
translates `τ` and a denominator `D₁` of `c`, such that at every level `R ≥ R₀`
(`M = M₀ N_β^R`, `T = s! M`) there are a cut `L ≤ κ R`, a bounded lower rule, a lower failure
set `E`, a family of tables `ι ∈ Ix` with values `I_ι(r)` (the integrals `∫𝒯_{U,t,w} dν_{r,M}`)
and failure masses `δ(r)` (the `ν_{r,M}`-mass of lower failure) with:

* (finite tail, the proof of `c:finite-state-orbit`) off `E` the cylinder is the central output
  `F_L(v)` of the machine;
* (the table and failure laws on prescribed high words, proof of `c:terminal-calibration`)
  for every table `ι` and class `r` there are integer intervals `[N₁, N₂)` at arbitrarily large
  comparable scales (`N₂ − N₁ ≥ θ N₂`) on which the class-`r` means of the orbit expectation
  `F̄_L^{orb}` and of the failure indicator are within `K δ(r)` (plus an arbitrarily small
  error) of `I_ι(r)`, respectively at most `K δ(r)`;
* (the finite-table law for the failure indicator and Lemma `c:marker-failure`, proof of
  `c:averaged-calibration`) the masses are nonnegative and the all-class average of
  `δ(P(u) + b)`, `u mod T`, is `≤ K β^{−c₂ R}` (the restriction to reduced classes, at cost
  `T/φ(T) = O(1)`, is proved in `CFPrmLevel.lean`);
* (the weighted failure bound and the evaluation of the prime class modes,
  Lemmas `c:marker-failure`, `c:ray-tori`, `c:table-modes`, `a:grh-progression`) uniformly for
  `R ≤ ε₁ log_β X`, intervals in `[1, X]` and shifts `b`: the `Λ`-weighted failure along
  `P(n) + b` is `≤ K (X log(2X) β^{−c₂R} + X^{1−η})`, and the `Λ`-weighted sum of `F̄_L^{orb}`
  is, up to the same error, `∑_k λ_k φ(T)⁻¹ ∑_{(u,T)=1} I_{ι_k}(P(u) + b)` for finitely many
  successful high intervals of lengths `λ_k ≥ 0`, `|∑ λ_k − |I|| ≤` the same error.

None of these clauses mentions the progression means of the cylinder or its prime sums of the
cylinder itself: those are handled in the proved reduction.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- The class-`r` mean of `g` on the integer interval `[N₁, N₂)`. -/
def cfprmAvg (g : ℕ → ℂ) (M : ℕ) (r : ZMod M) (N₁ N₂ : ℕ) : ℂ :=
  (∑ v ∈ (Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r), g v) /
    (((Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r)).card : ℂ)

open Classical in
/-- The indicator of a set of integers, as a complex function. -/
def cfprmInd (E : Set ℕ) (v : ℕ) : ℂ := if v ∈ E then 1 else 0

open Classical in
/-- The indicator of a set of integers, as a real function. -/
def cfprmIndR (E : Set ℕ) (v : ℕ) : ℝ := if v ∈ E then 1 else 0

/-- The error of the growing-scale estimates: `K (X log(2X) β^{−c₂R} + X^{1−η})`. -/
def cfprmErr (β K c₂ η X : ℝ) (R : ℕ) : ℝ :=
  K * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η))

/-- Paper: c:finite-state-primes (proof), the terminal input: the finite-tail representation
of the cylinder by a central output off the lower failure set (proof of `c:finite-state-orbit`),
the table and failure laws on prescribed high words (proof of `c:terminal-calibration`), the
all-class failure mass (proof of `c:averaged-calibration`), and the growing-scale prime
estimates for the failure and for the orbit expectation (Lemmas `c:marker-failure`,
`c:ray-tori`, `c:table-modes`, `a:grh-progression`), at every level `R ≥ R₀` (cut shifts
included). -/
def CFPrmTerminalHyp : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ M₀ : ℕ, 0 < M₀ ∧
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (Nm : Automaton (⌊β⌋₊ + 1) Q)
    (Fr : PisotFrame Nm β) (nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ),
    1 ≤ D₁ ∧ IsIntegral ℤ ((D₁ : Fld β) * c) ∧
  ∃ ε₁ c₂ η K κ : ℝ, 0 < ε₁ ∧ 0 < c₂ ∧ 0 < η ∧ 0 < κ ∧ 0 ≤ K ∧ ∃ R₀ : ℕ,
  ∀ R : ℕ, R₀ ≤ R →
  ∃ (L : ℕ) (ℛ : CFCmpRule nτ Q) (E : Set ℕ) (Ix : Type)
    (I : Ix → ZMod (cfprmM M₀ (cfprmNβ β) R) → ℂ) (δ : ZMod (cfprmM M₀ (cfprmNβ β) R) → ℝ),
    (L : ℝ) ≤ κ * R ∧ ℛ.Bounded ∧
    -- finite tail: off the lower failure set the cylinder is the central output
    (∀ v : ℕ, v ∉ E →
      cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ v = cfcmpF c Nm ℛ τ D₁ L (v : ℝ)) ∧
    -- the table and failure laws on prescribed high words
    (∀ (ι : Ix) (r : ZMod (cfprmM M₀ (cfprmNβ β) R)), ∃ θ : ℝ, 0 < θ ∧
      ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧ (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧
        ‖cfprmAvg (fun v => cfcmpOrb c Fr ℛ τ D₁ L (v : ℝ)) (cfprmM M₀ (cfprmNβ β) R) r N₁ N₂ -
            I ι r‖ ≤ K * δ r + ε ∧
        ‖cfprmAvg (cfprmInd E) (cfprmM M₀ (cfprmNβ β) R) r N₁ N₂‖ ≤ K * δ r + ε) ∧
    -- the failure masses and their all-class average along `P(u) + b`
    (∀ r, 0 ≤ δ r) ∧
    (∀ b : ℕ, ((cfprmT P M₀ (cfprmNβ β) R : ℕ) : ℝ)⁻¹ *
      ∑ u ∈ Finset.range (cfprmT P M₀ (cfprmNβ β) R),
        δ ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R)) ≤
      K * β ^ (-(c₂ * (R : ℝ)))) ∧
    -- the growing-scale prime estimates for the failure and the orbit expectation
    (∀ X : ℝ, 2 ≤ X → (R : ℝ) ≤ ε₁ * Real.logb β X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ∑ n ∈ Finset.Icc m₁ m₂, ArithmeticFunction.vonMangoldt n *
          cfprmIndR E (intEval P n + b).toNat ≤ cfprmErr β K c₂ η X R ∧
      ∃ (m : ℕ) (lam : Fin m → ℝ) (ιs : Fin m → Ix), (∀ k, 0 ≤ lam k) ∧
        |∑ k, lam k - ((Finset.Icc m₁ m₂).card : ℝ)| ≤ cfprmErr β K c₂ η X R ∧
        ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
            cfcmpOrb c Fr ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) -
          ∑ k, (lam k : ℂ) * (((Nat.totient (cfprmT P M₀ (cfprmNβ β) R) : ℕ) : ℂ)⁻¹ *
            ∑ u ∈ (Finset.range (cfprmT P M₀ (cfprmNβ β) R)).filter
                (fun u => Nat.Coprime u (cfprmT P M₀ (cfprmNβ β) R)),
              I (ιs k) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R)))‖ ≤
          cfprmErr β K c₂ η X R)

end GelfondSarnak.PisotNumeration
