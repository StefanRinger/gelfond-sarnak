import GelfondSarnak.PisotNumeration.CXStmtMaster
import GelfondSarnak.Targets.MainFromGlobal
import GelfondSarnak.Foundation.CharactersCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Statements (local laws in Pisot and rank systems)

Paper, the three tools of Section `a:local-tools`
(`sections/local-limit-tools.tex`), Theorem `cllt:pllt` with Corollary `cllt:multinacci`
(`appendices/pisot-laws.tex`) and Corollary `c:multinacci`
(`sections/pisot-multinacci.tex`). This file contains only definitions and target
propositions; no proofs.

## Tools (Section `a:local-tools`)

* `CentralComparisonStatement`, `CentralComparisonConsequenceStatement`,
  `CentralComparisonDirectionalStatement`: Lemma `a:central-comparison` ("Central comparison
  with a retained selector"): the inequality (a:central-error), its "In particular"
  consequence, and its fixed-dimensional directional form.
* `LatticeInversionStatement`: Lemma `a:lattice-inversion` ("Local inversion on a fixed
  lattice"); `LatticeTorusOffCentreStatement`: the final observation of Section
  `a:local-tools` (the full-torus check of the off-centre hypothesis).
* `ReadoutSmoothingStatement`, `ReadoutProductStatement`: Lemma `a:readout-smoothing`
  ("One boundary estimate for bounded readouts", `appendices/tools.tex`) and its telescoping
  addendum.

## Pisot and rank laws (Section `cllt:pisot-rank-laws`)

* `PlltCapConstants β μ σsq`: the constants `μ_+`, `σ_+²` of (cllt:pvariance), defined from
  the cap chain of Section `cllt:pmarkov`.
* `PlltStatement`: Theorem `cllt:pllt` (= `cllt:gllt`) for `z = z_+` and `z = z_G`, both
  samples, with the prime attainment clause.
* `PlltResonanceReplacementStatement`: the sentence "The residue probability may be replaced
  by its finite common-torus formula [...] within the displayed error. The limiting value may
  also be used": for any replacement `ρ'` of the residue probability with a power error.
  The torus formula and the limiting value of Propositions `c:pisot-resonance`,
  `c:rank-resonance` are instances.
* `MultinacciStructureStatement`, `MultinacciCharacterStatement`,
  `MultinacciResidueStatement`, `MultinacciJointCoprimeStatement`,
  `TribonacciParityStatement`, `MultinacciAutomataStatement`,
  `CMultinacciStatement`: Corollary `c:multinacci`.
* `CLLTMultinacciStatement`: Corollary `cllt:multinacci`.
* `RankCongruenceInput`: the form of (c:rank-congruence) (Proposition `c:rank-resonance`)
  through which the residue assertions of the two multinacci corollaries are proved in the paper;
  proved as `rankCongruenceInput_holds` in `PisotResidues/RankCongruence.lean`.

## Conventions

* Samples. `plawProb primeStarts X E` is `#{1 ≤ n ≤ X : E n}/⌊X⌋` (`primeStarts = false`) or
  `#{p ≤ X prime : E p}/π(X)` (`primeStarts = true`), exactly the normalization of the
  appendix ("The integer and prime samples are normalized by `⌊X⌋` and `π(X)`").
* Inputs are `v = P(n) + b` with `P ∈ ℚ[X]` integer valued (`intEval P n = ⌊P(n)⌋`); the
  scores `pisotScore`, `crankScore` are zero at negative inputs ("At boundedly many initially
  negative inputs, give every digit and score the value zero").
* `L = s log_β X` (`plawL`), Gaussian factor `plawGauss`.
* Uniformity "uniformly for integer `0 ≤ b ≤ C₀X^s` and `k ∈ ℤ`" is a single pair of constants
  `C, X₀` chosen before `X, b, k`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory Filter
open scoped BigOperators Matrix

/-! ## Lemma `a:markov-moments` -/

/-- A finite directed (multi)graph with edge probabilities `p(e) > 0` and row sums one
(Paper: `a:markov-moments`, "Let a finite directed graph have edge probabilities `p(e)>0`
with row sums one"). -/
structure MarkovGraph (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] where
  /-- The initial vertex `i` of an edge `e : i → j` -/
  src : E → V
  /-- The terminal vertex `j` of an edge `e : i → j` -/
  tgt : E → V
  /-- The edge probability `p(e)` -/
  prob : E → ℝ
  prob_pos : ∀ e, 0 < prob e
  row_sum : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => src e = i), prob e = 1

namespace MarkovGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MarkovGraph V E)

/-- The vertex transition matrix `P_{ij} = ∑_{e : i → j} p(e)`. -/
def mat : Matrix V V ℝ := fun i j =>
  ∑ e ∈ Finset.univ.filter (fun e => G.src e = i ∧ G.tgt e = j), G.prob e

/-- The vertex transition matrix is primitive: some power has only positive entries. -/
def Primitive : Prop := ∃ N : ℕ, ∀ i j, 0 < (G.mat ^ N) i j

/-- The probability of a finite edge path (first edge first) from the vertex `i`:
`∏ p(e_k)` if the path starts at `i` and is consecutive, `0` otherwise. -/
def chainWeight : V → List E → ℝ
  | _, [] => 1
  | i, e :: w => if G.src e = i then G.prob e * chainWeight (G.tgt e) w else 0

/-- The expectation of a real function of the first `n` edges of the chain started from the
initial row `ν`. -/
def pathExpect (ν : V → ℝ) (n : ℕ) (F : List E → ℝ) : ℝ :=
  ∑ i, ν i * ∑ w : Fin n → E, G.chainWeight i (List.ofFn w) * F (List.ofFn w)

/-- The expectation of a complex function of the first `n` edges of the chain started from the
initial row `ν`. -/
def pathExpectC (ν : V → ℝ) (n : ℕ) (F : List E → ℂ) : ℂ :=
  ∑ i, (ν i : ℂ) * ∑ w : Fin n → E, (G.chainWeight i (List.ofFn w) : ℂ) * F (List.ofFn w)

/-- `a_i = ∑_{e : i → j} p(e) g(e)`. -/
def rowMean (g : E → ℝ) (i : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => G.src e = i), G.prob e * g e

/-- Paper: `a:markov-moments`, the data `π, h, μ, v`: `π` the stationary probability row,
`μ = πa`, `(I − P)h = a − μ1`, `πh = 0`, and `v` as in (a:markov-variance). -/
def IsPoissonData (g : E → ℝ) (π h : V → ℝ) (μ v : ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ (∀ j, ∑ i, π i * G.mat i j = π j) ∧
    μ = ∑ i, π i * G.rowMean g i ∧
    (∀ i, h i - ∑ j, G.mat i j * h j = G.rowMean g i - μ) ∧ ∑ i, π i * h i = 0 ∧
    v = ∑ i, π i * ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
      G.prob e * (g e - μ + h (G.tgt e) - h i) ^ 2

end MarkovGraph

/-- `Z_n = ∑_{k ≤ n} (g(e_k) − μ)` for the path `e_1, …, e_n`. -/
def markovCentredSum {E : Type} (g : E → ℝ) (μ : ℝ) (w : List E) : ℝ :=
  (w.map fun e => g e - μ).sum

/-! ## Lemma `a:central-comparison` -/

/-- Paper: Lemma `a:central-comparison` ("Central comparison with a retained selector"),
inequality (a:central-error). Real random variables `X, Y` on two probability spaces, a
selector `|χ| ≤ 1` on the space of `X`, `|a| ≤ 1`, an integer `r ≥ 1`, `|Eχ − a| ≤ Δ₀`,
`|E(χX^j) − aEY^j| ≤ Δ_j` (`1 ≤ j < 2r`), `E|Y|^{2r} ≤ M_{2r}`,
`|EX^{2r} − EY^{2r}| ≤ Δ_{2r}`; then for every real `t`
`|E(χe(tX)) − aEe(tY)| ≤ Δ₀ + ∑_{j=1}^{2r−1} (2π|t|)^jΔ_j/j! + (2π|t|)^{2r}(2M_{2r} +
Δ_{2r})/(2r)!`.

Added hypotheses (implicit in the paper, where the expectations are assumed to exist):
`X, Y` are a.e. measurable, `χ` is a.e. strongly measurable, and `X^{2r}, Y^{2r}` are
integrable. -/
def CentralComparisonStatement : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : Ω → ℝ) (Y : Ω' → ℝ) (χ : Ω → ℂ)
    (a : ℂ) (r : ℕ) (Δ : ℕ → ℝ) (M₂ : ℝ),
    AEMeasurable X P → AEMeasurable Y Q → AEStronglyMeasurable χ P →
    (∀ ω, ‖χ ω‖ ≤ 1) → ‖a‖ ≤ 1 → 1 ≤ r →
    Integrable (fun ω => X ω ^ (2 * r)) P → Integrable (fun ω => Y ω ^ (2 * r)) Q →
    ‖(∫ ω, χ ω ∂P) - a‖ ≤ Δ 0 →
    (∀ j : ℕ, 1 ≤ j → j < 2 * r →
      ‖(∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ)‖ ≤ Δ j) →
    (∫ ω, |Y ω| ^ (2 * r) ∂Q) ≤ M₂ →
    |(∫ ω, X ω ^ (2 * r) ∂P) - ∫ ω, Y ω ^ (2 * r) ∂Q| ≤ Δ (2 * r) →
    ∀ t : ℝ,
      ‖(∫ ω, χ ω * e (t * X ω) ∂P) - a * ∫ ω, e (t * Y ω) ∂Q‖ ≤
        Δ 0 + ∑ j ∈ Finset.Ico 1 (2 * r),
            (2 * Real.pi * |t|) ^ j * Δ j / (j.factorial : ℝ) +
          (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) * (2 * M₂ + Δ (2 * r))

/-- The moment comparisons of `a:central-comparison` through order `2r` with a given error
profile `bound j`: the weighted ones for `1 ≤ j < 2r` and the unweighted even one. -/
def CentralMomentErrors {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (X : Ω → ℝ) (Y : Ω' → ℝ) (χ : Ω → ℂ) (a : ℂ) (r : ℕ)
    (bound : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j < 2 * r →
      ‖(∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ)‖ ≤ bound j) ∧
    |(∫ ω, X ω ^ (2 * r) ∂P) - ∫ ω, Y ω ^ (2 * r) ∂Q| ≤ bound (2 * r)

/-- The first error regime `Δ_j ≤ (CL)^j exp(−c(log L)³)`. -/
def centralRegimeOne (C c L : ℝ) (j : ℕ) : ℝ :=
  (C * L) ^ j * Real.exp (-c * Real.log L ^ 3)

/-- The second error regime `Δ_j ≤ L^{j/2} exp(−c(log L)²/log log L)`. -/
def centralRegimeTwo (c L : ℝ) (j : ℕ) : ℝ :=
  L ^ ((j : ℝ) / 2) * Real.exp (-c * Real.log L ^ 2 / Real.log (Real.log L))

/-- The moment order `r = ⌈C₁ log L⌉` of the consequence of `a:central-comparison`. -/
def centralOrder (C₁ L : ℝ) : ℕ := ⌈C₁ * Real.log L⌉₊

/-- Paper: Lemma `a:central-comparison`, "In particular" clause. Fix `K, M, C, c > 0`. For
every sufficiently large fixed `C₁` there are constants such that for all large `L`: if
`r = ⌈C₁ log L⌉`, `E|Y|^{2r} ≤ 4(CL)^r r!`, and all moment errors through order `2r`
(the weighted ones and the unweighted even one) obey one of the two regimes, then uniformly for
`|t| ≤ T = K√(log L/L)` the left side of (a:central-error) is `O(Δ₀ + |t|L^{−M})`.
Here `Δ₀ = |Eχ − a|` (so `Δ₀ = 0` when `a = Eχ`). The constants are independent of the
probability spaces and random variables. Added hypotheses as in
`CentralComparisonStatement`. -/
def CentralComparisonConsequenceStatement : Prop :=
  ∀ K M C c : ℝ, 0 < K → 0 < M → 0 < C → 0 < c →
  ∃ C₁₀ : ℝ, ∀ C₁ : ℝ, C₁₀ ≤ C₁ → ∃ A L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : Ω → ℝ) (Y : Ω' → ℝ) (χ : Ω → ℂ)
      (a : ℂ),
      AEMeasurable X P → AEMeasurable Y Q → AEStronglyMeasurable χ P →
      (∀ ω, ‖χ ω‖ ≤ 1) → ‖a‖ ≤ 1 →
      Integrable (fun ω => X ω ^ (2 * centralOrder C₁ L)) P →
      Integrable (fun ω => Y ω ^ (2 * centralOrder C₁ L)) Q →
      (∫ ω, |Y ω| ^ (2 * centralOrder C₁ L) ∂Q) ≤
        4 * (C * L) ^ centralOrder C₁ L * ((centralOrder C₁ L).factorial : ℝ) →
      (CentralMomentErrors P Q X Y χ a (centralOrder C₁ L) (centralRegimeOne C c L) ∨
        CentralMomentErrors P Q X Y χ a (centralOrder C₁ L) (centralRegimeTwo c L)) →
      ∀ t : ℝ, |t| ≤ K * Real.sqrt (Real.log L / L) →
        ‖(∫ ω, χ ω * e (t * X ω) ∂P) - a * ∫ ω, e (t * Y ω) ∂Q‖ ≤
          ‖(∫ ω, χ ω ∂P) - a‖ + A * |t| * L ^ (-M)

/-- Paper: Lemma `a:central-comparison`, last sentence: "For a fixed-dimensional vector the
statement applies to each direction `X = ∑_i b_iX_i`, `Y = ∑_i b_iY_i`, `|b_i| ≤ 1`, provided
all displayed hypotheses hold uniformly in that direction." The constants depend only on
`K, M, C, c, C₁`. -/
def CentralComparisonDirectionalStatement : Prop :=
  ∀ K M C c : ℝ, 0 < K → 0 < M → 0 < C → 0 < c →
  ∃ C₁₀ : ℝ, ∀ C₁ : ℝ, C₁₀ ≤ C₁ → ∃ A L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    ∀ (d : ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
      (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : Ω → Fin d → ℝ)
      (Y : Ω' → Fin d → ℝ) (χ : Ω → ℂ) (a : ℂ),
      (∀ ω, ‖χ ω‖ ≤ 1) → ‖a‖ ≤ 1 → AEStronglyMeasurable χ P →
      ∀ b : Fin d → ℝ, (∀ i, |b i| ≤ 1) →
      AEMeasurable (fun ω => ∑ i, b i * X ω i) P → AEMeasurable (fun ω => ∑ i, b i * Y ω i) Q →
      Integrable (fun ω => (∑ i, b i * X ω i) ^ (2 * centralOrder C₁ L)) P →
      Integrable (fun ω => (∑ i, b i * Y ω i) ^ (2 * centralOrder C₁ L)) Q →
      (∫ ω, |∑ i, b i * Y ω i| ^ (2 * centralOrder C₁ L) ∂Q) ≤
        4 * (C * L) ^ centralOrder C₁ L * ((centralOrder C₁ L).factorial : ℝ) →
      (CentralMomentErrors P Q (fun ω => ∑ i, b i * X ω i) (fun ω => ∑ i, b i * Y ω i) χ a
          (centralOrder C₁ L) (centralRegimeOne C c L) ∨
        CentralMomentErrors P Q (fun ω => ∑ i, b i * X ω i) (fun ω => ∑ i, b i * Y ω i) χ a
          (centralOrder C₁ L) (centralRegimeTwo c L)) →
      ∀ t : ℝ, |t| ≤ K * Real.sqrt (Real.log L / L) →
        ‖(∫ ω, χ ω * e (t * ∑ i, b i * X ω i) ∂P) - a * ∫ ω, e (t * ∑ i, b i * Y ω i) ∂Q‖ ≤
          ‖(∫ ω, χ ω ∂P) - a‖ + A * |t| * L ^ (-M)

/-! ## Lemma `a:lattice-inversion` -/

section Lattice

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

/-- The residue event `S ≡ r` (componentwise modulo `D_i`). -/
def latResidueSet (S : Ω → Fin d → ℤ) (Dm : Fin d → ℕ) (r : Fin d → ℤ) : Set Ω :=
  {ω | ∀ i, S ω i ≡ r i [ZMOD (Dm i : ℤ)]}

/-- `ν̂_r(t) = ∫ e(t·S) dν_r`, `ν_r = 1_{S ≡ r} ν`. -/
def latFourier (ν : Measure Ω) (S : Ω → Fin d → ℤ) (Dm : Fin d → ℕ) (r : Fin d → ℤ)
    (t : Fin d → ℝ) : ℂ :=
  ∫ ω in latResidueSet S Dm r, e (∑ i, t i * (S ω i : ℝ)) ∂ν

/-- `ρ_r = ν_r(1)`. -/
def latMass (ν : Measure Ω) (S : Ω → Fin d → ℤ) (Dm : Fin d → ℕ) (r : Fin d → ℤ) : ℝ :=
  (ν (latResidueSet S Dm r)).toReal

end Lattice

/-- The fundamental box `𝓕 = ∏_i [−1/(2D_i), 1/(2D_i)]`. -/
def latFundamental {d : ℕ} (Dm : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {t | ∀ i, |t i| ≤ 1 / (2 * (Dm i : ℝ))}

/-- The main term of (a:lattice-law):
`(∏D_i)ρ (2π)^{−d/2}(det Σ)^{−1/2} exp(−½(k − m)ᵀΣ^{−1}(k − m))`. -/
def latGaussMain {d : ℕ} (Dm : Fin d → ℕ) (ρ : ℝ) (m : Fin d → ℝ)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (k : Fin d → ℤ) : ℝ :=
  (∏ i, (Dm i : ℝ)) * ρ / ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt Sig.det) *
    Real.exp (-(1 / 2) * ((fun i => (k i : ℝ) - m i) ⬝ᵥ (Sig⁻¹ *ᵥ fun i => (k i : ℝ) - m i)))

/-- Paper: Lemma `a:lattice-inversion` ("Local inversion on a fixed lattice"). Fix `d ≥ 1`,
integers `D_i ≥ 1`, `c₀, C₀`, `A, B, c > 0` and `M > 0`; for every sufficiently large `K` there
is a constant such that: for every `L ≥ 3`, every positive measure `ν` of mass at most one on an
integer vector `S`, every `m ∈ ℝ^d`, every real symmetric `Σ` with `c₀L I ≤ Σ ≤ C₀L I` and all
`w, δ ≥ 0`, if uniformly in `r`
`|ν̂_r(t)| ≤ AL^B exp(−cL‖t‖²_∞)` on `𝓕` and
`ν̂_r(t) = ρ_r e(t·m) exp(−2π²tᵀΣt) + O(A(w‖t‖_∞ + δ))` for `‖t‖_∞ ≤ T = K√(log L/L)`
(the `O` written with constant one, which is no loss since `A` is arbitrary), then uniformly
for every `k ∈ ℤ^d`
`ν(S = k) = (∏D_i)ρ_{[k]}(2π)^{−d/2}(det Σ)^{−1/2}exp(−½(k−m)ᵀΣ^{−1}(k−m)) + E` with
`E = O(wT^{d+1} + δT^d + L^{−M})`,
with constants independent of `ν, S, m, Σ, w, δ, k` and the masses `ρ_r` (empty classes
included). The residue vectors `r` are integer representatives; positive definiteness of `Σ`
follows from `c₀L I ≤ Σ`. -/
def LatticeInversionStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (Dm : Fin d → ℕ), (∀ i, 1 ≤ Dm i) →
  ∀ c₀ C₀ A B c M : ℝ, 0 < c₀ → 0 < C₀ → 0 < A → 0 < B → 0 < c → 0 < M →
  ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∃ Cerr : ℝ, ∀ L : ℝ, 3 ≤ L →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω), ν Set.univ ≤ 1 →
    ∀ S : Ω → Fin d → ℤ, Measurable S →
    ∀ (m : Fin d → ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ), Sig.transpose = Sig →
      (∀ x : Fin d → ℝ, c₀ * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x) ∧
        x ⬝ᵥ (Sig *ᵥ x) ≤ C₀ * L * (∑ i, x i ^ 2)) →
    ∀ w δ : ℝ, 0 ≤ w → 0 ≤ δ →
      (∀ r : Fin d → ℤ, ∀ t ∈ latFundamental Dm,
        ‖latFourier ν S Dm r t‖ ≤ A * L ^ B * Real.exp (-c * L * ‖t‖ ^ 2)) →
      (∀ r : Fin d → ℤ, ∀ t : Fin d → ℝ, ‖t‖ ≤ K * Real.sqrt (Real.log L / L) →
        ‖latFourier ν S Dm r t -
            (latMass ν S Dm r : ℂ) * e (∑ i, t i * m i) *
              (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℂ)‖ ≤
          A * (w * ‖t‖ + δ)) →
      ∀ k : Fin d → ℤ,
        |(ν (S ⁻¹' {k})).toReal - latGaussMain Dm (latMass ν S Dm k) m Sig k| ≤
          Cerr * (w * (K * Real.sqrt (Real.log L / L)) ^ (d + 1) +
            δ * (K * Real.sqrt (Real.log L / L)) ^ d + L ^ (-M))

/-- Paper: Section `a:local-tools`, final observation (after `a:lattice-inversion`): "To
check the off-centre hypothesis one may instead use, on the full torus,
`|ν̂(t)| ≤ AL^B exp(−cL max_i ‖D_it_i‖²_𝕋)`. [...] On `𝓕` they are at least `‖t‖_∞`, giving the
required bound for every `ν_r`." The bound with `max_i` is written as one bound for each `i`
(equivalent, since `exp(−cL max_i x_i²) = min_i exp(−cL x_i²)`). -/
def LatticeTorusOffCentreStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (Dm : Fin d → ℕ), (∀ i, 1 ≤ Dm i) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (S : Ω → Fin d → ℤ), Measurable S →
  ∀ A B c L : ℝ, 0 ≤ c → 0 < L →
    (∀ (t : Fin d → ℝ) (i : Fin d),
      ‖∫ ω, e (∑ i, t i * (S ω i : ℝ)) ∂ν‖ ≤
        A * L ^ B * Real.exp (-c * L * circleNorm ((Dm i : ℝ) * t i) ^ 2)) →
    ∀ r : Fin d → ℤ, ∀ t ∈ latFundamental Dm,
      ‖latFourier ν S Dm r t‖ ≤ A * L ^ B * Real.exp (-c * L * ‖t‖ ^ 2)

/-! ## Lemma `a:readout-smoothing` (`appendices/tools.tex`) -/

/-- The one-dimensional Fejér kernel `F_K(t) = K^{−1}|∑_{0 ≤ j < K} e(jt)|²` on `𝕋 = ℝ/ℤ`
(Paper, `appendices/tools.tex`, "the Fejér kernels `K^{−1}|∑_{j∈[K]} e(jx)|²`"). -/
def fejerKernel1 (K : ℕ) (t : UnitAddCircle) : ℝ :=
  (K : ℝ)⁻¹ * ‖∑ j ∈ Finset.range K, fourier (j : ℤ) t‖ ^ 2

/-- The product Fejér kernel `∏_i F_K(x_i)` on `𝕋^ι`. -/
def fejerKernelProd {ι : Type} [Fintype ι] (K : ℕ) (x : UnitAddTorus ι) : ℝ :=
  ∏ i, fejerKernel1 K (x i)

/-- The product Fejér convolution `f_K(x) = ∫ ∏_i F_K(x_i − y_i) f(y) dy` (Haar measure). -/
def fejerSmooth {ι : Type} [Fintype ι] (K : ℕ) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :
    ℂ :=
  ∫ y, (fejerKernelProd K (x - y) : ℂ) * f y

/-- The Fourier multiplier of the product Fejér kernel, `∏_i (1 − |k_i|/K)_+`. -/
def fejerWeight {ι : Type} [Fintype ι] (K : ℕ) (k : ι → ℤ) : ℝ :=
  ∏ i, max 0 (1 - |(k i : ℝ)| / K)

/-- The frequency box `{k ∈ ℤ^ι : ‖k‖_∞ ≤ K}`, of cardinality `(2K + 1)^{|ι|}`. -/
def torusBox {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K

/-- Paper: Lemma `a:readout-smoothing` ("One boundary estimate for bounded readouts",
`appendices/tools.tex`). Fix `d = |ι| ≥ 1`. Let `f : 𝕋^d → ℂ` be Borel measurable with
`|f| ≤ 1`, constant off its closed jump set `Γ` on every connected component, with
`|Γ_δ| ≤ Bδ` for `0 < δ ≤ 1/8` and `B ≥ 1` (`Γ_δ` its `ℓ^∞` neighbourhood, the open
`δ`-thickening in the sup metric of `𝕋^d`). Let `ν` be a positive measure of mass at most one
with `|ν̂(k)| ≤ e` for `0 < ‖k‖_∞ ≤ K`, `K ≥ 2` an integer. For the product Fejér convolution
`f_K`, (cllt:readout-error) `‖f − f_K‖_{L¹(ν)} + |∫f dν − ν(1)∫f dx| ≪_d BK^{−1/8} + K^d e`; its
supremum is at most one and its absolute coefficient mass at most `(2K + 1)^d`. The constant
depends only on `ι`. The coefficients are made explicit: `f_K = ∑_{‖k‖_∞ ≤ K} w_K(k) f̂(k) e(k·x)`
with the Fejér weights `w_K(k)` (`w_K(0) = 1`, so the constant coefficient is `∫ f`). The
estimate includes arbitrary values and atoms on `Γ` (no hypothesis on `f|_Γ` or on `ν(Γ)`); for
an indicator `f = 1_A` the second term gives "its sample mass is at most its Haar mass plus the
displayed error". The bound `e` is called `η` here (`e` is the additive character). -/
def ReadoutSmoothingStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι],
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : UnitAddTorus ι → ℂ) (Γ : Set (UnitAddTorus ι)) (B : ℝ)
      (ν : Measure (UnitAddTorus ι)) (K : ℕ) (η : ℝ),
      Measurable f → (∀ x, ‖f x‖ ≤ 1) → IsClosed Γ →
      (∀ x ∈ Γᶜ, ∀ y ∈ connectedComponentIn Γᶜ x, f y = f x) →
      1 ≤ B →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
        volume (Metric.thickening δ Γ) ≤ ENNReal.ofReal (B * δ)) →
      ν Set.univ ≤ 1 → 2 ≤ K →
      (∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ x, UnitAddTorus.mFourier k x ∂ν‖ ≤ η) →
      (∫ x, ‖f x - fejerSmooth K f x‖ ∂ν) +
            ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ ≤
          C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ Fintype.card ι * η) ∧
        (∀ x, ‖fejerSmooth K f x‖ ≤ 1) ∧
        (∀ x, fejerSmooth K f x =
          ∑ k ∈ torusBox K,
            ((fejerWeight K k : ℂ) * UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourier k x) ∧
        ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * UnitAddTorus.mFourierCoeff f k‖ ≤
          (2 * (K : ℝ) + 1) ^ Fintype.card ι

/-- Paper: Lemma `a:readout-smoothing`, telescoping addendum: "For several possibly dependent
coordinates, telescoping bounds the mean error in a product by the sum of these individual
errors. If the readouts have common bound `A` instead, normalize first and multiply this error
by `A^j` for `j` factors." For readouts `f_i` and approximations `g_i` bounded by `A` on any
finite measure space, `∫|∏f_i − ∏g_i| dν ≤ A^{j−1}∑_i ∫|f_i − g_i| dν` with `j = |s|` (which is
`A^j` times the sum of the normalized errors `∫|f_i/A − g_i/A| dν`). -/
def ReadoutProductStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν] (α : Type)
    (s : Finset α) (f g : α → Ω → ℂ) (A : ℝ), 0 ≤ A →
    (∀ i ∈ s, AEStronglyMeasurable (f i) ν) → (∀ i ∈ s, AEStronglyMeasurable (g i) ν) →
    (∀ i ∈ s, ∀ ω, ‖f i ω‖ ≤ A) → (∀ i ∈ s, ∀ ω, ‖g i ω‖ ≤ A) →
    ∫ ω, ‖∏ i ∈ s, f i ω - ∏ i ∈ s, g i ω‖ ∂ν ≤
      A ^ (s.card - 1) * ∑ i ∈ s, ∫ ω, ‖f i ω - g i ω‖ ∂ν

/-! ## Samples, scores and the local law of `cllt:pllt` -/

open Classical in
/-- The sample count `∑_{1 ≤ n ≤ X, E n} h(n)`, `h = 1` (`primeStarts = false`) or
`h = 1_prime` (`primeStarts = true`). -/
def plawCount (primeStarts : Bool) (X : ℝ) (E : ℕ → Prop) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if E n then (mainSamplingWeight primeStarts).value n else 0

/-- The sample probability `Pr_X`, normalized by `⌊X⌋` or `π(X)` (Paper, Appendix
`cllt:appendix`, first paragraph). -/
def plawProb (primeStarts : Bool) (X : ℝ) (E : ℕ → Prop) : ℝ :=
  plawCount primeStarts X E / (mainBaseline ⌊X⌋₊ primeStarts : ℝ)

/-- `L = s log_β X`. -/
def plawL (β : ℝ) (s : ℕ) (X : ℝ) : ℝ := (s : ℝ) * Real.logb β X

/-- The Gaussian factor `exp(−(k − μL)²/(2σ²L))/√(2πσ²L)`. -/
def plawGauss (μ σsq L : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-((k : ℝ) - μ * L) ^ 2 / (2 * σsq * L)) / Real.sqrt (2 * Real.pi * σsq * L)

/-- The residue probability `Pr_X(z(P(n) + b) ≡ k (mod D))` as a function of `X, b, k`. -/
def plawResidue (primeStarts : Bool) (D : ℕ) (z : ℤ → ℤ) (P : Polynomial ℚ) :
    ℝ → ℕ → ℤ → ℝ :=
  fun X b k => plawProb primeStarts X (fun n => z (intEval P n + b) ≡ k [ZMOD (D : ℤ)])

/-- The local law (cllt:plltformula) with a given residue factor `ρ(X, b, k)`:
`Pr_X(z(P(n)+b) = k) = Dρ(X,b,k) exp(−(k−μL)²/(2σ²L))/√(2πσ²L) + O((log L)^{12}/L)`,
uniformly for integer `0 ≤ b ≤ C₀X^s` and `k ∈ ℤ`. -/
def PlltLocalLawWith (β : ℝ) (D : ℕ) (μ σsq : ℝ) (z : ℤ → ℤ) (P : Polynomial ℚ) (C₀ : ℝ)
    (primeStarts : Bool) (ρ : ℝ → ℕ → ℤ → ℝ) : Prop :=
  ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ k : ℤ,
    |plawProb primeStarts X (fun n => z (intEval P n + b) = k) -
        (D : ℝ) * ρ X b k * plawGauss μ σsq (plawL β P.natDegree X) k| ≤
      C * Real.log (plawL β P.natDegree X) ^ 12 / plawL β P.natDegree X

/-- The local law (cllt:plltformula) with the exact residue probability. -/
def PlltLocalLaw (β : ℝ) (D : ℕ) (μ σsq : ℝ) (z : ℤ → ℤ) (P : Polynomial ℚ) (C₀ : ℝ)
    (primeStarts : Bool) : Prop :=
  PlltLocalLawWith β D μ σsq z P C₀ primeStarts (plawResidue primeStarts D z P)

/-- Paper: `cllt:pllt`, last sentence: "For each fixed `b`, every sufficiently large integer
in a class of positive limiting prime probability occurs as `z(P(p)+b)` at a prime `p`."
"Positive limiting prime probability" is written as a positive lower bound for all large `X`
(implied by a positive limit; the existence of the limit is not needed). -/
def PlltPrimeAttainment (D : ℕ) (z : ℤ → ℤ) (P : Polynomial ℚ) : Prop :=
  ∀ (b : ℕ) (r : ℤ),
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, δ ≤ plawResidue true D z P X b r) →
    ∀ᶠ k : ℤ in atTop, k ≡ r [ZMOD (D : ℤ)] → ∃ p : ℕ, p.Prime ∧ z (intEval P p + b) = k

/-! ### The cap chain and the constants of (cllt:pvariance) -/

/-- The edge probability `p(c, j) = c'/(βc)`, `c' = min(1, βc − j)` (Section `cllt:pmarkov`). -/
def capProb (β c : ℝ) (j : ℕ) : ℝ := capStep β c j / (β * c)

open Classical in
/-- The cap transition matrix `M_{cc'} = ∑_{j < βc, min(1, βc−j) = c'} p(c, j)`. -/
def capTrans (β c c' : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌈β * c⌉₊, if capStep β c j = c' then capProb β c j else 0

/-- `a(c) = ∑_j p(c, j) j`. -/
def capMean (β c : ℝ) : ℝ := ∑ j ∈ Finset.range ⌈β * c⌉₊, capProb β c j * (j : ℝ)

/-- Paper: Section `cllt:pmarkov`, (cllt:pvariance). `μ, σsq` are the constants `μ_+, σ_+²`
of the cap chain on the (finite) set `caps β` of reachable caps: edges `c → c' = min(1, βc − j)`
for the digits `0 ≤ j < βc` with probability `p(c, j) = c'/(βc)`; `π` its stationary
probability, `a(c) = ∑_j p(c,j)j`, `μ_+ = πa`, `(1 − M)h = a − μ_+1`, `πh = 0` and
`σ_+² = ∑_c π_c ∑_j p(c,j)(j − μ_+ + h(c') − h(c))²`. (The paper calls the auxiliary column
`b`; it is `h` here, `b` being the shift.) -/
def PlltCapConstants (β μ σsq : ℝ) : Prop :=
  ∃ (K : Finset ℝ) (π h : ℝ → ℝ), (K : Set ℝ) = caps β ∧
    (∀ c ∈ K, 0 ≤ π c) ∧ ∑ c ∈ K, π c = 1 ∧
    (∀ c' ∈ K, ∑ c ∈ K, π c * capTrans β c c' = π c') ∧
    μ = ∑ c ∈ K, π c * capMean β c ∧
    (∀ c ∈ K, h c - ∑ c' ∈ K, capTrans β c c' * h c' = capMean β c - μ) ∧
    ∑ c ∈ K, π c * h c = 0 ∧
    σsq = ∑ c ∈ K, π c * ∑ j ∈ Finset.range ⌈β * c⌉₊,
      capProb β c j * ((j : ℝ) - μ + h (capStep β c j) - h c) ^ 2

/-- The two scores of `cllt:pllt`: `z_+(v)` (the digits at nonnegative powers of the genuine
greedy expansion of `v`, i.e. `pisotScore β 1`), or a rank score `z_G` with positive
multiplicities `m(a)` at the reachable caps, a fixed integral terminal table `b_*` and the exact
eventual trace hypothesis (c:rank-trace) with `c ∈ ℚ(β)`, `c > 0`. -/
def PlltScore (β : ℝ) [Fact (IsIntegral ℤ β)] (z : ℤ → ℤ) : Prop :=
  z = (fun v => (pisotScore β 1 v : ℤ)) ∨
    ∃ (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : Fld β), (∀ a ∈ caps β, 0 < m a) ∧
      0 < (c : ℝ) ∧ CRankTrace β m c ∧ z = crankScore β m bstar

/-- Paper: Theorem `cllt:pllt` (= `cllt:gllt`, "Pisot and rank local laws"). Let `β > 1` be
a nonintegral Pisot number, `D = |f(1)|`. The constants `μ_+, σ_+²` of (cllt:pvariance) exist,
and for them: `μ_+ > 0`, `σ_+² > 0`, and for either `z = z_+` or `z = z_G` (rank digits with a
fixed integral terminal table under (c:rank-trace), arbitrary fixed positive terminal
multiplicities), every integer-valued `P` of degree `s ≥ 1` with positive leading coefficient,
every `C₀` and either sample, uniformly for integer `0 ≤ b ≤ C₀X^s` and `k ∈ ℤ`,
(cllt:plltformula) `Pr_X(z(P(n)+b) = k) = D Pr_X(z(P(n)+b) ≡ k (mod D))
exp(−(k−μ_+L)²/(2σ_+²L))/√(2πσ_+²L) + O((log L)^{12}/L)`, `L = s log_β X`; and the prime
attainment clause holds. The constants are the same in both systems because they are defined
from `β` alone. (`C₀ > 0` is not required; for `C₀ ≤ 0` the law is a special case.) -/
def PlltStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (∃ μ σsq : ℝ, PlltCapConstants β μ σsq) ∧
    ∀ μ σsq : ℝ, PlltCapConstants β μ σsq →
      0 < μ ∧ 0 < σsq ∧
      ∀ z : ℤ → ℤ, PlltScore β z →
      ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
        (∀ (C₀ : ℝ) (primeStarts : Bool),
          PlltLocalLaw β (resonanceD β) μ σsq z P C₀ primeStarts) ∧
        PlltPrimeAttainment (resonanceD β) z P

/-- Paper: Theorem `cllt:pllt`, the sentence "The residue probability may be replaced by its
finite common-torus formula in Proposition `c:pisot-resonance` or `c:rank-resonance`, within
the displayed error. The limiting value may also be used, with Dirichlet GRH for this
quantitative replacement on the prime sample." Stated for an arbitrary replacement `ρ'` that
approximates the residue probability with a power error, uniformly for `0 ≤ b ≤ C₀X^s` and all
residues; the torus formula (c:pisot-resonance-formula) and the limiting values of the two
propositions (`PisotResidues`; GRH for the prime limiting value) are the intended instances. -/
def PlltResonanceReplacementStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ μ σsq : ℝ, PlltCapConstants β μ σsq →
    ∀ z : ℤ → ℤ, PlltScore β z →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (C₀ : ℝ) (primeStarts : Bool) (ρ' : ℝ → ℕ → ℤ → ℝ),
      (∃ C' c' X₁ : ℝ, 0 < c' ∧ ∀ X : ℝ, X₁ ≤ X → ∀ b : ℕ,
        (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ k : ℤ,
          |ρ' X b k - plawResidue primeStarts (resonanceD β) z P X b k| ≤ C' * X ^ (-c')) →
      PlltLocalLawWith β (resonanceD β) μ σsq z P C₀ primeStarts ρ'

/-! ## Multinacci ranks (Corollaries `c:multinacci` and `cllt:multinacci`) -/

/-- `f_k(x) = x^k − x^{k−1} − ⋯ − x − 1`. -/
def mnPoly (k : ℕ) : Polynomial ℤ := Polynomial.X ^ k - ∑ i ∈ Finset.range k, Polynomial.X ^ i

/-- `G_0, …, G_{k−1} = 1, 2, …, 2^{k−1}` and `G_i = G_{i−1} + ⋯ + G_{i−k}` thereafter. -/
def mnG (k : ℕ) (i : ℕ) : ℕ :=
  if h : i < k then 2 ^ i else ∑ j : Fin k, mnG k (i - (j + 1))
termination_by i
decreasing_by omega

/-- A binary word, given by the set `e` of positions of its ones, has no `k` consecutive
ones. -/
def MnNoRun (k : ℕ) (e : Finset ℕ) : Prop := ∀ i : ℕ, ∃ j < k, i + j ∉ e

/-- The standard multinacci digit sum `z_G` in the increasing rank enumeration: the rank score
in the standard convention `m(a) = 1`, `b_* = 0` (Section `c:ranks`). -/
def mnScore (β : ℝ) : ℤ → ℤ := crankScore β (fun _ => 1) (fun _ _ => 0)

/-- Paper: Corollary `c:multinacci`, structural part (first paragraph and proof): for `k ≥ 2`,
`f_k` is irreducible, it has a unique root `β_k > 1`, the binary words with no `k` consecutive
ones represent the natural numbers uniquely by `v = ∑ e_iG_i`, and for `β = β_k`:
`β < 2`, `β` is a Pisot unit with minimal polynomial `f_k` (`N_β = 1`), `D = |f_k(1)| = k − 1`,
the legal language of the cap recursion is exactly the binary no-`k`-ones language, the rank
counts of Section `c:ranks` (standard convention) are the `G_i`, `G_i = Tr(cβ^i)` for every
`i ≥ 0` with `c ∈ ℚ(β)`, `c > 0` (the exact trace relation (c:rank-trace) with `i₀ = 0`),
and the rank object of `v` is its representation word with digit sum `z_G(v) = ∑ e_i`.
(The `Fact (IsIntegral ℤ β)` binder is implied by `f_k(β) = 0`; it only provides the trace on
`ℚ(β)`.) -/
def MultinacciStructureStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Irreducible (mnPoly k) ∧
    (∃! β : ℝ, 1 < β ∧ Polynomial.aeval β (mnPoly k) = 0) ∧
    (∀ v : ℕ, ∃! e : Finset ℕ, MnNoRun k e ∧ v = ∑ i ∈ e, mnG k i) ∧
    ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], 1 < β → Polynomial.aeval β (mnPoly k) = 0 →
      β < 2 ∧ IsPisot β ∧ minpoly ℤ β = mnPoly k ∧ cfprmNβ β = 1 ∧ resonanceD β = k - 1 ∧
      (∀ w : List ℕ, Legal β w ↔ (∀ x ∈ w, x ≤ 1) ∧ ¬ List.replicate k 1 <:+: w) ∧
      (∀ i : ℕ, crankG β (fun _ => 1) i = mnG k i) ∧
      (∃ c : Fld β, 0 < (c : ℝ) ∧ ∀ i : ℕ,
        (mnG k i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)) ∧
      ∀ (v : ℕ) (e : Finset ℕ), MnNoRun k e → v = ∑ i ∈ e, mnG k i →
        (crankObjOf β (fun _ => 1) v).1 =
            (List.range (v + 1)).reverse.map (fun i => if i ∈ e then 1 else 0) ∧
          mnScore β v = e.card

/-- Paper: Corollary `c:multinacci`, "the rank character [...] theorem[s] apply with
`D = k − 1`": the bound (c:pisot-character-bound) of Theorem `c:rank-character` for the
multinacci digit sum, with obstruction `D = k − 1`. -/
def MultinacciCharacterStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 1 < β → Polynomial.aeval β (mnPoly k) = 0 →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k' : ℕ,
    CCharScoreBound (mnScore β) (k - 1) P S k'

/-- Paper: Corollary `c:multinacci` ("For a single polynomial input, on integers or primes,
every fixed digit-sum residue has mass `Pr_X(z_G(P(n)+b) ≡ r (mod m)) = 1/m + O_m(X^{−η_m})`
uniformly in `b ≥ 0`") and the same sentence of Corollary `cllt:multinacci`. In the paper this
is (c:rank-congruence) of Proposition `c:rank-resonance` with `H₀ = 1`. -/
def MultinacciResidueStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 1 < β → Polynomial.aeval β (mnPoly k) = 0 →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ m : ℕ, 1 ≤ m →
    ∃ η C : ℝ, 0 < η ∧ ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X → ∀ (b : ℕ) (r : ℤ),
      |plawProb primeStarts X (fun n => mnScore β (intEval P n + b) ≡ r [ZMOD (m : ℤ)]) -
          1 / (m : ℝ)| ≤ C * X ^ (-η)

/-- Paper: Corollary `c:multinacci`, "For words at several input positions the exact residual
law is that of Proposition `c:rank-resonance`; it is uniform when `(m, k−1) = 1`": the uniform
joint law `m^{−|S|}` for coprime moduli (from Theorem `c:rank-character` and Corollary
`c:preperiod-residue` with `g₀ = 1`), uniformly in the shifts `b_j ≥ 0` and the residues. The
general joint law of Proposition `c:rank-resonance` is in `PisotResidues`. -/
def MultinacciJointCoprimeStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 1 < β → Polynomial.aeval β (mnPoly k) = 0 →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) →
  ∀ m : ℕ, 1 ≤ m → Nat.Coprime m (k - 1) →
    ∃ η C : ℝ, 0 < η ∧ ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X → ∀ (b : ℕ → ℕ) (a : ℕ → ℤ),
      |plawProb primeStarts X
          (fun n => ∀ j ∈ S, mnScore β (intEval P (n + j) + b j) ≡ a j [ZMOD (m : ℤ)]) -
        (1 / (m : ℝ)) ^ S.card| ≤ C * X ^ (-η)

/-- Paper: Corollary `c:multinacci`, "In particular the two single-input Tribonacci parity
masses are both `1/2`, including at polynomial prime inputs" (`k = 3`, `m = 2`). -/
def TribonacciParityStatement : Prop :=
  ∀ β : ℝ, 1 < β → Polynomial.aeval β (mnPoly 3) = 0 →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∃ η C : ℝ, 0 < η ∧ ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X → ∀ (b : ℕ) (r : ℤ),
      |plawProb primeStarts X (fun n => mnScore β (intEval P n + b) ≡ r [ZMOD 2]) - 1 / 2| ≤
        C * X ^ (-η)

/-- Paper: Corollary `c:multinacci`, "Finite automata on these rank words satisfy Theorems
`c:finite-state-orbit` and `c:finite-state-primes`, with the latter's stated progression-mean
assumption": every finite-state output (read in either direction, leading zeros deleted, with a
prescribed value at zero; the output may also see the terminal cap and copy) on the multinacci
rank words has the conclusions of master:C (ii) and (iii) (`N = N_β = 1`; the progression-mean
assumption is part of `CXStmtPartThreeConcl`). -/
def MultinacciAutomataStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 1 < β → Polynomial.aeval β (mnPoly k) = 0 →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (δ : Fin (⌊β⌋₊ + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℝ → ℕ → ℂ) (z : Option ℂ),
    CXStmtPartTwoConcl (cxstmtPrescribe (cxstmtRankSeq β (fun _ => 1) δ s₀ dir o) z) ∧
      CXStmtPartThreeConcl (cxstmtPrescribe (cxstmtRankSeq β (fun _ => 1) δ s₀ dir o) z) 1

/-- Paper: Corollary `c:multinacci` ("Multinacci ranks and finite-state outputs"), all
assertions. -/
def CMultinacciStatement : Prop :=
  MultinacciStructureStatement ∧ MultinacciCharacterStatement ∧ MultinacciResidueStatement ∧
    MultinacciJointCoprimeStatement ∧ TribonacciParityStatement ∧ MultinacciAutomataStatement

/-- Paper: Corollary `cllt:multinacci` ("Multinacci ranks, including Tribonacci"). For `r ≥ 2`
(written `k` here), `β` the positive root of `f_k` and `z_G` the standard multinacci digit
sum: for every fixed modulus `m` every residue has probability `1/m + O_m(X^{−c_m})` at
`P(n) + b` on both samples (uniformly in `b ≥ 0`); consequently the resonance multiplier in
(cllt:plltformula) is one within its displayed error, i.e. `Pr_X(z_G(P(n)+b) = k') =
exp(−(k'−μ_+L)²/(2σ_+²L))/√(2πσ_+²L) + O((log L)^{12}/L)` uniformly for `0 ≤ b ≤ C₀X^s`;
and for each fixed `b ≥ 0` every sufficiently large integer occurs as `z_G(P(p)+b)` at a prime
`p`. For `k = 3` this is the Tribonacci case of [DMS, Problem 8]. -/
def CLLTMultinacciStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, 1 < β → Polynomial.aeval β (mnPoly k) = 0 →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ m : ℕ, 1 ≤ m →
      ∃ η C : ℝ, 0 < η ∧ ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X → ∀ (b : ℕ) (r : ℤ),
        |plawProb primeStarts X (fun n => mnScore β (intEval P n + b) ≡ r [ZMOD (m : ℤ)]) -
            1 / (m : ℝ)| ≤ C * X ^ (-η)) ∧
    (∀ μ σsq : ℝ, PlltCapConstants β μ σsq → ∀ (C₀ : ℝ) (primeStarts : Bool),
      ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ k' : ℤ,
        |plawProb primeStarts X (fun n => mnScore β (intEval P n + b) = k') -
            plawGauss μ σsq (plawL β P.natDegree X) k'| ≤
          C * Real.log (plawL β P.natDegree X) ^ 12 / plawL β P.natDegree X) ∧
    ∀ b : ℕ, ∀ᶠ k' : ℤ in atTop, ∃ p : ℕ, p.Prime ∧ mnScore β (intEval P p + b) = k'

/-! ## The rank congruence -/

/-- `H₀ = gcd(D, G_1 − 1, …, G_{d−1} − 1)` of Proposition `c:rank-resonance` (the paper proves
that it equals `gcd_{i ≥ 0}(G_i − 1)` when (c:rank-trace) holds from `i₀ = 0`), for the rank
counts `G_i = crankG β m i`. -/
def rankH0 (β : ℝ) (m : ℝ → ℕ) : ℕ :=
  Nat.gcd (resonanceD β)
    ((Finset.Ico 1 (minpoly ℤ β).natDegree).gcd fun i => crankG β m i - 1)

/-- Paper: Proposition `c:rank-resonance`, (c:rank-congruence), in the form used by the
residue assertions of `c:multinacci` and `cllt:multinacci`: standard convention, (c:rank-trace)
from `i₀ = 0`; if `(gcd(m, D), N_β) = 1` and `g₁ = (m, H₀)`, then at one polynomial input
`v = P(n) + b`, on integers or primes, `Pr_X(z_G(v) ≡ a (mod m)) = (g₁/m)Pr_X(v ≡ a (mod g₁))
+ O_m(X^{−c_m})`, uniformly in `b ≥ 0` (the uniformity asserted in `c:multinacci`). Proved as
`rankCongruenceInput_holds` in `PisotResidues/RankCongruence.lean`; `MultinacciResidueStatement` is
derived from it. -/
def RankCongruenceInput : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ c : Fld β, 0 < (c : ℝ) →
    (∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)) →
  ∀ m : ℕ, 1 ≤ m → Nat.Coprime (Nat.gcd m (resonanceD β)) (cfprmNβ β) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∃ η C : ℝ, 0 < η ∧ ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X → ∀ (b : ℕ) (a : ℤ),
      |plawProb primeStarts X (fun n =>
            crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) ≡ a [ZMOD (m : ℤ)]) -
          ((Nat.gcd m (rankH0 β (fun _ => 1)) : ℕ) : ℝ) / (m : ℝ) *
            plawProb primeStarts X (fun n =>
              intEval P n + b ≡ a [ZMOD ((Nat.gcd m (rankH0 β (fun _ => 1)) : ℕ) : ℤ)])| ≤
        C * X ^ (-η)

end GelfondSarnak.LocalLaws
