import GelfondSarnak.Morphic.LogFactorsBasic

/-!
# The four inputs of Proposition `d:log-factors`

Paper, Appendix E, subsection on logarithmic phases. The proof of Proposition
`d:log-factors` ("Proof of Proposition d:log-factors") combines

* the growth types `d:word-growth-type` of complete words (`WordGrowthType`, length part),
* Lemma `d:exponential-phase` (`ExponentialPhase`),
* the second clause of Proposition `d:polynomial-phase` (`PolynomialFactorPhase`), and
* Lemma `d:ordered-lists`, third alternative, with its hypothesis discharged by the first
  clause of Proposition `d:polynomial-phase` (`OrderedListPhase`).

All four are stated, as in the paper, after "Take a power making all recurrent diagonal
blocks positive": here for nonerasing presentations whose occurrence relation is transitively
closed (`MorphicPresentation.OccurrenceClosed`, which gives positive recurrent diagonal blocks,
`MorphicPresentation.recurrent_block_pos`). Output letters have modulus at most one
(`MorphicPresentation.OneBounded`). The scale data are `N → ∞`, `|t| → ∞`, `|t|/N → 0`
(`ScaleSeq`); `s = N/|t|`. A placement at `A` of a word of length `H` is admissible when
`δN ≤ A` and `A + H ≤ N + 1` (`PhaseBound`). A letter is polynomial (`λ_a = 1`) when its
tile lengths are polynomially bounded (`MorphicPresentation.IsPolyLetter`).

The assembly `logFactors_of` is in `LogFactorsProof.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

/-- Paper, Appendix E, equation `d:word-growth-type`, length part: after a power making all
recurrent diagonal blocks positive, every source letter has a growth type
`L_j(a) ∼ c_a j^{d_a} λ_a^j` with `λ_a ≥ 1`, `d_a ≥ 0`, `c_a > 0`.
Statement, proved (`wordGrowthType_of` in `GrowthTypes.lean`, from `MorphicInputs.PerronPositive`).
-/
def WordGrowthType : Prop :=
  ∀ P : MorphicPresentation, P.Nonerasing → P.OccurrenceClosed → ∀ a : P.Letter,
    ∃ lam : ℝ, 1 ≤ lam ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun j : ℕ => (P.tileLength j a : ℝ) / (c * (j : ℝ) ^ d * lam ^ j)) atTop (𝓝 1)

/-- Paper, Appendix E, Lemma `d:exponential-phase`: for each exponential letter `a`, if
`L_j(a)/s → ∞`, its complete word has phase sum `o(L_j(a))`, uniformly in admissible
placements. Written with an explicit threshold: for every `η > 0` there is `R` such that
eventually every complete word of length at least `R s` has phase sum at most `η L`.
Statement, proved (`exponentialPhase_of` in `ExpPhaseProof.lean`, from
`MorphicInputs.PerronPositive`). -/
def ExponentialPhase : Prop :=
  ∀ P : MorphicPresentation, P.Nonerasing → P.OccurrenceClosed → P.OneBounded →
    ∀ a : P.Letter, ¬ P.IsPolyLetter a →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (N : ℕ → ℕ) (t : ℕ → ℝ), ScaleSeq N t →
      ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ j in atTop, ∀ k : ℕ,
        R * ((N j : ℝ) / |t j|) ≤ P.tileLength k a →
          PhaseBound (t j) δ (N j) (η * P.tileLength k a) (P.tile k a)

/-- Paper, Appendix E, Proposition `d:polynomial-phase`, second clause, for a single
polynomial letter: every contiguous factor of the complete words `U_k(a)` has phase sum
`o(N)`, uniformly in its level, factor and admissible placement. (Factors of complete words
of polynomial words are concatenations of boundedly many such factors.)
Statement, proved (`polynomialFactorPhase_of` in `PolyPhaseProof.lean`, from `OrderedListPhase`). -/
def PolynomialFactorPhase : Prop :=
  ∀ P : MorphicPresentation, P.Nonerasing → P.OccurrenceClosed → P.OneBounded →
    ∀ a : P.Letter, P.IsPolyLetter a →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (N : ℕ → ℕ) (t : ℕ → ℝ), ScaleSeq N t →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ k p h : ℕ,
        PhaseBound (t j) δ (N j) (ε * N j) (((P.tile k a).drop p).take h)

/-- Paper, Appendix E, Lemma `d:ordered-lists`, third alternative (`H ≥ εN`), with its
hypothesis ("every fixed complete word of degree at most `d` has phase sum `o(L_i)` whenever
`L_i/s → ∞`") discharged by the first clause of Proposition `d:polynomial-phase`: for a fixed
polynomial word `v`, the concatenation of `U_i(v)` over successive levels, in increasing or in
decreasing order, of length `H ≥ εN` has phase sum `o(H)`.
Statement, proved (`orderedListPhase_of` in `OrdComplete.lean`, from
`MorphicInputs.PerronPositive`). -/
def OrderedListPhase : Prop :=
  ∀ P : MorphicPresentation, P.Nonerasing → P.OccurrenceClosed → P.OneBounded →
    ∀ v : List P.Letter, (∀ c ∈ v, P.IsPolyLetter c) →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (N : ℕ → ℕ) (t : ℕ → ℝ), ScaleSeq N t →
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ j in atTop, ∀ b m : ℕ,
        (ε * N j ≤ (P.incList v b m).length →
          PhaseBound (t j) δ (N j) (η * (P.incList v b m).length) (P.incList v b m)) ∧
        (ε * N j ≤ (P.decList v b m).length →
          PhaseBound (t j) δ (N j) (η * (P.decList v b m).length) (P.decList v b m))

end

end GelfondSarnak.Morphic
