import GelfondSarnak.PisotNumeration.CNegDefs
import GelfondSarnak.PisotNumeration.CQuadBasic

/-!
# Paired quadratic words: the lower factors, the local theorem and the sampling (statements)

Paper, Appendix `pisot.tex`, Section `c:quadratic-units`, Proposition `c:quadratic-local`
("Paired quadratic local data") and Proposition `c:quadratic-sampling` ("Arithmetic realization
for paired quadratic words"), for a quadratic unit `β² = aβ + 1` (`σ = −1`). This file contains
only definitions.

## The paired words

For `h = rW` the window `[h − W, h)` is paired with its mirror `[1 − h, 1 − h + W)`
(`i ↔ −i`). The mirror word of `v`, high first, is the word of `v β^{rW − 1}` on `[0, W)`
(`cqlocMirWord`). The central digits `|i| < A_1 W` form the word of `v β^{A_1 W − 1}` on
`[0, 2A_1 W − 1)` (`cqlocCentWord`). The retained window `[K, K + W)` of the distinguished group
is paired with `[1 − K − W, 1 − K)`, the second reading of Lemma `c:quadratic-cube`
(`B_i = e_i + e_{−i}`).

## The tests

The four tests of `c:quadratic-local` are taken to be the case-(P) tests with `c = 1`
(`PisotLocalHypotheses 1`): root tests at the positive upper labels, `c:pisot-affine` at the
heights `0 ≤ b ≤ M_0 = (H + 2)W`, the slope tests of case (P) (individual rows through
`Q^{200d}`, mixed rows with `|ξ(k)| ≤ Q^{7/5}`, `|ξ'(k)| ≤ Q^{2η_*}`, `|ℓ| ≤ Q^{η_*}`) outside
data mass `O(Q^{-1})`, and the domination of the offset laws at `R_*` used by
`c:quadratic-cube`.

## Remarks

* The cutoffs of the slope tests are those of case (P) (`CSampSepRange`), so the tests of
  `c:quadratic-sampling` are exactly the case-(P) tests of `c:arithmetic-sampling` (`c = 1`).
* The case-(B) form of the local theorem (`CNegLocalStatement`, separate negative windows and
  negative upper labels) cannot be used for quadratic units: its mixed negative slope rows
  `k w_{−(rW − u_0)} v_g + ℓ w_{R_*} v_g` vanish identically for `r = ⌈(log_Q N)/5⌉`, `ℓ = e_0`
  and the `k` with `γ^{rW−u_0} ξ'(k) = β^{−R_*} ξ(ℓ)` (this `k` lies in `CSampSepRange`), so
  `CNegLocalHyp` fails for every datum once `ε ≤ 1/(5A_1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic MeasureTheory Matrix

open scoped ComplexConjugate

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-! ### Paired words -/

/-- The mirror word of the window `[rW − W, rW)`: the digits `e_{1−rW+W−1}(v) ⋯ e_{1−rW}(v)` of
`v` on `[1 − rW, 1 − rW + W)`, high first; it is the word of `v β^{rW−1}` on `[0, W)`. -/
def cqlocMirWord (v : ℝ) (r W : ℕ) : List ℕ := clocWord β (v * β ^ (r * W - 1)) W W

/-- The central word of `v` on `[1 − A_1 W, A_1 W)` (the digits `|i| < A_1 W`), high first. -/
def cqlocCentWord (ε N v : ℝ) : List ℕ :=
  clocWord β (v * β ^ (csampA1 β * csampW β ε N - 1)) (2 * (csampA1 β * csampW β ε N) - 1)
    (2 * (csampA1 β * csampW β ε N) - 1)

/-- The lower factors of one copy for paired quadratic words: a function `disc r` of the pair
(word, mirror word) of every discarded window `r`, a central function `cent` of the central
word on `[1 − A_1 W, A_1 W)`, and the retained frequency `θ`. -/
structure CQLocFactors where
  disc : ℕ → List ℕ → List ℕ → ℂ
  cent : List ℕ → ℂ
  θ : ℝ

/-- The paired lower factors are bounded by one. -/
def CQLocFactors.Bounded (F : CQLocFactors) : Prop :=
  (∀ r w w', ‖F.disc r w w'‖ ≤ 1) ∧ ∀ w, ‖F.cent w‖ ≤ 1

/-- The lower factor of one copy of an argument `v` in group `i` for paired words: the paired
discarded windows `r ∈ (A_1, H]` (the retained window excluded in the distinguished group), the
central digits `|i| < A_1 W` and, in the distinguished group, the paired retained digit
character `e(θ (∑_{K ≤ i < K+W} e_i(v) + ∑_{1−K−W ≤ i < 1−K} e_i(v)))`. -/
def cqlocLowerValue {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) (F : CQLocFactors) (v : ℝ) :
    ℂ :=
  (∏ r ∈ clocDiscSet β g₀ ε N i,
      F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))
        (cqlocMirWord β v r (csampW β ε N))) *
    F.cent (cqlocCentWord β ε N v) *
    (if i = g₀ then
      eR (F.θ * (((clocWord β v (csampK β ε N + csampW β ε N) (csampW β ε N)).sum : ℝ) +
        ((cqlocMirWord β v ((csampK β ε N + csampW β ε N) / csampW β ε N)
          (csampW β ε N)).sum : ℝ)))
    else 1)

/-- The paired lower factors of one copy with frequency `ϑ`: the digit characters
`e(ϑ · (digit sum))` of every paired discarded window and of the central digits, and the
retained frequency `ϑ`. -/
def cqlocLower (ϑ : ℝ) : CQLocFactors where
  disc _ w w' := eR (ϑ * ((w.sum : ℝ) + (w'.sum : ℝ)))
  cent w := eR (ϑ * (w.sum : ℝ))
  θ := ϑ

/-! ### The local theorem -/

/-- Paper: c:quadratic-local (Proposition "Paired quadratic local data"), scalar digit
characters, for a quadratic unit of negative norm. Fix the shape `sh` and the twist degree `d₀`.
For sufficiently small fixed `ε > 0` there are `C, c₄ > 0, N₀` such that for `N ≥ N₀`, every
data measure satisfying the four tests (`PisotLocalHypotheses 1`), every real polynomial twist
of degree `≤ d₀`, arbitrary bounded grid functions of denominator `⌈Q^{10}⌉` at the upper
coordinates `q_b(z) = β^{-b} z ω`, `b = (r+1)W`, `H < r ≤ m`, and arbitrary paired lower factors
bounded by one, the integrated absolute `(x,t)`-mean of the product is
`O(Q^{-c₄ ‖a θ_{j_*}‖²})` (`a = D = resonanceD β`). -/
def CQuadLocalStatement : Prop :=
  ∀ (sh : CSampLocalShape β) (d₀ : ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c₄ N₀ : ℝ), 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : CSampLocalData sh, PisotLocalHypotheses (1 : Fld β) sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS →
            (Fin (dimP β) → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → CQLocFactors, (∀ i j, (F i j).Bounded) →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (clocUpperV (1 : Fld β) ε N) (f ι)
                (fun i j => cqlocLowerValue β sh.g₀ ε N i (F i j))‖ ≤
            C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) * (F sh.g₀ sh.jstar).θ) ^ 2))

/-! ### The sampling -/

variable {β}

/-- Paper: c:quadratic-sampling, "the four tests in Proposition c:quadratic-local hold for
the products": the normalized sum `Y^{-1} ∑_{y ∈ J} G(y)` equals, up to `err`, the data average
of terminal factors times original `(x,t)`-means of the paired local theorem, for a data
measure satisfying the four tests (`PisotLocalHypotheses 1`), twists of degree `≤ k`, upper
grid functions of denominator `⌈Q^{10}⌉` bounded by one, and the actual paired lower words of
the copies (copy `j` has the frequency `θ (en j)`, with the sign of its group). -/
def CQuadLocalRep (sh : CSampLocalShape β) (ε N : ℝ) (k : ℕ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, PisotLocalHypotheses (1 : Fld β) sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS →
        (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (clocUpperV (1 : Fld β) ε N) (f ι)
              (fun i j => cqlocLowerValue β sh.g₀ ε N i
                (cqlocLower (ccharSign i * θ (en j))))‖ ≤ err

variable (β)

/-- Paper: c:quadratic-sampling (Proposition "Arithmetic realization for paired quadratic
words") for the full score `S(v) = ∑_{i ∈ ℤ} e_i(v)` (`cquadS`), in the form used by the proof of
c:quadratic-character: the quantifiers of `CArithSamplingStatement` (Type I boxes, and Type II
boxes outside a power-small set of pairs with power-small average error), with the paired local
representation `CQuadLocalRep`. -/
def CQuadSamplingStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ (υ Lstar slopeBound Cdom C₁ CF : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 < cerr ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      CQuadLocalRep
        (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar slopeBound Cdom C₁ CF
          hυ hL)
        ε ((X / m₁) ^ ζ₁) k θ (ccharEnum S) (X / m₁)
        (fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y)) J.indices
        (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            CQuadLocalRep
              (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar slopeBound Cdom
                C₁ CF hυ hL)
              ε ((Y : ℝ) ^ ζ₂) k θ (ccharEnum S) Y
              (fun y => cnegF (cquadS β) P S b θ Q₀ (m₁ * y) *
                conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂))

/-- The two inputs of the negative-norm case of c:quadratic-character (from Barge's weak
finiteness): the paired local theorem c:quadratic-local and the paired sampling
c:quadratic-sampling. -/
def CQuadNegInputs : Prop :=
  WeakFiniteness → ∀ q : CQuadData, q.σ = -1 →
    CQuadLocalStatement q.β ∧ CQuadSamplingStatement q.β

end GelfondSarnak.PisotNumeration
