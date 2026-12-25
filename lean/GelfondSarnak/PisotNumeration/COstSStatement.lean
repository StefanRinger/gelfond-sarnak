import GelfondSarnak.PisotNumeration.COstLStatement
import GelfondSarnak.PisotNumeration.CCharSampling

/-!
# Arithmetic realization for Ostrowski words: statement

Paper, Appendix `pisot.tex`, Proposition `c:ostrowski-sampling` ("Arithmetic realization for
Ostrowski words"), the Ostrowski analogue of Proposition `c:arithmetic-sampling` with the
parameters of Table `c:row-parameter-table`, row "Ostrowski" (`r = 1`), in the form used by the
proof of Theorem `c:ostrowski-character`.

This file contains only definitions.

## The statement

Fix `α = [0; a_1, a_2, …]` with bounded partial quotients `1 ≤ a_i ≤ A` (no density assumption),
an integer-valued `P` of degree `s ≥ 1` with positive leading coefficient, a finite nonempty
`S ⊂ ℤ_{≥ 0}` (a singleton if `s = 1`) and a twist degree `k`. The cutoff exponent `b`
(`U_ar = X^b`), the exponents `ζ_1, ζ_2` (`N = Y^{ζ_g}`) and the constants of the four tests of
`c:ostrowski-local` (root exponent `υ`, height budget `L_* > 2`, the failure mass constant of
test 3 and the arc constant of test 4) are chosen first; the data mass bound is `2`. Then for
every sufficiently small fixed `ε > 0` there are constants such that for large `X`, all shifts
`b_j ≥ 0`, all real `θ_j`, every real twist `Q_0` of degree `≤ k` and every distinguished copy
`j_* ∈ S`:

* **Type I** (`g = 1`): for every multiplier `1 ≤ m_1 ≤ X^{2b}`, `Y = X/m_1`, `N = Y^{ζ_1}`, and
  every interval `J ⊂ [Y, 2Y)`, the normalized sum `Y^{-1} ∑_{y ∈ J} f(m_1 y)` admits the local
  representation of `c:ostrowski-local` with error `≤ C Y^{-c}`;
* **Type II** (`g = 2`): for `M, Y > X^b/2`, `X/4 < MY < 2X`, outside a set of at most
  `C M² Y^{-c}` multiplier pairs `(m_1, m_2) ∈ [M, 2M)²`, and for every `J ⊂ [Y, 2Y)`, the
  normalized correlation `Y^{-1} ∑_{y ∈ J} f(m_1 y) conj f(m_2 y)` admits the local
  representation with an error `e(m_1, m_2)` independent of `J`, whose sum over all pairs is
  `≤ C M² Y^{-c}`.

Here `f(n) = e(Q_0(n) + ∑_{j ∈ S} θ_j z_α(P(n+j) + b_j))` (`costsF`), `z_α` the Ostrowski digit
sum.

"The local representation" (`COstCharLocalRep`) means: there is a data measure satisfying the
four tests of `c:ostrowski-local` (`OstrowskiLocalHypotheses`, total mass `≤ 2`), and for each
datum a twist of degree `≤ k`, grid functions of denominator `⌈Q^5⌉` bounded by one at the upper
coordinates `P_{h_r}(v)`, `H < r ≤ m` (the grid readings of the upper words, unused labels equal
to one), and a terminal factor of modulus `≤ 1` (the high word, constant under the
translations), such that the normalized sum is `∑_ι mass_ι · term_ι · cupOriginalMean(…)` up to
the error, where the lower factors are the actual words: for the copy `j` of group `i`, every
discarded lower window `[h_{r−1}, h_r)` contributes `e(±θ_j · (digit sum of the window))`, and the
distinguished group carries the retained first-prefix character `e(±θ_j Z_{h_1}(α v))`
(`costsLower`); the sign is `−` in the conjugated second group of Type II.

## Conventions

* The grid-replacement error, the translation error `O(N^{-2})` and the cost of the deleted
  high-word changes are merged into one error, power-small in `Y` (Type I) and power-small on
  average over the pairs (Type II), as in the paper's proof of `c:ostrowski-character`.
* `z_α` of an integer argument `v` is `z_α(max(v, 0))` (`costsScore`); for the arguments
  `P(n+j) + b_j` of large `n` this is the paper's `z_α`.
* The copies `j ∈ S` are enumerated by `ccharEnum S`; the shapes are built by `costsShape`
  (`s = deg P`, `|S|` copies, `g ∈ {1, 2}` groups, the last one distinguished, mass bound `2`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.Arithmetic

open scoped ComplexConjugate

/-- The Ostrowski digit sum `z_α` of an integer argument (zero for negative arguments). -/
def costsScore (a : ℕ → ℕ) (v : ℤ) : ℕ := z a v.toNat

/-- Paper: c:ostrowski-character. The sequence
`f(n) = e(Q_0(n) + ∑_{j ∈ S} θ_j z_α(P(n+j) + b_j))`. -/
def costsF (a : ℕ → ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q : Polynomial ℝ) (n : ℕ) : ℂ :=
  eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (costsScore a (intEval P (n + j) + b j) : ℝ))

/-- The lower factors of one copy with frequency `ϑ`: the digit characters
`e(ϑ · (digit sum))` of every discarded lower window, and the retained frequency `ϑ`. -/
def costsLower (ϑ : ℝ) : COstLFactors where
  disc _ w := eR (ϑ * (w.sum : ℝ))
  θ := ϑ

/-- The shapes of c:ostrowski-local used by the sampling: degree `s`, `ng ∈ {1,2}` groups with
the last one distinguished, `nS` copies with the distinguished copy `jstar`, the fixed test
constants, and data mass bound `2`. -/
def costsShape (s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ) (jstar : Fin nS)
    (υ Lstar slopeBound C₁ : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) : COstLShape where
  s := s
  s_pos := hs
  ng := ng
  g₀ := ⟨ng - 1, by omega⟩
  nS := nS
  jstar := jstar
  υ := υ
  υ_pos := hυ.1
  υ_le := hυ.2
  Lstar := Lstar
  Lstar_gt := hL
  massBound := 2
  slopeBound := slopeBound
  C₁ := C₁

/-- Paper: c:ostrowski-sampling, "all four tests of Theorem c:ostrowski-local hold": the
normalized sum `Y^{-1} ∑_{y ∈ J} G(y)` equals, up to `err`, the data average of terminal factors
times original `(x,t)`-means of c:ostrowski-local, for a data measure satisfying the four tests,
twists of degree `≤ k`, upper grid functions of denominator `⌈Q^5⌉` bounded by one, and the
actual lower words of the copies (copy `j` has the frequency `θ (en j)`, with the sign of its
group). -/
def COstCharLocalRep (a : ℕ → ℕ) (sh : COstLShape) (ε N : ℝ) (k : ℕ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : COstLData sh, OstrowskiLocalHypotheses a sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS →
        (Fin 2 → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f ι b j) ∧ ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
              (fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (en j))))‖
        ≤ err

/-- Paper: c:ostrowski-sampling (Proposition "Arithmetic realization for Ostrowski words"),
in the form used by the proof of c:ostrowski-character: the products at `P(n+j) + b_j` admit the
local representation of c:ostrowski-local in every Type I box and in Type II outside a
power-small proportion of multiplier pairs; the grid-replacement error is power-small in Type I
and power-small on average over the Type II pairs; the high words are constant (they appear as
bounded constants per datum); all four tests hold for one measure of total mass at most two.
No density assumption is needed. See the module docstring for the quantifiers. -/
def COstSamplingStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A →
  ∀ P : Polynomial ℚ, IntegerValued P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ (υ Lstar slopeBound C₁ : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 < cerr ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      COstCharLocalRep a
        (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar slopeBound C₁ hυ hL)
        ε ((X / m₁) ^ ζ₁) k θ (ccharEnum S) (X / m₁)
        (fun y => costsF a P S b θ Q₀ (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            COstCharLocalRep a
              (costsShape P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar slopeBound C₁ hυ hL)
              ε ((Y : ℝ) ^ ζ₂) k θ (ccharEnum S) Y
              (fun y => costsF a P S b θ Q₀ (m₁ * y) * conj (costsF a P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂))

end GelfondSarnak.PisotNumeration.COst
