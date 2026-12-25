import GelfondSarnak.PisotNumeration.CLocStatement
import GelfondSarnak.Arithmetic.TransferInterface

/-!
# The statement of the arithmetic sampling (case (P))

Paper, Appendix `pisot.tex`, Proposition `c:arithmetic-sampling` ("Arithmetic realization of
the local tests"), case (P), as it is used in the proof of Theorem `c:pisot-character`.

This file contains only definitions. The proposition `CArithSamplingStatement β` is proved
as `csmp4_arith_sampling` in `PisotNumeration/CSmp4Final.lean` from the pieces in `CSamp*`, `CSmp2*`,
`CSmp3*` (data `csmp2Data` on the atoms `(y, u)`, data `csmp2Datum`, the weighted
translation `csamp_typeI_translation`/`csmp2_typeII_translation`, the four tests).

## The statement

Fix `c ∈ ℚ(β)`, `c > 0`, an integer-valued `P` of degree `s ≥ 1` with positive leading
coefficient, a finite nonempty `S ⊂ ℤ_{≥ 0}` (a singleton if `s = 1`) and a twist degree `k`.
The paper's fixed parameters `b` (the cutoff exponent, `U_ar = X^b`), `ζ_1, ζ_2`
(`N = Y^{ζ_g}`) and the constants of the four tests (root exponent `υ`, height budget `L_*`,
the slope-failure mass and the domination constants) are chosen first; the local shape has
total data mass at most `2`. Then, for every sufficiently small fixed `ε > 0`, there are
constants such that for large `X`, all shifts `b_j ≥ 0`, all real `θ_j`, every real twist `Q_0`
of degree `≤ k` and every distinguished element `j_* ∈ S` (chosen before the data):

* **Type I** (`g = 1`): for every multiplier `1 ≤ m_1 ≤ X^{2b}`, with `Y = X/m_1`,
  `N = Y^{ζ_1}`, and every interval `J ⊂ [Y, 2Y)`, the normalized sum
  `Y^{-1} ∑_{y ∈ J} f(m_1 y)` admits the local representation of `c:pisot-local` with error
  `≤ C Y^{-c}`;
* **Type II** (`g = 2`): for `M, Y > X^b/2`, `X/4 < MY < 2X`, outside a set of at most
  `C M² Y^{-c}` multiplier pairs `(m_1, m_2) ∈ [M, 2M)²`, and for every `J ⊂ [Y, 2Y)`, the
  normalized correlation `Y^{-1} ∑_{y ∈ J} f(m_1 y) conj f(m_2 y)` admits the local
  representation with an error `e(m_1, m_2)` independent of `J`, whose sum over all pairs is
  `≤ C M² Y^{-c}`.

Here `f(n) = e(Q_0(n) + ∑_{j ∈ S} θ_j z(P(n+j) + b_j))`, `z(v) = z_+(v/c)` (`ccharF`).

"The local representation" (`CCharLocalRep`) means: there is a data measure satisfying the
four tests (`PisotLocalHypotheses`, total mass `≤ 2`), and for each datum a twist of degree
`≤ k` (the twist `∑_i ±Q_0(m_i(y + x + d_st t))`), grid functions of denominator `⌈Q^{10}⌉`
bounded by one at the upper coordinates (the grid readings of the upper words, unused labels
equal to one), and a terminal factor of modulus `≤ 1` (the terminal words, constant under the
translations), such that the normalized sum is
`∑_ι mass_ι · term_ι · cupOriginalMean(…)` up to the error, where the lower factors are the
actual words: for the copy `j` of group `i`, every lower window `[h − W, h)` contributes
`e(±θ_j · (digit sum of the window))`, the central block `[0, A_1 W)` contributes
`e(±θ_j · (its digit sum))`, and the retained window `[K, K + W)` of the distinguished group
carries the retained digit character with frequency `±θ_j` (`ccharLower`); the sign is `−`
in the conjugated second group of Type II.

## Deviations and conventions

* The grid-replacement error, the translation error `O(N^{-2})` and the cost of the deleted
  terminal changes are merged into one error, power-small in `Y` (Type I) and power-small on
  average over the pairs (Type II), as in the paper's proof of `c:pisot-character`.
* The central factor uses only the central word of `v` itself (one translate `τ = 0`); the
  integer remainder of `c:pisot-lower-elimination` is not used in case (P) (its argument is ignored,
  so the denominator `D_1` and the cut `L` are irrelevant; we write `D_1 = 1`, `L = 0`).
* The copies `j ∈ S` are enumerated by `ccharEnum S : Fin |S| → ℕ` (increasing order of
  `S.equivFin`); the distinguished copy is `jstar : Fin |S|`. The shapes are built by
  `ccharShape` with `s = deg P`, `|S|` copies, `g ∈ {1, 2}` groups (the last one
  distinguished) and data mass bound `2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic

open scoped ComplexConjugate

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The enumeration of the copies `j ∈ S` by `Fin |S|`. -/
def ccharEnum (S : Finset ℕ) (j : Fin S.card) : ℕ := (S.equivFin.symm j : ℕ)

/-- Paper: c:pisot-character. The sequence
`f(n) = e(Q_0(n) + ∑_{j ∈ S} θ_j z(P(n+j) + b_j))` with `z = pisotScore β c` (case (P)). -/
def ccharF (c : ℝ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q : Polynomial ℝ) (n : ℕ) : ℂ :=
  eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (pisotScore β c (intEval P (n + j) + b j) : ℝ))

/-- The lower factors of one copy with frequency `ϑ`: the actual digit characters
`e(ϑ · (digit sum))` of every discarded lower window and of the central block, and the
retained frequency `ϑ`. -/
def ccharLower (ϑ : ℝ) : CLocFactors 1 where
  disc _ w := eR (ϑ * (w.sum : ℝ))
  cent ws _ := eR (ϑ * ((ws 0).sum : ℝ))
  θ := ϑ

/-- The sign of a group: `+1` for the first group, `−1` for the conjugated second group. -/
def ccharSign {ng : ℕ} (i : Fin ng) : ℝ := if (i : ℕ) = 0 then 1 else -1

variable {β}

/-- The lower factor of the copy of group `i` with frequency `ϑ` at the argument `v`, as in the
local theorem (central translate `τ = 0`, `D_1 = 1`, `L = 0`). -/
def ccharLowerValue (c : Fld β) (sh : CSampLocalShape β) (ε N ϑ : ℝ) (i : Fin sh.ng)
    (v : ℝ) : ℂ :=
  clocLowerValue c sh.g₀ ε N (fun _ : Fin 1 => 0) 1 0 i (ccharLower ϑ) v

variable (β)

/-- The shapes of the local theorem used by the sampling: degree `s`, `ng ∈ {1,2}` groups with
the last one distinguished, `nS` copies with the distinguished copy `jstar`, the fixed test
constants, and data mass bound `2`. -/
def ccharShape (s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ) (jstar : Fin nS)
    (υ Lstar slopeBound Cdom C₁ CF : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) : CSampLocalShape β where
  s := s
  s_pos := hs
  ng := ng
  ng_mem := hng
  g₀ := ⟨ng - 1, by omega⟩
  g₀_last := by simp only; omega
  nS := nS
  jstar := jstar
  υ := υ
  υ_pos := hυ.1
  υ_le := hυ.2
  Lstar := Lstar
  Lstar_gt := hL
  massBound := 2
  slopeBound := slopeBound
  Cdom := Cdom
  C₁ := C₁
  CF := CF

variable {β}

/-- Paper: c:arithmetic-sampling, "admit the local representation of Theorem c:pisot-local":
the normalized sum `Y^{-1} ∑_{y ∈ J} G(y)` equals, up to `err`, the data average of terminal
factors times original `(x,t)`-means of the local theorem, for a data measure satisfying the
four tests, twists of degree `≤ k`, upper grid functions of denominator `⌈Q^{10}⌉` bounded by
one, and the actual lower words of the copies (copy `j` has the frequency `θ (en j)`, with the
sign of its group). -/
def CCharLocalRep (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (k : ℕ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, PisotLocalHypotheses c sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS →
        (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι)
              (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i)‖ ≤ err

variable (β)

/-- Paper: c:arithmetic-sampling (Proposition "Arithmetic realization of the local tests"),
case (P), in the form used by the proof of c:pisot-character: the products at
`P(n+j) + b_j` admit the local representation of c:pisot-local in every Type I box and in
Type II outside a power-small proportion of multiplier pairs; the grid-replacement error is
power-small in Type I and power-small on average over the Type II pairs; the terminal factors
are constant (they appear as bounded constants per datum); all four tests hold for one
measure of total mass at most two. See the module docstring for the quantifiers. -/
def CArithSamplingStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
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
      CCharLocalRep c
        (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar slopeBound Cdom C₁ CF
          hυ hL)
        ε ((X / m₁) ^ ζ₁) k θ (ccharEnum S) (X / m₁)
        (fun y => ccharF β c P S b θ Q₀ (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            CCharLocalRep c
              (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar slopeBound Cdom
                C₁ CF hυ hL)
              ε ((Y : ℝ) ^ ζ₂) k θ (ccharEnum S) Y
              (fun y => ccharF β c P S b θ Q₀ (m₁ * y) *
                conj (ccharF β c P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂))

end GelfondSarnak.PisotNumeration
