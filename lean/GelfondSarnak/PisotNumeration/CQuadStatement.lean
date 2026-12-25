import GelfondSarnak.PisotNumeration.CCharCaseB

/-!
# Theorem `c:quadratic-character` (full scalar sums in quadratic units): the statement

Paper, Appendix `pisot.tex`, Section `c:quadratic-units` ("Quadratic units: finite words and
reflection"), Lemma `c:quadratic-reflection` and Theorem `c:quadratic-character`.

## The setting of Section `c:quadratic-units`

"Write `β² − aβ + σ = 0`, `γ = σ/β`, `σ ∈ {−1, 1}`, `a ≥ 1 (σ = −1)`, `a ≥ 3 (σ = 1)` [...]
These are all nonintegral quadratic Pisot units." `CQuadData` records a real `β > 1` with
`β² − aβ + σ = 0`, `a ∈ ℤ`, `σ = ±1`; the ranges of `a` follow from `β > 1` (`CQuadBasic.lean`).

## The scores (Lemma `c:quadratic-reflection`)

For an integer `v ≥ 0` with finite greedy digits `e_i(v)`, `i ∈ ℤ`,
`Z(v) = ∑_{i ≥ 0} e_i(v)` and `S(v) = ∑_{i ∈ ℤ} e_i(v)`. The digits at the places `i ≥ 0` are
`digitAt β v i` (so `Z(v) = posDigitSum β v`), the digits at the negative places are the greedy
digits `e_{−(i+1)}(v) = ccharNegDigit β v i` of the remainder at height `0` (`CCharCaseB.lean`),
so `S(v) = posDigitSum β v + ∑ᶠ i, ccharNegDigit β v i`. The expansion is finite
(Lemma `c:quadratic-finiteness`), so the finite sum is the sum of all negative digits. Negative
inputs get the score `0` ("initially negative inputs are omitted", as for `pisotScore`).

## The statement

`D = a − 1 − σ`, `D_Z = D`, `D_S = D` for negative norm and `D_S = 2D` for positive norm.
`CQuadCharacterStatement` is Theorem `c:quadratic-character`: for `F = Z` or `S`, every
integer-valued `P` of degree `s ≥ 1` with positive leading coefficient, every finite nonempty
`J` (a singleton if `s = 1`) and every twist degree `k`, the bound
(c:pisot-character-bound) holds with `D_F` (`CCharScoreBound`: the five weights, progressions,
shifts `b_j ≥ 0`, real frequencies and real twists of degree `≤ k`). As in `CRankStatement`, the
only hypothesis of the statement is Barge's weak finiteness (`WeakFiniteness`), which
enters through case (P) of Theorem `c:pisot-character` (used for `Z` and for positive-norm `S`).
The supplementary sentences of the theorem (the exact word law modulo `m` for negative-norm `S`
and uniformity for `(m, D_F) = 1`) are not part of this statement.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The data of Section `c:quadratic-units`: a real `β > 1` with `β² − aβ + σ = 0`, `a ∈ ℤ`,
`σ ∈ {−1, 1}` (a nonintegral quadratic Pisot unit; the norm is `σ`). -/
structure CQuadData where
  β : ℝ
  a : ℤ
  σ : ℤ
  hσ : σ = 1 ∨ σ = -1
  root : β ^ 2 - a * β + σ = 0
  one_lt : 1 < β

/-- The two scores of Theorem `c:quadratic-character`. -/
inductive CQuadScore
  | Z
  | S
  deriving DecidableEq

/-- Paper: c:quadratic-reflection. `Z(v) = ∑_{i ≥ 0} e_i(v)` (zero for negative inputs). -/
def cquadZ (β : ℝ) (v : ℤ) : ℤ :=
  if 0 ≤ v then (posDigitSum β (v : ℝ) : ℤ) else 0

/-- Paper: c:quadratic-reflection. `S(v) = ∑_{i ∈ ℤ} e_i(v)`: the digits at the places `≥ 0`
and all negative digits of the (finite) greedy expansion (zero for negative inputs). -/
def cquadS (β : ℝ) (v : ℤ) : ℤ :=
  if 0 ≤ v then (posDigitSum β (v : ℝ) : ℤ) + ((∑ᶠ i : ℕ, ccharNegDigit β (v : ℝ) i : ℕ) : ℤ)
  else 0

/-- The score `F(v)` for `F = Z` or `S`. -/
def cquadScore (β : ℝ) : CQuadScore → ℤ → ℤ
  | .Z => cquadZ β
  | .S => cquadS β

/-- Paper: c:quadratic-units. `D = a − 1 − σ`. -/
def cquadD (q : CQuadData) : ℕ := (q.a - 1 - q.σ).toNat

/-- Paper: c:quadratic-character. `D_F = D`, except `D_S = 2D` for positive norm. -/
def cquadDF (q : CQuadData) : CQuadScore → ℕ
  | .Z => cquadD q
  | .S => if q.σ = 1 then 2 * cquadD q else cquadD q

/-- Paper: c:quadratic-character (Theorem "Full scalar sums in quadratic units"). Under
Barge's weak finiteness, for every quadratic unit of Section `c:quadratic-units`, `F = Z` or `S`,
every integer-valued `P` of degree `s ≥ 1` with positive leading coefficient, every finite
nonempty `J` (a singleton if `s = 1`) and every twist degree `k`, the score `F` satisfies
(c:pisot-character-bound) with `D_F`. -/
def CQuadCharacterStatement : Prop :=
  WeakFiniteness → ∀ (q : CQuadData) (F : CQuadScore) (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) → ∀ k : ℕ,
      CCharScoreBound (cquadScore q.β F) (cquadDF q F) P J k

end GelfondSarnak.PisotNumeration
