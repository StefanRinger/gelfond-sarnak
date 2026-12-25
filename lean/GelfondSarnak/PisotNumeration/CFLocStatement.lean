import GelfondSarnak.PisotNumeration.CLocStatement
import GelfondSarnak.PisotNumeration.CMatStatement

/-!
# The centred lower elimination and the centred four-test local theorem: statements

Paper, Appendix `pisot.tex`, Section `c:pisot-lower`, in the centred finite-state case used by
the proof of Proposition `c:finite-state-comparison`:

* Lemma `c:pisot-lower-elimination` ("Discarding the lower windows"), case (P), where the
  retained factors of the distinguished group are transition entries of a fixed low-first
  machine on the retained window `[K, K+W)`, the distinguished one centred in the sense of
  Lemma `c:frame-projection` ("in the centred finite-state case", bound `O(Q^{-c_1})`):
  `CFLocLowerElimStatement`;
* Theorem `c:pisot-local` ("Four-test local theorem for Pisot words"), case (P), "if a retained
  centred automaton entry is used" (bound `O(Q^{-c_4})`): `CFLocStatement`. Its data and four
  tests are exactly those of the scalar case (`PisotLocalHypotheses`); only the
  retained lower factor changes.

This file contains only definitions.

## How `c:finite-state-comparison` uses it

In the proof of Proposition `c:finite-state-comparison` the output `F_L − F̄_L^{orb}` is expanded
over paths through triples at the window cuts. In every term:
* the central factor (initial state, the scalar of `c:pisot-lower-elimination` and finitely many lower
  words of `(v+j)/c`) is an arbitrary bounded function of the central words of fixed translates
  and of the integer remainder (`cent`);
* every discarded lower window carries an (ordinary) transition entry, i.e. a bounded function
  of its word (`disc`); the upper grids carry bounded grid functions (`f`, as in the scalar
  statement);
* the retained window `[K, K+W)` of the distinguished group carries transition entries
  (`ent`, an optional `CMatEntry` of the fixed machine `Nm` with frame `Fr`), ordinary or
  centred; the distinguished copy `j_*` carries a centred one (at a nonminimal exit it is the
  ordinary entry, the convention of `c:frame-projection`, which is built into `cmatEntryVal`).
The entries are admissible (`CMatOptOK`, as required by `c:matrix-cube`) and fixed per term.

## Conventions (as in `CLocStatement.lean`)

* The word of the retained window is `clocWord β (v/c) (K + W) W` (high first); the entry reads
  its letters low first (`cmatLetters`), exactly as in `c:matrix-cube` (`cmatF`).
* All windows of the other group are discarded, also its window `[K, K+W)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The lower factors of one copy in the centred finite-state case: a function `disc r` of the
word of every discarded window `r`, a central function `cent` of the central words of the fixed
translates and of the integer remainder, and an optional transition entry `ent` on the retained
window (used only in the distinguished group; `none` is the factor `1`). -/
structure CFLocFactors (nτ : ℕ) (Q : Type) where
  disc : ℕ → List ℕ → ℂ
  cent : (Fin nτ → List ℕ) → ℤ → ℂ
  ent : Option (CMatEntry Q)

/-- The discarded and central functions are bounded by one (the entries are bounded by one
automatically, `cmat_factor_abs_le`). -/
def CFLocFactors.Bounded {nτ : ℕ} {Q : Type} (F : CFLocFactors nτ Q) : Prop :=
  (∀ r w, ‖F.disc r w‖ ≤ 1) ∧ ∀ ws z, ‖F.cent ws z‖ ≤ 1

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The retained entry factor of an argument `v`: the value of the optional transition entry on
the letters (low first) of the retained window `[K, K+W)` of `v/c`. -/
def cflocEntry (c : Fld β) (Fr : PisotFrame Nm β) (ε N : ℝ) (E : Option (CMatEntry Q))
    (v : ℝ) : ℂ :=
  ((cmatFactor Fr E (cmatLetters β
    (clocWord β (v / (c : ℝ)) (csampK β ε N + csampW β ε N) (csampW β ε N))) : ℝ) : ℂ)

/-- The lower factor of one copy of an argument `v` in group `i`, centred finite-state case:
the discarded windows, the central factor (central words `[0, A_1 W)` of `v + τ_a` and the
integer remainder `R_L(v)`) and, in the distinguished group, the retained transition entry. -/
def cflocLowerValue (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CFLocFactors nτ Q) (v : ℝ) : ℂ :=
  (∏ r ∈ clocDiscSet β g₀ ε N i,
      F.disc r (clocWord β (v / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))) *
    F.cent (fun a => clocWord β ((v + (τ a : ℝ)) / (c : ℝ))
        (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)) (clocRem β c D₁ L v) *
    (if i = g₀ then cflocEntry c Fr ε N F.ent v else 1)

/-- The integrated absolute lower mean `∑_ω mass(ω) |𝔼_{t ∈ [T]} ∏_κ F_κ(v_κ(t))|`, centred
finite-state case. -/
def cflocLowerMean (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CFLocFactors nτ Q) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (arg : Ω → Cp → ℤ → ℝ) : ℝ :=
  ∑ ω, mass ω * ‖cupMean (csampT β ε N) fun t =>
    ∏ κ, cflocLowerValue c Fr g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t)‖

variable (β) in
/-- Paper: c:pisot-lower-elimination (with c:pisot-affine and c:pisot-lower-elimination), case (P),
centred finite-state case. For `c ∈ ℚ(β)`, `c > 0` and a fixed low-first machine `Nm` on the
digits with a frame `Fr` (`c:frames`) there is `ε₀ > 0` such that for every `0 < ε < ε₀` and
every fixed shape (groups `g ∈ {1,2}` with the distinguished group `g₀`, a finite set of copies
with their groups and the distinguished copy `κ₀ ∈ g₀`, the fixed translates `τ` of the central
factor, the denominator `D_1` with `D_1 c ∈ 𝒪`, and the constants of the mass and of the
domination) there are `C, c₁ > 0, N₀` such that for `N ≥ N₀`, every `L ≤ A_1 W`, every data
measure satisfying the hypotheses (`CLocLowerHyp`, as in the scalar case), all discarded and
central functions bounded by one, and admissible retained entries (`CMatOptOK`, for the copies
of `g₀`; the entries of the other group are not used) with a centred entry at `κ₀`, the
integrated absolute lower mean is at most `C Q^{-c₁}`. -/
def CFLocLowerElimStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
        (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
      ∀ (nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
      ∀ (massBound Cdom C₁ CF : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            CLocLowerHyp c g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
            ∀ F : Cp → CFLocFactors nτ Q, (∀ κ, (F κ).Bounded) →
            (∀ κ, grp κ = g₀ → CMatOptOK (β := β) Nm (F κ).ent) →
            ∀ E₀ : CMatEntry Q, (F κ₀).ent = some E₀ → E₀.centred = true →
              cflocLowerMean c Fr g₀ ε N τ D₁ L grp F mass arg ≤ C * csampQ β ε N ^ (-c₁)

variable (β) in
/-- Paper: c:pisot-local (Theorem "Four-test local theorem for Pisot words"), case (P), with a
retained centred automaton entry (the centred local theorem used in the proof of Proposition
c:finite-state-comparison). Fix `c ∈ ℚ(β)`, `c > 0`, a low-first machine `Nm` on the digits with
a frame `Fr` (`c:frames`), the shape `sh` (degree `s`, groups, copies, root exponent,
`L_* > 2 + ν^{-1}`, the constants of the tests), the twist degree `d₀`, and the fixed translates
`τ` and the denominator `D_1` (`D_1 c ∈ 𝒪`) of the central factor. For sufficiently small fixed
`ε > 0` there are `C, c₄ > 0, N₀` such that for `N ≥ N₀`, every data measure satisfying the four
tests (`PisotLocalHypotheses`), every real polynomial twist of degree `≤ d₀`, arbitrary bounded
grid functions of denominator `⌈Q^{10}⌉` at the upper coordinates `q_b(z) = β^{-b} z ω_c`,
`b = (r + 1)W`, `H < r ≤ m` (per group and copy), arbitrary discarded and central lower
functions bounded by one (with `L ≤ A_1 W`), and admissible transition entries on the retained
window `[K, K+W)` of the distinguished group whose entry at the distinguished copy `j_*` is
centred (`c:frame-projection`), the integrated absolute `(x,t)`-mean of the product is
`O(Q^{-c₄})`. The twist and the upper factors may depend on the datum; the entries are fixed
(the constants are uniform in them). -/
def CFLocStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ (sh : CSampLocalShape β) (d₀ nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ),
    1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c₄ N₀ : ℝ), 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : CSampLocalData sh, PisotLocalHypotheses c sh ε N data →
        ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS →
            (Fin (dimP β) → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → CFLocFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι)
                (fun i j => cflocLowerValue c Fr sh.g₀ ε N τ D₁ L i (F i j))‖ ≤
            C * csampQ β ε N ^ (-c₄)

end GelfondSarnak.PisotNumeration
