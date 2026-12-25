import GelfondSarnak.PisotNumeration.CXFnwStatement

/-!
# The centred finite-state local theorem of case (B) at a positive retained window: statements

Paper, Appendix `pisot.tex`: Theorem `c:pisot-local` in case (B) (`e_i(v)`, `i ∈ ℤ`, `c = 1`)
"if a retained centred automaton entry is used", as needed for the first term
`o (T_+ − T̄_+) T_− e_in` of the proof of `c:full-automata` ("Centre the positive retained entry
in the first term"; "The two cases use the four tests of Proposition `c:arithmetic-sampling`").

In Lean, the case-(B) local theorem of part (i) (`CNegLocalStatement`, `cnegLocal_holds`) is
scalar (the retained factor is the digit character `e(θ ∑ e_i)`), and the centred finite-state
local theorem (`CFLocStatement`, `cfloc_theorem`) is case (P) only (no negative windows and no
negative upper coordinates). The statement here combines the two: the lower factors are those of
case (B) (positive and negative discarded windows, the central block `[−A_1 W, A_1 W)` of fixed
translates) and the retained factor of the distinguished group is a transition entry of a fixed
low-first machine with a frame on the positive retained window `[K, K + W)`, centred at the
distinguished copy; the data satisfy the four tests of case (B) (`CNegLocalHyp`, positive target
`R_*`). It is the positive-window counterpart of `CXFnwLocalStatement`.

This file contains only definitions. The lower factors are those of `CXFnwFactors`: `disc`
for the positive discarded windows, `ndisc` for the negative discarded windows, `cent` for the
central words of the translates and `ent` for the retained entry.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory UnitAddTorus Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The retained entry factor of an argument `v` at the positive retained window `[K, K + W)`
(case (B), `c = 1`): the value of the optional transition entry on its letters (low first). -/
def cxfcmPEntry (Fr : PisotFrame Nm β) (ε N : ℝ) (E : Option (CMatEntry Q)) (v : ℝ) : ℂ :=
  ((cmatFactor Fr E (cmatLetters β
    (clocWord β v (csampK β ε N + csampW β ε N) (csampW β ε N))) : ℝ) : ℂ)

/-- The lower factor of one copy of an argument `v` in group `i`, case (B), with the positive
retained window: the positive discarded windows (all windows `A_1 < r ≤ H` except the retained
one of the distinguished group), all negative discarded windows `A_1 ≤ r < H_-`, the central
factor of the translates and, in the distinguished group, the retained transition entry. -/
def cxfcmPLowerValue (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) (F : CXFnwFactors nτ Q) (v : ℝ) : ℂ :=
  (∏ r ∈ clocDiscSet β g₀ ε N i, F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))) *
    (∏ r ∈ cnegNegSet β ε N, F.ndisc r (cnegNegWord β v r (csampW β ε N))) *
    F.cent (fun a => cnegCentWord β ε N (v + (τ a : ℝ))) *
    (if i = g₀ then cxfcmPEntry Fr ε N F.ent v else 1)

variable (β) in
/-- Paper: c:pisot-local, case (B), with a retained centred automaton entry at the positive
retained window. Fix a low-first machine `Nm` on the digits with a frame `Fr`, the shape `sh`,
the twist degree `d₀` and the fixed translates `τ` of the central factor. For sufficiently small
fixed `ε > 0` there are `C, c₄ > 0, N₀` such that for `N ≥ N₀`, every data measure satisfying
the four tests of case (B) (`CNegLocalHyp`), every real polynomial twist of degree `≤ d₀`,
arbitrary bounded grid functions of denominator `⌈Q^{10}⌉` at the positive and negative upper
coordinates, arbitrary discarded and central lower functions bounded by one, and admissible
transition entries on the retained window of the distinguished group whose entry at `j_*` is
centred, the integrated absolute `(x,t)`-mean of the product is `O(Q^{-c₄})`. -/
def CXFcmPosLocalStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ (sh : CSampLocalShape β) (d₀ nτ : ℕ) (τ : Fin nτ → ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c₄ N₀ : ℝ), 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : CSampLocalData sh, CNegLocalHyp sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι)
                (fun i j => cxfcmPLowerValue Fr sh.g₀ ε N τ i (F i j))‖ ≤
            C * csampQ β ε N ^ (-c₄)

/-- Paper: c:pisot-local, case (B), centred finite-state, positive retained window, as a
proposition over all nonintegral Pisot numbers of case (B), with Barge's weak finiteness as
the only hypothesis. -/
def CXFcmPosLocalTheorem : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    CXFcmPosLocalStatement β

/-- A local representation of `Y^{-1} ∑_{y ∈ J} G(y)` in case (B) with the positive target (the
data of c:arithmetic-sampling satisfying the four tests of case (B), grid functions at the
positive and negative upper coordinates) with arbitrary lower values `Fl`. -/
def CXFcmPLocalRep (sh : CSampLocalShape β) (ε N : ℝ) (k : ℕ)
    (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, CNegLocalHyp sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι) Fl‖ ≤ err

variable (β) in
/-- Paper: c:pisot-local, case (B), centred finite-state, positive retained window: the local
saving in one box (the analogue of `cfcmp_box_of_rep` and of `CXFnwBoxOfRepStatement`). -/
def CXFcmPosBoxOfRepStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ (sh : CSampLocalShape β) (k nτ : ℕ) (τ : Fin nτ → ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
        ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
          CXFcmPLocalRep sh ε N k (fun i j => cxfcmPLowerValue Fr sh.g₀ ε N τ i (F i j))
            Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err)

end GelfondSarnak.PisotNumeration
