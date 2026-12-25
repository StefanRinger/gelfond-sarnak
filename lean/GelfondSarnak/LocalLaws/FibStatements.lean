import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Segment
import GelfondSarnak.PisotNumeration.COstDefs
import GelfondSarnak.PisotNumeration.Interface

/-!
# Fibonacci cells, localized changes, and finite block averaging: statements

Paper, Appendix `pisot-laws.tex`, Section `cllt:fibonacci-geometry`:
* `FibCellsStatement`: Lemma `cllt:fibonacci-cells` ("Exact Fibonacci geometry"), split into
  `FibCellsWords`, `FibCellsArcs`, `FibCellsLift`, `FibCellsPolygon`, `FibCellsShape`,
  `FibCellsTails`, `FibCellsAgreement`, `FibCellsChain`;
* `FibLocalizationStatement`: Lemma `cllt:fibonacci-localization` ("Localization and margins"),
  split into `FibLocB`, `FibLocShift`, `FibLocExterior`, `FibLocEdge`, `FibLocMarker`,
  `FibLocMargin`;
* `FibColorsExpansion`: Lemma `cllt:fibonacci-colors` ("Finite expansions");
* `FibBlockAveragingStatement`: Lemma `cllt:fibonacci-block-averaging` ("Block classes and
  successful centers"), split into `FibCylinderReplacement`, `FibBlockAveragingIdentity`,
  `FibBlockAveragingBound`;
* `FibInterfaceStatement`: the identification of Section `cllt:fibonacci-interface` with the
  Ostrowski numeration of `PisotNumeration/COst*` at `α = 1/φ = [0; 1, 1, …]`.

This file contains only definitions and statements.

## Conventions
* `φ = (1 + √5)/2` and `ψ = (1 - √5)/2 = -φ⁻¹` are Mathlib's `Real.goldenRatio`,
  `Real.goldenConj`; `F_i = Nat.fib i` (`F_0 = 0`, `F_1 = 1`).
* The Zeckendorf digits `δ_i(y)`, `i ≥ 2`, of `y ∈ ℕ` are read from Mathlib's
  `Nat.zeckendorf y` (`fibDigit`); digits at `i ∈ {0, 1}` are zero.
* A word on `[a, h)` is a digit function `w : ℕ → ℕ` that vanishes outside `[a, h)`.
* A point of `𝕋` is a real number read modulo `1`; a point of `𝕋²` is a point of `ℝ²` modulo
  `ℤ²`. Haar probability on `𝕋` is Lebesgue measure on `[0, 1)`, on `𝕋^n` Lebesgue measure on
  `[0, 1)^n`. Norms on `ℝ²` are sup norms (the Mathlib norm on `Fin 2 → ℝ`); `‖y‖_𝕋²` is the
  sup of the two coordinate distances to `ℤ` (`fibT2Norm`).
* The circle digits `δ_i(x)` of a real `x` are read from the half-open arcs
  `cllt:fibonacci-arcs` with the paper's endpoint convention ("assign each endpoint to the arc
  beginning there after reflection"), i.e. the arcs are `[left, right)` in the actual circle
  coordinate; this is the right-continuous reading of the paper.

## Deviations from the paper (all stated again at the propositions)
* `cllt:fibonacci-cells`: "the reading on `L_h(x)` agrees with the circle reading in cell
  interiors" is stated with the topological interior of the lifted polygon; the integer reading
  is stated exactly (half-open polygons), as used in `cllt:blockselected`. The sup norm is used
  on `𝕋²`. Added (from the proofs and cllt:fibonacci-interface): the explicit
  parallelogram, its area, multiplicity one of the tiling, the level maps, the circle expansion.
* `cllt:fibonacci-localization`: the edge estimate is stated with sup-norm neighbourhoods (they
  contain the Euclidean ones, so this is the stronger form). The proof sentence "on exterior
  agreement the middle integer word values differ by exactly `B_k(u)`" is included as
  `FibLocExterior`, for an arbitrary integer translation.
* `cllt:fibonacci-colors`: certificates are formalized as pairs of finite legal words with a
  common lower separator; the claim "their common lower tails can be fixed" is stated for the
  points of `ℤ[φ]` (the only points used later); the progression part is stated for arbitrary
  open color sets (the proof uses only openness near the contact and density of the union).
* `cllt:fibonacci-block-averaging`: the informal class construction is formalized by an
  abstract class structure on the input torus (finite sets of integer translation vectors,
  invariant under their own translations and unchanged by translations at other blocks), with
  a factorization of the integrand over the blocks; the bound is stated in terms of the number
  `m` of separated centres (the paper's `m ≥ W/(8B+8)` gives `O(e^{-cW}) + O(e^{-c'γW})`).
  Restriction to an event of the outer data is included since the outer data measure is
  arbitrary under the upper mass and arc bounds.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Zeckendorf digits and words -/

/-- Paper: cllt:block-statement. The Zeckendorf digit `δ_i(y)` of `y ∈ ℕ` (legal
representation `y = ∑_{i ≥ 2} δ_i(y) F_i`, no adjacent ones). -/
def fibDigit (i y : ℕ) : ℕ := if i ∈ Nat.zeckendorf y then 1 else 0

/-- `ℓ(y)`, the largest occupied index of `y`, with `ℓ(0) = 1`. -/
def fibTop (y : ℕ) : ℕ := (Nat.zeckendorf y).headD 1

/-- The value `∑_{i < h} δ_i(y) F_i` of the word of `y` on `[2, h)`. -/
def fibLow (h y : ℕ) : ℕ := ∑ i ∈ range h, fibDigit i y * Nat.fib i

/-- A legal word on `[a, h)`: binary, no two adjacent ones, zero outside `[a, h)`. -/
def FibLegalOn (w : ℕ → ℕ) (a h : ℕ) : Prop :=
  (∀ i, w i ≤ 1) ∧ (∀ i, ¬ (w i = 1 ∧ w (i + 1) = 1)) ∧ ∀ i, (i < a ∨ h ≤ i) → w i = 0

/-- The integer value `∑_{a ≤ i < h} w_i F_i` of a word on `[a, h)`. -/
def fibWordVal (w : ℕ → ℕ) (a h : ℕ) : ℕ := ∑ i ∈ Ico a h, w i * Nat.fib i

/-- The digits of `y` on `[a, h)` as a word (zero outside). -/
def fibWordOf (a h y : ℕ) : ℕ → ℕ := fun i => if a ≤ i ∧ i < h then fibDigit i y else 0

/-! ### Circle arcs and circle digits -/

/-- Left endpoint of the half-open arc `(-1)^h (-φ^{1-h}, φ^{-h})` (last digit `c = 0`) or
`(-1)^h (-φ^{-1-h}, φ^{-h})` (`c ≠ 0`) of cllt:fibonacci-arcs, after reflection. -/
def fibArcLeft (h c : ℕ) : ℝ :=
  if Even h then (if c = 0 then -φ ^ (1 - (h : ℤ)) else -φ ^ (-1 - (h : ℤ)))
  else -φ ^ (-(h : ℤ))

/-- Right endpoint of the arc of cllt:fibonacci-arcs, after reflection. -/
def fibArcRight (h c : ℕ) : ℝ :=
  if Even h then φ ^ (-(h : ℤ))
  else (if c = 0 then φ ^ (1 - (h : ℤ)) else φ ^ (-1 - (h : ℤ)))

/-- Paper: cllt:fibonacci-arcs. The half-open arc `[left, right)` for the last digit `c`. -/
def fibArc (h c : ℕ) : Set ℝ := Set.Ico (fibArcLeft h c) (fibArcRight h c)

/-- Paper: cllt:fibonacci-arcs. The point `x` of the circle lies in the arc
`uφ + (-1)^h(…)` of the legal word on `[2, h)` of value `u` (its last digit is `δ_{h-1}(u)`). -/
def FibInArc (h u : ℕ) (x : ℝ) : Prop :=
  ∃ n : ℤ, x - u * φ - n ∈ fibArc h (fibDigit (h - 1) u)

open Classical in
/-- The value `u < F_h` of the level-`h` arc containing `x` (the least one; it is unique by
`FibCellsArcs`). -/
def fibCircWord (h : ℕ) (x : ℝ) : ℕ :=
  if hx : ∃ u, u < Nat.fib h ∧ FibInArc h u x then Nat.find hx else 0

/-- The circle digit `δ_i(x)` (`i ≥ 2`; it is zero for `i < 2`). -/
def fibCircDigit (i : ℕ) (x : ℝ) : ℕ := fibDigit i (fibCircWord (i + 1) x)

/-- The circle digits of `x` on `[a, h)` as a word (zero outside). -/
def fibCircWordOn (a h : ℕ) (x : ℝ) : ℕ → ℕ :=
  fun i => if a ≤ i ∧ i < h then fibCircDigit i x else 0

/-- The Markov transition probabilities cllt:fibonacci-chain:
`P_00 = φ^{-1}`, `P_01 = φ^{-2}`, `P_10 = 1`, `P_11 = 0`. -/
def fibTrans (a b : ℕ) : ℝ :=
  if a = 0 then (if b = 0 then φ⁻¹ else φ⁻¹ ^ 2) else (if b = 0 then 1 else 0)

/-! ### The two-torus coordinates and the polygons -/

/-- `p_h(v) = (φ^{-h} v, φ^{-h-1} v)` (as a point of `ℝ²`, read modulo `ℤ²`). -/
def fibP (h : ℕ) (v : ℝ) : Fin 2 → ℝ := ![φ ^ (-(h : ℤ)) * v, φ ^ (-(h : ℤ) - 1) * v]

/-- `L_h(x) = ((-1)^{h+1} F_h x, (-1)^h F_{h+1} x)` (read modulo `ℤ²`). -/
def fibL (h : ℕ) (x : ℝ) : Fin 2 → ℝ :=
  ![(-1) ^ (h + 1) * (Nat.fib h : ℝ) * x, (-1) ^ h * (Nat.fib (h + 1) : ℝ) * x]

/-- The integral level map `A = [[1, 1], [1, 0]]` (Section cllt:fibonacci-interface). -/
def fibLevelMap : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]

/-- `‖y‖_{𝕋²}`: the sup of the distances of the two coordinates to `ℤ`. -/
def fibT2Norm (y : Fin 2 → ℝ) : ℝ := max (distZ (y 0)) (distZ (y 1))

/-- Integer vectors as real vectors. -/
def fibCastZ {n : ℕ} (m : Fin n → ℤ) : Fin n → ℝ := fun i => (m i : ℝ)

/-- `R = F_{a - w_a}`, the number of lower completions of a word on `[a, h)`. -/
def fibPolyR (w : ℕ → ℕ) (a : ℕ) : ℕ := Nat.fib (a - w a)

/-- `b = -φ` or `-φ^{-1}` according as `w_{h-1} = 0` or `1`. -/
def fibPolyB (w : ℕ → ℕ) (h : ℕ) : ℝ := if w (h - 1) = 0 then -φ else -φ⁻¹

/-- Paper: cllt:fibonacci-polygon. The lifted cell of a word `w` on `[a, h)`:
`M ≤ F_{h+1} x + F_h y < M + R`, `b ≤ y - x/φ < 1`. -/
def fibPolygon (w : ℕ → ℕ) (a h : ℕ) : Set (Fin 2 → ℝ) :=
  {y | (fibWordVal w a h : ℝ) ≤ (Nat.fib (h + 1) : ℝ) * y 0 + (Nat.fib h : ℝ) * y 1 ∧
    (Nat.fib (h + 1) : ℝ) * y 0 + (Nat.fib h : ℝ) * y 1 < fibWordVal w a h + fibPolyR w a ∧
    fibPolyB w h ≤ y 1 - y 0 / φ ∧ y 1 - y 0 / φ < 1}

/-- `e_h = (F_h, -F_{h+1})`, the primitive kernel vector of the first linear form. -/
def fibE (h : ℕ) : Fin 2 → ℝ := ![(Nat.fib h : ℝ), -(Nat.fib (h + 1) : ℝ)]

/-! ### Lemma cllt:fibonacci-cells -/

/-- cllt:fibonacci-cells, words: the Zeckendorf digits are legal, represent `y`, `ℓ(y)` is the
top digit, `y < F_h` iff all digits from `h` on vanish (for `h ≥ 1`; for `h = 0, y = 0` the
equivalence fails since `F_0 = 0`), and the legal words on `[2, h)`
enumerate `[0, F_h)` by their values ("Legal words in `[2,h)` enumerate `[F_h]`"). -/
def FibCellsWords : Prop :=
  (∀ y i, fibDigit i y ≤ 1 ∧ ¬ (fibDigit i y = 1 ∧ fibDigit (i + 1) y = 1)) ∧
  (∀ y, fibDigit 0 y = 0 ∧ fibDigit 1 y = 0) ∧
  (∀ y, y = ∑ i ∈ range (fibTop y + 1), fibDigit i y * Nat.fib i) ∧
  (∀ y, 0 < y → fibDigit (fibTop y) y = 1 ∧ ∀ i, fibTop y < i → fibDigit i y = 0) ∧
  (∀ y h, 1 ≤ h → (y < Nat.fib h ↔ ∀ i, h ≤ i → fibDigit i y = 0)) ∧
  ∀ h, 2 ≤ h →
    Set.BijOn (fun w => fibWordVal w 2 h) {w | FibLegalOn w 2 h} (Set.Iio (Nat.fib h)) ∧
    ∀ w, FibLegalOn w 2 h → ∀ i, fibDigit i (fibWordVal w 2 h) = w i

/-- cllt:fibonacci-cells, arcs: for `h ≥ 2` the arcs cllt:fibonacci-arcs of the values
`u < F_h` partition the circle and refine (the arc of a word on `[2, h+1)` lies in the arc of
its restriction to `[2, h)`); the circle point `vφ` reads the digits of every integer `v ≥ 0`;
the reading is right continuous; and `x ≡ -∑_{i ≥ 2} ψ^i δ_i(x) (mod 1)` on the whole
circle. -/
def FibCellsArcs : Prop :=
  (∀ h, 2 ≤ h → ∀ x : ℝ, ∃! u, u < Nat.fib h ∧ FibInArc h u x) ∧
  (∀ h, 2 ≤ h → ∀ u, u < Nat.fib (h + 1) → ∀ x, FibInArc (h + 1) u x →
    FibInArc h (fibLow h u) x) ∧
  (∀ (v h : ℕ), 2 ≤ h → FibInArc h (fibLow h v) (φ * v)) ∧
  (∀ (i v : ℕ), fibCircDigit i (φ * v) = fibDigit i v) ∧
  (∀ h (x : ℝ), ∃ ε > 0, ∀ y, x ≤ y → y < x + ε → fibCircWord h y = fibCircWord h x) ∧
  ∀ x : ℝ, ∃ n : ℤ, HasSum (fun i : ℕ => -(ψ ^ i * (fibCircDigit i x : ℝ))) (x - n)

/-- cllt:fibonacci-cells: `p_h(v) = L_h(φ v)` for integral `v`, and the integral level maps
`p_h = A p_{h+1}`, `L_h = A L_{h+1}` (Section cllt:fibonacci-interface). -/
def FibCellsLift : Prop :=
  (∀ (h : ℕ) (v : ℤ), COst.T2Eq (fibP h v) (fibL h (φ * v))) ∧
  (∀ (h : ℕ) (v : ℝ), fibP h v = fibLevelMap.mulVec (fibP (h + 1) v)) ∧
  (∀ (h : ℕ) (x : ℝ), fibL h x = fibLevelMap.mulVec (fibL (h + 1) x))

/-- cllt:fibonacci-cells, cllt:fibonacci-polygon: for `2 ≤ a < h` the cell of a word on
`[a, h)` is the parallelogram `[M, M+R) d_h + (-1, -b] φ^{-h} e_h` with `d_h = p_h(1)` and
area `R(1 - b)φ^{-h}`; the projections tile `𝕋²` with multiplicity one; the cells read the
digits of the integer points `p_h(v)` exactly ("agreement on the integral points"); and the
reading on `L_h(x)` agrees with the circle reading in cell interiors. -/
def FibCellsPolygon : Prop :=
  ∀ a h, 2 ≤ a → a < h →
    (∀ w, FibLegalOn w a h →
      fibPolygon w a h = {y | ∃ s t : ℝ, (fibWordVal w a h : ℝ) ≤ s ∧
        s < fibWordVal w a h + fibPolyR w a ∧ -1 < t ∧ t ≤ -fibPolyB w h ∧
        y = s • fibP h 1 + (t * φ ^ (-(h : ℤ))) • fibE h} ∧
      volume (fibPolygon w a h) =
        ENNReal.ofReal (fibPolyR w a * (1 - fibPolyB w h) * φ ^ (-(h : ℤ)))) ∧
    (∀ y : Fin 2 → ℝ, ∃! p : (ℕ → ℕ) × (Fin 2 → ℤ),
      FibLegalOn p.1 a h ∧ y - fibCastZ p.2 ∈ fibPolygon p.1 a h) ∧
    (∀ (v : ℕ) (w : ℕ → ℕ), FibLegalOn w a h →
      ((∃ n : Fin 2 → ℤ, fibP h v - fibCastZ n ∈ fibPolygon w a h) ↔
        ∀ i, a ≤ i → i < h → fibDigit i v = w i)) ∧
    ∀ (x : ℝ) (w : ℕ → ℕ), FibLegalOn w a h →
      (∃ n : Fin 2 → ℤ, fibL h x - fibCastZ n ∈ interior (fibPolygon w a h)) →
      ∀ i, a ≤ i → i < h → fibCircDigit i x = w i

/-- cllt:fibonacci-cells: there are `O(φ^{h-a})` cells, each lift lies in a fixed bounded
square, and each has a bounded number (four) of bounded edges. -/
def FibCellsShape : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a h, 2 ≤ a → a < h →
    {w | FibLegalOn w a h}.Finite ∧
    (({w | FibLegalOn w a h}.ncard : ℕ) : ℝ) ≤ C * φ ^ (h - a) ∧
    ∀ w, FibLegalOn w a h →
      (∀ y ∈ fibPolygon w a h, ‖y‖ ≤ C) ∧
      ∃ e : Fin 4 → (Fin 2 → ℝ) × (Fin 2 → ℝ),
        frontier (fibPolygon w a h) = ⋃ k, segment ℝ (e k).1 (e k).2 ∧
        ∀ k, ‖(e k).1 - (e k).2‖ ≤ C

/-- cllt:fibonacci-geometry: `‖p_h(F_i)‖ ≤ 3 φ^{-|i-h|}` for `i ≥ 2`. -/
def FibCellsTails : Prop :=
  ∀ i h : ℕ, 2 ≤ i → fibT2Norm (fibP h (Nat.fib i)) ≤ 3 * φ ^ (-|(i : ℤ) - h|)

/-- cllt:fibonacci-cells: agreement of two circle digit strings on `[k-B, k+B)` implies distance
at most `40 φ^{U-B}` in `L_{k+U}` when `B > U` (indices below `2` carry no digits). -/
def FibCellsAgreement : Prop :=
  ∀ k U B : ℕ, U < B → ∀ x x' : ℝ,
    (∀ i, k - B ≤ i → i < k + B → fibCircDigit i x = fibCircDigit i x') →
    fibT2Norm (fibL (k + U) x - fibL (k + U) x') ≤ 40 * φ ^ ((U : ℤ) - B)

/-- cllt:fibonacci-chain: under Haar measure the circle digits, starting with digit zero at
index one, form the Markov chain `P_00 = φ^{-1}`, `P_01 = φ^{-2}`, `P_10 = 1`: the cylinder of
every legal word on `[2, h)` has the product probability. -/
def FibCellsChain : Prop :=
  ∀ h, 2 ≤ h → ∀ u, u < Nat.fib h →
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ i, 2 ≤ i → i < h → fibCircDigit i x = fibDigit i u} =
      ENNReal.ofReal (∏ i ∈ Ico 2 h, fibTrans (fibDigit (i - 1) u) (fibDigit i u))

/-- Paper: cllt:fibonacci-cells (Lemma "Exact Fibonacci geometry"). -/
def FibCellsStatement : Prop :=
  FibCellsWords ∧ FibCellsArcs ∧ FibCellsLift ∧ FibCellsPolygon ∧ FibCellsShape ∧
    FibCellsTails ∧ FibCellsAgreement ∧ FibCellsChain

/-! ### Lemma cllt:fibonacci-localization -/

/-- `u = a + bφ ∈ ℤ[φ]`. -/
def fibVal (a b : ℤ) : ℝ := a + b * φ

/-- The conjugate `u' = a + bψ`. -/
def fibConj (a b : ℤ) : ℝ := a + b * ψ

/-- cllt:fibonacci-B: `B_k(u) = a F_k + b F_{k+1}` for `u = a + bφ`. -/
def fibB (k : ℕ) (a b : ℤ) : ℤ := a * Nat.fib k + b * Nat.fib (k + 1)

/-- cllt:fibonacci-B: `B_k(u) = (φ^k u - ψ^k u')/√5` and `φ B_k(u) ≡ -ψ^k u' (mod 1)`. -/
def FibLocB : Prop :=
  ∀ (k : ℕ) (a b : ℤ),
    (fibB k a b : ℝ) = (φ ^ k * fibVal a b - ψ ^ k * fibConj a b) / √5 ∧
    ∃ n : ℤ, φ * fibB k a b = -(ψ ^ k * fibConj a b) + n

/-- cllt:fibonacci-shift: for large `k`, translation of a Haar circle point by `φ B_k(u)`
changes no digit outside `[k-R, k+R)` except on a set of measure
`100 (1 + |u| + |u'|) φ^{-R}`. -/
def FibLocShift : Prop :=
  ∀ a b : ℤ, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ R : ℕ,
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i, 2 ≤ i ∧ (i + R < k ∨ k + R ≤ i) ∧
        fibCircDigit i (x + φ * fibB k a b) ≠ fibCircDigit i x} ≤
      ENNReal.ofReal (100 * (1 + |fibVal a b| + |fibConj a b|) * φ ^ (-(R : ℤ)))

/-- cllt:fibonacci-localization (proof): on exterior agreement the middle integer word values
of `x` and `x + φ n` differ by exactly `n` (stated for an arbitrary integer `n`; the lemma uses
`n = B_k(u)`). -/
def FibLocExterior : Prop :=
  ∀ (x : ℝ) (n : ℤ) (lo hi : ℕ),
    (∀ i, (i < lo ∨ hi ≤ i) → fibCircDigit i (x + φ * n) = fibCircDigit i x) →
    ∑ i ∈ Ico lo hi, (((fibCircDigit i (x + φ * n) : ℤ) - fibCircDigit i x) * Nat.fib i) = n

/-- The polygon edges `∂_{lo,hi}` for `[lo, hi)`, with all their integer translates. -/
def fibEdgeSet (lo hi : ℕ) : Set (Fin 2 → ℝ) :=
  {z | ∃ (w : ℕ → ℕ) (n : Fin 2 → ℤ) (y : Fin 2 → ℝ), FibLegalOn w lo hi ∧
    y ∈ frontier (fibPolygon w lo hi) ∧ z = y + fibCastZ n}

/-- cllt:fibonacci-polygon: `Pr{dist(L_{k+U}(x), ∂_{k,U}) ≤ δ} ≤ 10^6 φ^{2U} (δ + F_{k+U}^{-1})`
(sup-norm distance; `k - U ≥ 2`). -/
def FibLocEdge : Prop :=
  ∀ k U : ℕ, U + 2 ≤ k → ∀ δ : ℝ, 0 ≤ δ →
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ z ∈ fibEdgeSet (k - U) (k + U), ‖fibL (k + U) x - z‖ ≤ δ} ≤
      ENNReal.ofReal (10 ^ 6 * φ ^ (2 * U) * (δ + 1 / (Nat.fib (k + U) : ℝ)))

/-- A legal binary list (no two adjacent ones). -/
def FibLegalList (s : List ℕ) : Prop :=
  (∀ t, s.getD t 0 ≤ 1) ∧ ∀ t, ¬ (s.getD t 0 = 1 ∧ s.getD (t + 1) 0 = 1)

/-- cllt:fibonacci-marker: for a fixed legal separator `s = 0z` (read in increasing index
order, `|s| = |z| + 1`), the Haar probability of no occurrence of `s` inside an interval
`[j, j + m)` of `m` digits is at most `(1 - φ^{-2(|z|+1)})^{⌊m/(|z|+1)⌋}`. -/
def FibLocMarker : Prop :=
  ∀ s : List ℕ, s.head? = some 0 → FibLegalList s → ∀ j m : ℕ, 2 ≤ j →
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ¬ ∃ p, j ≤ p ∧ p + s.length ≤ j + m ∧
          ∀ t, t < s.length → fibCircDigit (p + t) x = s.getD t 0} ≤
      ENNReal.ofReal ((1 - φ ^ (-(2 * s.length : ℤ))) ^ (m / s.length))

/-- cllt:fibonacci-localization, last assertion: if `L_h(x)` lies in a cell for `[b, h)` with
(sup-norm) margin `δ` and `|n| φ^{-h} < δ`, translation by `φ n` preserves all digits from `b`
upwards. -/
def FibLocMargin : Prop :=
  ∀ b h : ℕ, 2 ≤ b → b < h → ∀ (x : ℝ) (w : ℕ → ℕ) (δ : ℝ), FibLegalOn w b h →
    (∃ n : Fin 2 → ℤ, ∀ y : Fin 2 → ℝ, ‖y - (fibL h x - fibCastZ n)‖ < δ →
      y ∈ fibPolygon w b h) →
    ∀ N : ℤ, |(N : ℝ)| * φ ^ (-(h : ℤ)) < δ →
      ∀ i, b ≤ i → fibCircDigit i (x + φ * N) = fibCircDigit i x

/-- Paper: cllt:fibonacci-localization (Lemma "Localization and margins"). -/
def FibLocalizationStatement : Prop :=
  FibLocB ∧ FibLocShift ∧ FibLocExterior ∧ FibLocEdge ∧ FibLocMarker ∧ FibLocMargin

/-! ### Lemma cllt:fibonacci-colors -/

/-- A finite legal word indexed by `ℤ` (binary, no adjacent ones, finite support). -/
def FibFinWord (w : ℤ → ℕ) : Prop :=
  (∀ i, w i ≤ 1) ∧ (∀ i, ¬ (w i = 1 ∧ w (i + 1) = 1)) ∧ (Function.support w).Finite

/-- The physical value `val(w) = ∑_i w_i φ^i`. -/
def fibPhys (w : ℤ → ℕ) : ℝ := ∑ᶠ i : ℤ, (w i : ℝ) * φ ^ i

/-- Membership in `ℤ[φ]`. -/
def FibRing (x : ℝ) : Prop := ∃ a b : ℤ, x = a + b * φ

/-- cllt:fibonacci-colors: every nonnegative element of `ℤ[φ]` has a finite legal (greedy)
expansion, and it is unique. -/
def FibColorsExpansion : Prop :=
  ∀ x : ℝ, FibRing x → 0 ≤ x → ∃! w : ℤ → ℕ, FibFinWord w ∧ fibPhys w = x

/-- The open set of a certificate: `y ∈ (val v⁻, val v⁻ + φ^{b-1})` (then
`y + Δ ∈ (val v⁺, val v⁺ + φ^{b-1})`). -/
def fibCertSet (vm : ℤ → ℕ) (b : ℤ) : Set ℝ := Set.Ioo (fibPhys vm) (fibPhys vm + φ ^ (b - 1))

/-! ### Lemma cllt:fibonacci-block-averaging -/

/-- cllt:fibonacci-block-averaging (proof, via cllt:fibonacci-arcs): a legal cylinder
replacement with equal top digit is exactly the circle translation by `φ(u' - u)`, with the
same arc length, and it preserves every higher digit. -/
def FibCylinderReplacement : Prop :=
  ∀ h u u' : ℕ, 2 ≤ h → u < Nat.fib h → u' < Nat.fib h →
    fibDigit (h - 1) u = fibDigit (h - 1) u' →
    ∀ x : ℝ, (FibInArc h u x ↔ FibInArc h u' (x + φ * ((u' : ℝ) - u))) ∧
      (FibInArc h u x → ∀ i, h ≤ i →
        fibCircDigit i (x + φ * ((u' : ℝ) - u)) = fibCircDigit i x)

/-- The unit cube `[0,1)^n`, the Haar fundamental domain of `𝕋^n`. -/
def fibCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1

/-- Translation of the inputs by `(φ a_0, …, φ a_{n-1})`. -/
def fibShift {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℤ) : Fin n → ℝ := fun i => x i + φ * a i

/-- An abstract system of block classes on the input torus `𝕋^n` for the finite set `K` of
centres: at each centre `k` and input point `x`, the class `cls k x` is the finite set of integer
vectors `a` such that translation by `φ a` reaches an equivalent array (it contains `0`). The
class is a measurable, `ℤ^n`-periodic function of `x`, is invariant under its own translations
(`cls k (x + φ a) = cls k x - a`, the equivalence relation), and is unchanged by translations
from the class at a different centre (changes on disjoint blocks leave all other arrays fixed). -/
structure FibClasses (n : ℕ) (K : Finset ℕ) (cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ)) :
    Prop where
  zero_mem : ∀ k ∈ K, ∀ x, (0 : Fin n → ℤ) ∈ cls k x
  periodic : ∀ k ∈ K, ∀ x (m : Fin n → ℤ), cls k (x + fibCastZ m) = cls k x
  measurable : ∀ k ∈ K, ∀ s, MeasurableSet {x | cls k x = s}
  shift : ∀ k ∈ K, ∀ x, ∀ a ∈ cls k x, cls k (fibShift x a) = (cls k x).image (· - a)
  commute : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ∀ x, ∀ a ∈ cls k x, cls k' (fibShift x a) = cls k' x

/-- The class average of `G` at `x`: independent uniform choices `a_k ∈ cls k x` at all centres,
applied together. -/
def fibClassAvg (n : ℕ) (K : Finset ℕ) (cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ))
    (G : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  (∏ k ∈ K, ((cls k x).card : ℂ))⁻¹ *
    ∑ a ∈ K.pi (fun k => cls k x), G (fibShift x (∑ k ∈ K.attach, a k.1 k.2))

/-- cllt:fibonacci-block-averaging, first paragraph: every class is averaged by a
measure-preserving piecewise translation, and these averages commute on disjoint blocks. Stated
as the invariance of the Haar integral of a bounded measurable periodic integrand under the
joint independent class averaging at all centres. -/
def FibBlockAveragingIdentity : Prop :=
  ∀ (n : ℕ) (K : Finset ℕ) (cls : ℕ → (Fin n → ℝ) → Finset (Fin n → ℤ))
    (G : (Fin n → ℝ) → ℂ), FibClasses n K cls → Measurable G →
    (∀ x (m : Fin n → ℤ), G (x + fibCastZ m) = G x) → (∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) →
    ∫ x in fibCube n, G x = ∫ x in fibCube n, fibClassAvg n K cls G x

/-- Paper: cllt:fibonacci-block-averaging, second paragraph and cllt:fibonacci-centers.

Data: `d + 1` independent Haar inputs `x_0, …, x_d`; `r ≥ 1` streams, of which the offsets
`c_j`, `j ≠ 0`, come from an outer data measure `η` of mass `≤ M` with individual arc bounds
`η(c_j ∈ I) ≤ C₁(|I| + Q^{-3})`, `Q = φ^W` (no independence of the offsets); a bounded
measurable periodic integrand `G` (the product over streams and vertices); separated centres
`k ∈ K` whose blocks `[k-B, k+B)` lie in `[2, W)`; block classes (`FibClasses`) on which `G`
factorizes into a fixed exterior factor and block factors. Suppose the good words of each
external offset on `[k-B, k+B)` fail under Haar with probability at most `1/(10^4 r)`, and that
whenever all offset words are good, fixed legal words of the `d+1` inputs on `[k-B, k+B)` force
a class whose phase average has modulus at most `1 - γ`. Then the integrated product is
`O(e^{-c m}) + O(e^{-c' γ m})`, `m = #K`, where the rates `c, c' > 0` depend only on
`d, r, B` (independent of the frequencies, of `γ` and of the offset law, including its mass and
arc constants `M, C₁`) and only the implied constant `K₀` depends also on `M, C₁`. With
`m ≥ W/(8B+8)` this is the paper's `O(e^{-cW}) + O(e^{-c'γW})`. Restriction to an event of the
outer data is the special case `η.restrict A`. -/
def FibBlockAveragingBound : Prop :=
  ∀ (d r B : ℕ), 1 ≤ r → ∃ (c c' : ℝ), 0 < c ∧ 0 < c' ∧ ∀ (M C₁ : ℝ), ∃ K₀ : ℝ,
  ∀ (W : ℕ) (K : Finset ℕ), (∀ k ∈ K, B + 2 ≤ k ∧ k + B ≤ W) →
  (∀ k ∈ K, ∀ k' ∈ K, k < k' → k + 2 * B + 1 ≤ k') →
  ∀ (Θ : Type) [MeasurableSpace Θ] (η : Measure Θ) [IsFiniteMeasure η],
    η Set.univ ≤ ENNReal.ofReal M →
  ∀ (off : Θ → Fin r → ℝ), Measurable off →
    (∀ j : Fin r, j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      η {ϑ | Int.fract (off ϑ j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + (φ ^ (3 * W))⁻¹))) →
  ∀ (G : Θ → (Fin (d + 1) → ℝ) → ℂ), Measurable (Function.uncurry G) →
    (∀ ϑ x, ‖G ϑ x‖ ≤ 1) → (∀ ϑ x (m : Fin (d + 1) → ℤ), G ϑ (x + fibCastZ m) = G ϑ x) →
  ∀ (cls : ℕ → Θ → (Fin (d + 1) → ℝ) → Finset (Fin (d + 1) → ℤ)),
    (∀ ϑ, FibClasses (d + 1) K (fun k => cls k ϑ)) →
  ∀ (ext : Θ → (Fin (d + 1) → ℝ) → ℂ)
    (blk : ℕ → Θ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℤ) → ℂ),
    (∀ ϑ x, ‖ext ϑ x‖ ≤ 1) → (∀ k ϑ x a, ‖blk k ϑ x a‖ ≤ 1) →
    (∀ ϑ x (a : ∀ k ∈ K, Fin (d + 1) → ℤ), (∀ k (hk : k ∈ K), a k hk ∈ cls k ϑ x) →
      G ϑ (fibShift x (∑ k ∈ K.attach, a k.1 k.2)) =
        ext ϑ x * ∏ k ∈ K.attach, blk k.1 ϑ x (a k.1 k.2)) →
  ∀ (good : ℕ → Fin r → Set (ℕ → ℕ)) (force : ℕ → Fin (d + 1) → ℕ → ℕ) (γ : ℝ),
    (∀ k ∈ K, ∀ j : Fin r, j.val ≠ 0 →
      volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWordOn (k - B) (k + B) y ∉ good k j} ≤
        ENNReal.ofReal (1 / (10 ^ 4 * r))) →
    (∀ k ∈ K, ∀ i, FibLegalOn (force k i) (k - B) (k + B)) →
    (∀ k ∈ K, ∀ ϑ,
      (∀ j : Fin r, j.val ≠ 0 → fibCircWordOn (k - B) (k + B) (off ϑ j) ∈ good k j) →
      ∀ x : Fin (d + 1) → ℝ, (∀ i, fibCircWordOn (k - B) (k + B) (x i) = force k i) →
        ‖((cls k ϑ x).card : ℂ)⁻¹ * ∑ a ∈ cls k ϑ x, blk k ϑ x a‖ ≤ 1 - γ) →
    ∫ ϑ, ‖∫ x in fibCube (d + 1), G ϑ x‖ ∂η ≤
      K₀ * (Real.exp (-(c * K.card)) + Real.exp (-(c' * γ * K.card)))

/-- Paper: cllt:fibonacci-block-averaging (Lemma "Block classes and successful centers"). -/
def FibBlockAveragingStatement : Prop :=
  FibCylinderReplacement ∧ FibBlockAveragingIdentity ∧ FibBlockAveragingBound

/-! ### Section cllt:fibonacci-interface -/

/-- The partial quotients of `1/φ = [0; 1, 1, …]`. -/
def fibOneA : ℕ → ℕ := fun _ => 1

/-- Paper: cllt:fibonacci-interface. At `α = 1/φ = [0;1,1,…]` the Ostrowski denominators are
`q_j = F_{j+1}`, `e_j = (-1)^j φ^{-j-1}`, the Ostrowski digits are `d_j = δ_{j+1}` (also on the
circle), the Ostrowski cells of level `h - 1` are the Fibonacci arcs of level `h`, and
`l_h = (F_h, F_{h+1})`, `b_h = (e_{h-1}, e_h)` differs from `p_h(1)` only by signs. -/
def FibInterfaceStatement : Prop :=
  (∀ j, COst.q fibOneA j = Nat.fib (j + 1)) ∧ COst.alpha fibOneA = φ⁻¹ ∧
  (∀ j, COst.e fibOneA j = (-1) ^ j * φ ^ (-(j : ℤ) - 1)) ∧
  (∀ j v, COst.digit fibOneA j v = fibDigit (j + 1) v) ∧
  (∀ j (x : ℝ), COst.circDigit fibOneA j x = fibCircDigit (j + 1) x) ∧
  (∀ h u (x : ℝ), 2 ≤ h → (COst.inCell fibOneA (h - 1) u x ↔ FibInArc h u x)) ∧
  ∀ h, 1 ≤ h → COst.lvec fibOneA h = ![(Nat.fib h : ℝ), (Nat.fib (h + 1) : ℝ)] ∧
    COst.bvec fibOneA h = ![(-1) ^ (h - 1) * φ ^ (-(h : ℤ)), (-1) ^ h * φ ^ (-(h : ℤ) - 1)]

end GelfondSarnak.LocalLaws
