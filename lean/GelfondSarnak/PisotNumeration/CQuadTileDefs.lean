import GelfondSarnak.PisotNumeration.CQuadLegal
import GelfondSarnak.PisotNumeration.CQuadNeg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lemma `c:quadratic-finiteness`: the rectangle models — definitions and statements

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness` ("Quadratic finiteness and rectangle
models"), for `β² − aβ + σ = 0`, `σ = ±1`, `γ = σ/β`, `A = ⌊β⌋`, `c = β − A`,
`Γ = {(x, x') : x ∈ ℤ[β]} = {(M + Kβ, M + Kγ) : M, K ∈ ℤ}`.

This file fixes the objects of the second half of the lemma and the statements proved in
`CQuadTileLattice.lean`, `CQuadTileCoding.lean`, `CQuadTileUnique.lean`, `CQuadTileRefine.lean` and
`CQuadTileProject.lean` (collected in `CQuadTile.lean`):

* `CQuadTileLegalityStatement`: a finite word is a greedy expansion exactly when it is legal;
* `CQuadTileTilingStatement`: the lattice translates of the reflected coding rectangles tile the
  plane up to boundaries;
* `CQuadTileCodingStatement`: the coding by legal two-sided words, its values in the two
  rectangles, surjectivity, and uniqueness off the exceptional set;
* `CQuadTileRefinementStatement`: fixed finite digit refinements have boundary in finitely many
  axis-parallel segments, whose `δ`-neighbourhood has area `O(δ)`;
* `CQuadTileProjectionStatement`: the stable projections are the displayed intervals, before and
  after any fixed refinement.

Everything is stated for both norms at once. Pairs are written `(r, y)` in the coordinates of
the rectangles and `(x, z) = (−r, y)` in the embedding coordinates of `ℝ²/Γ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- A compact axis-parallel segment in the plane (vertical or horizontal). -/
def IsAxisSegment (s : Set (ℝ × ℝ)) : Prop :=
  (∃ u v w : ℝ, v ≤ w ∧ s = {u} ×ˢ Set.Icc v w) ∨ (∃ u v w : ℝ, v ≤ w ∧ s = Set.Icc v w ×ˢ {u})

/-- A nonempty open box `(u, u') × (v, v')` in the plane. -/
def IsOpenBox (s : Set (ℝ × ℝ)) : Prop :=
  ∃ u u' v v' : ℝ, u < u' ∧ v < v' ∧ s = Set.Ioo u u' ×ˢ Set.Ioo v v'

namespace CQuadData

variable (q : CQuadData)

/-! ### The rectangles -/

/-- Paper: c:quadratic-units. The largest digit `A = ⌊β⌋` (both norms). -/
def digA : ℕ := ⌊q.β⌋₊

/-- Paper: c:quadratic-units. The restricted cap length `c = β − A` (both norms). -/
def capC : ℝ := q.β - q.digA

/-- Paper: c:quadratic-finiteness. The lower end of the stable coordinate in the table of
rectangles: `0` for `σ = 1`, `−1` for `σ = −1`. -/
def lowY : ℝ := if q.σ = 1 then 0 else -1

/-- Paper: c:quadratic-finiteness. The first coding rectangle: `0 ≤ r ≤ 1` and `−1 ≤ y ≤ β − 1`
(`σ = −1`), `0 ≤ y ≤ β − 1` (`σ = 1`). -/
def wideRect : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc q.lowY (q.β - 1)

/-- Paper: c:quadratic-finiteness. The second coding rectangle: `0 ≤ r ≤ c`,
`β − 1 ≤ y ≤ β`. -/
def narrowRect : Set (ℝ × ℝ) := Set.Icc 0 q.capC ×ˢ Set.Icc (q.β - 1) q.β

/-- Paper: c:quadratic-finiteness. The coding domain `T`: the union of the two rectangles, in
the coordinates `(r, y)`. -/
def Tile : Set (ℝ × ℝ) := q.wideRect ∪ q.narrowRect

/-- The half-open version of `T`:
`[0, 1) × [lo, β − 1) ∪ [0, c) × [β − 1, β)`. -/
def TileHO : Set (ℝ × ℝ) :=
  Set.Ico 0 1 ×ˢ Set.Ico q.lowY (q.β - 1) ∪ Set.Ico 0 q.capC ×ˢ Set.Ico (q.β - 1) q.β

/-- The element `(M + Kβ, M + Kγ)` of the lattice `Γ = {(x, x') : x ∈ ℤ[β]}`. -/
def lat (M K : ℤ) : ℝ × ℝ := (M + K * q.β, M + K * q.γ)

/-- Paper: c:quadratic-finiteness ("written in coordinates `(r, y)` and then reflected by
`(r, y) ↦ (−r, y)`"). `p = (r, y)` is a lift of the point `P = (x, z)`:
`(−r, y) = (x, z) + g` with `g ∈ Γ`, that is `P ≡ (−r, y) (mod Γ)`. -/
def IsLift (P p : ℝ × ℝ) : Prop := ∃ M K : ℤ, ((-p.1, p.2) : ℝ × ℝ) = P + q.lat M K

/-- The six boundary segments of `T`. -/
def tileEdges : Set (Set (ℝ × ℝ)) :=
  {({0} : Set ℝ) ×ˢ Set.Icc q.lowY q.β, ({1} : Set ℝ) ×ˢ Set.Icc q.lowY (q.β - 1),
    ({q.capC} : Set ℝ) ×ˢ Set.Icc (q.β - 1) q.β, Set.Icc (0 : ℝ) 1 ×ˢ {q.lowY},
    Set.Icc q.capC 1 ×ˢ {q.β - 1}, Set.Icc 0 q.capC ×ˢ {q.β}}

/-- `M^l` for `M = diag(β, γ)`, `l ∈ ℤ`, in embedding coordinates. -/
def hyp (l : ℤ) (P : ℝ × ℝ) : ℝ × ℝ := (q.β ^ l * P.1, q.γ ^ l * P.2)

/-- Paper: c:quadratic-finiteness ("the countable union of greedy cuts and edges at all
heights"). The exceptional set `E ⊆ ℝ²`: the images under `M^l`, `l ∈ ℤ`, of the
`Γ`-translates of the reflected boundary segments of `T`. -/
def excSet : Set (ℝ × ℝ) :=
  ⋃ (l : ℤ) (M : ℤ) (K : ℤ), ⋃ e ∈ q.tileEdges,
    (fun p : ℝ × ℝ => q.hyp l ((-p.1, p.2) + q.lat M K)) '' e

/-! ### Legal words and the coding -/

/-- Paper: c:quadratic-finiteness, the legality rule for a two-sided word `f : ℤ → ℕ` (no
finiteness assumed). Digits are `≤ A = ⌊β⌋`; read from high to low, for `σ = −1` the digit `A` is
followed by `0`, and for `σ = 1` there is no factor `A(A − 1)^jA`, `j ≥ 0` (`cqLegal`). -/
def Legal (f : ℤ → ℕ) : Prop :=
  (q.σ = -1 ∧ (∀ l, f l ≤ q.digA) ∧ ∀ l, f l = q.digA → f (l - 1) = 0) ∨
    (q.σ = 1 ∧ cqLegal q.digA f)

/-- The cut below the place `l` is restricted by the digits at the places `≥ l`: for `σ = −1`
the digit at `l` is `A`; for `σ = 1` the digits at `l, l + 1, …` start with `(A − 1)^jA`. A cut
that is not restricted is called free. -/
def Restricted (f : ℤ → ℕ) (l : ℤ) : Prop :=
  (q.σ = -1 ∧ f l = q.digA) ∨ (q.σ = 1 ∧ cqRst q.digA f l)

/-- Paper: c:quadratic-finiteness. The remainder
`r_l = ∑_{i<l} f_iβ^{i−l} = ∑_{k≥0} f_{l−1−k}β^{−(k+1)}` of a two-sided word. -/
def codeR (f : ℤ → ℕ) (l : ℤ) : ℝ := ∑' k : ℕ, (f (l - 1 - k) : ℝ) * (q.β⁻¹) ^ (k + 1)

/-- Paper: c:quadratic-finiteness. The stable coordinate
`y_l = ∑_{i≥l} f_iγ^{i−l} = ∑_{k≥0} f_{l+k}γ^k` of a two-sided word. -/
def codeY (f : ℤ → ℕ) (l : ℤ) : ℝ := ∑' k : ℕ, (f (l + k) : ℝ) * q.γ ^ k

/-- The point `(r_l, y_l)` of a two-sided word, in the coordinates of the rectangles. -/
def codeP (f : ℤ → ℕ) (l : ℤ) : ℝ × ℝ := (q.codeR f l, q.codeY f l)

/-- `f` codes the point `P (mod Γ)`: `f` is legal and `P ≡ p_0(f) = (−r_0, y_0) (mod Γ)`. -/
def Codes (f : ℤ → ℕ) (P : ℝ × ℝ) : Prop := q.Legal f ∧ q.IsLift P (q.codeP f 0)

/-- The digit cell of the word `w` on the window `[−n, n)`: the points `(r_0, y_0) ∈ T` of the
legal words that agree with `w` on `[−n, n)`. -/
def digitCell (n : ℕ) (w : ℤ → ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ f, q.Legal f ∧ (∀ l : ℤ, -(n : ℤ) ≤ l → l < n → f l = w l) ∧ q.codeP f 0 = p}

end CQuadData

/-! ### The statements -/

/-- Paper: c:quadratic-finiteness ("A finite word, padded by zeros, is legal exactly when [...]").
In both norms every greedy string `(e_l(x))_{l ∈ ℤ}`, `x ≥ 0`, satisfies the rule, and a finitely
supported word is the greedy string of some `x ≥ 0` exactly when it satisfies the rule. -/
def CQuadTileLegalityStatement : Prop :=
  ∀ q : CQuadData,
    (∀ x : ℝ, 0 ≤ x → q.Legal (cqDig q.β x)) ∧
    ∀ f : ℤ → ℕ, f.support.Finite → ((∃ x : ℝ, 0 ≤ x ∧ cqDig q.β x = f) ↔ q.Legal f)

/-- Paper: c:quadratic-finiteness ("Their lattice translates tile up to boundaries"). In both
norms every point of the plane has exactly one lift in the half-open domain; it has a lift in
`T`; and a lift in the interior of `T` excludes every other lift in `T`. In terms of the reflected
domain `T' = {(−r, y) : (r, y) ∈ T}`: the translates `T' + g`, `g ∈ Γ`, cover the plane, and the
interior of a translate meets no other translate. -/
def CQuadTileTilingStatement : Prop :=
  ∀ q : CQuadData,
    (∀ P : ℝ × ℝ, ∃! p : ℝ × ℝ, p ∈ q.TileHO ∧ q.IsLift P p) ∧
    (∀ P : ℝ × ℝ, ∃ p ∈ q.Tile, q.IsLift P p) ∧
    (∀ P p p' : ℝ × ℝ, q.IsLift P p → q.IsLift P p' → p ∈ interior q.Tile → p' ∈ q.Tile →
      p = p') ∧
    (⋃ (M : ℤ) (K : ℤ), (fun p : ℝ × ℝ => (-p.1, p.2) + q.lat M K) '' q.Tile) = Set.univ ∧
    (∀ M K M' K' : ℤ, (M, K) ≠ (M', K') →
      Disjoint ((fun p : ℝ × ℝ => (-p.1, p.2) + q.lat M K) '' interior q.Tile)
        ((fun p : ℝ × ℝ => (-p.1, p.2) + q.lat M' K') '' q.Tile))

/-- Paper: c:quadratic-finiteness (the coding rectangles, and "Away from the countable union of
greedy cuts and edges at all heights the coding is unique"). In both norms:

1. for every legal two-sided word both series converge, `(r_l, y_l) ∈ T` for all `l ∈ ℤ`, in the
   narrow rectangle at restricted cuts and in the wide one at free cuts, and
   `βr_{l+1} = f_l + r_l`, `y_l = f_l + γy_{l+1}`;
2. if `f` codes `P`, then `p_l(f) ≡ M^{−l}P (mod Γ)` for all `l`;
3. every point of the plane is coded by a legal word;
4. every point outside `E` is coded by exactly one legal word;
5. the edges are the boundary of `T`, and `E` is a countable union of compact axis-parallel
   segments; in particular it is a null set. -/
def CQuadTileCodingStatement : Prop :=
  ∀ q : CQuadData,
    (∀ f : ℤ → ℕ, q.Legal f → ∀ l : ℤ,
      (Summable fun k : ℕ => (f (l - 1 - k) : ℝ) * (q.β⁻¹) ^ (k + 1)) ∧
      (Summable fun k : ℕ => (f (l + k) : ℝ) * q.γ ^ k) ∧
      q.codeP f l ∈ q.Tile ∧
      (q.Restricted f l → q.codeP f l ∈ q.narrowRect) ∧
      (¬ q.Restricted f l → q.codeP f l ∈ q.wideRect) ∧
      q.β * q.codeR f (l + 1) = f l + q.codeR f l ∧
      q.codeY f l = f l + q.γ * q.codeY f (l + 1)) ∧
    (∀ (f : ℤ → ℕ) (P : ℝ × ℝ), q.Codes f P → ∀ l : ℤ, q.IsLift (q.hyp (-l) P) (q.codeP f l)) ∧
    (∀ P : ℝ × ℝ, ∃ f : ℤ → ℕ, q.Codes f P) ∧
    (∀ P : ℝ × ℝ, P ∉ q.excSet → ∃! f : ℤ → ℕ, q.Codes f P) ∧
    frontier q.Tile = ⋃₀ q.tileEdges ∧
    (∃ S : Set (Set (ℝ × ℝ)), S.Countable ∧ (∀ s ∈ S, IsAxisSegment s) ∧ q.excSet = ⋃₀ S) ∧
    volume q.excSet = 0

/-- Paper: c:quadratic-finiteness ("Every fixed finite digit refinement has boundary a finite
union of line segments; its `δ`-neighborhood has area `O(δ)`"). In both norms, for every `n` there
are a finite set `S` of compact axis-parallel segments in `T` and a finite set `B` of pairwise
disjoint open boxes such that `T` minus the segments is the union of the boxes; on each box the
digits `f_{−n}, …, f_{n−1}` of all words coding its points are constant; every digit cell of the
window `[−n, n)` is, off the segments, the union of a subfamily of the boxes, and its boundary lies in
the segments; and the closed `δ`-neighbourhood of the segments has area `≤ Cδ` for `0 < δ ≤ 1`.
(The metric of `ℝ × ℝ` is the maximum metric, whose `δ`-neighbourhoods contain the Euclidean
ones; `volume` is Lebesgue area.) -/
def CQuadTileRefinementStatement : Prop :=
  ∀ (q : CQuadData) (n : ℕ), ∃ S B : Set (Set (ℝ × ℝ)),
    S.Finite ∧ (∀ s ∈ S, IsAxisSegment s ∧ s ⊆ q.Tile) ∧
    B.Finite ∧ (∀ b ∈ B, IsOpenBox b) ∧ B.PairwiseDisjoint id ∧
    q.Tile \ ⋃₀ S = ⋃₀ B ∧
    (∀ b ∈ B, ∃ w : ℤ → ℕ, ∀ p ∈ b, ∀ f : ℤ → ℕ, q.Codes f (-p.1, p.2) →
      q.codeP f 0 = p ∧ ∀ l : ℤ, -(n : ℤ) ≤ l → l < n → f l = w l) ∧
    (∀ w : ℤ → ℕ, (∃ B' ⊆ B, q.digitCell n w \ ⋃₀ S = ⋃₀ B') ∧
      frontier (q.digitCell n w) ⊆ ⋃₀ S) ∧
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume (Metric.cthickening δ (⋃₀ S)) ≤ ENNReal.ofReal (C * δ)

/-- Paper: c:quadratic-finiteness ("Its stable projections are the displayed intervals, with
finitely many endpoints after any fixed refinement"). In both norms:

1. the points `(r_0, y_0)` of the legal words fill `T`; those with a free cut at `0` have closure
   the wide rectangle, those with a restricted cut the narrow one;
2. hence the stable coordinates `y_0` at free cuts have closure `[−1, β − 1]` (`σ = −1`),
   `[0, β − 1]` (`σ = 1`), at restricted cuts `[β − 1, β]`; the remainders `r_0` have closure
   `[0, 1]` and `[0, c]` ("The two cap lengths are `1, c`");
3. the stable projection of every nonempty digit cell of a window `[−n, n)` is a single compact
   interval, the image of `[lo, β − 1]` or of `[lo, β]` under
   `u ↦ ∑_{i<n} w_iγ^i + γ^nu`. -/
def CQuadTileProjectionStatement : Prop :=
  ∀ q : CQuadData,
    ({p | ∃ f, q.Legal f ∧ q.codeP f 0 = p} = q.Tile ∧
      closure {p | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeP f 0 = p} = q.wideRect ∧
      closure {p | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeP f 0 = p} = q.narrowRect) ∧
    (closure {y | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeY f 0 = y} =
        Set.Icc q.lowY (q.β - 1) ∧
      closure {y | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeY f 0 = y} =
        Set.Icc (q.β - 1) q.β ∧
      closure {r | ∃ f, q.Legal f ∧ ¬ q.Restricted f 0 ∧ q.codeR f 0 = r} = Set.Icc 0 1 ∧
      closure {r | ∃ f, q.Legal f ∧ q.Restricted f 0 ∧ q.codeR f 0 = r} = Set.Icc 0 q.capC) ∧
    ∀ (n : ℕ) (w : ℤ → ℕ), (q.digitCell n w).Nonempty →
      ∃ top : ℝ, (top = q.β - 1 ∨ top = q.β) ∧
        Prod.snd '' q.digitCell n w =
          (fun u : ℝ => ∑ i ∈ Finset.range n, (w i : ℝ) * q.γ ^ i + q.γ ^ n * u) ''
            Set.Icc q.lowY top

end GelfondSarnak.PisotNumeration
