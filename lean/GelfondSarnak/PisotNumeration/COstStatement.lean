import GelfondSarnak.PisotNumeration.COstDefs
import GelfondSarnak.PisotNumeration.Interface
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Int.ModEq

/-!
# Ostrowski numeration, circle and two-torus detection, exact resonance: statements

Paper, Appendix `pisot.tex`, Section `c:ostrowski-geometry`:
* `COstExpansion`: existence and uniqueness of the Ostrowski expansion of `v ≥ 0` under the
  Ostrowski rules, and the digit sum `z_α`;
* `COstDetection`: Lemma `c:ostrowski-detection` (circle and two-torus detection), split into
  the parts `COstDetRecurrence` … `COstDetBlock` (one per sentence of the lemma, in order);
* `COstResidueIdentity`, `COstResidueArcs`, `COstResidueChoice`: the exact part of
  Proposition `c:ostrowski-resonance` (choice of `j₀, r_*, s_*`, the finite arc readings `C`,
  `G_c` and `c:ostrowski-residue-identity`);
* `COstResonanceFormula`: `c:ostrowski-resonance-formula`; `COstResonanceUniform*`: the two
  uniformity remarks.

Conventions (all implied constants depend only on `A`; norms on `ℝ²`, `ℤ²` are sup norms):
* "Haar probability on `𝕋`" is Lebesgue measure on `[0, 1)`, "on `𝕋^s`" Lebesgue measure on
  `[0,1)^s`, a point of `𝕋²` is represented by a point of `ℝ²` modulo `ℤ²`.
* The words on `[lo, h)` (`1 ≤ lo < h`) are represented by their values
  `M = ∑_{lo ≤ i < h} d_i q_i` (`topWords`); a word determines `M` and conversely.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak.Targets Matrix

/-! ### Target (1): the expansion -/

/-- Paper: c:ostrowski-geometry. Every integer `v ≥ 0` has the unique expansion
`v = ∑_j d_j(v) q_j` under the Ostrowski rules; `z_α(v) = ∑_j d_j(v)`. -/
def COstExpansion : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ v : ℕ,
    Admissible a (fun j => digit a j v) ∧
    (∀ h, v < q a h →
      SupportedBelow (fun j => digit a j v) h ∧ value a (fun j => digit a j v) h = v ∧
      z a v = ∑ j ∈ range h, digit a j v) ∧
    ∀ (d : ℕ → ℕ) (h : ℕ), Admissible a d → SupportedBelow d h → value a d h = v →
      d = fun j => digit a j v

/-! ### Lemma c:ostrowski-detection -/

/-- c:ostrowski-detection, first sentence: `e_j = (-1)^j t_j` with `t_j > 0`, `e_{-1} = -1`,
`t_{j-1} = a_{j+1} t_j + t_{j+1}`, `q_j t_{j-1} + q_{j-1} t_j = 1`, `q_{j+2} ≥ 2 q_j`,
`q_{j+1} ≤ (A+1) q_j`, and `‖lα‖ ≥ [4(A+1)|l|]^{-1}` for `l ≠ 0`. -/
def COstDetRecurrence : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A →
    (∀ j, e a j = (-1) ^ j * t a j ∧ 0 < t a j) ∧ ePrev a 0 = -1 ∧
    (∀ j, tPrev a j = a (j + 1) * t a j + t a (j + 1)) ∧
    (∀ j, (q a j : ℝ) * tPrev a j + qPrev a j * t a j = 1) ∧
    (∀ j, 2 * q a j ≤ q a (j + 2)) ∧ (∀ j, q a (j + 1) ≤ (A + 1) * q a j) ∧
    ∀ l : ℤ, l ≠ 0 → ∀ u : ℤ, 1 / (4 * ((A : ℝ) + 1) * |(l : ℝ)|) ≤ |l * alpha a - u|

/-- c:ostrowski-detection: the words on `[0, h)` enumerate the integers in `[0, q_h)`. -/
def COstDetWords : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ h,
    Set.BijOn (fun d => value a d h) {d | Admissible a d ∧ SupportedBelow d h} (Set.Iio (q a h))

/-- c:ostrowski-detection, c:ostrowski-arcs: the circle cells `α u + J_{h,c}` partition the
circle and refine each other, `α v` lies in the cell of every prefix of `v` (so `αv` reads the
digits of `v`), and the lengths `|J_{h,c}|` lie in `[1/(2q_h), 2/q_h]`. -/
def COstDetCircle : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A →
    (∀ h (x : ℝ), ∃! u, u < q a h ∧ inCell a h u x) ∧
    (∀ h u, u < q a (h + 1) → prefixVal a h u < q a h ∧
      ∀ x, inCell a (h + 1) u x → inCell a h (prefixVal a h u) x) ∧
    (∀ (v h : ℕ), inCell a h (prefixVal a h v) (alpha a * v)) ∧
    (∀ (v i : ℕ), circDigit a i (alpha a * v) = digit a i v) ∧
    ∀ h u, u < q a h →
      1 / (2 * (q a h : ℝ)) ≤ (volume (J a h (cflag a h u))).toReal ∧
      (volume (J a h (cflag a h u))).toReal ≤ 2 / (q a h : ℝ)

/-- The event `{x ∈ [0,1) : d_i(x) = d_i(u) for i < h}` (digits on `[0, h)` equal the word of
`u`). -/
def wordEvent (a : ℕ → ℕ) (h u : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i < h, circDigit a i x = digit a i u}

/-- c:ostrowski-detection, Markov part: under Haar probability the digits form an
inhomogeneous Markov chain whose state is whether the preceding digit is zero (the transition
probability `κ h s l` from a word of state `s = cflag` to the next digit `l` depends only on
`(h, s, l)`); each allowed transition (`l ≤ a_{h+1} - s`) has probability at least `p_*`, and
both states have probability at least `p_*²` from index three on. -/
def COstDetMarkov : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A →
    volume (wordEvent a 0 0) = 1 ∧
    (∃ κ : ℕ → ℕ → ℕ → ℝ, (∀ h s l, s ≤ 1 → l + s ≤ a (h + 1) → pStar A ≤ κ h s l) ∧
      ∀ h u, u < q a (h + 1) →
        volume (wordEvent a (h + 1) u) =
          ENNReal.ofReal (κ h (cflag a h (prefixVal a h u)) (digit a h u)) *
            volume (wordEvent a h (prefixVal a h u))) ∧
    ∀ h, 3 ≤ h →
      ENNReal.ofReal (pStar A ^ 2) ≤
          volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ circDigit a (h - 1) x = 0} ∧
      ENNReal.ofReal (pStar A ^ 2) ≤
          volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ circDigit a (h - 1) x ≠ 0}

/-- c:ostrowski-floor: `∑_i d_i(v) p_i = ⌊α(v+1)⌋`. -/
def COstDetFloor : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ v : ℕ,
    ((∑ i ∈ range (v + 1), digit a i v * p a i : ℕ) : ℤ) = ⌊alpha a * ((v : ℝ) + 1)⌋

/-- c:ostrowski-detection: `P_h(v) = L_h(α v)` for integers `v`. -/
def COstDetTorusLift : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (h : ℕ) (v : ℤ),
    T2Eq ((v : ℝ) • bvec a h) ((alpha a * v) • lvec a h)

/-- The words on `[lo, h)`, by their values `M = ∑_{lo ≤ i < h} d_i q_i`. -/
def topWords (a : ℕ → ℕ) (lo h : ℕ) : Set ℕ :=
  {M | ∃ v < q a h, M = ∑ i ∈ Ico lo h, digit a i v * q a i}

/-- The lower-completion count `R = q_lo`, or `q_{lo-1}` when the bottom digit is maximal. -/
def lowerCount (a : ℕ → ℕ) (lo M : ℕ) : ℕ :=
  if digit a lo M = a (lo + 1) then qPrev a lo else q a lo

/-- c:ostrowski-cell: the parallelogram `b_h v + l_h u`, `M - 1/2 ≤ v < M + R - 1/2`,
`u ∈ J_{h,c}`, of the word of value `M` on `[lo, h)`. -/
def torusCell (a : ℕ → ℕ) (lo h M : ℕ) : Set (Fin 2 → ℝ) :=
  {y | ∃ v u : ℝ, (M : ℝ) - 1 / 2 ≤ v ∧ v < M + lowerCount a lo M - 1 / 2 ∧
    u ∈ J a h (cflag a h M) ∧ y = v • bvec a h + u • lvec a h}

/-- c:ostrowski-cell: the parallelograms tile `𝕋²` and read the words: `L_h x` lies in the cell
of a word on `[lo, h)` iff the circle digits of `x` on `[lo, h)` are this word. -/
def COstDetCellTiling : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ lo h, 1 ≤ lo → lo < h →
    (∀ y : Fin 2 → ℝ, ∃! M, M ∈ topWords a lo h ∧ ∃ n, y - castZ2 n ∈ torusCell a lo h M) ∧
    ∀ (x : ℝ) M, M ∈ topWords a lo h →
      ((∃ n, x • lvec a h - castZ2 n ∈ torusCell a lo h M) ↔
        ∀ i, lo ≤ i → i < h → circDigit a i x = digit a i M)

/-- c:ostrowski-detection: the cells have uniformly bounded perimeter
`2(R‖b_h‖ + |J_{h,c}| ‖l_h‖)` and diameter, and there are `O(q_h/q_lo)` of them. -/
def COstDetCellShape : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ lo h, 1 ≤ lo → lo < h →
    (∀ M ∈ topWords a lo h,
      2 * ((lowerCount a lo M : ℝ) * ‖bvec a h‖ +
          (volume (J a h (cflag a h M))).toReal * ‖lvec a h‖) ≤ C ∧
      ∀ y ∈ torusCell a lo h M, ∀ y' ∈ torusCell a lo h M, ‖y - y'‖ ≤ C) ∧
    ((topWords a lo h).ncard : ℝ) ≤ C * q a h / q a lo

/-- c:ostrowski-detection: the `δ`-thickening of the cell boundaries has area
`O((q_h/q_lo) δ)` on `𝕋²`. -/
def COstDetCellBoundary : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ lo h, 1 ≤ lo → lo < h →
    ∀ δ : ℝ, 0 < δ →
      volume {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ M ∈ topWords a lo h,
          ∃ n, y - castZ2 n ∈ Metric.thickening δ (frontier (torusCell a lo h M))} ≤
        ENNReal.ofReal (C * (q a h / q a lo) * δ)

/-- c:ostrowski-detection: for Haar `x ∈ 𝕋` a translated square of side `δ` has
`L_h x`-probability `δ² + O(δ/q_h)`. -/
def COstDetSquare : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ (h : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ y : Fin 2 → ℝ,
      |(volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n,
          x • lvec a h - castZ2 n - y ∈ Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) δ)}).toReal -
        δ ^ 2| ≤ C * δ / q a h

/-- c:ostrowski-detection: for `h ≤ h'` an integral matrix `A_{h,h'}` with
`P_h(v) = A_{h,h'} P_{h'}(v)` (exactly on the lifts `v b_h = A_{h,h'} (v b_{h'})`, `v ∈ ℝ`) and
`‖A_{h,h'}‖ ≪ q_{h'}/q_h` (entrywise). -/
def COstDetMatrix : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ h h', h ≤ h' →
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ v : ℝ, v • bvec a h = (M.map (Int.cast : ℤ → ℝ)) *ᵥ (v • bvec a h')) ∧
      ∀ i j, |((M i j : ℤ) : ℝ)| ≤ C * q a h' / q a h

/-- c:ostrowski-dual: for `0 < |k| < q_h`, `k ∈ ℤ²`: `k·l_h ≠ 0`, `|k·b_h| ≫ (q_h|k|)^{-1}`,
`|k·l_h| ≫ q_h/|k|`. -/
def COstDetDual : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ (h : ℕ) (k : Fin 2 → ℤ),
    k ≠ 0 → ‖k‖ < q a h →
      k ⬝ᵥ lInt a h ≠ 0 ∧ C / (q a h * ‖k‖) ≤ |castZ2 k ⬝ᵥ bvec a h| ∧
      C * q a h / ‖k‖ ≤ |((k ⬝ᵥ lInt a h : ℤ) : ℝ)|

/-- c:ostrowski-detection, last sentence: two circle points whose digits agree on
`[k - B, k + B)` have images under `L_{k+U}` at distance `≤ C_A 2^{-(B-U)/2}` on `𝕋²`
(`B > U`). -/
def COstDetBlock : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ (k B U : ℕ), U < B →
    ∀ x x' : ℝ, (∀ i, k ≤ i + B → i < k + B → circDigit a i x = circDigit a i x') →
      ∃ n : Fin 2 → ℤ, ‖x • lvec a (k + U) - x' • lvec a (k + U) - castZ2 n‖ ≤
        C * (2 : ℝ) ^ (-(((B : ℝ) - U) / 2))

/-- Paper: c:ostrowski-detection (Circle and two-torus detection), all parts. -/
def COstDetection : Prop :=
  COstDetRecurrence ∧ COstDetWords ∧ COstDetCircle ∧ COstDetMarkov ∧ COstDetFloor ∧
    COstDetTorusLift ∧ COstDetCellTiling ∧ COstDetCellShape ∧ COstDetCellBoundary ∧
    COstDetSquare ∧
    COstDetMatrix ∧ COstDetDual ∧ COstDetBlock

/-! ### Proposition c:ostrowski-resonance -/

open Classical in
/-- `d_α`: the gcd of the partial quotient values occurring infinitely often (for a sequence
bounded by `A`; independent of `A`). -/
def dAlpha (a : ℕ → ℕ) (A : ℕ) : ℕ :=
  ((Finset.Icc 1 A).filter (fun x => ∀ N, ∃ i, N ≤ i ∧ a i = x)).gcd id

open Classical in
/-- Positive lower density of a set of indices. -/
def PosLowerDensity (s : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * N ≤ ((Finset.range N).filter (· ∈ s)).card

open Classical in
/-- Paper: c:ostrowski-density. -/
def DensityCondition (a : ℕ → ℕ) (A : ℕ) : Prop :=
  ((Finset.Icc 1 A).filter (fun x => PosLowerDensity {i | a i = x})).gcd id = dAlpha a A

/-- The admissible choices of `j₀, r_*, s_*` in c:ostrowski-resonance (modulus `d`):
`d ∣ a_{j+1}` for `j ≥ j₀ + 1` and `r_* q_j + s_* p_j ≡ 1 (mod d)` for `j = j₀, j₀ + 1`. -/
def ResChoice (a : ℕ → ℕ) (d j₀ : ℕ) (r s : ℤ) : Prop :=
  (∀ j, j₀ + 1 ≤ j → (d : ℤ) ∣ (a (j + 1) : ℤ)) ∧
    r * q a j₀ + s * p a j₀ ≡ 1 [ZMOD d] ∧ r * q a (j₀ + 1) + s * p a (j₀ + 1) ≡ 1 [ZMOD d]

/-- `C(x) = ∑_{j<j₀} (1 - r_* q_j - s_* p_j) d_j(x)` (circle digits). -/
def Ccorr (a : ℕ → ℕ) (j₀ : ℕ) (r s : ℤ) (x : ℝ) : ℤ :=
  ∑ j ∈ range j₀, (1 - r * q a j - s * p a j) * (circDigit a j x : ℤ)

/-- `G_c(x) = r_* c + s_* ⌊d_α {x} + α⌋ + C(d_α x)` (to be read modulo `d_α`). -/
def Gres (a : ℕ → ℕ) (d j₀ : ℕ) (r s : ℤ) (c : ℤ) (x : ℝ) : ℤ :=
  r * c + s * ⌊(d : ℝ) * Int.fract x + alpha a⌋ + Ccorr a j₀ r s (d * x)

/-- c:ostrowski-resonance: `j₀` and `r_*, s_*` exist. -/
def COstResidueChoice : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → 1 ≤ dAlpha a A ∧
    ∃ j₀, (∀ j, j₀ + 1 ≤ j → (dAlpha a A : ℤ) ∣ (a (j + 1) : ℤ)) ∧
      ∃ r s : ℤ, ResChoice a (dAlpha a A) j₀ r s

/-- A function on `ℝ` is a finite arc reading: `1`-periodic and constant on the half-open arcs
of `[0,1)` cut at a finite set `F` of points. -/
def ArcReading (f : ℝ → ℤ) : Prop :=
  (∀ x, f (x + 1) = f x) ∧ ∃ F : Finset ℝ, ∀ x y, 0 ≤ x → x ≤ y → y < 1 →
    (∀ b ∈ F, ¬ (x < b ∧ b ≤ y)) → f x = f y

/-- c:ostrowski-resonance: `C` and `G_c` are finite arc readings. -/
def COstResidueArcs : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (j₀ : ℕ) (r s : ℤ),
    ArcReading (Ccorr a j₀ r s) ∧ ∀ c : ℤ, ArcReading (Gres a (dAlpha a A) j₀ r s c)

/-- c:ostrowski-residue-identity: `z_α(v) ≡ G_v(α v / d_α) (mod d_α)`. -/
def COstResidueIdentity : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (j₀ : ℕ) (r s : ℤ), ResChoice a (dAlpha a A) j₀ r s →
    ∀ v : ℕ, (z a v : ℤ) ≡ Gres a (dAlpha a A) j₀ r s v (alpha a * v / dAlpha a A)
      [ZMOD (dAlpha a A)]

/-- `V_j(n) = P(n + j) + b_j`. -/
def Vval (P : Polynomial ℚ) (b : ℕ → ℕ) (j : ℕ) (n : ℤ) : ℤ :=
  ⌊P.eval ((n : ℚ) + j)⌋ + b j

/-- The integer coefficients `a_{jl}` (`l ≥ 1`) of `B (V_j(n) - V_j(0)) = ∑_l a_{jl} n^l`,
`B = s!`. -/
def rowCoeff (P : Polynomial ℚ) (j l : ℕ) : ℤ :=
  ⌊(P.natDegree.factorial : ℚ) * (P.comp (Polynomial.X + Polynomial.C (j : ℚ))).coeff l⌋

/-- The word law `W_c(w)` of c:ostrowski-resonance. -/
def Wlaw (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (m j₀ : ℕ)
    (r s : ℤ) (c : ℕ) (w : ℕ → ℤ) : ℝ :=
  ((Nat.gcd m (dAlpha a A) : ℝ) / m) ^ S.card *
    (volume {x : Fin P.natDegree → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j ∈ S,
      Gres a (dAlpha a A) j₀ r s (Vval P b j c)
          (alpha a * Vval P b j 0 / dAlpha a A +
            ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) ≡ w j
        [ZMOD (Nat.gcd m (dAlpha a A))]}).toReal

open Classical in
/-- c:ostrowski-resonance-formula, for the quantifiers of c:pisot-character (polynomial `P`,
positions `S`, shifts `b_j`, the five weights, intervals `I ⊆ [1, X]`); inputs `V_j(n) < 0`
(finitely many `n`) are given the score `z_α(0) = 0`. -/
def COstResonanceFormula : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (S : Finset ℕ), S.Nonempty → (P.natDegree = 1 → S.card = 1) →
    ∀ (m : ℕ), 1 ≤ m → ∀ (j₀ : ℕ) (r s : ℤ), ResChoice a (dAlpha a A) j₀ r s →
      ∃ cm : ℝ, 0 < cm ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ (wt : ArithmeticWeight) (lo up : ℝ),
        1 ≤ lo → up ≤ X → ∀ (b : ℕ → ℕ) (w : ℕ → ℤ),
          |∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ up),
              wt.value n * ∏ j ∈ S,
                (if (z a (Vval P b j n).toNat : ℤ) ≡ w j [ZMOD m] then (1 : ℝ) else 0) -
            ∑ c ∈ range (P.natDegree.factorial * dAlpha a A),
              Wlaw a A P S b m j₀ r s c w *
                ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ up ∧
                    n % (P.natDegree.factorial * dAlpha a A) = c), wt.value n| ≤
            C * X ^ (1 - cm)

/-- c:ostrowski-resonance: if `g₀ = (m, d_α) = 1`, the word law is uniform. -/
def COstResonanceUniformOne : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (m j₀ : ℕ) (r s : ℤ), 1 ≤ m → Nat.gcd m (dAlpha a A) = 1 → ∀ c w,
      Wlaw a A P S b m j₀ r s c w = (1 / (m : ℝ)) ^ S.card

/-- c:ostrowski-resonance: if `|S| ≤ s` and `(s_*, d_α) = 1`, the word law is uniform for
every `m`. -/
def COstResonanceUniformCoprime : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff → ∀ (S : Finset ℕ), S.card ≤ P.natDegree →
    ∀ (b : ℕ → ℕ) (m j₀ : ℕ) (r s : ℤ), 1 ≤ m → ResChoice a (dAlpha a A) j₀ r s →
      IsCoprime s (dAlpha a A : ℤ) → ∀ c w,
        Wlaw a A P S b m j₀ r s c w = (1 / (m : ℝ)) ^ S.card

end GelfondSarnak.PisotNumeration.COst
