import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Ostrowski numeration: basic definitions

Paper, Appendix `pisot.tex`, Section `c:ostrowski-geometry`.

Let `α = [0; a_1, a_2, …]` with `1 ≤ a_i ≤ A`. We keep the paper indexing of the partial
quotients: `a : ℕ → ℕ` with `a i = a_i` for `i ≥ 1`; the value `a 0` is never used.

* `q a j`, `p a j` (`j ≥ 0`): the convergent denominators and numerators,
  `q_0 = 1, q_1 = a_1, q_{j+1} = a_{j+1} q_j + q_{j-1}` and `p_0 = 0, p_1 = 1`, same recurrence;
  `qPrev a h = q_{h-1}`, `pPrev a h = p_{h-1}` with `q_{-1} = 0`, `p_{-1} = 1`.
* `alpha a = α`, defined as the supremum of the even convergents `p_{2n}/q_{2n}`
  (equivalently the limit of `p_j/q_j`, see `COstBasic`).
* `e a j = q_j α - p_j`, `t a j = (-1)^j e_j` (so `e_j = (-1)^j t_j`), `ePrev`, `tPrev` with
  `e_{-1} = -1`, `t_{-1} = 1`.
* `digit a j v = d_j(v)`: the Ostrowski digits, by the greedy algorithm (`dBelow`);
  `z a v = z_α(v) = ∑_j d_j(v)`.
* `Admissible a d`: the Ostrowski rules `0 ≤ d_0 < a_1`, `d_j ≤ a_{j+1}`,
  `d_j = a_{j+1} ⇒ d_{j-1} = 0` (`j ≥ 1`).
* `J a h c` the arcs `J_{h,c} = (-1)^h [-t_h, t_{h-1} - c t_h]` of c:ostrowski-arcs, as half-open
  intervals `[left, right)` after the reflection; `cflag a h u` the flag `c` of a prefix.
* `inCell`, `cellIndex`, `circDigit`: circle cells, the level-`h` cell containing a point, and
  the circle digits of a real point (of the circle `ℝ/ℤ`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

/-- Bounded partial quotients `1 ≤ a_i ≤ A` for `i ≥ 1` (Paper: c:ostrowski-geometry). -/
structure Bounded (a : ℕ → ℕ) (A : ℕ) : Prop where
  pos : ∀ i, 1 ≤ i → 1 ≤ a i
  le : ∀ i, 1 ≤ i → a i ≤ A

/-- Convergent denominators `q_j`. -/
def q (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | j + 2 => a (j + 2) * q a (j + 1) + q a j

/-- Convergent numerators `p_j`. -/
def p (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j + 2 => a (j + 2) * p a (j + 1) + p a j

/-- `q_{h-1}`, with `q_{-1} = 0`. -/
def qPrev (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => q a h

/-- `p_{h-1}`, with `p_{-1} = 1`. -/
def pPrev (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => p a h

/-- `α = [0; a_1, a_2, …]`, the supremum of the even convergents. -/
def alpha (a : ℕ → ℕ) : ℝ := ⨆ n : ℕ, (p a (2 * n) : ℝ) / q a (2 * n)

/-- `e_j = q_j α - p_j`. -/
def e (a : ℕ → ℕ) (j : ℕ) : ℝ := q a j * alpha a - p a j

/-- `t_j = (-1)^j e_j`, so that `e_j = (-1)^j t_j`. -/
def t (a : ℕ → ℕ) (j : ℕ) : ℝ := (-1) ^ j * e a j

/-- `e_{h-1}`, with `e_{-1} = -1`. -/
def ePrev (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => -1
  | h + 1 => e a h

/-- `t_{h-1}`, with `t_{-1} = 1`. -/
def tPrev (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => t a h

/-- Greedy digits of `v` below height `h` (meaningful for `v < q_h`): the digit at `h - 1` is
`v / q_{h-1}`, the lower digits are those of `v % q_{h-1}`. -/
def dBelow (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _ => fun _ => 0
  | h + 1, v => Function.update (dBelow a h (v % q a h)) h (v / q a h)

/-- The Ostrowski digit `d_j(v)` (computed at height `v + 1`, where `v < q_{v+1}`). -/
def digit (a : ℕ → ℕ) (j v : ℕ) : ℕ := dBelow a (v + 1) v j

/-- The Ostrowski digit sum `z_α(v) = ∑_j d_j(v)`. -/
def z (a : ℕ → ℕ) (v : ℕ) : ℕ := ∑ j ∈ range (v + 1), digit a j v

/-- The Ostrowski rules for a digit sequence. -/
def Admissible (a : ℕ → ℕ) (d : ℕ → ℕ) : Prop :=
  d 0 < a 1 ∧ ∀ j, 1 ≤ j → d j ≤ a (j + 1) ∧ (d j = a (j + 1) → d (j - 1) = 0)

/-- A digit sequence vanishing at all indices `≥ h` (a word on `[0, h)`). -/
def SupportedBelow (d : ℕ → ℕ) (h : ℕ) : Prop := ∀ j, h ≤ j → d j = 0

/-- The value `∑_{j<h} d_j q_j`. -/
def value (a : ℕ → ℕ) (d : ℕ → ℕ) (h : ℕ) : ℕ := ∑ j ∈ range h, d j * q a j

/-- The prefix value `∑_{j<h} d_j(v) q_j` of `v` (the value of its word on `[0, h)`). -/
def prefixVal (a : ℕ → ℕ) (h v : ℕ) : ℕ := value a (fun j => digit a j v) h

/-- The flag `c` of a prefix of value `u` at level `h`: `c = 1_{d_{h-1}(u) ≠ 0}` for `h ≥ 1`;
for the empty prefix `c = 1` (the rule `d_0 < a_1`, so that the level-`0` arc is
`[-α, 1 - α)`, as in the proof of c:ostrowski-detection). -/
def cflag (a : ℕ → ℕ) (h u : ℕ) : ℕ :=
  if h = 0 then 1 else if digit a (h - 1) u = 0 then 0 else 1

/-- Left endpoint of `J_{h,c}`. -/
def Jleft (a : ℕ → ℕ) (h c : ℕ) : ℝ :=
  if Even h then -t a h else -(tPrev a h - c * t a h)

/-- Right endpoint of `J_{h,c}`. -/
def Jright (a : ℕ → ℕ) (h c : ℕ) : ℝ :=
  if Even h then tPrev a h - c * t a h else t a h

/-- Paper: c:ostrowski-arcs. The arc `J_{h,c} = (-1)^h [-t_h, t_{h-1} - c t_h]`,
half-open `[left, right)` after the reflection. -/
def J (a : ℕ → ℕ) (h c : ℕ) : Set ℝ := Set.Ico (Jleft a h c) (Jright a h c)

/-- `x ∈ ℝ` lies (modulo `1`) in the level-`h` circle cell `α u + J_{h,c}` of the prefix of
value `u`. -/
def inCell (a : ℕ → ℕ) (h u : ℕ) (x : ℝ) : Prop :=
  ∃ n : ℤ, x - alpha a * u - n ∈ J a h (cflag a h u)

open Classical in
/-- The prefix value `u < q_h` of the level-`h` cell containing `x` (the least one; it is unique
by the partition property). -/
def cellIndex (a : ℕ → ℕ) (h : ℕ) (x : ℝ) : ℕ :=
  if hx : ∃ u, u < q a h ∧ inCell a h u x then Nat.find hx else 0

/-- The circle digit `d_i(x)` of a real point `x` (read modulo `1`). -/
def circDigit (a : ℕ → ℕ) (i : ℕ) (x : ℝ) : ℕ := digit a i (cellIndex a (i + 1) x)

/-- `p_* = (A + 2)^{-6}`. -/
def pStar (A : ℕ) : ℝ := 1 / ((A : ℝ) + 2) ^ 6

/-! ### Two-torus coordinates -/

/-- `l_h = (q_{h-1}, q_h)`, an integer vector. -/
def lInt (a : ℕ → ℕ) (h : ℕ) : Fin 2 → ℤ := ![(qPrev a h : ℤ), (q a h : ℤ)]

/-- `l_h = (q_{h-1}, q_h)` as a real vector. -/
def lvec (a : ℕ → ℕ) (h : ℕ) : Fin 2 → ℝ := ![(qPrev a h : ℝ), (q a h : ℝ)]

/-- `b_h = (e_{h-1}, e_h)`. -/
def bvec (a : ℕ → ℕ) (h : ℕ) : Fin 2 → ℝ := ![ePrev a h, e a h]

/-- Real points of `ℝ²` agreeing modulo `ℤ²` (equality on `𝕋²`). -/
def T2Eq (y y' : Fin 2 → ℝ) : Prop := ∃ n : Fin 2 → ℤ, y - y' = fun i => (n i : ℝ)

/-- The integer vectors as real vectors. -/
def castZ2 (n : Fin 2 → ℤ) : Fin 2 → ℝ := fun i => (n i : ℝ)

end GelfondSarnak.PisotNumeration.COst
