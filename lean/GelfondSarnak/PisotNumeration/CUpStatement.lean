import GelfondSarnak.Differencing.FiniteLaw
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The statement of the adaptive upper elimination

Paper: c:upper-tree (Lemma "Adaptive upper-window elimination", appendix pisot.tex,
section c:upper-mechanism), with its root test c:upper-root, the inherited leading condition
c:inherited-leading, the adaptive return c:adaptive-return, the leaf linearization
c:leaf-linearization, the leaf law bound c:tent-draw and the conditional draw character
c:upper-draw-character.

Everything is phrased for abstract data, independent of any numeration system:

* labels `b : ι` (a finite type), each with a group `grp b`, a family `fam b`, a normalized
  logarithmic height `ht b`, a linear map `q_b : ℝ → ℝ^d`, `q_b z = z • v b`, a grid
  denominator `R b`, and, for every copy `j`, an upper factor `f b j : ℝ^d → ℂ`, a grid
  function of denominator `R b` on the torus `ℝ^d / ℤ^d` of modulus at most one;
* polynomials `P i j` (group `i`, copy `j : Fin nS`) of degree at most `s` with common
  coefficient `Cl i` of `z^s`, a step `dst`, a real polynomial twist `tw` in `(x,t)` of total
  degree at most `d₀`, a congruence step `R₀` and a linear map `α_* : ℝ → ℝ^{d_*}`,
  `α_* z = z • α`.

The conclusion is stated for one datum. The paper's "measure of bounded mass on the data"
is recovered by integrating, since every constant is uniform and every choice of the
construction is made per datum (the paper: "All choices below use only coordinates, grids
and earlier variables").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-! ## Basic notation -/

/-- An integral row applied to a real vector: `k · v = ∑ k_m v_m`. -/
def cupRow {n : ℕ} (k : Fin n → ℤ) (v : Fin n → ℝ) : ℝ := ∑ m, (k m : ℝ) * v m

/-- The uniform complex mean over `[M] = {1, …, M}`. -/
def cupMean (M : ℕ) (f : ℤ → ℂ) : ℂ := (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (n : ℤ)

/-- The uniform real mean over `[M] = {1, …, M}`. -/
def cupRealMean (M : ℕ) (f : ℤ → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (n : ℤ)

/-- A complex function on `ℝ^d` which is a grid function of denominator `R` on the torus:
its value depends only on the residues of `⌊R y_m⌋` modulo `R`. Constant functions qualify. -/
def CUpGridFunction (d R : ℕ) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ y y' : Fin d → ℝ, (∀ m, ⌊(R : ℝ) * y m⌋ ≡ ⌊(R : ℝ) * y' m⌋ [ZMOD (R : ℤ)]) → f y = f y'

/-! ## The hypotheses -/

/-- Paper: c:upper-root. The root test at one label: for integral rows `k ∈ ℤ^d`,
`ℓ ∈ ℤ^{d_*}`, `|k| ≤ N^υ`, `0 < |ℓ| ≤ N^υ` (sup norms),
`‖R₀^s (k q_b(C_i) + ℓ α_* C_g)‖ ≥ N^{-1/2}`. Here `qC = q_b(C_i)` and `αC = α_*(C_g)`. -/
def CUpRootTest {d dstar : ℕ} (s R₀ : ℕ) (N υ : ℝ) (qC : Fin d → ℝ) (αC : Fin dstar → ℝ) :
    Prop :=
  ∀ k : Fin d → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
    ∀ ℓ : Fin dstar → ℤ, ℓ ≠ 0 → (∀ m, |(ℓ m : ℝ)| ≤ N ^ υ) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((R₀ : ℝ) ^ s * (cupRow k qC + cupRow ℓ αC))

/-- Paper: c:upper-tree, band hypothesis. Heights lie in `[0, L_*]`; for every `γ > 0`,
inside every band of width `γ/20` of one group and one family there is a coordinate `b₀`
with integral matrices `A_{b,b₀}`, `q_b = A_{b,b₀} q_{b₀}`, `‖A_{b,b₀}‖ ≤ C_A Q^{C₀} N^{γ/20}`
(entrywise). -/
def CUpBandHypothesis {ι : Type} {ng nfam d : ℕ} (grp : ι → Fin ng) (fam : ι → Fin nfam)
    (ht : ι → ℝ) (v : ι → Fin d → ℝ) (N Q C₀ CA Lstar : ℝ) : Prop :=
  (∀ b, 0 ≤ ht b ∧ ht b ≤ Lstar) ∧
  ∀ γ : ℝ, 0 < γ → ∀ (i : Fin ng) (φ : Fin nfam) (a : ℝ),
    let band : ι → Prop := fun b => grp b = i ∧ fam b = φ ∧ a ≤ ht b ∧ ht b ≤ a + γ / 20
    (∃ b, band b) → ∃ b₀, band b₀ ∧ ∀ b, band b →
      ∃ M : Matrix (Fin d) (Fin d) ℤ,
        (∀ m n, |(M m n : ℝ)| ≤ CA * Q ^ C₀ * N ^ (γ / 20)) ∧
        v b = (M.map (fun z : ℤ => (z : ℝ))).mulVec (v b₀)

/-- Paper: c:inherited-leading. The inherited leading condition for a displacement step `D`
at scale `ν`: `‖a' α_* C_g D^s‖ ≥ N^{-ν/2}` for `0 < |a'| ≤ N^{ν/(100 d)}`, `a' ∈ ℤ^{d_*}`. -/
def CUpInheritedLeading {dstar : ℕ} (d s : ℕ) (N ν : ℝ) (αC : Fin dstar → ℝ) (D : ℤ) : Prop :=
  ∀ a : Fin dstar → ℤ, a ≠ 0 → (∀ m, |(a m : ℝ)| ≤ N ^ (ν / (100 * d))) →
    N ^ (-(ν / 2)) ≤ circleNorm (cupRow a αC * (D : ℝ) ^ s)

/-- Paper: c:adaptive-return. A multiplier `l` returns the listed coefficients `c_j` of
order `k` at the coordinate `q_b`, `q_b z = z • w`: `‖q_b(c_j l^k)‖ ≤ N^{-γ}` for every `j`
(distance of each coordinate to `ℤ`). -/
def CUpAdaptiveReturn {d J : ℕ} (k : ℕ) (w : Fin d → ℝ) (c : Fin J → ℝ) (N γ : ℝ) (l : ℕ) :
    Prop :=
  ∀ j m, circleNorm (c j * (l : ℝ) ^ k * w m) ≤ N ^ (-γ)

/-! ## The history of the construction -/

/-- The iterated expectation over `A` adaptively drawn pairs `(p_k, p'_k)`: at stage `k` the
two draws are independent with the common law `κ prefix`, where `prefix` is the list of the
earlier pairs in chronological order. -/
def cupSeqMean {B : ℕ} : (A : ℕ) → (List (Fin B × Fin B) → FiniteLaw (Fin B)) →
    (List (Fin B × Fin B) → ℝ) → ℝ
  | 0, _, F => F []
  | A + 1, κ, F => (κ []).real fun p => (κ []).real fun p' =>
      cupSeqMean A (fun l => κ ((p, p') :: l)) (fun l => F ((p, p') :: l))

/-- The history produced by c:upper-tree for one datum. `Base` collects the independent
uniform variables (the original `x`, the internal variables `x_u` and the leaf values `y_e`);
`x b` is the original variable, `X b` the inserted point `X'`, `D b k` the actual
displacement step of the `k`-th direction (`D_e` of its leaf), and `law b prefix` the original
conditional law of both draws of the `k`-th direction, given the base and the earlier pairs. -/
structure CUpHistory (A B : ℕ) where
  Base : Type
  [baseFintype : Fintype Base]
  base : FiniteLaw Base
  x : Base → ℤ
  X : Base → ℤ
  D : Base → Fin A → ℤ
  law : Base → List (Fin B × Fin B) → FiniteLaw (Fin B)

attribute [instance] CUpHistory.baseFintype

namespace CUpHistory

variable {A B : ℕ} (h : CUpHistory A B)

/-- The value `p_k - p'_k` of the `k`-th pair (zero if absent). -/
def pairDiff (pairs : List (Fin B × Fin B)) (k : Fin A) : ℤ :=
  ((pairs[k.val]?).map (fun pq => (pq.1.val : ℤ) - pq.2.val)).getD 0

/-- The cube vertex `z_σ = X' + ∑_k σ_k D_k (p_k - p'_k)`. -/
def point (b : h.Base) (pairs : List (Fin B × Fin B)) (σ : Fin A → Bool) : ℤ :=
  h.X b + ∑ k : Fin A, if σ k then h.D b k * pairDiff pairs k else 0

/-- The expectation over the whole history. -/
def mean (F : h.Base → List (Fin B × Fin B) → ℝ) : ℝ :=
  h.base.real fun b => cupSeqMean A (h.law b) (F b)

/-- A property of the history holds almost surely: its failure has probability zero. -/
def AlmostSurely (Prp : h.Base → List (Fin B × Fin B) → Prop) : Prop :=
  h.mean (fun b pairs => if Prp b pairs then 0 else 1) = 0

end CUpHistory

/-- Conjugate a cube vertex value according to the parity of `σ`. -/
def cupConj {A : ℕ} (σ : Fin A → Bool) (z : ℂ) : ℂ :=
  if Odd (Finset.univ.filter fun k => σ k = true).card then conj z else z

/-- The original `(x,t)`-mean of one datum with lower factors `Fl`. -/
def cupOriginalMean {ι : Type} [Fintype ι] {ng nS d : ℕ} (N2 T dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grp : ι → Fin ng)
    (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) : ℂ :=
  cupMean N2 fun x => cupMean T fun t =>
    e (MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw) *
      (∏ i, ∏ j, Fl i j ((P i j).eval ((x : ℝ) + dst * t))) *
      ∏ b, ∏ j, f b j (fun m => (P (grp b) j).eval ((x : ℝ) + dst * t) * v b m)

/-- The absolute lower mean at the cube vertices `z σ`: only lower factors remain, at the
arguments `P_ij(z_σ + d_st t)`, conjugated by the parity of `σ`. -/
def cupLowerMean {ng nS A : ℕ} (T dst : ℕ) (P : Fin ng → Fin nS → Polynomial ℝ)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) (z : (Fin A → Bool) → ℤ) : ℝ :=
  ‖cupMean T fun t => ∏ σ : Fin A → Bool,
      cupConj σ (∏ i, ∏ j, Fl i j ((P i j).eval ((z σ : ℝ) + dst * t)))‖

/-! ## The conclusion and the statement -/

/-- Paper: c:upper-tree, conclusion for one datum, with `A` directions, draws in `[0,B)`,
constants `C`, `c` and the original interval `[N2] = [⌊N²⌋]`:

1. the original variable `x` is uniform on `[N2]`;
2. `X' = z_0` has, on arbitrary events, the law of `x` up to `C Q^{-5}`;
3. `X' ≡ x (mod R₀)` and `R₀ ∣ D_k`, so `z_σ ≡ x (mod R₀)`;
4. almost surely `|z_σ| ≤ 2N²` for every vertex `σ`;
5. in degree `s = 1`: `X' = x` and `D_k = R₀`;
6. c:upper-draw-character: every draw, conditionally on the base and the earlier pairs
   (hence also on its companion), has `|𝔼_p e(H(p))| ≤ C Q^{-20}` whenever `H` has degree at
   most `s` and `[p^s] H = a' α_* C_g D_k^s`, `0 < |a'| ≤ Q^6`, `a' ∈ ℤ^{d_*}`, uniformly in
   the lower coefficients;
7. for all lower factors of modulus at most one (chosen after the history),
   `|original mean|^{2^A} ≤ 𝔼_history |lower mean| + C Q^{-c}`. -/
def UpperTreeConclusion {ι : Type} [Fintype ι] {ng nS d dstar : ℕ} (s A B : ℕ) (N Q C c : ℝ)
    (T dst R₀ : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ)
    (grp : ι → Fin ng) (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (αC : Fin dstar → ℝ) : Prop :=
  ∃ hist : CUpHistory A B,
    (∀ φ : ℤ → ℝ, hist.base.real (fun b => φ (hist.x b)) = cupRealMean ⌊N ^ 2⌋₊ φ) ∧
    (∀ E : Set ℤ, |hist.base.real (fun b => E.indicator 1 (hist.X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ C * Q ^ (-5 : ℝ)) ∧
    (∀ b, hist.base.weight b ≠ 0 →
      hist.X b ≡ hist.x b [ZMOD (R₀ : ℤ)] ∧ ∀ k, (R₀ : ℤ) ∣ hist.D b k) ∧
    hist.AlmostSurely (fun b pairs => ∀ σ, |(hist.point b pairs σ : ℝ)| ≤ 2 * N ^ 2) ∧
    (s = 1 → ∀ b, hist.base.weight b ≠ 0 → hist.X b = hist.x b ∧ ∀ k, hist.D b k = R₀) ∧
    (∀ b, hist.base.weight b ≠ 0 → ∀ k : Fin A, ∀ pre : List (Fin B × Fin B),
      pre.length = k.val → ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ s →
        H.coeff s = cupRow a' αC * (hist.D b k : ℝ) ^ s →
        ‖(hist.law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ C * Q ^ (-20 : ℝ)) ∧
    ∀ Fl : Fin ng → Fin nS → ℝ → ℂ, (∀ i j y, ‖Fl i j y‖ ≤ 1) →
      ‖cupOriginalMean ⌊N ^ 2⌋₊ T dst tw P grp v f Fl‖ ^ (2 ^ A) ≤
        hist.mean (fun b pairs => cupLowerMean T dst P Fl (hist.point b pairs)) +
          C * Q ^ (-c)

/-- Paper: c:upper-tree (Lemma "Adaptive upper-window elimination"), as a proposition.

Fixed parameters: the degree `s ≥ 1`, the twist degree `d₀`, the number of groups `ng`, the
number of copies `nS = |S|`, the number of families `nfam`, the dimensions `d_* ≤ d`, the band
constants `C₀`, `C_A`, the grid constant `c_grid`, the root exponent `0 < υ ≤ 1/10`, the
exponent `F₀` of `T`, the height budget `L_*` and the factor `K_q` in `Q ≍ N^ε`. Then for all
sufficiently small `ε > 0` there are constants such that for all large `N`, all `Q` with
`N^ε / K_q ≤ Q ≤ K_q N^ε` and every datum satisfying the hypotheses the conclusion holds with
a bounded number `A ≤ A_max` of shifted Cauchy–Schwarz steps. The distinguished group is
`g₀` (the paper's `g`). -/
def UpperTreeStatement : Prop :=
  ∀ (s d₀ ng nS nfam d dstar : ℕ) (C₀ CA cgrid υ F₀ Lstar Kq : ℝ),
    1 ≤ s → dstar ≤ d → 0 ≤ C₀ → 0 ≤ CA → 0 < cgrid → 0 < υ → υ ≤ 1 / 10 → 0 < F₀ →
    0 < Lstar → 1 ≤ Kq →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c N₀ : ℝ) (Amax : ℕ), 0 < c ∧
        ∀ (N Q : ℝ), N₀ ≤ N → N ^ ε ≤ Kq * Q → Q ≤ Kq * N ^ ε →
        ∀ (ι : Type) [Fintype ι] [Nonempty ι] (grp : ι → Fin ng) (fam : ι → Fin nfam)
          (ht : ι → ℝ) (v : ι → Fin d → ℝ) (R : ι → ℕ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
          (P : Fin ng → Fin nS → Polynomial ℝ) (Cl : Fin ng → ℝ) (dst R₀ T : ℕ)
          (tw : MvPolynomial (Fin 2) ℝ) (α : Fin dstar → ℝ) (g₀ : Fin ng),
          CUpBandHypothesis grp fam ht v N Q C₀ CA Lstar →
          (Fintype.card ι : ℝ) ≤ 4 * Lstar / ε + 40 →
          (∀ b, cgrid * Q ≤ R b ∧ (R b : ℝ) ≤ 2 * Q ^ 10) →
          (∀ b j, CUpGridFunction d (R b) (f b j) ∧ ∀ y, ‖f b j y‖ ≤ 1) →
          (∀ i j, (P i j).natDegree ≤ s ∧ (P i j).coeff s = Cl i) →
          0 < dst → tw.totalDegree ≤ d₀ →
          1 ≤ R₀ → (R₀ : ℝ) ≤ N ^ (76 / 100 : ℝ) →
          (∀ b, CUpRootTest s R₀ N υ (fun m => Cl (grp b) * v b m) (fun m => Cl g₀ * α m)) →
          1 ≤ T → (T : ℝ) ≤ Q ^ F₀ →
          ∃ (A B : ℕ), A ≤ Amax ∧
            UpperTreeConclusion s A B N Q C c T dst R₀ tw P grp v f (fun m => Cl g₀ * α m)

end GelfondSarnak.PisotNumeration
