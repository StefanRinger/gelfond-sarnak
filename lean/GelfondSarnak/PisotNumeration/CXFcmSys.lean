import GelfondSarnak.PisotNumeration.CXFcmPosStatement
import GelfondSarnak.PisotNumeration.CFCmSRepII

/-!
# Window systems of case (B) and their arithmetic sampling: statements

Paper, proof of Theorem `c:full-automata`: "Expand at every ordinary cut of both lists in case
(B) and at the central band. The top row and complete negative terminal word are exactly the
terminal factors of Proposition `c:arithmetic-sampling`; replace their grids and freeze the index
on the original sample, before translation."

As in `CFCmSSys`, `cfcmS_typeI`, `cfcmS_typeII`, the sampling is stated for
arbitrary *window systems*: every copy `(i, j)` (group `i`, copy `j`, argument `V_ij(z)`) carries

* `Fl i j`: the lower value (a function of the argument, as in `c:pisot-local`);
* `up i k j`: a function of the word of the positive upper window `r = H + 1 + k` (places
  `[(H+k)W, (H+1+k)W)`), used for `r ≤ J_t`;
* `nup i k j`: a function of the word of the negative upper window `r = H_- + k` (places
  `[−(r+1)W, −rW)`), used for `r < J_-`;
* `deep i j`: a function of the deep remainder `r_{−J_- W}(v)` (it determines the complete
  negative terminal word below `−J_- W` and the entry state, Lemma `c:preperiod-entry`);
* `Tm i j`: the terminal factor of the top row (a function of the argument which only depends on
  the digits at the places `≥ J_t W`, `CXFcmSys.TermOK`).

`cxfcmSAct` is the actual summand `e(∑_i ±Q₀(m_i z)) ∏ Fl ∏ up ∏ nup ∏ deep ∏ Tm`.

The sampling statements (`CXFcmSampI`, `CXFcmSampII`) are those of `cfcmS_typeI`,
`cfcmS_typeII` in case (B), for a given representation predicate `Rep` (the four tests of case
(B) with the positive target, `CXFcmPLocalRep`, or with the negative target of
`c:negative-window`, `CXFnwLocalRep`): on Type I boxes, and on Type II boxes outside a
power-small set of pairs with power-small average error, after choosing the last positive upper
window `J_t` and the deep negative label `J_-` per box, the actual summand of every bounded
window system admits a local representation. The exported window facts are `CXFcmWin`, the size
of `J_t` and the depth `J_- W ≤ j(v)` of the first entry of all arguments of the box.

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A window system of case (B). -/
structure CXFcmSys (sh : CSampLocalShape β) where
  Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ
  up : Fin sh.ng → ℕ → Fin sh.nS → List ℕ → ℂ
  nup : Fin sh.ng → ℕ → Fin sh.nS → List ℕ → ℂ
  deep : Fin sh.ng → Fin sh.nS → ℝ → ℂ
  Tm : Fin sh.ng → Fin sh.nS → ℝ → ℂ

/-- All factors of a window system of case (B) are bounded by one. -/
def CXFcmSys.Bounded {sh : CSampLocalShape β} (S : CXFcmSys sh) : Prop :=
  (∀ i j x, ‖S.Fl i j x‖ ≤ 1) ∧ (∀ i k j w, ‖S.up i k j w‖ ≤ 1) ∧
    (∀ i k j w, ‖S.nup i k j w‖ ≤ 1) ∧ (∀ i j x, ‖S.deep i j x‖ ≤ 1) ∧
    ∀ i j x, ‖S.Tm i j x‖ ≤ 1

/-- The terminal factors of the arguments `V i j z`, `z ≥ z₀`, only depend on the digits at
the places `≥ h`. -/
def CXFcmSys.TermOK {sh : CSampLocalShape β} (S : CXFcmSys sh)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (z₀ : ℝ) (h : ℕ) : Prop :=
  ∀ i j (z z' : ℤ), z₀ ≤ (z : ℝ) → z ≤ z' →
    (∀ l, h ≤ l → digitAt β (V i j (z' : ℝ)) l = digitAt β (V i j (z : ℝ)) l) →
    S.Tm i j (V i j (z' : ℝ)) = S.Tm i j (V i j (z : ℝ))

/-- The positive upper factor of the label `b = (i, k)` at copy `j` with the actual word. -/
def cxfcmSUpAct {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (Jt : ℕ)
    (b : Fin sh.ng × Fin (clocUpperCount sh ε N)) (j : Fin sh.nS) (x : ℝ) : ℂ :=
  if csampH β ε N + 1 + (b.2 : ℕ) ≤ Jt then
    S.up b.1 b.2 j (clocWord β x ((csampH β ε N + 1 + b.2) * csampW β ε N) (csampW β ε N))
  else 1

/-- The negative upper factor of the label `b = (i, k)` (`r = H_- + k`) at copy `j` with the
actual word of `[−(r+1)W, −rW)`. -/
def cxfcmSNupAct {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (Jm : ℕ)
    (b : Fin sh.ng × Fin (cnegUpperCount sh ε N)) (j : Fin sh.nS) (x : ℝ) : ℂ :=
  if cnegHm β ε N + (b.2 : ℕ) < Jm then
    S.nup b.1 b.2 j (cnegNegWord β x (cnegHm β ε N + b.2) (csampW β ε N))
  else 1

/-- The actual summand of a window system of case (B). -/
def cxfcmSAct {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (Q₀ : Polynomial ℝ)
    (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt Jm : ℕ) (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, S.Fl i j (V i j z)) *
    (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j, cxfcmSUpAct ε N S Jt b j (V b.1 j z)) *
    (∏ b : Fin sh.ng × Fin (cnegUpperCount sh ε N), ∏ j,
      cxfcmSNupAct ε N S Jm b j (V b.1 j z)) *
    (∏ i, ∏ j, S.deep i j (ccharRemNeg β (V i j z) (Jm * csampW β ε N))) *
    (∏ i, ∏ j, S.Tm i j (V i j z))

/-- The window facts of a box in case (B): those of case (P) (`CFCmSWin`: `A_1 ≤ H`, `W ≥ 1`,
`W ≥ ε log_β N / 2`, the positive retained window `K + W = r₀ W`, `A_1 < r₀ ≤ H`, and the last
positive upper window `H ≤ J_t ≤ H + m'`, `J_t ≤ 2L_*/ε + 1`), the negative retained window
`A_1 ≤ m_- − 1 < H_-` of `c:negative-window`, and the deep label `H_- ≤ J_- < H_- + m'_-`,
`J_- ≤ 2L_*/(εν) + 1`. -/
def CXFcmWin (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) : Prop :=
  CFCmSWin sh ε N Jt ∧ csampA1 β ≤ cxfnwR β ε N ∧ cxfnwR β ε N < cnegHm β ε N ∧
    cnegHm β ε N ≤ Jm ∧ Jm < cnegHm β ε N + cnegUpperCount sh ε N ∧
    (Jm : ℝ) ≤ sh.Lstar * (2 / (ε * csampNu β)) + 1

/-- Paper: c:arithmetic-sampling, case (B), Type I boxes, for window systems of case (B), for a
representation predicate `Rep ε N Fl Y G J err` and the shape `sh` (one group, one copy): for
small `ε` there are `C, c > 0`, `X₀` such that for `X ≥ X₀`, every shift, twist of degree
`≤ k`, `m ≤ X^{2b}` and interval `J` at scale `X/m`, after choosing `J_t, J_-` (window facts,
`β^{(J_t+1)W} ≤ X^{s − 1/100}` and `J_- W ≤ j(P(my) + b)` on `J`), the actual summand of every
bounded window system with admissible terminal factors has a representation on `J` with error
`C (X/m)^{-c}`, at `N = (X/m)^ζ`. -/
def CXFcmSampI (sh : CSampLocalShape β)
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (P : Polynomial ℚ) (k : ℕ) (en : Fin sh.nS → ℕ) (bexp ζ : ℝ) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
  ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
  ∃ Jt Jm : ℕ, CXFcmWin sh ε ((X / m₁) ^ ζ) Jt Jm ∧
    β ^ ((Jt + 1) * csampW β ε ((X / m₁) ^ ζ)) ≤ X ^ ((P.natDegree : ℝ) - 1 / 100) ∧
    (∀ i j (z : ℤ), X / m₁ ≤ (z : ℝ) → Jm * csampW β ε ((X / m₁) ^ ζ) ≤
      ccharEntryIndex β (cfcmSV P b (fun _ : Fin sh.ng => (m₁ : ℝ)) en i j (z : ℝ))) ∧
    ∀ Sy : CXFcmSys sh, Sy.Bounded →
      Sy.TermOK (cfcmSV P b (fun _ => (m₁ : ℝ)) en) (X / m₁)
        (Jt * csampW β ε ((X / m₁) ^ ζ)) →
      Rep ε ((X / m₁) ^ ζ) Sy.Fl (X / m₁)
        (fun y => cxfcmSAct ε ((X / m₁) ^ ζ) Sy Q₀ (fun _ => (m₁ : ℝ))
          (cfcmSV P b (fun _ => (m₁ : ℝ)) en) Jt Jm (y : ℝ))
        J.indices (Cerr * (X / m₁) ^ (-cerr))

/-- Paper: c:arithmetic-sampling, case (B), Type II boxes, for window systems of case (B), for
a representation predicate `Rep` and the shape `sh` (two groups): for small `ε` there are `C,
c > 0`, `X₀` such that for `X ≥ X₀`, every shift, twist and box `M, Y > X^b/2`, `MY ≍ X`,
after choosing `J_t, J_-`, outside a set of `O(M² Y^{-c})` pairs `(m₁, m₂)` with errors of total
`O(M² Y^{-c})`, the actual summand of every bounded window system with admissible terminal
factors has a representation on every interval at scale `Y`, at `N = Y^ζ`. -/
def CXFcmSampII (sh : CSampLocalShape β)
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (P : Polynomial ℚ) (k : ℕ) (en : Fin sh.nS → ℕ) (bexp ζ : ℝ) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
  ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
    X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
  ∃ Jt Jm : ℕ, CXFcmWin sh ε ((Y : ℝ) ^ ζ) Jt Jm ∧
    β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ)) ≤
      ((M : ℝ) * Y) ^ ((P.natDegree : ℝ) - bexp / 200) ∧
  ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
  ∃ err : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ err m₁ m₂) ∧
    (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), err m₁ m₂) ≤
      Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
    ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
      (∀ i j (z : ℤ), (Y : ℝ) ≤ (z : ℝ) → Jm * csampW β ε ((Y : ℝ) ^ ζ) ≤
        ccharEntryIndex β (cfcmSV P b (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ))) ∧
      ∀ J : SummationInterval (Y : ℝ), ∀ Sy : CXFcmSys sh, Sy.Bounded →
      Sy.TermOK (cfcmSV P b (cfcmSMM m₁ m₂) en) (Y : ℝ) (Jt * csampW β ε ((Y : ℝ) ^ ζ)) →
        Rep ε ((Y : ℝ) ^ ζ) Sy.Fl Y
          (fun y => cxfcmSAct ε ((Y : ℝ) ^ ζ) Sy Q₀ (cfcmSMM m₁ m₂)
            (cfcmSV P b (cfcmSMM m₁ m₂) en) Jt Jm (y : ℝ))
          J.indices (err m₁ m₂)

/-- The representation predicate of case (B) with the positive target. -/
def cxfcmRepP (sh : CSampLocalShape β) (k : ℕ) :
    ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop :=
  fun ε N Fl Y G J err => CXFcmPLocalRep sh ε N k Fl Y G J err

/-- The representation predicate of case (B) with the negative target of c:negative-window. -/
def cxfcmRepN (sh : CSampLocalShape β) (k : ℕ) :
    ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop :=
  fun ε N Fl Y G J err => CXFnwLocalRep sh ε N k Fl Y G J err

variable (β) in
/-- Paper: c:arithmetic-sampling, case (B), for window systems of case (B), with the target
`Rep` (`cxfcmRepP` or `cxfcmRepN`), in the form used by the proof of c:full-automata: for every
nonconstant integer-valued `P` with positive leading coefficient, nonnegative on the positive
integers, and every twist degree `k` there are `b ∈ (0, 1/4]`, scale exponents
`0 < ζ₂ ≤ ζ₁`, and shapes `sh₁` (one group, one copy) and `sh₂` (two groups, one copy) with the
Type I and the Type II sampling. -/
def CXFcmSampStatement
    (Rep : (sh : CSampLocalShape β) → ℕ →
      ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ, ∃ bexp ζ₁ ζ₂ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < ζ₂ ∧ ζ₂ ≤ ζ₁ ∧
    ∃ sh₁ sh₂ : CSampLocalShape β, sh₁.ng = 1 ∧ sh₁.nS = 1 ∧ sh₂.ng = 2 ∧ sh₂.nS = 1 ∧
      CXFcmSampI sh₁ (Rep sh₁ k) P k (fun _ => 0) bexp ζ₁ ∧
        CXFcmSampII sh₂ (Rep sh₂ k) P k (fun _ => 0) bexp ζ₂

end GelfondSarnak.PisotNumeration
