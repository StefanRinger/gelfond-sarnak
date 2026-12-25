import GelfondSarnak.PisotNumeration.COstCStatement
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statements (Ostrowski local laws and the preperiod correction)

Paper, Appendix `pisot-laws.tex`, Section `cllt:ostrowski-laws` ("Ostrowski local laws and the
preperiod correction"): Theorem `cllt:o-llt`, Lemma `cllt:o-mgf`, the introductory notions of
the section, the displayed claims of the proof (`cllt:o-momphase`, `cllt:o-compare`) and, in
addition, the period constants (`cllt:o-linear`) and the comparison with Problem 5 of [DMS].
This file contains only definitions and statements; the proofs are in the files `Ost*` of this
directory.

## Statements

* Introductory notions: `OstIntroStatement` (Ostrowski expansion, choice of `j₀, r_*, s_*`,
  `G_c` as finite arc functions depending only on `c mod d`, the identity (cllt:o-identity),
  `G_c(x + 1/d) = G_c(x) + s_*`, Haar uniformity for `(s_*, d) = 1`, the purely periodic
  choice `j₀ = 0, r_* = s_* = 1`, the preperiod example `[0; 1, 2, 2, …]`, the coordinate
  facts and (cllt:o-bad)).
* `OstCutOrderStatement`: `q_L ≍ X^s`, `L ≍ log X` (Paragraph `cllt:o-limit`).
* `OstWordMomentsStatement`: Lemma `cllt:o-mgf` ("Uniform word moments").
* `OstLocalLimitStatement`: Theorem `cllt:o-llt`, the conjunction of
  `OstMeanVarOrderStatement` (`M_L, V_L ≍ L`), `OstLocalLawStatement` (cllt:o-gauss),
  `OstPhiBoundStatement` (cllt:o-phibound), `OstSmallArcStatement` (cllt:o-small),
  `OstCoprimeRhoStatement` (`dρ_X(k) = 1` for `(s_*, d) = 1`) and
  `OstPrimeAttainmentStatement` (prime attainment for `(s_*, d) = 1`).

## Displayed claims of the proof (intermediate statements)

* `OstWordEvenMomentStatement` (`E|z(U) − M_L|^{2r} ≤ 4(CL)^r r!`, Paragraph "Completion"),
* `OstMomPhaseStatement` (cllt:o-momphase), `OstCompareStatement` (cllt:o-compare),
* `OstResidueMassStatement` (Paragraph "Completion": the actual residue mass differs from
  `ρ_X(k)` by `O(δ)`).

## Further statements

* `OstPeriodConstantsStatement` (Paragraph "Period constants", (cllt:o-linear)),
* `OstPerturbStatement` ("Either linear expression may replace its coefficient in
  (cllt:o-gauss) … The change in (cllt:o-small) is `O(|t|)`"),
* `OstProblemFiveStatement` (Paragraph "Comparison with Problem 5").

## Conventions (deviations from the paper's wording, all explicit)

* `α = [0; a_1, a_2, …]` is given by `a : ℕ → ℕ` with `Bounded a A` (`1 ≤ a_i ≤ A`, `i ≥ 1`);
  `d = dAlpha a A`, (cllt:o-density) is `DensityCondition a A`, a choice of `j₀, r_*, s_*` is
  `ResChoice a d j₀ r_* s_*`, `G_c = Gres a d j₀ r_* s_* c` (all from `PisotNumeration.COstStatement`).
* Samples: `ostSample false X = {1, …, ⌊X⌋}`, `ostSample true X = {p ≤ X prime}`;
  `Pr`, `E` are normalized by the cardinality, i.e. by `⌊X⌋` and `π(X)` (same normalization
  as `plawProb`).
* `V = P(n) + b` (`ostV`, with `intEval P n = ⌊P(n)⌋`); zero completion: the score and every
  digit of a negative input are `0` (`ostScore`, `ostDigit`, via `Int.toNat`).
* `U` is uniform on `[q_L] = {0, …, q_L − 1}` (the proof of `cllt:o-mgf` enumerates
  `0 ≤ v < q_L`).
* Haar probability on `𝕋` is Lebesgue measure on `[0, 1)`.
* "Take `X` large" and the `O`-constants: one pair `X₀, C` chosen after the fixed data
  (`α`, `P`, `C₀`, the choice `j₀, r_*, s_*`) and before `X, b, k, t, j`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-! ## Notation -/

/-- `B = s!`, `s = deg P`. -/
def ostB (P : Polynomial ℚ) : ℕ := P.natDegree.factorial

/-- Paper: `cllt:o-limit`. The cutoff `L`: the first index with `q_L ≥ X^s`. -/
def ostCut (a : ℕ → ℕ) (s : ℕ) (X : ℝ) : ℕ := costcFirst a (X ^ s)

/-- Paper: `cllt:o-limit`. `M_L = E z(U)`, `U` uniform on `[q_L] = {0, …, q_L − 1}`. -/
def ostWordMean (a : ℕ → ℕ) (L : ℕ) : ℝ :=
  (∑ v ∈ range (q a L), (z a v : ℝ)) / (q a L : ℝ)

/-- Paper: `cllt:o-limit`. `V_L = Var z(U)`. -/
def ostWordVar (a : ℕ → ℕ) (L : ℕ) : ℝ :=
  (∑ v ∈ range (q a L), ((z a v : ℝ) - ostWordMean a L) ^ 2) / (q a L : ℝ)

/-- Paper: `cllt:o-mgf`. `E exp(t z(U))` for complex `t`. -/
def ostWordMgf (a : ℕ → ℕ) (L : ℕ) (t : ℂ) : ℂ :=
  (∑ v ∈ range (q a L), Complex.exp (t * (z a v : ℂ))) / (q a L : ℂ)

/-- `M_L, V_L ≍ L` for large `L`. -/
def ostMeanVarOrder (a : ℕ → ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    c * L ≤ ostWordMean a L ∧ ostWordMean a L ≤ C * L ∧
      c * L ≤ ostWordVar a L ∧ ostWordVar a L ≤ C * L

/-- The sample: `{1, …, ⌊X⌋}` (`prime = false`) or the primes `p ≤ X` (`prime = true`). -/
def ostSample (prime : Bool) (X : ℝ) : Finset ℕ :=
  if prime then (Icc 1 ⌊X⌋₊).filter Nat.Prime else Icc 1 ⌊X⌋₊

/-- The sample mean `E f(n)`, normalized by `⌊X⌋` or `π(X)`. -/
def ostMeanC (prime : Bool) (X : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ ostSample prime X, f n) / ((ostSample prime X).card : ℂ)

open Classical in
/-- The sample probability `Pr(E)`, normalized by `⌊X⌋` or `π(X)`. -/
def ostProb (prime : Bool) (X : ℝ) (E : ℕ → Prop) : ℝ :=
  (((ostSample prime X).filter E).card : ℝ) / ((ostSample prime X).card : ℝ)

/-- `V = P(n) + b`. -/
def ostV (P : Polynomial ℚ) (b n : ℕ) : ℤ := intEval P n + b

/-- `z(v)` with zero completion at negative inputs (equal to `costsScore a v`). -/
def ostScore (a : ℕ → ℕ) (v : ℤ) : ℕ := z a v.toNat

/-- `d_i(v)` with zero completion at negative inputs. -/
def ostDigit (a : ℕ → ℕ) (i : ℕ) (v : ℤ) : ℕ := digit a i v.toNat

/-- Paper: `cllt:o-limit`. `φ_X(t) = E e(t z(V))`. -/
def ostPhi (a : ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (prime : Bool) (X t : ℝ) : ℂ :=
  ostMeanC prime X (fun n => eR (t * (ostScore a (ostV P b n) : ℝ)))

/-- `Pr_x(G_c(x) ≡ k (mod d))`, `x` Haar on `𝕋`. -/
def ostGLaw (a : ℕ → ℕ) (d j₀ : ℕ) (rS sS : ℤ) (c k : ℤ) : ℝ :=
  (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ Gres a d j₀ rS sS c x ≡ k [ZMOD (d : ℤ)]}).toReal

/-- Paper: `cllt:o-limit`.
`ρ_X(k) = ∑_{c ∈ [Bd]} Pr(n ≡ c mod Bd) Pr_x(G_{P(c)+b}(x) = k mod d)`. -/
def ostRho (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (prime : Bool)
    (X : ℝ) (k : ℤ) : ℝ :=
  ∑ c ∈ range (ostB P * dAlpha a A),
    ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) *
      ostGLaw a (dAlpha a A) j₀ rS sS (intEval P c + b) k

/-- Paper: `cllt:o-limit`. `ρ̂_X(j) = ∑_{k ∈ [d]} ρ_X(k) e(jk/d)`. -/
def ostRhoHat (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (prime : Bool)
    (X : ℝ) (j : ℕ) : ℂ :=
  ∑ k ∈ range (dAlpha a A),
    (ostRho a A P b j₀ rS sS prime X k : ℂ) * eR ((j : ℝ) * k / dAlpha a A)

/-- The Gaussian density `exp(−(k − M)²/(2V))/√(2πV)`. -/
def ostGauss (M V k : ℝ) : ℝ := Real.exp (-(k - M) ^ 2 / (2 * V)) / Real.sqrt (2 * Real.pi * V)

/-! ## Introductory notions of Section `cllt:ostrowski-laws` -/

/-- Paper: `cllt:ostrowski-laws`. "Each `G_c` is a finite arc function, depending only on
`c (mod d)`": the dependence on `c`. (The arc property is `COstResidueArcs`.) -/
def OstGClassStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (j₀ : ℕ) (rS sS c c' : ℤ),
    c ≡ c' [ZMOD (dAlpha a A : ℤ)] → ∀ x : ℝ,
      Gres a (dAlpha a A) j₀ rS sS c x ≡ Gres a (dAlpha a A) j₀ rS sS c' x
        [ZMOD (dAlpha a A : ℤ)]

/-- Paper: `cllt:ostrowski-laws`. `G_c(x + 1/d) = G_c(x) + s_* (mod d)`. -/
def OstGShiftStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (j₀ : ℕ) (rS sS c : ℤ) (x : ℝ),
    Gres a (dAlpha a A) j₀ rS sS c (x + 1 / (dAlpha a A : ℝ)) ≡
      Gres a (dAlpha a A) j₀ rS sS c x + sS [ZMOD (dAlpha a A : ℤ)]

/-- Paper: `cllt:ostrowski-laws`. "When `(s_*, d) = 1` it is Haar-uniform modulo `d`":
`Pr_x(G_c(x) ≡ k (mod d)) = 1/d`. Stated for every `s_*` coprime to `d` and all `r_*, j₀`. -/
def OstGUniformStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (j₀ : ℕ) (rS sS : ℤ),
    IsCoprime sS (dAlpha a A : ℤ) → ∀ c k : ℤ,
      (dAlpha a A : ℝ) * ostGLaw a (dAlpha a A) j₀ rS sS c k = 1

/-- Paper: `cllt:ostrowski-laws`. "Purely periodic continued fractions with all partial
quotients divisible by `d` allow `j₀ = 0` and `r_* = s_* = 1`." (Stated for every sequence all
of whose partial quotients are divisible by `d`; periodicity is not used.) -/
def OstAllDivisibleChoiceStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → (∀ i, 1 ≤ i → dAlpha a A ∣ a i) →
    ResChoice a (dAlpha a A) 0 1 1

/-- The partial quotients of `[0; 1, 2, 2, …]` (`a 0` is unused). -/
def ostPreperiodExample : ℕ → ℕ := fun i => if i = 1 then 1 else 2

/-- Paper: `cllt:ostrowski-laws`. "A preperiod can change this conclusion: for
`[0; 1, 2, 2, …]` every `q_j` is odd, so `z(v) ≡ v (mod 2)`." Here `d = 2`. -/
def OstPreperiodExampleStatement : Prop :=
  Bounded ostPreperiodExample 2 ∧ dAlpha ostPreperiodExample 2 = 2 ∧
    (∀ j, Odd (q ostPreperiodExample j)) ∧ ∀ v : ℕ, z ostPreperiodExample v ≡ v [MOD 2]

/-- Paper: `cllt:ostrowski-laws`. "The only integral relation between the two coordinates
of `b_h` is trivial; for the circle row `l_h`, the shortest nonzero integral relation is a
multiple of `(q_h, −q_{h−1})`." -/
def OstCoordRelationsStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (h : ℕ) (k : Fin 2 → ℤ),
    (castZ2 k ⬝ᵥ bvec a h = 0 → k = 0) ∧
    (k ⬝ᵥ lInt a h = 0 ↔ ∃ m : ℤ, k = m • ![(q a h : ℤ), -(qPrev a h : ℤ)])

/-- Paper: Section `cllt:ostrowski-laws`, the introductory notions: the Ostrowski expansion
and `z`; the choice of `j₀, r_*, s_*` (with `d ≥ 1`); `C` and `G_c` as finite arc functions; the
identity (cllt:o-identity) `z(v) ≡ G_v(αv/d) (mod d)`; the dependence of `G_c` on `c mod d`;
`G_c(x + 1/d) = G_c(x) + s_*`; Haar uniformity for `(s_*, d) = 1`; the choice
`j₀ = 0, r_* = s_* = 1`; the preperiod example; `q_{j+2} ≥ 2q_j`, `q_{j+1} ≤ (A+1)q_j` and
(cllt:o-bad) (in `COstDetRecurrence`); bounded detection cells with boundary neighbourhoods of
area `O(u)` (`COstDetCellShape`, `COstDetCellBoundary`); the coordinate relations.
The identity (cllt:o-identity) is the exact part of Proposition `c:ostrowski-resonance`
(`COstResidueIdentity`). -/
def OstIntroStatement : Prop :=
  COstExpansion ∧ COstResidueChoice ∧ COstResidueArcs ∧ COstResidueIdentity ∧
    OstGClassStatement ∧ OstGShiftStatement ∧ OstGUniformStatement ∧
    OstAllDivisibleChoiceStatement ∧ OstPreperiodExampleStatement ∧
    COstDetRecurrence ∧ COstDetCellShape ∧ COstDetCellBoundary ∧ OstCoordRelationsStatement

/-- Paper: `cllt:o-limit`. "Let `L` be the first index with `q_L ≥ X^s`. Thus `q_L ≍ X^s`,
`L ≍ log X`." -/
def OstCutOrderStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ s : ℕ, 1 ≤ s →
    ∃ c C X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X →
      X ^ s ≤ (q a (ostCut a s X) : ℝ) ∧ (q a (ostCut a s X) : ℝ) ≤ C * X ^ s ∧
        c * Real.log X ≤ (ostCut a s X : ℝ) ∧ (ostCut a s X : ℝ) ≤ C * Real.log X

/-! ## Lemma `cllt:o-mgf` -/

/-- Paper: Lemma `cllt:o-mgf` ("Uniform word moments"). "On a complex disc about zero of
fixed radius, for `L ≥ 2`, `log E exp(tz(U)) = M_L t + V_L t²/2 + O(L|t|³)`. The branch
vanishes at zero. Both coefficients `M_L, V_L` are of order `L` for large `L` and their
successive differences are bounded."

The logarithm is a holomorphic `F` on the disc with `F(0) = 0` and `exp ∘ F = E exp(tz(U))`
(this determines the branch). The radius and the constants may depend on `α`. -/
def OstWordMomentsStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A →
    (∃ τ C : ℝ, 0 < τ ∧ ∀ L : ℕ, 2 ≤ L → ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F (Metric.ball (0 : ℂ) τ) ∧ F 0 = 0 ∧
        (∀ t ∈ Metric.ball (0 : ℂ) τ, Complex.exp (F t) = ostWordMgf a L t) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) τ,
          ‖F t - ((ostWordMean a L : ℂ) * t + (ostWordVar a L : ℂ) * t ^ 2 / 2)‖ ≤
            C * L * ‖t‖ ^ 3) ∧
      ostMeanVarOrder a ∧
      ∃ C : ℝ, ∀ L : ℕ, |ostWordMean a (L + 1) - ostWordMean a L| ≤ C ∧
        |ostWordVar a (L + 1) - ostWordVar a L| ≤ C

/-! ## Theorem `cllt:o-llt` -/

/-- Paper: `cllt:o-llt`, "We have `M_L, V_L ≍ L`". -/
def OstMeanVarOrderStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ostMeanVarOrder a

/-- Paper: `cllt:o-llt`, (cllt:o-gauss): uniformly for integers `k` and shifts
`0 ≤ b ≤ C₀X^s`, on either sample,
`Pr(z(V) = k) = dρ_X(k) exp(−(k − M_L)²/(2V_L))/√(2πV_L) + O((log L)^9/L)`. -/
def OstLocalLawStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ C₀ : ℝ, 0 < C₀ → ∀ (j₀ : ℕ) (rS sS : ℤ), ResChoice a (dAlpha a A) j₀ rS sS →
      ∃ C X₀ : ℝ, ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
        ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ k : ℤ,
          |ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) = k) -
              (dAlpha a A : ℝ) * ostRho a A P b j₀ rS sS prime X k *
                ostGauss (ostWordMean a (ostCut a P.natDegree X))
                  (ostWordVar a (ostCut a P.natDegree X)) k| ≤
            C * Real.log (ostCut a P.natDegree X) ^ 9 / (ostCut a P.natDegree X : ℝ)

/-- Paper: `cllt:o-llt`, (cllt:o-phibound): `|φ_X(t)| ≪ L^7 X^{−c‖dt‖²}` uniformly for real
`t`. Stated for all shifts `b ≥ 0` (the paper's theorem restricts to `b ≤ C₀X^s`; the
underlying Theorem `c:ostrowski-character` is uniform in all shifts). -/
def OstPhiBoundStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c C X₀ : ℝ, 0 < c ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X → ∀ (b : ℕ) (t : ℝ),
        ‖ostPhi a P b prime X t‖ ≤
          C * (ostCut a P.natDegree X : ℝ) ^ 7 *
            X ^ (-(c * distZ ((dAlpha a A : ℝ) * t) ^ 2))

/-- Paper: `cllt:o-llt`, (cllt:o-small): for `j ∈ [d]`, `|t| ≤ 1/(2d)`,
`φ_X(j/d + t) = ρ̂_X(j) e(M_L t) exp(−2π²V_L t²) + O(|t|(log L)^8 + 1_{j≠0} exp(−c'(log L)²))`,
uniformly for `0 ≤ b ≤ C₀X^s`. -/
def OstSmallArcStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ C₀ : ℝ, 0 < C₀ → ∀ (j₀ : ℕ) (rS sS : ℤ), ResChoice a (dAlpha a A) j₀ rS sS →
      ∃ c' C X₀ : ℝ, 0 < c' ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
        ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree →
        ∀ j : ℕ, j < dAlpha a A → ∀ t : ℝ, |t| ≤ 1 / (2 * (dAlpha a A : ℝ)) →
          ‖ostPhi a P b prime X ((j : ℝ) / dAlpha a A + t) -
              ostRhoHat a A P b j₀ rS sS prime X j *
                eR (ostWordMean a (ostCut a P.natDegree X) * t) *
                (Real.exp (-(2 * Real.pi ^ 2 * ostWordVar a (ostCut a P.natDegree X) * t ^ 2)) :
                  ℂ)‖ ≤
            C * (|t| * Real.log (ostCut a P.natDegree X) ^ 8 +
              if j = 0 then 0 else Real.exp (-(c' * Real.log (ostCut a P.natDegree X) ^ 2)))

/-- Paper: `cllt:o-llt`, "For `(s_*, d) = 1` we have `dρ_X(k) = 1`." Stated for every `s_*`
coprime to `d`, every `j₀, r_*`, every shift and every `X ≥ 2` (where the sample is nonempty). -/
def OstCoprimeRhoStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (P : Polynomial ℚ) (j₀ : ℕ) (rS sS : ℤ),
    IsCoprime sS (dAlpha a A : ℤ) → ∀ (prime : Bool) (X : ℝ), 2 ≤ X → ∀ (b : ℕ) (k : ℤ),
      (dAlpha a A : ℝ) * ostRho a A P b j₀ rS sS prime X k = 1

/-- Paper: `cllt:o-llt`, last sentence: "In this case [`(s_*, d) = 1`] for every fixed
`b ≥ 0` and all sufficiently large integers `k` there is a prime `p` with `z(P(p) + b) = k`." -/
def OstPrimeAttainmentStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (j₀ : ℕ) (rS sS : ℤ), ResChoice a (dAlpha a A) j₀ rS sS →
      IsCoprime sS (dAlpha a A : ℤ) → ∀ b : ℕ, ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∃ p : ℕ, p.Prime ∧ 0 ≤ intEval P p + b ∧ z a (intEval P p + b).toNat = k

/-- Paper: Theorem `cllt:o-llt`, all parts. -/
def OstLocalLimitStatement : Prop :=
  OstMeanVarOrderStatement ∧ OstLocalLawStatement ∧ OstPhiBoundStatement ∧
    OstSmallArcStatement ∧ OstCoprimeRhoStatement ∧ OstPrimeAttainmentStatement

/-! ## Displayed claims of the proof (intermediate statements) -/

/-- `w = ⌈(log L)^8⌉`. -/
def ostW (L : ℕ) : ℕ := ⌈Real.log L ^ 8⌉₊

/-- `D = 2⌈(log L)²⌉` (the maximal number of selected digits). -/
def ostDm (L : ℕ) : ℕ := 2 * ⌈Real.log L ^ 2⌉₊

/-- `K = ⌈exp((log L)^4)⌉`. -/
def ostKc (L : ℕ) : ℕ := ⌈Real.exp (Real.log L ^ 4)⌉₊

/-- `𝓘 = [w, L − w) ∩ ℤ`. -/
def ostI (L : ℕ) : Finset ℕ := Ico (ostW L) (L - ostW L)

/-- `λ = ∑_l k_l · b_{i_l+1}`. -/
def ostLam (a : ℕ → ℕ) {r : ℕ} (i : Fin r → ℕ) (kk : Fin r → Fin 2 → ℤ) : ℝ :=
  ∑ l, castZ2 (kk l) ⬝ᵥ bvec a (i l + 1)

/-- Paper: `cllt:o-llt`, proof, Paragraph "Completion of the local law":
"`E|z(U) − M_L|^{2r} ≤ 4(CL)^r r!`" (from `cllt:o-mgf` at `±√(2r/L)`), for `r ≤ cL`. -/
def OstWordEvenMomentStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∃ c C : ℝ, 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ c * L →
      (∑ v ∈ range (q a L), ((z a v : ℝ) - ostWordMean a L) ^ (2 * r)) / (q a L : ℝ) ≤
        4 * (C * L) ^ r * (r.factorial : ℝ)

/-- Paper: `cllt:o-llt`, proof, (cllt:o-momphase): for `r ≤ D`, positions in `𝓘`, digit
frequencies `|k_l| ≤ K` in `ℤ²`, an integer frequency `|k| ≤ K` at `αV/d` and
`(k, λ) ≠ (0, 0)`, for every `a`:
`|E e((λ + kα/d)V + an/(Bd))| ≪ exp(−c₃w)`. The phase uses the actual integer `V = P(n) + b`
(no zero completion); `a` ranges over all naturals (the phase is periodic in `a`). -/
def OstMomPhaseStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ c₃ C X₀ : ℝ, 0 < c₃ ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
        ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree →
        ∀ r : ℕ, r ≤ ostDm (ostCut a P.natDegree X) →
        ∀ i : Fin r → ℕ, (∀ l, i l ∈ ostI (ostCut a P.natDegree X)) →
        ∀ kk : Fin r → Fin 2 → ℤ, (∀ l, ‖kk l‖ ≤ (ostKc (ostCut a P.natDegree X) : ℝ)) →
        ∀ k : ℤ, |(k : ℝ)| ≤ ostKc (ostCut a P.natDegree X) →
          (k ≠ 0 ∨ ostLam a i kk ≠ 0) → ∀ aa : ℕ,
            ‖ostMeanC prime X (fun n =>
                eR ((ostLam a i kk + k * alpha a / dAlpha a A) * (ostV P b n : ℝ) +
                  (aa : ℝ) * n / (ostB P * dAlpha a A : ℕ)))‖ ≤
              C * Real.exp (-(c₃ * ostW (ostCut a P.natDegree X)))

/-- Paper: `cllt:o-llt`, proof, (cllt:o-compare): for `0 ≤ r ≤ D`, `i_1, …, i_r ∈ 𝓘` (with
repetitions) and `j ∈ [d]`,
`E[e(jz(V)/d) ∏_l d_{i_l}(V)] = ρ̂_X(j) E ∏_l d_{i_l}(U) + O(exp(−c₂(log L)^4))`. -/
def OstCompareStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ C₀ : ℝ, 0 < C₀ → ∀ (j₀ : ℕ) (rS sS : ℤ), ResChoice a (dAlpha a A) j₀ rS sS →
      ∃ c₂ C X₀ : ℝ, 0 < c₂ ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
        ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree →
        ∀ r : ℕ, r ≤ ostDm (ostCut a P.natDegree X) →
        ∀ i : Fin r → ℕ, (∀ l, i l ∈ ostI (ostCut a P.natDegree X)) →
        ∀ j : ℕ, j < dAlpha a A →
          ‖ostMeanC prime X (fun n =>
              eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) *
                ∏ l, (ostDigit a (i l) (ostV P b n) : ℂ)) -
            ostRhoHat a A P b j₀ rS sS prime X j *
              ((∑ v ∈ range (q a (ostCut a P.natDegree X)), ∏ l, (digit a (i l) v : ℂ)) /
                (q a (ostCut a P.natDegree X) : ℂ))‖ ≤
            C * Real.exp (-(c₂ * Real.log (ostCut a P.natDegree X) ^ 4))

/-- Paper: `cllt:o-llt`, proof, Paragraph "Completion of the local law": "At `t = 0` it also
says that the actual residue mass differs from `ρ_X(k)` by `O(δ)`", `δ = exp(−c'(log L)²)`. -/
def OstResidueMassStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ C₀ : ℝ, 0 < C₀ → ∀ (j₀ : ℕ) (rS sS : ℤ), ResChoice a (dAlpha a A) j₀ rS sS →
      ∃ c' C X₀ : ℝ, 0 < c' ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
        ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ k : ℤ,
          |ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) ≡ k [ZMOD (dAlpha a A : ℤ)]) -
              ostRho a A P b j₀ rS sS prime X k| ≤
            C * Real.exp (-(c' * Real.log (ostCut a P.natDegree X) ^ 2))

/-! ## Additions (Paragraphs "Period constants" and "Comparison with Problem 5") -/

/-- `S_a(t) = ∑_{j<a} exp(jt)`. -/
def ostS (m : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range m, Real.exp (j * t)

/-- The step matrix `((S_{a_l}(t), exp(a_l t)), (1, 0))`. -/
def ostStep (a : ℕ → ℕ) (l : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ostS (a l) t, Real.exp (a l * t); 1, 0]

/-- The period product `M(t)` over `l = l₀, …, l₀ + p − 1`, in chronological order with the
earliest factor on the right. -/
def ostPeriodMat (a : ℕ → ℕ) (l₀ : ℕ) : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | p + 1, t => ostStep a (l₀ + p) t * ostPeriodMat a l₀ p t

/-- `λ(t)`, the largest root `(tr M(t) + √(tr² − 4 det))/2` of the characteristic polynomial of
`M(t)` (real `t`). -/
def ostPerron (a : ℕ → ℕ) (l₀ p : ℕ) (t : ℝ) : ℝ :=
  ((ostPeriodMat a l₀ p t).trace +
      Real.sqrt ((ostPeriodMat a l₀ p t).trace ^ 2 - 4 * (ostPeriodMat a l₀ p t).det)) / 2

/-- `(log λ)'(0)`. -/
def ostPerMu (a : ℕ → ℕ) (l₀ p : ℕ) : ℝ :=
  deriv (fun t => Real.log (ostPerron a l₀ p t)) 0

/-- `(log λ)''(0)`. -/
def ostPerSigma2 (a : ℕ → ℕ) (l₀ p : ℕ) : ℝ :=
  deriv (deriv (fun t => Real.log (ostPerron a l₀ p t))) 0

/-- An eventually periodic sequence of partial quotients: `a_{i+p} = a_i` for `i ≥ N`. -/
def OstEventuallyPeriodic (a : ℕ → ℕ) (p N : ℕ) : Prop :=
  1 ≤ p ∧ ∀ i, N ≤ i → a (i + p) = a i

/-- Paper: `cllt:ostrowski-laws`, Paragraph "Period constants", (cllt:o-linear): for an
eventually periodic tail of period `p` and a full period starting at `l₀ ≥ 2` in the tail,
`λ(0) > 1`, `M_L = (log λ)'(0) s log X / log λ(0) + O(1)`,
`V_L = (log λ)''(0) s log X / log λ(0) + O(1)`, and these constants are positive.
-/
def OstPeriodConstantsStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ p N : ℕ, OstEventuallyPeriodic a p N →
    ∀ l₀ : ℕ, 2 ≤ l₀ → N ≤ l₀ →
      1 < ostPerron a l₀ p 0 ∧ 0 < ostPerMu a l₀ p ∧ 0 < ostPerSigma2 a l₀ p ∧
      ∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        |ostWordMean a (ostCut a s X) -
            ostPerMu a l₀ p * s * Real.log X / Real.log (ostPerron a l₀ p 0)| ≤ C ∧
        |ostWordVar a (ostCut a s X) -
            ostPerSigma2 a l₀ p * s * Real.log X / Real.log (ostPerron a l₀ p 0)| ≤ C

/-- Paper: `cllt:ostrowski-laws`, Paragraph "Period constants": "Either linear expression may
replace its coefficient in (cllt:o-gauss). […] The change in (cllt:o-small) is `O(|t|)`."
Stated for arbitrary replacements `M', V'` within a fixed distance `C₁` of `M_L, V_L`, which
covers the linear expressions of `OstPeriodConstantsStatement` (one or both).
-/
def OstPerturbStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ C₀ : ℝ, 0 < C₀ → ∀ (j₀ : ℕ) (rS sS : ℤ), ResChoice a (dAlpha a A) j₀ rS sS →
    ∀ C₁ : ℝ, 0 ≤ C₁ →
      ∃ c' C X₀ : ℝ, 0 < c' ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
        ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ M' V' : ℝ,
          |M' - ostWordMean a (ostCut a P.natDegree X)| ≤ C₁ →
          |V' - ostWordVar a (ostCut a P.natDegree X)| ≤ C₁ →
          (∀ k : ℤ,
            |ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) = k) -
                (dAlpha a A : ℝ) * ostRho a A P b j₀ rS sS prime X k * ostGauss M' V' k| ≤
              C * Real.log (ostCut a P.natDegree X) ^ 9 / (ostCut a P.natDegree X : ℝ)) ∧
          ∀ j : ℕ, j < dAlpha a A → ∀ t : ℝ, |t| ≤ 1 / (2 * (dAlpha a A : ℝ)) →
            ‖ostPhi a P b prime X ((j : ℝ) / dAlpha a A + t) -
                ostRhoHat a A P b j₀ rS sS prime X j * eR (M' * t) *
                  (Real.exp (-(2 * Real.pi ^ 2 * V' * t ^ 2)) : ℂ)‖ ≤
              C * (|t| * Real.log (ostCut a P.natDegree X) ^ 8 +
                if j = 0 then 0 else Real.exp (-(c' * Real.log (ostCut a P.natDegree X) ^ 2)))

/-- Paper: `cllt:ostrowski-laws`, Paragraph "Comparison with Problem 5" (the four analogues
of [DMS, Problem 5] for eventually periodic expansions with `d = 1`, `P(n) = n`, `b = 0`), on
either sample, with `μ = (log λ)'(0)/log λ(0)`, `σ² = (log λ)''(0)/log λ(0)`:
(i) every sufficiently large integer is `z(p)` for a prime `p`;
(ii) `Pr(z(n) = k) = exp(−(k − μ log X)²/(2σ² log X))/√(2πσ² log X) + O_ε((log X)^{−1+ε})`;
(iii) every fixed residue law: `Pr(z(n) ≡ w (mod m)) = 1/m + O_m(X^{−c_m})`;
(iv) `|∑_n e(tz(n))| ≪ X^{1−c‖t‖²/2} log³(2X)` (sum over the sample), and on the small arc
`|t| ≤ 1/2`, `φ_X(t) = e(μ log X · t) exp(−2π²σ² log X · t²) + O_ν(|t|(log X)^ν)` for every
`ν > 0`. The density condition holds automatically for eventually periodic expansions.
-/
def OstProblemFiveStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ p N : ℕ, OstEventuallyPeriodic a p N →
    dAlpha a A = 1 → ∀ l₀ : ℕ, 2 ≤ l₀ → N ≤ l₀ →
      (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∃ p' : ℕ, p'.Prime ∧ z a p' = k) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ (prime : Bool) (X : ℝ), X₀ ≤ X → ∀ k : ℤ,
        |ostProb prime X (fun n => (z a n : ℤ) = k) -
            ostGauss (ostPerMu a l₀ p * Real.log X / Real.log (ostPerron a l₀ p 0))
              (ostPerSigma2 a l₀ p * Real.log X / Real.log (ostPerron a l₀ p 0)) k| ≤
          C * Real.log X ^ (-1 + ε)) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ cm C : ℝ, 0 < cm ∧ ∀ (prime : Bool) (X : ℝ), 2 ≤ X → ∀ w : ℤ,
        |ostProb prime X (fun n => (z a n : ℤ) ≡ w [ZMOD (m : ℤ)]) - 1 / (m : ℝ)| ≤
          C * X ^ (-cm)) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ (prime : Bool) (X : ℝ), 2 ≤ X → ∀ t : ℝ,
        ‖∑ n ∈ ostSample prime X, eR (t * (z a n : ℝ))‖ ≤
          C * X ^ (1 - c * distZ t ^ 2 / 2) * Real.log (2 * X) ^ 3) ∧
      ∀ ν : ℝ, 0 < ν → ∃ C X₀ : ℝ, ∀ (prime : Bool) (X : ℝ), X₀ ≤ X → ∀ t : ℝ, |t| ≤ 1 / 2 →
        ‖ostMeanC prime X (fun n => eR (t * (z a n : ℝ))) -
            eR (ostPerMu a l₀ p * Real.log X / Real.log (ostPerron a l₀ p 0) * t) *
              (Real.exp (-(2 * Real.pi ^ 2 *
                (ostPerSigma2 a l₀ p * Real.log X / Real.log (ostPerron a l₀ p 0)) * t ^ 2)) :
                ℂ)‖ ≤
          C * |t| * Real.log X ^ ν

end GelfondSarnak.LocalLaws
