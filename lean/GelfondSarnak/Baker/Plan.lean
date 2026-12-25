import GelfondSarnak.Baker.Statements
import LambertDigits.Transcendence.LinearForms.Basis
import Mathlib.NumberTheory.Height.NumberField

/-!
# Baker-type bound for Lemma `cllt:sparse`: definitions and intermediate statements

This file contains definitions and intermediate statements only. They are proved in the other files
of this directory and combined in `Baker/MainFinal.lean`.

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Target: `BakerGoldenWeakStatement`
(`GelfondSarnak/Baker/Statements.lean`).

## Route

Cijsouw–Waldschmidt, *Linear forms and simultaneous approximations*, Compositio Math. 34
(1977) 173–197 (CW), Theorem 1 via Proposition 1 (§4, Kummer case, prime `p = 2`) and
Proposition 2 (§5, Kummer reduction, after Baker, Acta Arith. 27 (1975) 247–252, §4, and
Baker–Stark, Ann. of Math. 94 (1971), Lemmas 3–4). `LambertDigits` formalizes CW
Proposition 1 for two logarithms of fixed numbers (`baker_pair_linear_form_bound`). Here:

* three logarithms `log u, log v, log w` with `u, v` the fixed saturated pair of `LambertDigits` for
  `(q, φ)` and `w` a positive element of the same field with explicit height `H`
  (`BakerTripleStatement`, CW Prop. 1 with `n = 3`, `Ω ≍ H`);
* Kummer reduction of `γ = (x + yφ)/z` by repeated square roots, terminated through Mathlib's
  Weil height (`logHeight₁_pow`) and Northcott (`NumberField.finite_setOfPred_logHeight₁_le`)
  (`KummerReductionStatement`, replaces CW Prop. 2);
* the multiplicatively dependent case by the two-logarithm bound of `LambertDigits`
  (`PairLowerBoundStatement`).

The Baker core is divided into the same five statements as in `LambertDigits`
(`LambertDigits/Transcendence/LinearForms/Assumptions.lean`), now with three exponential
indices, two derivative directions and explicit dependence on `H`, `ℓ ≍ log H` and
`W ≍ ν + log B + log H`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-! ## 1. Kummer condition for a third number -/

/-- Kummer condition of CW Prop. 1 (`p = 2`, `n = 3`) for the fixed pair `(b.u, b.v)` and a third
number `w` of the same real field: the eight products of square roots are linearly independent
over `b.K`, i.e. `[K(√u, √v, √w) : K] = 8`. -/
def KummerTriple (b : BakerPair) (w : b.K) : Prop :=
  LinearIndependent b.K (fun e : Fin 2 × Fin 2 × Fin 2 =>
    Real.sqrt (b.u : ℝ) ^ (e.1 : ℕ) * Real.sqrt (b.v : ℝ) ^ (e.2.1 : ℕ) *
      Real.sqrt (w : ℝ) ^ (e.2.2 : ℕ))

/-- Elementary Kummer criterion (CW Lemma 6 for `p = 2`, here only over the pair of
`LambertDigits`): if none of `w, uw, vw, uvw` is a square in `K`, the Kummer condition
holds. -/
def KummerTripleCriterionStatement : Prop :=
  ∀ (b : BakerPair) (w : b.K), 0 < (w : ℝ) →
    (∀ e₁ e₂ : Fin 2,
      Real.sqrt ((b.u : ℝ) ^ (e₁ : ℕ) * (b.v : ℝ) ^ (e₂ : ℕ) * (w : ℝ)) ∉ b.K) →
    KummerTriple b w

/-- The homogeneous linear form `b₁ log u + b₂ log v + N log w`. -/
def tripleLinearForm (b : BakerPair) (w : b.K) (b₁ b₂ : ℤ) (N : ℕ) : ℝ :=
  (b₁ : ℝ) * Real.log (b.u : ℝ) + (b₂ : ℝ) * Real.log (b.v : ℝ) +
    (N : ℝ) * Real.log (w : ℝ)

/-! ## 2. The Baker core: CW Proposition 1 for three logarithms -/

/-- **Baker core.** CW 1977, Proposition 1, for `n = 3`, `p = 2`, `β₀ = 0` and rational
coefficients `b₁/N, b₂/N` (normalized at the third logarithm), with `Ω ≍ H`:
`|Λ| ≥ exp(−C H log H log(BH))`. The constant depends only on the fixed pair. No hypothesis
`Λ ≠ 0` is needed: the Kummer condition forces multiplicative independence. -/
def BakerTripleStatement : Prop :=
  ∀ b : BakerPair, ∃ C : ℝ, 0 < C ∧
    ∀ (w : b.K) (H B : ℕ), 0 < (w : ℝ) → 2 ≤ H → 2 ≤ B → logHeight₁ w ≤ H →
      KummerTriple b w →
      ∀ (b₁ b₂ : ℤ) (N : ℕ), 1 ≤ N → |b₁| ≤ B → |b₂| ≤ B → N ≤ B →
        Real.exp (-(C * H * Real.log H * Real.log ((B : ℝ) * H))) ≤
          |tripleLinearForm b w b₁ b₂ N|

/-! ### 2a. Data for three logarithms (generalizing `Basis.lean` of `LambertDigits`) -/

/-- Integer parameters: Feldman translates `R`, Feldman powers `M`, exponential degrees
`L₁, L₂, L₃`, points `S`, jet order `T`, number of descent stages `last`. -/
structure TripleParameters where
  R : ℕ
  M : ℕ
  L₁ : ℕ
  L₂ : ℕ
  L₃ : ℕ
  S : ℕ
  T : ℕ
  last : ℕ

/-- CW §4 parameters for `n = 3`, `Ω ≍ H`, `log Ω ≍ ℓ`, `log B + log Ω ≲ W`:
`R = νW`, `M = 12dν⁷H`, `L₁ = L₂ = ν⁶Hℓ`, `L₃ = ν⁶ℓ`, `S = ν²W`, `T = ν⁸Hℓ`. -/
def tripleParameters (d ν H ℓ W : ℕ) : TripleParameters where
  R := ν * W
  M := 12 * d * ν ^ 7 * H
  L₁ := ν ^ 6 * H * ℓ
  L₂ := ν ^ 6 * H * ℓ
  L₃ := ν ^ 6 * ℓ
  S := ν ^ 2 * W
  T := ν ^ 8 * H * ℓ
  last := Nat.log 2 (ν ^ 8 * H * ℓ - 1)

/-- The scale `νⁿ H ℓ W`. It plays the role of the quantity `U = Ω log Ω (log B + log Ω)` in the
argument of Cijsouw and Waldschmidt. -/
def tripleScale (ν n H ℓ W : ℕ) : ℝ := (ν : ℝ) ^ n * H * ℓ * W

/-- Exactly the finite parameter conditions used in the descent and the terminal step. -/
structure TripleParameterFacts (P : TripleParameters) : Prop where
  R_pos : 0 < P.R
  M_pos : 0 < P.M
  S_pos : 0 < P.S
  T_pos : 0 < P.T
  last_lt : 2 ^ P.last < P.T
  support_ends : P.L₁ < 2 ^ P.last ∧ P.L₂ < 2 ^ P.last ∧ P.L₃ < 2 ^ P.last
  roots_exceed_degree : P.R * P.M < (2 ^ P.last * P.S) / 2

/-- Admissible range of the third number and of the auxiliary parameters `H, ℓ, W`. -/
structure TripleRange (b : BakerPair) (ν : ℕ) (w : b.K) (B H ℓ W : ℕ) : Prop where
  w_pos : 0 < (w : ℝ)
  H_two : 2 ≤ H
  B_two : 2 ≤ B
  height_le : logHeight₁ w ≤ H
  ell_one : 1 ≤ ℓ
  log_H_le : Real.log H ≤ ℓ
  ell_le : ℓ ≤ H
  W_ge : (ν : ℝ) + Real.log B + Real.log H ≤ W

/-- Admissible coefficients: `1 ≤ N ≤ B`, `|b₁|, |b₂| ≤ B`. -/
structure TripleCoeffRange (B : ℕ) (b₁ b₂ : ℤ) (N : ℕ) : Prop where
  N_pos : 1 ≤ N
  N_le : N ≤ B
  b₁_le : |b₁| ≤ B
  b₂_le : |b₂| ≤ B

/-- Integer coefficients `p(t, i, j, l)` of the auxiliary function. -/
abbrev TripleCoefficients (P : TripleParameters) :=
  (Fin P.R × Fin P.M) → Fin (P.L₁ + 1) → Fin (P.L₂ + 1) → Fin (P.L₃ + 1) → ℤ

def tripleNonzero (P : TripleParameters) (c : TripleCoefficients P) : Prop :=
  ∃ t i j l, c t i j l ≠ 0

/-- Support at descent stage `J` (CW: `L_j^{(J)} ≤ p^{-J} L_j`). -/
def tripleSupport (P : TripleParameters) (J : ℕ) (c : TripleCoefficients P) : Prop :=
  ∀ (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)),
    P.L₁ < (i : ℕ) * 2 ^ J ∨ P.L₂ < (j : ℕ) * 2 ^ J ∨ P.L₃ < (l : ℕ) * 2 ^ J →
      c t i j l = 0

def tripleCoefficientBound (P : TripleParameters) (c : TripleCoefficients P) (K : ℝ) : Prop :=
  ∀ t i j l, |(c t i j l : ℝ)| ≤ K

/-- The real jet of stage `J` (CW `φ_{J,(τ)}`, `cwJet` of `LambertDigits`): Feldman derivative of
order `r` at `z/2^J`, directional factors `(i − l b₁/N)^{k₁} (j − l b₂/N)^{k₂}` and the true
exponential `u^{iz} v^{jz} w^{lz}`. At natural points it is an element of `K`, at half-odd points
an element of `K(√u, √v, √w)`. -/
def tripleJet (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (z : ℝ) : ℝ :=
  ((2 : ℝ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : ℝ) *
      (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval (z / (2 : ℝ) ^ J)) *
      (((i : ℕ) : ℝ) - ((l : ℕ) : ℝ) * ((b₁ : ℝ) / (N : ℝ))) ^ k₁ *
      (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ) * ((b₂ : ℝ) / (N : ℝ))) ^ k₂ *
      Real.exp ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) + ((j : ℕ) : ℝ) * Real.log (b.v : ℝ) +
        ((l : ℕ) : ℝ) * Real.log (w : ℝ)) * z)

/-- Vanishing at the odd integers of stage `J`. -/
def tripleIntegerJets (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J : ℕ) (c : TripleCoefficients P) : Prop :=
  ∀ r k₁ k₂ s : ℕ, (r + k₁ + k₂) * 2 ^ J < P.T → s < 2 ^ J * P.S → Odd s →
    tripleJet b w P b₁ b₂ N J r k₁ k₂ c (s : ℝ) = 0

/-- Vanishing at the odd half-integers of stage `J`. -/
def tripleHalfIntegerJets (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J : ℕ) (c : TripleCoefficients P) : Prop :=
  ∀ r k₁ k₂ s : ℕ, (r + k₁ + k₂) * 2 ^ (J + 1) < P.T → s < 2 ^ (J + 1) * P.S → Odd s →
    tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2) = 0

/-! ### 2b. The five statements (`Assumptions.lean` of `LambertDigits`, generalized) -/

/-- CW §4, Step 1 (Siegel's lemma). The constant `a_c` is chosen before `ν`. -/
def tripleAuxiliaryFunction : Prop :=
  ∀ b : BakerPair, ∃ a_c : ℝ, 0 < a_c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ ν : ℕ, N₀ ≤ ν → ∀ (w : b.K) (B H ℓ W : ℕ), TripleRange b ν w B H ℓ W →
      ∀ (b₁ b₂ : ℤ) (N : ℕ), TripleCoeffRange B b₁ b₂ N →
        let P := tripleParameters b.degree ν H ℓ W
        ∃ c : TripleCoefficients P,
          tripleSupport P 0 c ∧ tripleNonzero P c ∧
          tripleCoefficientBound P c (Real.exp (a_c * tripleScale ν 9 H ℓ W)) ∧
          tripleIntegerJets b w P b₁ b₂ N 0 c

/-- CW §4, Lemma 10: algebraic value gap at half-odd points, in `K(√u, √v, √w)` of degree at most
`8d`; house and denominator bounds with explicit `H` (through `logHeight₁ w ≤ H`). -/
def tripleValueGap : Prop :=
  ∀ (b : BakerPair) (a_c : ℝ), 0 < a_c → ∃ g : ℝ, 0 < g ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ ν : ℕ, N₀ ≤ ν → ∀ (w : b.K) (B H ℓ W : ℕ), TripleRange b ν w B H ℓ W →
      ∀ (b₁ b₂ : ℤ) (N : ℕ), TripleCoeffRange B b₁ b₂ N →
        let P := tripleParameters b.degree ν H ℓ W
        ∀ J : ℕ, J < P.last → ∀ c : TripleCoefficients P, tripleSupport P J c →
          tripleCoefficientBound P c (Real.exp (a_c * tripleScale ν 9 H ℓ W)) →
          ∀ r k₁ k₂ s : ℕ, (r + k₁ + k₂) * 2 ^ (J + 1) < P.T →
            s < 2 ^ (J + 1) * P.S → Odd s →
            tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2) = 0 ∨
              Real.exp (-g * tripleScale ν 9 H ℓ W) ≤
                |tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2)|

/-- CW §4, Lemma 9 and Step 2 (extrapolation with CW Lemma 2 = `hermite_odd_grid_bound` of
`LambertDigits`): if `Λ` is very small, the half-odd jets are small. -/
def tripleAnalyticHalfLatticeStep : Prop :=
  ∀ (b : BakerPair) (a_c : ℝ), 0 < a_c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ ν : ℕ, N₀ ≤ ν → ∀ (w : b.K) (B H ℓ W : ℕ), TripleRange b ν w B H ℓ W →
      ∀ (b₁ b₂ : ℤ) (N : ℕ), TripleCoeffRange B b₁ b₂ N →
        let P := tripleParameters b.degree ν H ℓ W
        ∀ J : ℕ, J < P.last → ∀ c : TripleCoefficients P, tripleSupport P J c →
          tripleCoefficientBound P c (Real.exp (a_c * tripleScale ν 9 H ℓ W)) →
          tripleIntegerJets b w P b₁ b₂ N J c →
          |tripleLinearForm b w b₁ b₂ N| ≤ Real.exp (-tripleScale ν 11 H ℓ W) →
          ∀ r k₁ k₂ s : ℕ, (r + k₁ + k₂) * 2 ^ (J + 1) < P.T →
            s < 2 ^ (J + 1) * P.S → Odd s →
            |tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2)| ≤
              Real.exp (-(tripleScale ν 10 H ℓ W / 1000))

/-- CW §4, Step 2, Kummer part (parity classes on the basis `√u^{e₁} √v^{e₂} √w^{e₃}`) and
CW Lemma 5 (affine moments, now in two directions): one nonzero parity slice satisfies the
integer jets of the next stage. The coefficient bound does not increase. -/
def tripleKummerParitySeparation : Prop :=
  ∀ (b : BakerPair) (w : b.K), 0 < (w : ℝ) → KummerTriple b w →
    ∀ (P : TripleParameters) (b₁ b₂ : ℤ) (N : ℕ), 1 ≤ N →
    ∀ (J : ℕ) (c : TripleCoefficients P) (K : ℝ),
      tripleSupport P J c → tripleNonzero P c → tripleCoefficientBound P c K →
      tripleHalfIntegerJets b w P b₁ b₂ N J c →
      ∃ c' : TripleCoefficients P,
        tripleSupport P (J + 1) c' ∧ tripleNonzero P c' ∧
        tripleCoefficientBound P c' K ∧ tripleIntegerJets b w P b₁ b₂ N (J + 1) c'

/-- Pure parameter arithmetic: `ν` is chosen after the gap constant `g`. -/
def tripleParameterArithmetic : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (g : ℝ), 0 < g → ∀ (N₀ : ℕ), 2 ≤ N₀ →
    ∃ ν : ℕ, N₀ ≤ ν ∧ ∀ (H ℓ W : ℕ), 2 ≤ H → 1 ≤ ℓ → 1 ≤ W →
      TripleParameterFacts (tripleParameters d ν H ℓ W) ∧
        g * tripleScale ν 9 H ℓ W < tripleScale ν 10 H ℓ W / 1000

/-- Combination of the five statements (descent induction, terminal polynomial with too many
roots via `dyadic_feldman_odd_roots_contradiction` of `LambertDigits`, choice `ℓ = ⌈log H⌉ + 1`,
`W = ⌈ν + log B + log H⌉`). -/
def TripleKernelStatement : Prop :=
  tripleAuxiliaryFunction → tripleValueGap → tripleAnalyticHalfLatticeStep →
    tripleKummerParitySeparation → tripleParameterArithmetic → BakerTripleStatement

/-! ## 3. Arithmetic of `γ = (x + yφ)/z` -/

/-- Auxiliary lemma for the Siegel step and the value gap (explicit dependence on `H`): every
conjugate and a denominator of `x` are bounded by Mathlib's relative multiplicative Weil height.
The denominator part is Mathlib's `NumberField.exists_nat_le_mulHeight₁`. -/
def HouseDenominatorHeightStatement : Prop :=
  ∀ (K : Subfield ℝ) [NumberField K] (x : K),
    (∀ σ : K →+* ℂ, ‖σ x‖ ≤ mulHeight₁ x) ∧
    ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ mulHeight₁ x ∧ IsIntegral ℤ ((D : K) * x)

/-- **Kummer reduction** (replaces CW Prop. 2): repeated square roots `δ = u^{e₁} v^{e₂} δ'²`
halve the Weil height up to a constant, Northcott bounds the depth. Either `γ` is
multiplicatively dependent on `u, v` with small exponents, or `log γ = a₁ log u + a₂ log v +
N log w` with `N ≤ C(h(γ)+1)`, `h(w) ≤ h(γ) + C` and the Kummer condition for `w`. -/
def KummerReductionStatement : Prop :=
  ∀ b : BakerPair, ∃ C : ℝ, 0 < C ∧ ∀ γ : b.K, 0 < (γ : ℝ) →
    (∃ (c : ℕ) (a₁ a₂ : ℤ), 1 ≤ c ∧ (c : ℝ) ≤ C * (logHeight₁ γ + 1) ^ 2 ∧
        |(a₁ : ℝ)| ≤ C * (logHeight₁ γ + 1) ^ 2 ∧ |(a₂ : ℝ)| ≤ C * (logHeight₁ γ + 1) ^ 2 ∧
        (c : ℝ) * Real.log (γ : ℝ) =
          (a₁ : ℝ) * Real.log (b.u : ℝ) + (a₂ : ℝ) * Real.log (b.v : ℝ)) ∨
    (∃ (w : b.K) (N : ℕ) (a₁ a₂ : ℤ), 0 < (w : ℝ) ∧ 1 ≤ N ∧
        (N : ℝ) ≤ C * (logHeight₁ γ + 1) ∧
        |(a₁ : ℝ)| ≤ C * (logHeight₁ γ + 1) ∧ |(a₂ : ℝ)| ≤ C * (logHeight₁ γ + 1) ∧
        logHeight₁ w ≤ logHeight₁ γ + C ∧ KummerTriple b w ∧
        Real.log (γ : ℝ) = (a₁ : ℝ) * Real.log (b.u : ℝ) + (a₂ : ℝ) * Real.log (b.v : ℝ) +
          (N : ℝ) * Real.log (w : ℝ))

/-- Two-logarithm bound for the fixed pair (`baker_pair_linear_form_bound` of
`LambertDigits`), in a sign-free form. Used in the dependent case. -/
def PairLowerBoundStatement : Prop :=
  ∀ b : BakerPair, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m n : ℤ, (m, n) ≠ (0, 0) →
    c * (max (max |(m : ℝ)| |(n : ℝ)|) 2) ^ (-C) ≤
      |(m : ℝ) * Real.log (b.u : ℝ) + (n : ℝ) * Real.log (b.v : ℝ)|

/-- The saturated pair for `(q, φ)` (`saturated_pair_in_numberField` of `LambertDigits` in
`ℚ(φ)`). -/
def GoldenPairStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (b : BakerPair) (A D : ℕ) (E : ℤ),
    LocalLaws.mixedPhi ∈ b.K ∧
    Real.log (q : ℝ) = (A : ℝ) * Real.log (b.u : ℝ) + (E : ℝ) * Real.log (b.v : ℝ) ∧
    Real.log LocalLaws.mixedPhi = (D : ℝ) * Real.log (b.v : ℝ)

/-- `h(γ) = O(log M)` for `γ = (x + yφ)/z`, `|x|, |y|, |z| ≤ M` (Mathlib Weil height). -/
def GoldenHeightStatement : Prop :=
  ∀ (K : Subfield ℝ) [NumberField K], LocalLaws.mixedPhi ∈ K → ∃ C : ℝ, 0 < C ∧
    ∀ (x y z : ℤ) (M : ℝ) (γ : K), z ≠ 0 →
      (γ : ℝ) = ((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ) →
      |(x : ℝ)| ≤ M → |(y : ℝ)| ≤ M → |(z : ℝ)| ≤ M →
      logHeight₁ γ ≤ C * Real.log (M + 2)

/-- Final assembly: the golden Baker bound from the triple core, the reductions and the heights. -/
def BakerGoldenAssemblyStatement : Prop :=
  BakerTripleStatement → KummerReductionStatement → PairLowerBoundStatement →
    GoldenPairStatement → GoldenHeightStatement → BakerGoldenWeakStatement

end GelfondSarnak.Baker
