import GelfondSarnak.Pisot.Digits
import GelfondSarnak.Pisot.Field
import GelfondSarnak.Pisot.Finiteness
import GelfondSarnak.Targets.Common
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem C: interface statements

Paper: master:C, Table tab:numeration-scores, Theorem c:pisot-character. This file contains
the definitions and the statements; the proofs are in the other files of `PisotNumeration`.

* `posDigitSum β x`: the positive greedy digit sum `z₊(x) = ∑_{i ≥ 0} e_i(x)`.
* `pisotScore β c v`: the score `z(v) = z₊(v/c)` of case (P), zero for negative inputs
  ("initially negative inputs are omitted"; a difference on finitely many `n` only).
* `resonanceD β = |f_β(1)|`, the integer `D_z` of the first row of the table.
* `PisotCharacterBound β c P S k`: the estimate `eq:main-pisot-character` of master:C (i) for
  this score, uniformly over the weights `ℋ = {1, μ, λ, Λ, 1_prime}`, intervals `I ⊆ [1, X]`,
  arithmetic progressions, shifts `b_j ≥ 0`, real `θ_j` and real polynomials `Q` of degree `≤ k`.
  The maximum over `j ∈ S` is written as a bound for every `j ∈ S`, which is equivalent since
  `X ≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets

/-- Paper: master:C. The positive greedy digit sum `z₊(x) = ∑_{0 ≤ i} e_i(x)`. -/
def posDigitSum (β x : ℝ) : ℕ :=
  ∑ i ∈ Finset.range (topPlace β x), digitAt β x i

/-- Paper: c:pisot-character, case (P). The score `z(v) = z₊(v/c)`, extended by zero to
negative integers. -/
def pisotScore (β c : ℝ) (v : ℤ) : ℕ :=
  if 0 ≤ v then posDigitSum β ((v : ℝ) / c) else 0

/-- Paper: master:C. `D_β = |f_β(1)|` for the minimal polynomial `f_β` over `ℤ`. -/
def resonanceD (β : ℝ) : ℕ :=
  ((minpoly ℤ β).eval 1).natAbs

/-- The distance to the nearest integer, `‖t‖_𝕋`. -/
def distZ (t : ℝ) : ℝ := |t - (round t : ℝ)|

/-- The additive character `e(t) = exp(2πit)`. -/
def eR (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- An integer-valued polynomial over `ℚ`, evaluated at a natural number (as the integer floor;
equal to the value when `P` is integer-valued). -/
def intEval (P : Polynomial ℚ) (n : ℕ) : ℤ := ⌊P.eval (n : ℚ)⌋

/-- `P` is integer-valued on the natural numbers. -/
def IntegerValued (P : Polynomial ℚ) : Prop := ∀ n : ℕ, ∃ m : ℤ, P.eval (n : ℚ) = m

/-- Paper: master:C (i), eq:main-pisot-character, for the score `pisotScore β c`. -/
def PisotCharacterBound (β c : ℝ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
      1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k →
        ∀ j₀ ∈ S,
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
              eR (Q.eval (n : ℝ) +
                ∑ j ∈ S, θ j * (pisotScore β c (intEval P (n + j) + b j) : ℝ))‖ ≤
            C * X * Real.log (2 * X) ^ 6 *
              X ^ (-(c₂ * distZ ((resonanceD β : ℝ) * θ j₀) ^ 2))

/-- The hypotheses of master:C (i), first row (genuine digits, case (P) with `c ∈ ℚ(β)`,
`c > 0`). -/
structure PisotRowData where
  β : ℝ
  pisot : IsPisot β
  nonintegral : ∀ m : ℤ, β ≠ m
  c : ℝ
  c_mem : ∃ x : Fld β, (x : ℝ) = c
  c_pos : 0 < c
  P : Polynomial ℚ
  P_int : IntegerValued P
  P_deg : 1 ≤ P.natDegree
  P_lead : 0 < P.leadingCoeff
  S : Finset ℕ
  S_nonempty : S.Nonempty
  S_linear : P.natDegree = 1 → S.card = 1

/-- Paper: master:C (i), first row of Table tab:numeration-scores (Theorem c:pisot-character,
case (P)). The only hypothesis is Barge's weak finiteness. -/
def MasterCRowOne : Prop :=
  WeakFiniteness → ∀ (D : PisotRowData) (k : ℕ), PisotCharacterBound D.β D.c D.P D.S k

end GelfondSarnak.PisotNumeration
