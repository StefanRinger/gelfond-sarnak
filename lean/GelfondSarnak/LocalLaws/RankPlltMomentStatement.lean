import GelfondSarnak.LocalLaws.RankPlltSeg
import GelfondSarnak.LocalLaws.RankInnerStatements

/-!
# The moment comparison (cllt:pmom) as an interface statement

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner` ("Comparison on a growing number
of inner digits") and the beginning of Section "The common local inversion": (cllt:pselected),
its consequence (cllt:pmom), and the paragraph "Grids and products" together with the smoothed
resonance readout of `χ(v) = e(lz(v)/D)`.

This file only contains definitions and the statement `PlltMomentInputStatement`. The common
local inversion (`RankPlltCentral`, `RankPlltInvert`) uses (cllt:pmom) only through
`PlltMomentHyp`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory

/-- The resonance character `χ_l(n) = e(lz(n)/D)` of an integer score `z` along the sample. -/
def plltChi (D : ℕ) (z : ℕ → ℤ) (l : ℕ) (n : ℕ) : ℂ := e ((l : ℝ) * (z n : ℝ) / D)

/-- (cllt:pmom) on one `X`, with given constants: for the residues `0 ≤ l < D` and
`0 ≤ j ≤ J = 2⌈t²⌉`,
`|E_X(χ_l Y₁^j) − E_Xχ_l · E Y₂(U)^j| ≤ C_m exp(−c_m t⁵)`, where `χ_l = e(lz/D)`, `Y₁` is the
centred inner score on the sample and `Y₂(U) = ∑_{w ≤ i < h−w} e_i(U) − μ_+L` for `U` uniform on
`[0, β^h)`. -/
def PlltMomentHyp (β : ℝ) (s D : ℕ) (μ cm Cm : ℝ) (ps : Bool) (X : ℝ) (z : ℕ → ℤ)
    (Y1 : ℕ → ℝ) : Prop :=
  ∀ l j : ℕ, l < D → j ≤ 2 * ⌈innerT β s X ^ 2⌉₊ →
    ‖plawExpect ps X (fun n => plltChi D z l n * (Y1 n : ℂ) ^ j) -
        plawExpect ps X (plltChi D z l) *
          (((β ^ innerLen β s X)⁻¹ * ∫ x in Set.Ico 0 (β ^ innerLen β s X),
            (innerModelSum β (innerLen β s X) (innerW β s X) x - μ * plawL β s X) ^ j : ℝ) : ℂ)‖ ≤
      Cm * Real.exp (-cm * innerT β s X ^ 5)

/-- The inner digit sum `∑_{i ∈ 𝓘} a_i(v)`, `𝓘 = [w, h − w)`, of a digit system `a` at the input
`v` (negative `v` read as `0`). -/
def plltInnerSum (β : ℝ) (s : ℕ) (X : ℝ) (a : ℕ → ℕ → ℕ) (v : ℤ) : ℝ :=
  ∑ i ∈ Finset.Ico (innerW β s X) (innerLen β s X - innerW β s X), (a v.toNat i : ℝ)

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- A score of `cllt:pllt` together with its digit system: `z = z_+` with the genuine digits and
`c = 1`, or a rank score `z = z_G` (positive multiplicities `m`, a fixed integral terminal table
`b_*`, the trace hypothesis (c:rank-trace) with `c > 0`) with the rank digits `d_i` and the trace
coefficient `c`. -/
def PlltScoreDigits (z : ℤ → ℤ) (a : ℕ → ℕ → ℕ) (c : ℝ) : Prop :=
  (z = (fun v => (pisotScore β 1 v : ℤ)) ∧ a = (fun (v : ℕ) (i : ℕ) => digitAt β (v : ℝ) i) ∧
      c = 1) ∨
    ∃ (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c' : Fld β), (∀ y ∈ caps β, 0 < m y) ∧
      0 < (c' : ℝ) ∧ CRankTrace β m c' ∧ z = crankScore β m bstar ∧ a = rankDigitAt β m ∧
      c = (c' : ℝ)

end GelfondSarnak.LocalLaws

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- Paper: Section `cllt:pisot-inner` ((cllt:pselected), with the paragraphs "The rank
displacement", "Nonzero modes", "Grids and products") and the first display block of Section
"The common local inversion" ((cllt:pmom)).

For a nonintegral Pisot number `β` with cap constants `μ_+, σ_+²`, a score `z` with its digit
system `(a, c)`, an integer-valued `P` of degree `s ≥ 1` with positive leading coefficient and
`C₀`, there are `c_m > 0`, `C_m` and `X₀` such that for `X ≥ X₀`, both samples and every integer
`0 ≤ b ≤ C₀X^s`, (cllt:pmom) holds for `v = P(n) + b`: with `Y₁(v) = ∑_{i∈𝓘} a_i(v) − μ_+L`,
`χ_l(v) = e(lz(v)/D)`, `D = |f(1)|`, for all `0 ≤ l < D` and `0 ≤ j ≤ J`,
`E_X(χ_l(v)Y₁(v)^j) = E_Xχ_l(v) E Y₂(U)^j + O(exp(−c_m t⁵))`.
The constants do not depend on `X`, `b`, the sample, `l` or `j`. -/
def PlltMomentInputStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ μ σsq : ℝ, PlltCapConstants β μ σsq →
  ∀ (z : ℤ → ℤ) (a : ℕ → ℕ → ℕ) (c : ℝ), PlltScoreDigits β z a c →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ C₀ : ℝ,
  ∃ cm Cm X₀ : ℝ, 0 < cm ∧ ∀ X : ℝ, X₀ ≤ X → ∀ (ps : Bool) (b : ℕ),
    (b : ℝ) ≤ C₀ * X ^ P.natDegree →
    PlltMomentHyp β P.natDegree (resonanceD β) μ cm Cm ps X (fun n => z (intEval P n + b))
      (fun n => plltInnerSum β P.natDegree X a (intEval P n + b) - μ * plawL β P.natDegree X)

end GelfondSarnak.LocalLaws
