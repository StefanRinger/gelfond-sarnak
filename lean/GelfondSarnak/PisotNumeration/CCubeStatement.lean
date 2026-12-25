import GelfondSarnak.PisotNumeration.CTorStatement
import GelfondSarnak.PisotNumeration.Interface
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The interior digit cube: statement

Paper, Appendix `pisot.tex`, Subsection `c:finite-changes`, Theorem `c:cube` with the bound
`c:cube-bound`.

**Framework (finite torus levels, as).** The paper integrates over the solenoid
`𝒮`. Every quantity in `c:cube` only involves the levels `≤ K + 2W` of the solenoid points
(the digits `e_i`, `K ≤ i < K + W`, are read at the level `K + 2W` with a reading margin `W`,
exactly as in `c:window-reading`), and Haar measure on `𝒮` projects to Haar measure on every
level. We therefore work on the top level `T = K + 2W`: points, offsets and directions are points
of the torus `V = 𝕋^d` (`CTorV β`), `x` is Haar distributed on `V`, and the level `R_*` is the
depth `T − R_* = 2W − ⌊W/2⌋` below the top (`ccubeStarDepth W`): the level-`R_*` coordinate of a
point `q` of the top level is `A^{2W − ⌊W/2⌋} q`. Since levels only enter relative to the top,
the statement is automatically uniform in `K`, which therefore does not appear.

**The digit sum.** `Z(x) = ∑_{K ≤ i < K+W} e_i(x)`: on the solenoid the coding is unique off a
Haar null set. At the finite level `T` a point has finitely many codings (`CTorCoding β q (2W)`,
the word `e_{T−1} ⋯ e_{T−2W}`, high first), whose words on `[K, K+W)` (`κ.word.drop W`) agree
off a set of Haar measure `O(Q^{−c})` (`c:window-reading`). We allow *any* measurable selection:
`Z` is measurable and `Z(q)` is the digit sum of the word on `[K, K + W)` of *some* coding of `q`
(`CCubeDigitSel`). (This hypothesis contains the existence of codings at every point.)

**The data.** A finite measure `μ` of mass `≤ M` on offsets `c : Fin r → V` with `c_0 = 0`
(`μ`-a.e.); for each `j ≠ 0` the marginal of `A^{T−R_*} c_j` (the offset at `R_*`) is dominated on
all Borel sets by `C_dom · ν_j + C₁ Q^{−1}` for a probability `ν_j` whose nonzero Fourier
coefficients through `Q^{η_*}` are at most `C_F Q^{−5}` (mixtures are allowed: such `ν_j` form a
convex set). Conditional on the offsets `c`, the directions `y_1, …, y_J` are independent with laws
`ν_i(c)` (Markov kernels), each with the same Fourier bound at `R_*` directly; nothing is assumed
about their higher lifts. There is no independence between the offsets.

**The bound.** With `F(x) = ∏_{j<r} e(θ_j Z(x + c_j))`, conjugation `𝒞`, and
`x + ω·y = x + ∑_{ω_i = 1} y_i`:
`𝔼 |∫_V ∏_{ω ∈ {0,1}^J} 𝒞^{|ω|} F(x + ω·y) dx| ≤ C Q^{−c ‖Dθ_0‖²}`, `Q = β^W`, `D = |f(1)|`,
uniformly in the frequencies, with `c > 0` and `C` depending only on the fixed data
`β, r, J, η_*, C_dom, C₁, C_F, M`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory UnitAddTorus

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The depth `T − R_* = 2W − ⌊W/2⌋` of the level `R_* = K + ⌊W/2⌋` below the top level
`T = K + 2W`. -/
def ccubeStarDepth (W : ℕ) : ℕ := 2 * W - W / 2

variable {β}

/-- The cube vertex `x + ω·y = x + ∑_{ω_i = 1} y_i`. -/
def ccubeVertex {J : ℕ} (x : CTorV β) (y : Fin J → CTorV β) (ω : Fin J → Bool) : CTorV β :=
  x + ∑ i, if ω i then y i else 0

/-- The weight `|ω| = #{i : ω_i = 1}`. -/
def ccubeWeight {J : ℕ} (ω : Fin J → Bool) : ℕ :=
  (Finset.univ.filter fun i => ω i = true).card

/-- `𝒞^n z`: conjugation applied `n` times. -/
def ccubeConj (n : ℕ) (z : ℂ) : ℂ := if Even n then z else (starRingEnd ℂ) z

/-- `F(x) = ∏_{j<r} e(θ_j Z(x + c_j))`. -/
def ccubeF {r : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β) (x : CTorV β) : ℂ :=
  ∏ j, eR (θ j * (Z (x + c j) : ℝ))

/-- The cube product `∏_{ω ∈ {0,1}^J} 𝒞^{|ω|} F(x + ω·y)`. -/
def ccubeProd {r J : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (x : CTorV β) : ℂ :=
  ∏ ω : Fin J → Bool, ccubeConj (ccubeWeight ω) (ccubeF Z θ c (ccubeVertex x y ω))

variable (β)

/-- The Fourier hypothesis of `c:cube` at the level `R_*`: the probability `ν` (a law at `R_*`)
has nonzero Fourier coefficients of size at most `C_F Q^{−5}` through frequency `Q^η`. -/
def CCubeFourierSmall (ν : Measure (CTorV β)) (Q η CF : ℝ) : Prop :=
  ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ η →
    ‖∫ x, mFourier k x ∂ν‖ ≤ CF * Q ^ (-5 : ℝ)

/-- The digit sum `Z(x) = ∑_{K ≤ i < K+W} e_i(x)` at the top level `T = K + 2W`: a measurable
function whose value at every point is the digit sum of the word on `[K, K+W)` of some coding of
depth `2W` of that point. -/
def CCubeDigitSel (W : ℕ) (Z : CTorV β → ℤ) : Prop :=
  Measurable Z ∧ ∀ q : CTorV β, ∃ κ : CTorCoding β q (2 * W), Z q = ((κ.word.drop W).sum : ℤ)

/-- The offsets of `c:cube`: a finite measure of mass `≤ M` on `c : Fin r → V` with `c_0 = 0`
a.e.; for each `j ≠ 0` the marginal of the offset at `R_*` is dominated on all Borel sets by
`C_dom` times a probability with the Fourier bound, plus `C₁ Q^{−1}`. -/
def CCubeOffsetLaw (r W : ℕ) (η Cdom C₁ CF M : ℝ) (μ : Measure (Fin r → CTorV β)) : Prop :=
  IsFiniteMeasure μ ∧ μ Set.univ ≤ ENNReal.ofReal M ∧
    (∀ᵐ c ∂μ, ∀ j : Fin r, j.val = 0 → c j = 0) ∧
    ∀ j : Fin r, j.val ≠ 0 → ∃ ν : Measure (CTorV β), IsProbabilityMeasure ν ∧
      CCubeFourierSmall β ν ((β : ℝ) ^ W) η CF ∧
      ∀ S : Set (CTorV β), MeasurableSet S →
        μ {c | (ctorA β)^[ccubeStarDepth W] (c j) ∈ S} ≤
          ENNReal.ofReal Cdom * ν S + ENNReal.ofReal (C₁ * ((β : ℝ) ^ W) ^ (-1 : ℝ))

/-- The directions of `c:cube`: conditional on the offsets `c`, independent directions
`y_i ∼ ν_i(c)` (Markov kernels), each with the Fourier bound at `R_*` directly. -/
def CCubeDirectionLaw (r J W : ℕ) (η CF : ℝ) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) :
    Prop :=
  (∀ i, IsMarkovKernel (ν i)) ∧
    ∀ i c, CCubeFourierSmall β ((ν i c).map ((ctorA β)^[ccubeStarDepth W])) ((β : ℝ) ^ W) η CF

/-- Paper: c:cube, with c:cube-bound. For a nonintegral Pisot number `β` (under weak
finiteness), fix `r, J ≥ 1`, `0 < η_* ≤ 1/100` and the constants `C_dom, C₁, C_F, M`. Then there
are `c > 0` and `C` such that for all `W`, all frequencies `θ`, all offset laws `μ`, direction
kernels `ν` and digit-sum selections `Z` as above,
`∫ |∫_V ∏_ω 𝒞^{|ω|} F(x + ω·y) dx| d(μ ⊗ ∏ ν_i) ≤ C · Q^{−c ‖Dθ_0‖²}`, `Q = β^W`. -/
def CCubeStatement : Prop :=
  ∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ Cdom C₁ CF M : ℝ, ∃ c C : ℝ, 0 < c ∧
      ∀ (W : ℕ) (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV β))
        (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) (Z : CTorV β → ℤ),
        CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
        CCubeDigitSel β W Z →
        ∫ c, ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-(c * distZ ((resonanceD β : ℝ) * θ ⟨0, hr⟩) ^ 2))

/-- Paper: c:cube, as a proposition over all nonintegral Pisot numbers, with Barge's weak
finiteness as the only hypothesis. -/
def CCubeTheorem : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    CCubeStatement β

end GelfondSarnak.PisotNumeration
