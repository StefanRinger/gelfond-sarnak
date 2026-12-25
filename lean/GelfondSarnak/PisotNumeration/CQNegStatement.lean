import GelfondSarnak.PisotNumeration.CQuadBasic
import GelfondSarnak.PisotNumeration.CCubeStatement

/-!
# Lemma `c:quadratic-cube` (a quantitative paired quadratic cube): the statement

Paper, Appendix `pisot.tex`, Section `c:quadratic-units`, Lemma `c:quadratic-cube`, for a
quadratic unit of negative norm `β² = aβ + 1` (`q.σ = −1`, `a ≥ 1`, `D = a − 1 − σ = a`).

## The paper's statement

"Suppose `σ = −1`, and write `𝓡 = −R` on `V = ℝ²/Γ`. For almost every `y ∈ V` let `ε_i(y)` be
its coded digits and put `B_i(y) = ε_i(y) + ε_{−i}(𝓡y)`,
`H(y) = ∏_{j<r} e(θ_j ∑_{K ≤ i < K+W} B_i(y + c_j))`, `c_0 = 0`. Let `Q = β^W`,
`R_* = K + ⌊W/2⌋` and `δ₀ = 1/1000`. Assume the data measure has bounded mass; every
nonreference `M^{−R_*}c_j` has a law dominated by a bounded multiple of a probability whose
nonzero character means through `Q^{δ₀}` are `O(Q^{−5})`, with an additive exceptional mass
`O(Q^{−1})`. Given the data, let `y_1, …, y_l` be independent directions whose laws at `R_*`
have the same character bounds. Then, for fixed `r, l`,
`𝔼|∫_V ∏_{ω ∈ {0,1}^l} 𝒞^{|ω|} H(y + ω·y) dy| ≪ Q^{−c‖aθ₀‖²}` with a fixed `c > 0`,
uniformly in the real frequencies."

## Formalization (finite torus levels, as in `CCubeStatement`)

The torus is `V = CTorV β = 𝕋²` in power-basis coordinates `(u, v) ↔ u + vβ`; the embedding
`(x, x') = (u + vβ, u + vγ)` identifies it with `ℝ²/Γ`, and `M = diag(β, γ)` is `A = calgA β`.
The reflection `R(x, x') = (x', x)` is `(u, v) ↦ (u + av, −v)` (since `γ = a − β`), so
`𝓡 = −R` is the integer matrix `cqnRefl q = [[−1, −a], [0, 1]]`.

As in `CCubeStatement` every quantity only involves finitely many levels. Write `y` for the
level-`0` point of the paper, so that the level-`h` point is `M^{−h}y`.

* *First reading.* `∑_{K ≤ i < K+W} ε_i(y)` is the digit sum of the window `[K, K+W)`, read at
  the top level `T = K + 2W` from the point `x = M^{−T}y`: this is `Z(x)` for a digit-sum
  selection `Z` (`CCubeDigitSel`, the digits on `[W, 2W)` of a coding of depth `2W`).
* *Second reading.* `∑_{K ≤ i < K+W} ε_{−i}(𝓡y)` is the digit sum of the window
  `[−K−W+1, −K]` of the point `𝓡y`, read at its top level `T' = −K + W + 1` from
  `M^{−T'}𝓡y`. Since `R M R = −M^{−1}` (because `βγ = −1`), `𝓡 M^T = (−1)^T M^{−T} 𝓡`, so this
  top point is `(−1)^K M^{−(3W+1)} 𝓡 x = cqnPhi q W s x` with the sign `s = (−1)^K`
  (`M^{−1} = calgAinvN β`, the adjugate of the unimodular matrix `A`). The second reading is
  therefore `Z(cqnPhi q W s x)` with the same selection.

Hence `∑_{K ≤ i < K+W} B_i(y + c_j) = Z₂(x + c_j)` for the paired digit sum
`Z₂ = cqnPair q W s Z = Z + Z ∘ Φ`, and `H` is `ccubeF Z₂ θ c`; the cube product is
`ccubeProd Z₂ θ c y`. The level `R_*` is the depth `T − R_* = 2W − ⌊W/2⌋` below the first top
(`ccubeStarDepth W`); the hypotheses on the offsets and the directions are exactly those of
`c:cube` (`CCubeOffsetLaw`, `CCubeDirectionLaw`), with the character cutoff `Q^η` for every
`0 < η ≤ 1/100` (the paper uses `η = δ₀ = 1/1000`). The bound is uniform in `K` (which enters
only through the sign `s`), in `W` and in the frequencies, with `D = a`.

`CQNegCubeTheorem` is the lemma for every quadratic unit of negative norm, with Barge's weak
finiteness as the only hypothesis (it enters through the marker lemma `c:marker`, as in
`c:cube`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

/-- The matrix of `𝓡 = −R` in power-basis coordinates: `𝓡(u, v) = (−u − av, v)`
(`R(u + vβ) = u + vγ = (u + av) − vβ`). Entries outside the indices `0, 1` vanish
(`dimP β = 2` for a quadratic unit). -/
def cqnRefl (q : CQuadData) : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ :=
  fun i k =>
    if (i : ℕ) = 0 ∧ (k : ℕ) = 0 then -1
    else if (i : ℕ) = 0 ∧ (k : ℕ) = 1 then -q.a
    else if (i : ℕ) = 1 ∧ (k : ℕ) = 1 then 1
    else 0

/-- The top point of the second reading: `Φ(x) = s · M^{−(3W+1)} 𝓡 x`, with `M^{−1}` the
integer matrix `calgAinvN β` (the inverse of `A` for a unit) and the sign `s = (−1)^K`. -/
def cqnPhi (q : CQuadData) (W : ℕ) (s : ℤ) : CTorV q.β → CTorV q.β :=
  ctorEndo (s • ((calgAinvN q.β) ^ (3 * W + 1) * cqnRefl q))

/-- Paper: c:quadratic-cube. The paired digit sum `∑_{K ≤ i < K+W} B_i = Z(x) + Z(Φ x)` of a
digit-sum selection `Z`, at the first top point `x`. -/
def cqnPair (q : CQuadData) (W : ℕ) (s : ℤ) (Z : CTorV q.β → ℤ) (x : CTorV q.β) : ℤ :=
  Z x + Z (cqnPhi q W s x)

/-- Paper: c:quadratic-cube. For a quadratic unit `q` of negative norm, fixed `r, J ≥ 1`,
`0 < η ≤ 1/100` and constants `C_dom, C₁, C_F, M`, there are `c > 0` and `C` such that for all
`W`, both signs `s = (−1)^K`, all frequencies `θ`, offset laws `μ`, direction kernels `ν` and
digit-sum selections `Z`:
`∫ |∫_V ∏_ω 𝒞^{|ω|} H(x + ω·y) dx| d(μ ⊗ ∏ ν_i) ≤ C · Q^{−c ‖aθ₀‖²}`, `Q = β^W`, where
`H = ∏_j e(θ_j Z₂(· + c_j))` with the paired digit sum `Z₂ = Z + Z ∘ Φ`. -/
def CQNegCubeStatement (q : CQuadData) : Prop :=
  ∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ Cdom C₁ CF M : ℝ, ∃ c C : ℝ, 0 < c ∧
      ∀ (W : ℕ) (s : ℤ), (s = 1 ∨ s = -1) →
      ∀ (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV q.β))
        (ν : Fin J → Kernel (Fin r → CTorV q.β) (CTorV q.β)) (Z : CTorV q.β → ℤ),
        CCubeOffsetLaw q.β r W η Cdom C₁ CF M μ → CCubeDirectionLaw q.β r J W η CF ν →
        CCubeDigitSel q.β W Z →
        ∫ c, ∫ y, ‖∫ x, ccubeProd (cqnPair q W s Z) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((q.β : ℝ) ^ W) ^ (-(c * distZ ((q.a : ℝ) * θ ⟨0, hr⟩) ^ 2))

/-- Paper: c:quadratic-cube, for every quadratic unit of negative norm, with Barge's weak
finiteness as the only hypothesis. -/
def CQNegCubeTheorem : Prop :=
  WeakFiniteness → ∀ q : CQuadData, q.σ = -1 → CQNegCubeStatement q

end GelfondSarnak.PisotNumeration
