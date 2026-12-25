import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The fixed-form Subspace Theorem and Lemma `c:small-coefficients` (statements)

Paper, Appendix `pisot.tex`, Lemma `c:small-coefficients`: "We use the fixed-linear-form
Subspace Theorem [...]; see [GrieveWang2019, Theorem 2.1]."

## `FixedFormSubspaceTheorem`

Statement of the literature, proved as `subspace_holds` in `Subspace/SubspaceHolds.lean` (N.
Grieve, J. T.-Y. Wang, *Greatest common divisors with moving targets and consequences for linear
recurrence sequences*, arXiv:1902.09109v2, Theorem 2.1, "Schmidt's Subspace Theorem", after
Vojta, Theorem 8.10): let `k` be a number field, `S` a finite set of places of `k` and
`H₁, …, H_q` distinct hyperplanes in `ℙⁿ(k)`. For every `ε > 0` the inequality
`∑_{v ∈ S} max_J ∑_{j ∈ J} λ_{H_j,v}(x) ≤ (n + 1 + ε) h(x)` holds for all `x ∈ ℙⁿ(k)` outside a
finite union of proper linear subspaces; the maximum runs over the `J ⊆ {1, …, q}` for which the
`H_j`, `j ∈ J`, are in general position.

Normalisations exactly as in Grieve–Wang, Section 2.1:
* `|x|_v = |σ x|` at a real place, `|σ x|²` at a complex place (`placeAbs (.inl w) x =
  w x ^ w.mult`), and `|x|_𝔭 = N𝔭^{−ord_𝔭 x}` at a finite place (Mathlib's `FinitePlace`, which is
  normalised so that the product formula `NumberField.prod_abs_eq_one` holds);
* `‖x‖_v = max_i |x_i|_v` (`placeNorm`), `h(x) = ∑_v log ‖x‖_v` (Mathlib's `Height.logHeight`,
  which is this sum by `NumberField.mulHeight_eq`; it is the non-normalised (relative) height,
  as in Grieve–Wang);
* `λ_{H,v}(x) = log (‖x‖_v ‖L‖_v / |L(x)|_v)` for `H = {L = 0}` (`weil`).

A hyperplane is given by the coefficient vector of its linear form `L(x) = ∑ L_i x_i`; distinct
hyperplanes are nonzero, pairwise non-proportional coefficient vectors. Hyperplanes `H_j`,
`j ∈ J`, are in general position if every subfamily of at most `n + 1` of the forms is linearly
independent (`GeneralPosition`). `λ_{H,v}` is defined only off `H`; the points on some `H_j` are
excluded by a hypothesis (they lie in the proper subspaces `H_j`, so this is the same
statement). A point of `ℙⁿ(k)` is represented by a nonzero vector in `k^{n+1}`; all quantities
are invariant under scaling.

## `SmallCoefficientsStatement`

Paper, Lemma `c:small-coefficients` (first assertion): "Fix a number field, a finite set of
places, a positive integer `r`, and positive `c₀, C₀, δ`. There are `η > 0, H₀` such that, if
`H ≥ H₀`, the `u_i` are units outside these places and `h(u_i) ≤ C₀H`, `h(u_i/u_j) ≥ c₀H`
(`i ≠ j`), `a_i ≠ 0`, `h(a_i) ≤ ηH`, then at a prescribed archimedean embedding
`|∑_i a_i u_i| ≥ e^{−δH} max_i |a_i u_i|`." Only the finite places of the fixed set matter for
"units outside these places", so the set is given as a finite set of finite places. Heights are
Mathlib's `Height.logHeight₁`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open NumberField Real

/-- The places of a number field: the infinite places and the finite places. -/
abbrev Place (K : Type*) [Field K] [NumberField K] : Type _ := InfinitePlace K ⊕ FinitePlace K

section Defs

variable {K : Type*} [Field K] [NumberField K]

/-- The normalised absolute value `|x|_v` of Grieve–Wang: `|σ x|` at a real place, `|σ x|²` at a
complex place, `N𝔭^{−ord_𝔭 x}` at a finite place. -/
def placeAbs : Place K → K → ℝ
  | .inl w, x => w x ^ w.mult
  | .inr v, x => v x

/-- `‖x‖_v = max_i |x_i|_v`. -/
def placeNorm {ι : Type*} [Fintype ι] (v : Place K) (x : ι → K) : ℝ := ⨆ i, placeAbs v (x i)

/-- The Weil function `λ_{H,v}(x) = log (‖x‖_v ‖L‖_v / |L(x)|_v)` of the hyperplane
`H = {L = 0}`, `L(x) = ∑ L_i x_i`. -/
def weil {n : ℕ} (v : Place K) (L x : Fin (n + 1) → K) : ℝ :=
  log (placeNorm v x * placeNorm v L / placeAbs v (L ⬝ᵥ x))

/-- The hyperplanes `{L_j = 0}`, `j ∈ J`, are in general position in `ℙⁿ`: every subfamily of at
most `n + 1` of the forms is linearly independent. -/
def GeneralPosition {n q : ℕ} (L : Fin q → Fin (n + 1) → K) (J : Finset (Fin q)) : Prop :=
  ∀ s ⊆ J, s.card ≤ n + 1 → LinearIndependent K (fun j : s => L j)

end Defs

/-- The fixed-form Subspace Theorem (Grieve–Wang, arXiv:1902.09109v2, Theorem 2.1; Schmidt's
Subspace Theorem in the form of Vojta, Theorem 8.10). Proved as `subspace_holds`. See the
module docstring for the normalisations. -/
def FixedFormSubspaceTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Place K)) (n q : ℕ)
    (L : Fin q → Fin (n + 1) → K), (∀ j, L j ≠ 0) → (∀ i j, i ≠ j → ∀ c : K, L i ≠ c • L j) →
    ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset (Submodule K (Fin (n + 1) → K)), (∀ W ∈ F, W ≠ ⊤) ∧
        ∀ x : Fin (n + 1) → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) → (∀ W ∈ F, x ∉ W) →
          ∑ v ∈ S, (⨆ J : {J : Finset (Fin q) // GeneralPosition L J},
              ∑ j ∈ J.1, weil v (L j) x) ≤
            ((n : ℝ) + 1 + ε) * Height.logHeight x

/-- Paper, Lemma `c:small-coefficients` (first assertion). -/
def SmallCoefficientsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (σ : K →+* ℂ) (r : ℕ),
    0 < r → ∀ c₀ C₀ δ : ℝ, 0 < c₀ → 0 < C₀ → 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ u a : Fin r → K,
        (∀ i, ∀ v : FinitePlace K, v ∉ S → v (u i) = 1) →
        (∀ i, Height.logHeight₁ (u i) ≤ C₀ * H) →
        (∀ i j, i ≠ j → c₀ * H ≤ Height.logHeight₁ (u i / u j)) →
        (∀ i, a i ≠ 0) →
        (∀ i, Height.logHeight₁ (a i) ≤ η * H) →
          rexp (-(δ * H)) * (⨆ i, ‖σ (a i * u i)‖) ≤ ‖σ (∑ i, a i * u i)‖

end GelfondSarnak.Subspace
