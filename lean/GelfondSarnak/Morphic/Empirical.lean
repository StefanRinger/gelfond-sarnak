import GelfondSarnak.Morphic.Statements
import GelfondSarnak.Morphic.Spectral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Joint empirical limits (Appendix E, `d:transfer-section`)

For `|b_N| ≤ C`, `b_N` is extended by zero to nonpositive integers; `S` is the
two-sided shift on sequences and `B(y) = y_0` is the coordinate. Points
`x_{N,n} ∈ X_w` with an optional finite tag are sampled along `n`, and a
*joint empirical limit* is a probability measure `ξ` with

`ξ = lim_j |I_j|⁻¹ ∑_{n ∈ I_j} δ_{(x_{j,n}, S^n b_j)}`

in the weak sense, i.e. tested against every bounded continuous function.

The system space is the one-sided orbit closure `X_w` with a complex tag
(`P.OrbitClosure × ℂ`); the step map is `T^D` on the point and the identity on
the tag. Koopman operators are the linear isometries
`Lp.compMeasurePreservingₗᵢ` of `L²`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-- Two-sided complex sequences (the ambient space of the weight shift). -/
abbrev Seq2 : Type := ℤ → ℂ

/-- The two-sided left shift `S`. -/
def shift2 (y : Seq2) : Seq2 := fun k => y (k + 1)

theorem continuous_shift2 : Continuous shift2 :=
  continuous_pi fun k => continuous_apply (k + 1)

theorem measurable_shift2 : Measurable shift2 := continuous_shift2.measurable

/-- The coordinate `B(y) = y_0`. -/
def coord0 (y : Seq2) : ℂ := y 0

/-- Extension by zero of an arithmetic function to the integers. -/
def extendByZero (b : ℕ → ℂ) (m : ℤ) : ℂ := if 0 < m then b m.toNat else 0

/-- The shifted weight `S^n b`, i.e. `k ↦ b(n+k)`, zero at nonpositive arguments. -/
def weightPoint (b : ℕ → ℂ) (n : ℕ) : Seq2 := fun k => extendByZero b ((n : ℤ) + k)

theorem coord0_weightPoint (b : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    coord0 (weightPoint b n) = b n := by
  have h : (0 : ℤ) < (n : ℤ) + 0 := by omega
  simp only [coord0, weightPoint, extendByZero, if_pos h]
  simp

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- Points of the (tagged) system: a point of `X_w` and a complex tag. -/
abbrev SysPoint : Type := P.OrbitClosure × ℂ

/-- Points of the joint system. -/
abbrev JointPoint : Type := P.SysPoint × Seq2

/-- The step map `(x, τ) ↦ (T^D x, τ)` of the tagged system. -/
def sysStep (D : ℕ) (p : P.SysPoint) : P.SysPoint := (P.orbitShift^[D] p.1, p.2)

/-- The joint step map `T^D × S` (identity on the tag). -/
def jointStep (D : ℕ) (z : P.JointPoint) : P.JointPoint := (P.sysStep D z.1, shift2 z.2)

end MorphicPresentation

/-- Sampling data for joint empirical limits along a sequence `j → ∞`:
scales `N_j`, windows `I_j = [lo_j, hi_j]`, tagged points `x_{j,n}` and weights
`b_j`. -/
structure EmpiricalData (P : MorphicPresentation) where
  /-- The scales `N_j`. -/
  N : ℕ → ℕ
  /-- Left endpoints of the windows `I_j`. -/
  lo : ℕ → ℕ
  /-- Right endpoints of the windows `I_j`. -/
  hi : ℕ → ℕ
  /-- The tagged points `x_{j,n}`. -/
  point : ℕ → ℕ → P.SysPoint
  /-- The weight arrays `b_j`. -/
  weight : ℕ → ℕ → ℂ

namespace EmpiricalData

variable {P : MorphicPresentation} (d : EmpiricalData P)

/-- The window `I_j = [lo_j, hi_j]`. -/
def window (j : ℕ) : Finset ℕ := Finset.Icc (d.lo j) (d.hi j)

/-- The empirical average of a test function on the window `I_j`. -/
def average (φ : P.JointPoint → ℂ) (j : ℕ) : ℂ :=
  ((d.window j).card : ℂ)⁻¹ * ∑ n ∈ d.window j, φ (d.point j n, weightPoint (d.weight j) n)

/-- Standing hypotheses of `d:transfer-section` common to all statements:
`N_j → ∞`, `I_j ⊆ [1, N_j]` of positive lower relative length, and uniformly
bounded multiplicative weights. -/
structure Standing : Prop where
  tendsto_N : Tendsto d.N atTop atTop
  one_le_lo : ∀ j, 1 ≤ d.lo j
  hi_le_N : ∀ j, d.hi j ≤ d.N j
  window_large : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * d.N j ≤ (d.window j).card
  weight_bounded : ∃ C : ℝ, ∀ j n, ‖d.weight j n‖ ≤ C
  weight_mult : ∀ j, CoprimeMultiplicative (d.weight j)

open Classical in
/-- Paper: d:resets. `x_{j,n+1} = T^D x_{j,n}`, with the same tag, outside
`o(N_j)` indices `1 ≤ n ≤ N_j`. -/
def FewResets (D : ℕ) : Prop :=
  Tendsto (fun j => (((Finset.Icc 1 (d.N j)).filter
    (fun n => d.point j (n + 1) ≠ P.sysStep D (d.point j n))).card : ℝ) / d.N j)
    atTop (𝓝 0)

/-- The tags take only finitely many values. -/
def FiniteTags : Prop := (Set.range fun p : ℕ × ℕ => (d.point p.1 p.2).2).Finite

end EmpiricalData

/-- A joint empirical limit `ξ` of the data `d` (Paper: d:joint-limit). -/
def IsJointLimit {P : MorphicPresentation} (d : EmpiricalData P) (ξ : Measure P.JointPoint) :
    Prop :=
  IsProbabilityMeasure ξ ∧ ∀ φ : P.JointPoint →ᵇ ℂ,
    Tendsto (fun j => d.average φ j) atTop (𝓝 (∫ z, φ z ∂ξ))

/-- An ordinary empirical limit of shifted weights `S^n u_j`, `n ∈ [lo_j, hi_j]`
(the weight marginal of `d:joint-limit`; `d:weight-spectrum`). -/
def IsWeightLimit (lo hi : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (η : Measure Seq2) : Prop :=
  IsProbabilityMeasure η ∧ ∀ φ : Seq2 →ᵇ ℂ,
    Tendsto (fun j => ((Finset.Icc (lo j) (hi j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (lo j) (hi j), φ (weightPoint (u j) n)) atTop (𝓝 (∫ y, φ y ∂η))

/-! ### Koopman operators and pullbacks -/

/-- The Koopman isometry `F ↦ F ∘ R` of a measure-preserving map on `L²`. -/
def koopman {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {R : Z → Z}
    (hR : MeasurePreserving R μ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ R hR

section Pullback

variable {P : MorphicPresentation}

theorem measurePreserving_fst_map (ξ : Measure P.JointPoint) :
    MeasurePreserving Prod.fst ξ (ξ.map Prod.fst) :=
  ⟨measurable_fst, rfl⟩

theorem measurePreserving_snd_map (ξ : Measure P.JointPoint) :
    MeasurePreserving Prod.snd ξ (ξ.map Prod.snd) :=
  ⟨measurable_snd, rfl⟩

/-- Pullback of system observables `F ↦ F ∘ π₁` to the joint system. -/
def pullFst (ξ : Measure P.JointPoint) : Lp ℂ 2 (ξ.map Prod.fst) →ₗᵢ[ℂ] Lp ℂ 2 ξ :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (measurePreserving_fst_map ξ)

/-- Pullback of weight observables `G ↦ G ∘ π₂` to the joint system. -/
def pullSnd (ξ : Measure P.JointPoint) : Lp ℂ 2 (ξ.map Prod.snd) →ₗᵢ[ℂ] Lp ℂ 2 ξ :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.snd (measurePreserving_snd_map ξ)

end Pullback

end

end GelfondSarnak.Morphic
