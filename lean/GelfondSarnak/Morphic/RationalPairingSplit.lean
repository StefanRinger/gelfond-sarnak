import GelfondSarnak.Morphic.RationalIntertwine
import GelfondSarnak.Morphic.Invariance
import GelfondSarnak.Morphic.Support
import GelfondSarnak.Morphic.BlockExtraction
import GelfondSarnak.Morphic.WeightJoint

/-!
# Proposition d:rational-pairing: the two parts of the proof

Paper, subsection d:completion, proof of Proposition d:rational-pairing: "Pass to limiting
interval endpoints divided by `N_j` and to a common extension of the joint model and the model of
Lemma d:height-projection. […] If `τ ≠ 0`, Lemma d:height-projection gives `𝓡B = 0`. Otherwise
pass to a further subsequence with either `|t_j| → ∞` or `t_j → t ∈ ℝ`. In the first case […] It
vanishes by Theorem d:logphase […] In the other case […] `B` is orthogonal to every
`1_{x∈J}1_{n≡a (q)}`, by (master:D) […] its rational projection is also orthogonal to `𝓗` and lies
in it, hence is zero."

This file states the two parts of that proof:

* `LogPhase`: Theorem d:logphase (slow logarithmic phases on morphic words);
* `HeightProjectionJoint`: Lemma d:height-projection, in the form used in the proof of
  d:rational-pairing ("These conclusions persist after adjoining other stationary observables and
  after restriction to a positive-length height interval"): either `𝓡B = 0`, or `τ = 0` and, in a
  joint limit of the samples together with height `x = n/N_j`, all residues of `n` and the phase
  `Z = n^{it_j}`, the pullback of `𝓡B` lies in the closed span of `Z φ(x) e(an/Q)`.

The extension recorded here (`HRZ`: height, residue roots, phase) is the factor of the common model
of d:weight-spectrum that the proof of d:rational-pairing uses. The height functions `φ` in the
generators are bounded, Lipschitz and vanish near height zero; their span is dense among the
functions of height because height has no atom at zero (`|I_j| ≥ cN_j`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal

/-! ### The radial retraction onto the closed unit disc -/

/-- `z / max(1, |z|)`: the identity on the closed unit disc, continuous and rotation-equivariant. -/
def discPart (z : ℂ) : ℂ := z / ((max 1 ‖z‖ : ℝ) : ℂ)

theorem continuous_discPart : Continuous discPart := by
  unfold discPart
  refine Continuous.div continuous_id
    (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)) fun z => ?_
  exact_mod_cast (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne'

theorem norm_discPart_le (z : ℂ) : ‖discPart z‖ ≤ 1 := by
  unfold discPart
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, div_le_one hm]
  exact le_max_right _ _

theorem discPart_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1) : discPart z = z := by
  unfold discPart
  rw [max_eq_left h]
  simp

theorem discPart_mul_unit (z : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : discPart (z * ζ) = discPart z * ζ := by
  unfold discPart
  rw [norm_mul, hζ, mul_one]
  ring

/-! ### Height, residues and phase -/

/-- Points `(x, (r_q)_q, Z)`: height, residue roots `r_q = e(n/(q+1))` and phase `Z = n^{it}`. -/
abbrev HRZ : Type := ℝ × (ℕ → ℂ) × ℂ

/-- The sample `(n/N, (e(n/(q+1)))_q, n^{it})`. -/
def hrzPoint (N : ℕ) (t : ℝ) (n : ℕ) : HRZ :=
  ((n : ℝ) / N, fun q => rootQ (q + 1) ^ n, Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I))

variable {P : MorphicPresentation}

/-- The step of the extension at `τ = 0`: the joint step, height and phase fixed, residues
advanced by one. -/
def hrzStep (P : MorphicPresentation) (D : ℕ) (z : P.JointPoint × HRZ) : P.JointPoint × HRZ :=
  (P.jointStep D z.1, (z.2.1, fun q => z.2.2.1 q * rootQ (q + 1), z.2.2.2))

/-- The joint samples along a subsequence `σ`, with twists `t_j` (indexed along `σ`). -/
def hrzSample (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (j n : ℕ) : P.JointPoint × HRZ :=
  (d.sample (σ j) n, hrzPoint (d.N (σ j)) (t j) n)

/-- A joint empirical limit of the samples with height, residues and phase, on the windows
`I_{σ(j)}`. -/
def IsHRZLimit (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (ξ' : Measure (P.JointPoint × HRZ)) :
    Prop :=
  IsProbabilityMeasure ξ' ∧ ∀ φ : (P.JointPoint × HRZ) →ᵇ ℂ,
    Tendsto (fun j => ((d.window (σ j)).card : ℂ)⁻¹ *
      ∑ n ∈ d.window (σ j), φ (hrzSample d σ t j n)) atTop (𝓝 (∫ z, φ z ∂ξ'))

/-- The generator `Z φ(x) r_q^a` (phase and residue retracted to the closed disc, which changes
nothing on the samples). -/
def hrzGen (φ : ℝ → ℂ) (q a : ℕ) (z : P.JointPoint × HRZ) : ℂ :=
  discPart z.2.2.2 * φ z.2.1 * discPart (z.2.2.1 q) ^ a

/-- The admissible height functions: bounded, Lipschitz, vanishing near height zero. -/
def AdmissibleHeight (φ : ℝ → ℂ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K φ) ∧ (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → φ x = 0

/-- The generators `Z φ(x) r_q^a` of `Z𝓗` in `L²(ξ')`. -/
def hrzGenSet (ξ' : Measure (P.JointPoint × HRZ)) : Set (Lp ℂ 2 ξ') :=
  {v | ∃ (φ : ℝ → ℂ) (q a : ℕ) (_ : AdmissibleHeight φ) (hm : MemLp (hrzGen φ q a) 2 ξ'),
    v = hm.toLp _}

/-! ### The statements -/

/-- Statement, proved (`logPhase_of` in `LogPhaseSplit.lean`) from `LogFactors` and
`CylinderRecoding`. Paper, Theorem d:logphase: "For every morphic word, every fixed `D ≥ 1`, fixed
periodic sequence `b`, and fixed `F ∈ C(X_w)`, if `|t| → ∞` and `|t|/N → 0`, then
`sup_{y∈X_w, I⊆[1,N]} |∑_{n∈I} n^{it} b(n) F(T^{Dn}y)| = o(N)`." (along every sequence of scales
`N_j` and frequencies `t_j`). -/
def LogPhase : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (b : ℕ → ℂ) (q : ℕ), 1 ≤ q →
    (∀ n, b (n + q) = b n) → ∀ (F : C(P.OrbitClosure, ℂ)) (N : ℕ → ℕ) (t : ℕ → ℝ),
    Tendsto N atTop atTop → Tendsto (fun j => |t j|) atTop atTop →
    Tendsto (fun j => |t j| / N j) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (y : P.OrbitClosure) (a c : ℕ), 1 ≤ a → c ≤ N j →
      ‖∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
          F (P.orbitShift^[D * n] y)‖ ≤ ε * N j

/-- Statement, proved (`heightProjectionJoint_of` in `HeightProjectionSplit.lean`). Paper, Lemma
d:height-projection ("The height and residue projection"), in the form used in the proof of
Proposition d:rational-pairing: for the joint limits of `(T^{Dn}y_j, S^n ḡ)` on windows of positive
lower relative length, either `𝓡B = 0` (the case `τ ≠ 0`), or, along a subsequence with twists
`t_j = o(N_j)` (the case `τ = 0`), the joint limit extends to a limit of the samples together with
height, residues and phase `Z = n^{it_j}`, invariant under the step with `Z` fixed, in which the
pullback of `𝓡B` lies in `Z𝓗`, the closed span of `Z φ(x) e(an/(q+1))` ("`𝓡B ∈ Z𝓗 (τ = 0)` […] These
conclusions persist after adjoining other stationary observables and after restriction to a
positive-length height interval"). -/
def HeightProjectionJoint : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ, BoundedSeq g →
    CoprimeMultiplicative g →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)),
      rationalProjection (koopman hS) (hB.toLp coord0) = 0 ∨
      ∃ (σ : ℕ → ℕ) (t : ℕ → ℝ) (ξ' : Measure (P.JointPoint × HRZ)), StrictMono σ ∧
        Tendsto (fun j => t j / d.N (σ j)) atTop (𝓝 0) ∧ IsHRZLimit d σ t ξ' ∧
        MeasurePreserving (hrzStep P D) ξ' ξ' ∧
        ∃ hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd),
          Lp.compMeasurePreservingₗᵢ ℂ _ hπ
              (rationalProjection (koopman hS) (hB.toLp coord0)) ∈
            (Submodule.span ℂ (hrzGenSet ξ')).topologicalClosure

end

end GelfondSarnak.Morphic
