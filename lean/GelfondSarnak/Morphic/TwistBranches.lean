import GelfondSarnak.Morphic.HeightProjectionSplit
import GelfondSarnak.Morphic.CommonModelAssembly
import GelfondSarnak.Morphic.WeightCaps

/-!
# Lemma d:height-projection: choice of the twist and the two cases

Paper, proof of Theorem d:weight-spectrum, "A common model and removal of a moving twist":
"After a subsequence, either there are a fixed character `χ`, a fixed `C₁`, and `|t_j| ≤ C₁N_j`
for which `𝔻_{N_j}(u_j, χn^{it_j})` stays bounded, or the corresponding infimum tends to infinity
[…]; in the latter case set `t_j = 0`. Arrange `t_j/N_j → τ`", applied to the prime-power reduced
weight `u' = ḡ/∏_{p∣n}c_p` ("For a general bound `C ≥ 1` …"), and Lemma d:height-projection in
its two cases `τ ≠ 0` and `τ = 0`.

`TwistAlternative` is proved from the choice of twists `TwistChoice` (proved from MRT Lemma C.1)
and the two cases, `TwistNonzero` and `TwistZero`. The degenerate case `g(1) = 0`
(then `g = 0` on positive integers and `B = 0`) is treated directly.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {P : MorphicPresentation}

/-- The twist data of the proof of d:weight-spectrum for the prime-power reduced weight `ḡ'`
along a subsequence `σ`: `t_j/N_{σ(j)} → τ` and equation (d:unique-twist). -/
def IsTwistData (d : EmpiricalData P) (g : ℕ → ℂ) (σ : ℕ → ℕ) (t : ℕ → ℝ) (τ : ℝ) : Prop :=
  StrictMono σ ∧ Tendsto (fun j => t j / d.N (σ j)) atTop (𝓝 τ) ∧
    UniqueTwist (fun j => d.N (σ j))
      (fun j => aArr (reducedWeight (fun n => conj (g n))) (t j))

/-- Statement, proved (`twistNonzero_of` in `TwistNonzeroProof.lean`) from Herglotz–Bochner,
Fejér–Riesz domination and `ProjectedFlatnessModel`. Paper, Lemma d:height-projection, case `τ ≠ 0`:
"`𝓡B = 0 (τ ≠ 0)`". Proof of the paper: "The twist restoration above shows that `ZA°` and, if
`τ ≠ 0`, also `Z𝓡A` are absolutely continuous", with the prime-power reduction ("The periodic
multipliers in the bounded reduction commute with `𝓡` and preserve `𝓗`") and the restriction to the
height interval of the windows. -/
def TwistNonzero : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ, BoundedSeq g →
    CoprimeMultiplicative g → g 1 = 1 →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)) (σ : ℕ → ℕ) (t : ℕ → ℝ) (τ : ℝ),
      IsTwistData d g σ t τ → τ ≠ 0 → rationalProjection (koopman hS) (hB.toLp coord0) = 0

/-- Statement, proved (`twistZero_of` in `TwistZeroSplit.lean`) from `ExtensionShortHeight`.
Paper, Lemma d:height-projection, case `τ = 0`: "`𝓡B ∈ Z𝓗 (τ = 0)`", with the
persistence clause, in every step-invariant extension with height, residues and phase along
further subsequences. Proof of the paper: the second assertion of Lemma d:short-projected for
`b(n) = e(−an/q)`, the mean ergodic theorem, multiplication by `e(an/q)`, "If `τ = 0`, `Z` is
invariant and `𝓡(ZA) = Z𝓡A`", the prime-power reduction, and "the strong-limit description of
`𝓡` commutes with pullback to an extension and with restriction to an invariant subset of
positive measure". -/
def TwistZero : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ, BoundedSeq g →
    CoprimeMultiplicative g → g 1 = 1 →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)) (σ : ℕ → ℕ) (t : ℕ → ℝ),
      IsTwistData d g σ t 0 →
      ∀ (ψ : ℕ → ℕ) (ξ' : Measure (P.JointPoint × HRZ)), StrictMono ψ →
        IsHRZLimit d (σ ∘ ψ) (t ∘ ψ) ξ' → MeasurePreserving (hrzStep P D) ξ' ξ' →
        ∀ hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd),
          Lp.compMeasurePreservingₗᵢ ℂ _ hπ
              (rationalProjection (koopman hS) (hB.toLp coord0)) ∈
            (Submodule.span ℂ (hrzGenSet ξ')).topologicalClosure

theorem weightPoint_mem_weightBall_zero {b : ℕ → ℂ} (hb : ∀ n, 0 < n → b n = 0) (n : ℕ) :
    weightPoint b n ∈ weightBall 0 := by
  intro k
  simp only [weightPoint, extendByZero]
  split_ifs with h
  · rw [hb _ (by omega)]; simp
  · simp

/-- The degenerate case `g(1) = 0`: then `g` vanishes on the positive integers and `B = 0`. -/
theorem rationalProjection_eq_zero_of_one {g : ℕ → ℂ} (hmult : CoprimeMultiplicative g)
    (hg1 : g 1 = 0) {d : EmpiricalData P} (hst : d.Standing) (hwt : ∀ j n, d.weight j n = conj (g n))
    {ξ : Measure P.JointPoint} (hξ : IsJointLimit d ξ)
    (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
    (hB : MemLp coord0 2 (ξ.map Prod.snd)) :
    rationalProjection (koopman hS) (hB.toLp coord0) = 0 := by
  haveI := hξ.1
  have hne : ∀ᶠ j in atTop, (d.window j).Nonempty := by
    obtain ⟨c, hc, hwin⟩ := hst.window_large
    filter_upwards [hwin, hst.tendsto_N.eventually (eventually_ge_atTop 1)] with j hj hN
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (d.window j).card :=
      lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hN)) hj
    exact_mod_cast this
  have hF : IsClosed (Prod.snd ⁻¹' weightBall 0 : Set P.JointPoint) :=
    (isClosed_weightBall _).preimage continuous_snd
  have h1 := hξ.measure_closed_eq_one hF (fun j n _ => weightPoint_mem_weightBall_zero
    (fun m hm => by rw [hwt, hmult.eq_zero_of_one hg1 hm, map_zero]) n) hne
  have hae : ∀ᵐ y ∂(ξ.map Prod.snd), y ∈ weightBall 0 := by
    refine (ae_map_iff (p := fun y => y ∈ weightBall 0) measurable_snd.aemeasurable
      (isClosed_weightBall _).measurableSet).mpr ?_
    rw [ae_iff]
    have : ξ (Prod.snd ⁻¹' weightBall 0)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hF.measurableSet]; exact h1
    exact this
  have h0 : hB.toLp coord0 = 0 := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp hB, Lp.coeFn_zero ℂ 2 (ξ.map Prod.snd), hae] with y e1 e2 e3
    rw [e1, e2]
    have := e3 0
    simpa [coord0] using this
  rw [h0, map_zero]

/-- Paper, Lemma d:height-projection, from the choice of twists (proved from MRT Lemma C.1)
applied to the prime-power reduced weight, and its two cases. -/
theorem twistAlternative_of (hTC : TwistChoice) (hN : TwistNonzero) (hZ : TwistZero) :
    TwistAlternative := by
  intro P D hD g hgb hmult d base hst hpt hwt ξ hξ hS hB
  rcases hmult.map_one_eq with h0 | h1
  · exact Or.inl (rationalProjection_eq_zero_of_one hmult h0 hst hwt hξ hS hB)
  obtain ⟨Cg, hCg⟩ := hgb
  set u : ℕ → ℂ := fun n => conj (g n) with hu
  have humult : CoprimeMultiplicative u := fun m n hm hn hmn => by
    simp only [hu]; rw [hmult m n hm hn hmn, map_mul]
  have hub : ∀ n, ‖u n‖ ≤ Cg := fun n => by simp only [hu, Complex.norm_conj]; exact hCg n
  have hu1 : reducedWeight u 1 = 1 := by
    simp [reducedWeight, hu, h1]
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp (hst.tendsto_N.eventually_ge_atTop 1)
  obtain ⟨φ, hφ, t, τ, htτ, hUT⟩ := hTC (fun j => d.N (j + j₀)) (fun _ => reducedWeight u)
    (hst.tendsto_N.comp (tendsto_add_atTop_nat j₀)) (fun j => hj₀ _ (by omega))
    (fun _ n => norm_reducedWeight_le_one humult hub n)
    (fun _ => coprimeMultiplicative_reducedWeight humult) (fun _ => hu1)
  set σ : ℕ → ℕ := fun j => φ j + j₀ with hσ
  have hσm : StrictMono σ := fun a b hab => by simpa [hσ] using hφ hab
  have hdata : IsTwistData d g σ t τ := ⟨hσm, htτ, hUT⟩
  by_cases hτ : τ = 0
  · subst hτ
    exact Or.inr ⟨σ, t, hσm, htτ, fun ψ ξ' hψ hlim hstep hπ =>
      hZ P D hD g ⟨Cg, hCg⟩ hmult h1 d base hst hpt hwt ξ hξ hS hB σ t hdata ψ ξ' hψ hlim hstep
        hπ⟩
  · exact Or.inl (hN P D hD g ⟨Cg, hCg⟩ hmult h1 d base hst hpt hwt ξ hξ hS hB σ t τ hdata hτ)

end

end GelfondSarnak.Morphic
