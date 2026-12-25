import GelfondSarnak.Morphic.HRZExtension

/-!
# Lemma d:height-projection with the common extension

Paper, proof of Proposition d:rational-pairing, first sentences: "Pass to limiting interval
endpoints divided by `N_j` and to a common extension of the joint model and the model of
Lemma d:height-projection. […] If `τ ≠ 0`, Lemma d:height-projection gives `𝓡B = 0`."

`HeightProjectionJoint` (the input of `rationalPairing_of`) is proved here from
`TwistAlternative`, Lemma d:height-projection for the original bounded coordinate with its
persistence clause, by constructing the common extension (`exists_hrzLimit`) and proving its
invariance (`IsHRZLimit.measurePreserving_step`) and that it extends the given limit
(`IsHRZLimit.map_fst`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Statement, proved (`twistAlternative_of` in `TwistBranches.lean`). Paper, Lemma
d:height-projection ("The height and residue projection") for the coordinate `B` of the original
bounded weight `ḡ`, "including the prime-power reduction", with its persistence clause ("These
conclusions persist after adjoining other stationary observables and after restriction to a
positive-length height interval"): either `𝓡B = 0` (the case `τ ≠ 0`), or (the case `τ = 0`) there
are a subsequence `σ` and twists `t_j = o(N_j)` such that in every step-invariant joint limit
along any further subsequence of the samples with height `n/N_j`, residues `e(n/(q+1))` and phase
`Z = n^{it_j}`, the pullback of `𝓡B` lies in `Z𝓗`, the closed span of the generators
`Z φ(x) r_q^a`. -/
def TwistAlternative : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ, BoundedSeq g →
    CoprimeMultiplicative g →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)),
      rationalProjection (koopman hS) (hB.toLp coord0) = 0 ∨
      ∃ (σ : ℕ → ℕ) (t : ℕ → ℝ), StrictMono σ ∧
        Tendsto (fun j => t j / d.N (σ j)) atTop (𝓝 0) ∧
        ∀ (ψ : ℕ → ℕ) (ξ' : Measure (P.JointPoint × HRZ)), StrictMono ψ →
          IsHRZLimit d (σ ∘ ψ) (t ∘ ψ) ξ' → MeasurePreserving (hrzStep P D) ξ' ξ' →
          ∀ hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd),
            Lp.compMeasurePreservingₗᵢ ℂ _ hπ
                (rationalProjection (koopman hS) (hB.toLp coord0)) ∈
              (Submodule.span ℂ (hrzGenSet ξ')).topologicalClosure

/-- Paper, proof of Proposition d:rational-pairing, first step: the common extension exists,
is invariant when `τ = 0`, and extends the given limit; Lemma d:height-projection then gives the
input `HeightProjectionJoint` of `rationalPairing_of`. -/
theorem heightProjectionJoint_of (h : TwistAlternative) : HeightProjectionJoint := by
  intro P D hD g hgb hmult d base hst hpt hwt ξ hξ hS hB
  rcases h P D hD g hgb hmult d base hst hpt hwt ξ hξ hS hB with h0 | ⟨σ, t, hσ, htN, hmem⟩
  · exact Or.inl h0
  obtain ⟨ψ, hψ, ξ', hlim⟩ := exists_hrzLimit hst hpt hσ t
  have hσψ : StrictMono (σ ∘ ψ) := hσ.comp hψ
  have htN' : Tendsto (fun j => (t ∘ ψ) j / d.N ((σ ∘ ψ) j)) atTop (𝓝 0) :=
    htN.comp hψ.tendsto_atTop
  have hstep := hlim.measurePreserving_step hst hpt hσψ htN'
  have hmap := hlim.map_fst hσψ hξ
  have p1 : MeasurePreserving Prod.fst ξ' ξ := ⟨measurable_fst, hmap⟩
  have hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd) :=
    (measurePreserving_snd_map ξ).comp p1
  exact Or.inr ⟨σ ∘ ψ, t ∘ ψ, ξ', hσψ, htN', hlim, hstep, hπ, hmem ψ ξ' hψ hlim hstep hπ⟩

end

end GelfondSarnak.Morphic
