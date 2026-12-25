import GelfondSarnak.Morphic.FlatnessDivergent

/-!
# Reduction of d:projected-flatness to convergent defect sums

Paper, proof of Proposition d:projected-flatness: "If `∑_p (1 − |a(p)|)/p = ∞`, then `A = 0`
almost surely. [...] We may therefore assume that the defect sum converges." The arithmetic part
of the proof (OAI Lemma 11.2) is applied "to the pointwise limits `ā, a`".

`projectedFlatnessAtHeight_of` derives `ProjectedFlatnessAtHeight` from
`ProjectedFlatnessConvergent`, which has in addition pointwise limits `a(n) = lim_j a_j(n)`
with convergent defect sum: a subsequence makes the arrays converge pointwise (Tychonoff), the
limit `ξ` stays a limit along the subsequence, and if the defect sum diverges the coordinate
`A` vanishes almost surely (`ae_modelA_eq_zero_of_not_summable`), hence so does `A° = A − 𝓡A`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

/-- Statement, proved (`projectedFlatnessConvergent_of` in `FlatnessAssembly.lean`) from OAI
Proposition 10.1 (`MorphicInputs.OAIDivisorGraphEstimate`), Lemma 11.2
(`MorphicInputs.OAIDivisorIntervalMass`), (d:raw-lower) (`RawLowerBound`, proved:
`rawLowerBound_holds` in `RawLowerProof.lean`) and the centering estimate
`CenteringNegligible` (proved: `centeringNegligible_of` in `CenteringAssembly.lean`, from
OAI Lemma 12.3 with (12.10), `MorphicInputs.HerglotzIsometry` and `ShortArcsCutoff`, d:short-arcs
for the cutoff coordinates). Paper: d:projected-flatness in the paper's form
(`ProjectedFlatnessAtHeight`) under the additional standing assumption of the proof, "We may
therefore assume that the defect sum converges": the arrays `a_j(n)` converge pointwise to `a(n)`
and `∑_p (1 − |a(p)|)/p < ∞`. -/
def ProjectedFlatnessConvergent : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∀ c : ℝ, 0 < c → ∀ ξ : Measure ModelPt,
      IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξ →
      ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ), ∀ k : ℕ, 1 ≤ k →
        ∫ ω, conj ((hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA)) ω) *
          (hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA))
            (modelShift^[k] ω) ∂ξ = 0

/-- Pointwise convergence of the arrays along a subsequence (Tychonoff). -/
theorem exists_subseq_pointwise (b : ℕ → ℕ → ℂ) (hb : ∀ j n, ‖b j n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → ℂ), StrictMono φ ∧ ∀ n, Tendsto (fun j => b (φ j) n) atTop (𝓝 (a n)) := by
  set K : Set (ℕ → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1 with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ j, b j ∈ K := fun j n _ => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hb j n
  obtain ⟨a, _, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  exact ⟨φ, a, hφ, fun n => (continuous_apply n).continuousAt.tendsto.comp hlim⟩

theorem IsPointLimit.comp_subseq_model {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {M : ℕ → ℕ} {ξ : Measure ModelPt} (h : IsPointLimit M (modelPoint N u t) ξ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsPointLimit (fun j => M (φ j))
      (modelPoint (fun j => N (φ j)) (fun j => u (φ j)) (fun j => t (φ j))) ξ :=
  ⟨h.1, fun f => (h.2 f).comp hφ.tendsto_atTop⟩

/-- Statement, proved from `ProjectedFlatnessConvergent`: Proposition d:projected-flatness in
the paper's form. -/
theorem projectedFlatnessAtHeight_of (h : ProjectedFlatnessConvergent) :
    ProjectedFlatnessAtHeight := by
  intro N u t τ hN hN1 hu hmult hu1 ht hU c hc ξ hξ hS hA k hk
  obtain ⟨φ, a, hφ, ha⟩ := exists_subseq_pointwise (fun j => aArr (u j) (t j))
    (fun j n => norm_aArr_le (hu j) (t j) n)
  have hξφ := hξ.comp_subseq_model hφ
  by_cases hs : Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ))
  · exact h (fun j => N (φ j)) (fun j => u (φ j)) (fun j => t (φ j)) τ
      (hN.comp hφ.tendsto_atTop) (fun j => hN1 _) (fun j n => hu _ n) (fun j => hmult _)
      (fun j => hu1 _) (ht.comp hφ.tendsto_atTop) (hU.comp hφ) a ha hs c hc ξ hξφ hS hA k hk
  · -- the coordinate vanishes
    have hM : Tendsto (fun j => ⌊c * N (φ j)⌋₊) atTop atTop := by
      have h1 : Tendsto (fun j => c * (N (φ j) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)).const_mul_atTop hc
      exact tendsto_nat_floor_atTop.comp h1
    have h0 := ae_modelA_eq_zero_of_not_summable hM hξφ (fun j n => hu _ n)
      (fun j => hmult _) ha hs
    have hA0 : hA.toLp modelA = 0 := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp hA, Lp.coeFn_zero ℂ 2 ξ, h0] with ω h1 h2 h3
      rw [h1, h2, h3]
      rfl
    have hdiff : hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA) = 0 := by
      rw [hA0, map_zero, sub_zero]
    rw [hdiff]
    have hz : ((0 : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] 0 := Lp.coeFn_zero ℂ 2 ξ
    have hzk : ((0 : Lp ℂ 2 ξ) : ModelPt → ℂ) ∘ modelShift^[k] =ᵐ[ξ]
        (0 : ModelPt → ℂ) ∘ modelShift^[k] :=
      hz.comp_tendsto (hS.iterate k).quasiMeasurePreserving.tendsto_ae
    have : (fun ω => conj (((0 : Lp ℂ 2 ξ) : ModelPt → ℂ) ω) *
        ((0 : Lp ℂ 2 ξ) : ModelPt → ℂ) (modelShift^[k] ω)) =ᵐ[ξ] 0 := by
      filter_upwards [hz, hzk] with ω h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, h2]
      simp
    rw [integral_congr_ae this]
    simp

end

end GelfondSarnak.Morphic
