import GelfondSarnak.Morphic.ExpPhaseEdges

/-!
# Lemma `d:exponential-phase`

Paper, Appendix E, Lemma `d:exponential-phase`: for each exponential letter `a`, if
`L_j(a)/s → ∞`, its complete word has phase sum `o(L_j(a))`, uniformly in admissible
placements.

Assembly: with `K` from `discard_small` and `R` from `retained_phase` (for `η/2`), put
`T = KRs`. A complete word of length in `[Rs, T]` is itself retained; a longer one is split
(`split_phase`), at relative cost `∑_i ψ_T(i) ≤ η/2` for large `T`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- Paper, Appendix E, Lemma `d:exponential-phase`, proved from the positive Perron input
(`MorphicInputs.PerronPositive`, through the growth types `exists_growthLim`).
Statement, proved. -/
theorem exponentialPhase_of (hPF : MorphicInputs.PerronPositive) : ExponentialPhase := by
  intro P hne hcl hob a ha δ hδ _hδ1 N t hNt η hη
  obtain ⟨K, hK1, hsmall⟩ := MorphicPresentation.discard_small hPF hne hcl
  obtain ⟨R, hR0, hret⟩ := MorphicPresentation.retained_phase hPF hne hcl hob hδ hNt
    (η := η / 2) (by positivity)
  refine ⟨R, ?_⟩
  have hK0 : 0 < K := by linarith
  have hT : Tendsto (fun j => K * R * ((N j : ℝ) / |t j|)) atTop atTop :=
    hNt.tendsto_s.const_mul_atTop (by positivity)
  filter_upwards [hret R le_rfl K hK1, hT.eventually (hsmall (η / 2) (by positivity)),
    hT.eventually_ge_atTop (∑ c, (P.tileLength 0 c : ℝ))] with j hretj hsmj hT0j k hk
  set s : ℝ := (N j : ℝ) / |t j| with hs
  set T : ℝ := K * R * s with hTdef
  have hT0 : ∀ c, (P.tileLength 0 c : ℝ) ≤ T := fun c =>
    (Finset.single_le_sum (f := fun c => (P.tileLength 0 c : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ c)).trans hT0j
  have hTK : T / K = R * s := by rw [hTdef]; field_simp
  by_cases hlong : (P.tileLength k a : ℝ) ≤ T
  · refine (hretj a ha k hk hlong).mono ?_
    have : (0 : ℝ) ≤ P.tileLength k a := Nat.cast_nonneg _
    nlinarith
  · push Not at hlong
    have hsplit := MorphicPresentation.split_phase (t := t j) (δ := δ) (N := (N j : ℝ)) (K := K)
      hob (η := η / 2) (by positivity) hT0
      (fun i c hc h1 h2 => hretj c hc i (by rw [← hTK]; exact h1) h2) k a ha hlong
    refine hsplit.mono ?_
    have h1 := hsmj k
    have : (0 : ℝ) ≤ P.tileLength k a := Nat.cast_nonneg _
    nlinarith

end

end GelfondSarnak.Morphic
