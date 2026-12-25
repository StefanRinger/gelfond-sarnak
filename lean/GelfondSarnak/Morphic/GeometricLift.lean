import GelfondSarnak.Morphic.GeometricMean
import GelfondSarnak.Morphic.JoiningLift

/-!
# The case `ρ ≥ 1` on the decorated system

Paper, subsection d:returns, "From configurations to invariant pairings": the bound
(d:geometric-pair-bound) is proved for invariant pairings on the decorated system `X` and
cylinders of `X`, "For every ergodic invariant probability `ν` of the decorated morphic system"
(Theorem d:same-component).

* `GeometricMeanBoundDecorated`: the pointwise bound for the limiting means `Z(x,y)` on `X × X`
  (proved in `GeometricPairCore.lean`);
* `geometricPairBound_of_decorated : GeometricMeanBoundDecorated → GeometricPairBound`:
  a dominated invariant pairing `τ` on `X_w × X_w` lifts to one on `X × X`
  (`exists_lift_joining`), cylinders of `X_w` pull back to cylinders of `X` under the
  letterwise factor map, the Lebesgue decomposition pulls back along the Koopman intertwiner
  (d:spectral-transport, `HasACSpectrum.of_intertwine`), and the pointwise bound integrates
  (`pair_bound_of_ae_avg`).
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate Topology
open scoped ENNReal

namespace GelfondSarnak.Morphic

noncomputable section

/-- Statement, proved (`geometricMeanBoundDecorated_of`). Paper, subsection d:returns, proof of
(d:geometric-pair-bound), pointwise form
on the decorated system: for an ergodic `ν` on the decorated system `X` with dominant growing
letter `a₀` and some root of the return-length recurrence other than the Perron value of modulus
`ρ ≥ 1`, and `1 ≤ p < q`, there is a constant `C` (in the paper `(δℓ₋)⁻¹`) such that for every
`T^{Dp} × T^{Dq}`-invariant probability `τ` on `X × X` with marginals `≤ Kν`, all cylinder
functions `F, G` of `X` and the Lebesgue decomposition `F = F_ac + F_s`, `τ`-almost every pair
`(x, y)` satisfies `limsup_N |N⁻¹ ∑_{n<N} F(T^{Dpn}x) conj G(T^{Dqn}y)| ≤ C ‖F_s‖₂ ‖G‖₂` (the
limiting mean `Z(x,y)` of the paper). In the paper: a violating pair in `E_{m,γ}²` at infinitely
many levels by (d:centre-bound), long-interval means, Proposition d:translation-configurations
(d:prefix-graphs, d:local-modulus, d:neutral-diameters, d:neutral-multidepth), windows,
(d:reindexed-pair), (d:positive-eq), spectral splitting and the Riemann–Lebesgue lemma. -/
def GeometricMeanBoundDecorated : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν),
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    (∃ Λ : ℝ, D.ComponentPerron a₀ Λ ∧ ∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∃ C : ℝ, ∀ (τ : Measure (D.OrbitClosure × D.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (D.orbitShift^[Dm * p]) (D.orbitShift^[Dm * q])) τ τ →
      ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • ν → τ.map Prod.snd ≤ K • ν →
      ∀ F G : D.OrbitClosure → ℂ, D.IsCylFun F → D.IsCylFun G →
      ∀ (hF : MemLp F 2 ν) (hG : MemLp G 2 ν) (a s : Lp ℂ 2 ν), hF.toLp F = a + s →
        HasACSpectrum (koopman hν.toMeasurePreserving) a →
        HasSingularSpectrum (koopman hν.toMeasurePreserving) s →
        ∀ᵐ z ∂τ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            F (D.orbitShift^[Dm * p * n] z.1) * conj (G (D.orbitShift^[Dm * q * n] z.2))‖ ≤
          C * ‖s‖ * ‖hG.toLp G‖ + ε

/-- Cylinder functions pull back to cylinder functions under a letterwise factor map. -/
theorem isCylFun_comp {P D : MorphicPresentation} {π : D.OrbitClosure → P.OrbitClosure}
    {φ : ℂ → ℂ} (hπφ : ∀ (x : D.OrbitClosure) (n : ℕ), (π x).1 n = φ (x.1 n))
    {F : P.OrbitClosure → ℂ} (hF : P.IsCylFun F) : D.IsCylFun (F ∘ π) := by
  obtain ⟨k, hk⟩ := hF
  refine ⟨k, fun x y hxy => ?_⟩
  exact hk (π x) (π y) fun i hi => by rw [hπφ, hπφ, hxy i hi]

/-- `GeometricPairBound`, proved from its pointwise form on the decorated system. -/
theorem geometricPairBound_of_decorated (h : GeometricMeanBoundDecorated) :
    GeometricPairBound := by
  intro P μ _ hμ D π hD hπc hπs hπT φ hπφ ν hν hνerg hνμ a₀ hgr hmass hpred hroot Dm hDm p q hp
    hpq
  have := hν
  obtain ⟨C, hC⟩ := h D hD ν hνerg a₀ hgr hmass hpred hroot Dm hDm p q hp hpq
  refine ⟨C, fun τ _ hτ K hK h1 h2 F G hFc hGc hF hG a s hdec ha hs => ?_⟩
  have hπm : Measurable π := hπc.measurable
  have hππ : Measurable (Prod.map π π) := hπm.prodMap hπm
  have hπmp : MeasurePreserving π ν μ := ⟨hπm, hνμ⟩
  rw [← hνμ] at h1 h2
  obtain ⟨τ', hτ'p, hτ', h1', h2', hproj⟩ :=
    exists_lift_joining π hπc hπT ν hνerg.toMeasurePreserving (Dm * p) (Dm * q) τ hτ hK h1 h2
  have := hτ'p
  set W : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ π hπmp with hW
  have hWU : ∀ v, W (koopman hμ.toMeasurePreserving v) =
      koopman hνerg.toMeasurePreserving (W v) := fun v =>
    compMeasurePreserving_koopman hπmp hμ.toMeasurePreserving hνerg.toMeasurePreserving hπT v
  have hF' : MemLp (F ∘ π) 2 ν := hF.comp_measurePreserving hπmp
  have hG' : MemLp (G ∘ π) 2 ν := hG.comp_measurePreserving hπmp
  have eF : hF'.toLp (F ∘ π) = W (hF.toLp F) := rfl
  have eG : hG'.toLp (G ∘ π) = W (hG.toLp G) := rfl
  have hdec' : hF'.toLp (F ∘ π) = W a + W s := by rw [eF, hdec, map_add]
  have hae := hC τ' hτ' K hK h1' h2' (F ∘ π) (G ∘ π) (isCylFun_comp hπφ hFc)
    (isCylFun_comp hπφ hGc) hF' hG' (W a) (W s) hdec' (ha.of_intertwine W hWU)
    (hs.of_intertwine W hWU)
  rw [eG, LinearIsometry.norm_map, LinearIsometry.norm_map] at hae
  have hb := pair_bound_of_ae_avg τ' hτ' ⟨F ∘ π, (isCylFun_comp hπφ hFc).continuous⟩
    ⟨G ∘ π, (isCylFun_comp hπφ hGc).continuous⟩ _ hae
  have hcont : Continuous fun w : P.OrbitClosure × P.OrbitClosure => F w.1 * conj (G w.2) :=
    (hFc.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (hGc.continuous.comp continuous_snd))
  rw [← hproj, integral_map hππ.aemeasurable hcont.aestronglyMeasurable]
  exact hb

end

end GelfondSarnak.Morphic
