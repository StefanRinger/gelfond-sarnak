import GelfondSarnak.Morphic.PairIntegral
import GelfondSarnak.Morphic.ReturnSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The case `ρ ≥ 1`: from the geometric pair bound to vanishing pairings

Paper, subsection d:returns, "From configurations to invariant pairings": "For `ρ ≥ 1` we
prove, for all cylinders `F, G`, (d:geometric-pair-bound)
`|∫ F(x) conj G(y) dτ| ≤ (δℓ_-)⁻¹ ‖F_s‖₂ ‖G‖₂` … Marginal domination makes the pairing
continuous in `L²(ν)`. Approximate by cylinders and insert `F_ac`; this proves
Theorem d:same-component when `ρ ≥ 1`, in fact for all positive integers `p < q` in that case."

* `GeometricPairBound`: (d:geometric-pair-bound) for cylinder functions (proved in
  `GeometricMean.lean` from its pointwise form).
* `returnGeometricCase_of : LebesgueSpectralDecomposition → GeometricPairBound →
  ReturnGeometricCase`: cylinder functions form a point-separating star subalgebra of
  `C(X_w, ℂ)`, dense by Stone–Weierstrass; `‖F_s‖₂` is the distance of `F` to the absolutely
  continuous vectors; the closed-set argument of `acPairsVanish_of_avg_bound`.
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate Polynomial
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- Cylinder functions on the orbit closure: functions of the first `k` coordinates. -/
def IsCylFun (F : P.OrbitClosure → ℂ) : Prop :=
  ∃ k : ℕ, ∀ x y : P.OrbitClosure, (∀ i < k, x.1 i = y.1 i) → F x = F y

/-- The continuous cylinder functions as a star subalgebra. -/
def cylAlg : StarSubalgebra ℂ C(P.OrbitClosure, ℂ) where
  carrier := {F | P.IsCylFun ⇑F}
  mul_mem' := by
    rintro F G ⟨k, hk⟩ ⟨k', hk'⟩
    refine ⟨max k k', fun x y hxy => ?_⟩
    simp only [ContinuousMap.mul_apply]
    rw [hk x y (fun i hi => hxy i (lt_max_of_lt_left hi)),
      hk' x y (fun i hi => hxy i (lt_max_of_lt_right hi))]
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨k, hk⟩ ⟨k', hk'⟩
    refine ⟨max k k', fun x y hxy => ?_⟩
    simp only [ContinuousMap.add_apply]
    rw [hk x y (fun i hi => hxy i (lt_max_of_lt_left hi)),
      hk' x y (fun i hi => hxy i (lt_max_of_lt_right hi))]
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  algebraMap_mem' := fun _ => ⟨0, fun _ _ _ => rfl⟩
  star_mem' := by
    rintro F ⟨k, hk⟩
    refine ⟨k, fun x y hxy => ?_⟩
    simp only [ContinuousMap.star_apply]
    rw [hk x y hxy]

theorem cylAlg_separatesPoints : P.cylAlg.SeparatesPoints := by
  intro x y hxy
  have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let e : C(P.OrbitClosure, ℂ) :=
    ⟨fun z => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  have he : e ∈ P.cylAlg := ⟨i + 1, fun a b hab => hab i (Nat.lt_succ_self i)⟩
  exact ⟨⇑e, ⟨e, he, rfl⟩, hi⟩

theorem dense_cylAlg : Dense (P.cylAlg : Set C(P.OrbitClosure, ℂ)) := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    P.cylAlg P.cylAlg_separatesPoints
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, h,
    StarSubalgebra.coe_top]

end MorphicPresentation

/-- `‖s‖` is the distance to the absolutely continuous vectors when `v = a + s` is a Lebesgue
decomposition. -/
theorem norm_le_acDist_of_decomp (hS2 : MorphicInputs.LebesgueSpectralDecomposition)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →ₗᵢ[ℂ] H) {v a s : H} (hv : v = a + s) (ha : HasACSpectrum U a)
    (hs : HasSingularSpectrum U s) : ‖s‖ ≤ acDist U v := by
  rw [acDist, Metric.le_infDist ⟨a, ha⟩]
  intro w hw
  have h0 : ⟪a - w, s⟫_ℂ = 0 := by
    rw [inner_sub_left, (hS2 H U).2 a s ha hs, (hS2 H U).2 w s hw hs, sub_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a - w) s h0
  rw [dist_eq_norm, hv, show a + s - w = (a - w) + s by abel]
  nlinarith [norm_nonneg (a - w), norm_nonneg s, norm_nonneg ((a - w) + s)]

/-- The closed-set argument: a pair bound in terms of the distance to the absolutely
continuous vectors on a dense set of continuous observables kills absolutely continuous
observables in every dominated invariant joining. -/
theorem acPairsVanish_of_dense_bound {P : MorphicPresentation} {ν : Measure P.OrbitClosure}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving P.orbitShift ν ν) {a b : ℕ}
    (S : Set C(P.OrbitClosure, ℂ)) (hS : Dense S) {c : ℝ}
    (h : ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ →
      ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • ν → τ.map Prod.snd ≤ K • ν →
      ∀ F₀ ∈ S, ∀ G₀ ∈ S, ‖∫ z, F₀ z.1 * conj (G₀ z.2) ∂τ‖ ≤
        c * acDist (koopman hν) (ContinuousMap.toLp 2 ν ℂ F₀) *
          ‖ContinuousMap.toLp 2 ν ℂ G₀‖) :
    ACPairsVanish P ν hν a b := by
  intro τ _ hτ K hK h1 h2 F G hF hG hFac
  have hfst : MeasurePreserving Prod.fst τ (τ.map Prod.fst) := measurable_fst.measurePreserving τ
  have hsnd : MeasurePreserving Prod.snd τ (τ.map Prod.snd) := measurable_snd.measurePreserving τ
  set Ψ₁ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 τ :=
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst hfst).toContinuousLinearMap.comp (lpRestrict hK h1)
  set Ψ₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 τ :=
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.snd hsnd).toContinuousLinearMap.comp (lpRestrict hK h2)
  have hΨ₁ : ∀ f : Lp ℂ 2 ν, (Ψ₁ f : _ → ℂ) =ᵐ[τ] fun z => (f : _ → ℂ) z.1 := by
    intro f
    have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h1 f) hfst
    have e2 := (lpRestrict_ae hK h1 f).comp_tendsto hfst.quasiMeasurePreserving.tendsto_ae
    exact e1.trans e2
  have hΨ₂ : ∀ f : Lp ℂ 2 ν, (Ψ₂ f : _ → ℂ) =ᵐ[τ] fun z => (f : _ → ℂ) z.2 := by
    intro f
    have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h2 f) hsnd
    have e2 := (lpRestrict_ae hK h2 f).comp_tendsto hsnd.quasiMeasurePreserving.tendsto_ae
    exact e1.trans e2
  set Φ : Lp ℂ 2 ν × Lp ℂ 2 ν → ℂ := fun p => ⟪Ψ₂ p.2, Ψ₁ p.1⟫_ℂ with hΦdef
  have hΦint : ∀ (F' G' : P.OrbitClosure → ℂ) (f g : Lp ℂ 2 ν), (f : _ → ℂ) =ᵐ[ν] F' →
      (g : _ → ℂ) =ᵐ[ν] G' → Φ (f, g) = ∫ z, F' z.1 * conj (G' z.2) ∂τ := by
    intro F' G' f g hf hg
    simp only [hΦdef]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΨ₁ f, hΨ₂ g, ae_fst_of_le h1 hf, ae_snd_of_le h2 hg] with z e1 e2 e3 e4
    rw [e1, e2, e3, e4, RCLike.inner_apply, mul_comm]
  set Tset : Set (Lp ℂ 2 ν × Lp ℂ 2 ν) :=
    {p | ‖Φ p‖ ≤ c * acDist (koopman hν) p.1 * ‖p.2‖} with hTdef
  have hΦc : Continuous Φ :=
    continuous_inner.comp ((Ψ₂.continuous.comp continuous_snd).prodMk
      (Ψ₁.continuous.comp continuous_fst))
  have hTclosed : IsClosed Tset :=
    isClosed_le hΦc.norm (((continuous_const.mul
      ((Metric.continuous_infDist_pt _).comp continuous_fst)).mul
      (continuous_norm.comp continuous_snd)))
  set img : Set (Lp ℂ 2 ν) := (fun F₀ : C(P.OrbitClosure, ℂ) => ContinuousMap.toLp 2 ν ℂ F₀) '' S
    with himg
  have hd1 : Dense img :=
    (ContinuousMap.toLp_denseRange ℂ ν ℂ (show (2 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top)).dense_image
      (ContinuousMap.toLp 2 ν ℂ).continuous hS
  have hsub : img ×ˢ img ⊆ Tset := by
    rintro ⟨_, _⟩ ⟨⟨F₀, hF₀, rfl⟩, ⟨G₀, hG₀, rfl⟩⟩
    simp only [hTdef, Set.mem_ofPred_eq]
    rw [hΦint F₀ G₀ _ _ (ContinuousMap.coeFn_toLp ν F₀) (ContinuousMap.coeFn_toLp ν G₀)]
    exact h τ hτ K hK h1 h2 F₀ hF₀ G₀ hG₀
  have hall : Tset = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (hd1.prod hd1).closure_eq]
    exact hTclosed.closure_subset_iff.mpr hsub
  have hmem : (hF.toLp F, hG.toLp G) ∈ Tset := hall ▸ Set.mem_univ _
  simp only [hTdef, Set.mem_ofPred_eq, acDist_eq_zero_of_hasACSpectrum hFac, mul_zero,
    zero_mul] at hmem
  rw [← hΦint F G (hF.toLp F) (hG.toLp G) (MemLp.coeFn_toLp hF) (MemLp.coeFn_toLp hG)]
  exact norm_le_zero_iff.mp hmem

/-- Statement, proved by `geometricPairBound_of_decorated` (`GeometricLift.lean`) from its
pointwise form on the decorated system, `GeometricMeanBoundDecorated`. Paper, subsection
d:returns, "From configurations to invariant pairings", display (d:geometric-pair-bound): with the
standing data of `ReturnGeometricCase` (some root of the return-length recurrence other than the
Perron value has modulus `ρ ≥ 1`), for `1 ≤ p < q` there is a constant (in the paper `(δℓ₋)⁻¹`,
`δ = r₋ / (24Dq)`) such that every dominated `T^{Dp} × T^{Dq}`-invariant probability satisfies, for
all cylinder functions `F, G` and the Lebesgue decomposition `F = F_ac + F_s` of `F` for the Koopman
operator, `|∫ F(x) conj G(y) dτ| ≤ C ‖F_s‖₂ ‖G‖₂`. In the paper it is proved from Proposition
d:translation-configurations (d:prefix-graphs, d:local-modulus, d:neutral-diameters,
d:neutral-multidepth), the ergodic theorem for `τ`, (d:centre-bound), (d:positive-eq) and the
Riemann–Lebesgue lemma. -/
def GeometricPairBound : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ]
    (hμ : Ergodic P.orbitShift μ) (D : MorphicPresentation) (π : D.OrbitClosure → P.OrbitClosure),
    D.Decorated → Continuous π → Function.Surjective π →
    (∀ x, π (D.orbitShift x) = P.orbitShift (π x)) →
    ∀ φ : ℂ → ℂ, (∀ (x : D.OrbitClosure) (n : ℕ), (π x).1 n = φ (x.1 n)) →
    ∀ ν : Measure D.OrbitClosure, IsProbabilityMeasure ν → Ergodic D.orbitShift ν →
    ν.map π = μ →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    (∃ Λ : ℝ, D.ComponentPerron a₀ Λ ∧ ∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∃ C : ℝ, ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[Dm * p]) (P.orbitShift^[Dm * q])) τ τ →
      ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • μ → τ.map Prod.snd ≤ K • μ →
      ∀ F G : P.OrbitClosure → ℂ, P.IsCylFun F → P.IsCylFun G →
      ∀ (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (a s : Lp ℂ 2 μ), hF.toLp F = a + s →
        HasACSpectrum (koopman hμ.toMeasurePreserving) a →
        HasSingularSpectrum (koopman hμ.toMeasurePreserving) s →
        ‖∫ z, F z.1 * conj (G z.2) ∂τ‖ ≤ C * ‖s‖ * ‖hG.toLp G‖

/-- `ReturnGeometricCase`, proved from (d:geometric-pair-bound) for cylinders:
"Marginal domination makes the pairing continuous in `L²(ν)`. Approximate by cylinders and
insert `F_ac`; this proves Theorem d:same-component when `ρ ≥ 1`." -/
theorem returnGeometricCase_of (hS2 : MorphicInputs.LebesgueSpectralDecomposition)
    (h : GeometricPairBound) : ReturnGeometricCase := by
  intro P μ _ hμ D π hD hπc hπs hπT φ hπφ ν hν hνerg hνμ a₀ hgr hmass hpred hroot Dm hDm p q hp
    hpq
  obtain ⟨C, hC⟩ := h P μ hμ D π hD hπc hπs hπT φ hπφ ν hν hνerg hνμ a₀ hgr hmass hpred hroot Dm
    hDm p q hp hpq
  refine acPairsVanish_of_dense_bound hμ.toMeasurePreserving (P.cylAlg : Set _) P.dense_cylAlg
    (c := max C 0) ?_
  intro τ _ hτ K hK h1 h2 F₀ hF₀ G₀ hG₀
  have hF₀m : MemLp (⇑F₀) 2 μ :=
    (Lp.memLp (ContinuousMap.toLp 2 μ ℂ F₀)).ae_eq (ContinuousMap.coeFn_toLp μ F₀)
  have hG₀m : MemLp (⇑G₀) 2 μ :=
    (Lp.memLp (ContinuousMap.toLp 2 μ ℂ G₀)).ae_eq (ContinuousMap.coeFn_toLp μ G₀)
  have e1 : hF₀m.toLp F₀ = ContinuousMap.toLp 2 μ ℂ F₀ :=
    Lp.ext ((MemLp.coeFn_toLp hF₀m).trans (ContinuousMap.coeFn_toLp μ F₀).symm)
  have e2 : hG₀m.toLp G₀ = ContinuousMap.toLp 2 μ ℂ G₀ :=
    Lp.ext ((MemLp.coeFn_toLp hG₀m).trans (ContinuousMap.coeFn_toLp μ G₀).symm)
  obtain ⟨a, s, hdec, ha, hs⟩ :=
    (hS2 _ (koopman hμ.toMeasurePreserving)).1 (ContinuousMap.toLp 2 μ ℂ F₀)
  have hb := hC τ hτ K hK h1 h2 F₀ G₀ hF₀ hG₀ hF₀m hG₀m a s (e1.trans hdec) ha hs
  rw [e2] at hb
  have hs' := norm_le_acDist_of_decomp hS2 _ hdec ha hs
  calc ‖∫ z, F₀ z.1 * conj (G₀ z.2) ∂τ‖
      ≤ C * ‖s‖ * ‖ContinuousMap.toLp 2 μ ℂ G₀‖ := hb
    _ ≤ max C 0 * ‖s‖ * ‖ContinuousMap.toLp 2 μ ℂ G₀‖ := by
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * acDist (koopman hμ.toMeasurePreserving) (ContinuousMap.toLp 2 μ ℂ F₀) *
        ‖ContinuousMap.toLp 2 μ ℂ G₀‖ := by
        gcongr

end

end GelfondSarnak.Morphic
