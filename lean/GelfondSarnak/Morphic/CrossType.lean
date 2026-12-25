import GelfondSarnak.Morphic.PairGlue
import GelfondSarnak.Morphic.SameComponentReduction
import GelfondSarnak.Morphic.SpectralTransportProof
import Mathlib.Dynamics.Ergodic.AddCircle

/-!
# Cross-type orthogonality in dominated joinings

Paper, proof of d:same-component: in a `T^a × T^b`-invariant probability `τ` whose
marginals are dominated by `μ`, an observable with absolutely continuous `T`-spectrum in the
first coordinate and one with singular `T`-spectrum in the second coordinate pair to zero.

Proof. Absolutely continuous spectrum passes from `T` to `T^a` (the map `t ↦ at` preserves
Haar measure), singular spectrum passes from `T` to `T^b` (Lebesgue decomposition for `T^b`
and `CoveringAbsCont`: a `T^b`-absolutely continuous part is `T`-absolutely continuous, hence
orthogonal to the `T`-singular vector). Both types pass to the dominated marginals
(`SpectralDomination`) and to `L²(τ)` along the coordinate projections, where the Koopman
operator of `T^a × T^b` intertwines; there the Lebesgue decomposition gives orthogonality.
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Powers of the circle and of isometries -/

theorem measurePreserving_nsmul_circle (a : ℕ) (ha : 1 ≤ a) :
    MeasurePreserving (fun t : Circle1 => a • t) volume volume := by
  rcases Nat.lt_or_ge 1 a with h | h
  · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving
  · have : a = 1 := le_antisymm h ha
    subst this
    convert MeasurePreserving.id (volume : Measure Circle1) using 1
    funext t
    simp

/-- Absolutely continuous spectrum passes to powers. -/
theorem HasACSpectrum.of_nsmul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U U' : H →ₗᵢ[ℂ] H} {v : H} (h : HasACSpectrum U v) {a : ℕ} (ha : 1 ≤ a)
    (hpow : ∀ n : ℕ, (⇑U')^[n] v = (⇑U)^[a * n] v) : HasACSpectrum U' v := by
  obtain ⟨σ, hσ, hac⟩ := h
  have hmp := measurePreserving_nsmul_circle a ha
  refine ⟨_, isSpectralMeasure_map_nsmul hσ a hpow, ?_⟩
  have := hac.map hmp.measurable
  rwa [hmp.map_eq] at this

/-- Singular spectrum passes to powers: the `U^a`-absolutely continuous part of a
`U`-singular vector is `U`-absolutely continuous (`CoveringAbsCont`), hence zero. -/
theorem HasSingularSpectrum.of_nsmul (hS2 : MorphicInputs.LebesgueSpectralDecomposition)
    (hHg : MorphicInputs.HerglotzIsometry) (hCov : MorphicInputs.CoveringAbsCont)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U U' : H →ₗᵢ[ℂ] H} {v : H} (h : HasSingularSpectrum U v) {a : ℕ} (ha : 1 ≤ a)
    (hpow : ∀ (n : ℕ) (w : H), (⇑U')^[n] w = (⇑U)^[a * n] w) : HasSingularSpectrum U' v := by
  obtain ⟨A, S, hvAS, hA, hS⟩ := (hS2 H U').1 v
  have hAU : HasACSpectrum U A := by
    obtain ⟨σ', hσ', hac'⟩ := hA
    obtain ⟨σ, hσ⟩ := hHg H U A
    have := hσ.1
    have := hσ'.1
    have hmap := isSpectralMeasure_map_nsmul hσ a (fun n => hpow n A)
    have := hmap.1
    have heq : σ.map (fun t => a • t) = σ' :=
      measure_eq_of_fourier_eq fun n => by rw [hmap.2 n, hσ'.2 n]
    exact ⟨σ, hσ, hCov a ha σ (heq ▸ hac')⟩
  have h1 : ⟪A, v⟫_ℂ = 0 := (hS2 H U).2 A v hAU h
  have h2 : ⟪A, S⟫_ℂ = 0 := (hS2 H U').2 A S hA hS
  have hA0 : A = 0 := by
    have e : A = v - S := by rw [hvAS]; abel
    have hAA : ⟪A, v - S⟫_ℂ = 0 := by rw [inner_sub_right, h1, h2, sub_zero]
    rw [← e] at hAA
    exact inner_self_eq_zero.mp hAA
  rw [hvAS, hA0, zero_add]
  exact hS

/-- Domination of the polynomial norms transfers singularity of spectral measures. -/
theorem hasSingularSpectrum_of_poly_le (hD : MorphicInputs.SpectralDomination)
    (hHg : MorphicInputs.HerglotzIsometry)
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] {U₁ : H₁ →ₗᵢ[ℂ] H₁} {U₂ : H₂ →ₗᵢ[ℂ] H₂} {v₁ : H₁} {v₂ : H₂}
    (h2 : HasSingularSpectrum U₂ v₂) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ (K : ℕ) (c : ℕ → ℂ), ‖∑ k ∈ Finset.range K, c k • (⇑U₁)^[k] v₁‖ ^ 2 ≤
      C * ‖∑ k ∈ Finset.range K, c k • (⇑U₂)^[k] v₂‖ ^ 2) :
    HasSingularSpectrum U₁ v₁ := by
  obtain ⟨σ₂, hσ₂, hs⟩ := h2
  obtain ⟨σ₁, hσ₁⟩ := hHg H₁ U₁ v₁
  have := hσ₁.1
  have := hσ₂.1
  refine ⟨σ₁, hσ₁, ?_⟩
  have hdom := hD σ₁ σ₂ C hC fun K c => by
    rw [← norm_sq_poly_eq_integral hσ₁, ← norm_sq_poly_eq_integral hσ₂]
    exact hle K c
  exact hs.mono_ac (Measure.absolutelyContinuous_of_le_smul hdom)
    Measure.AbsolutelyContinuous.rfl

section Koopman

variable {Z : Type} [MeasurableSpace Z]

/-- Singular spectrum passes to a dominated invariant measure. -/
theorem hasSingularSpectrum_of_le_smul (hD : MorphicInputs.SpectralDomination)
    (hHg : MorphicInputs.HerglotzIsometry) {μ ν : Measure Z} {S : Z → Z}
    (hSμ : MeasurePreserving S μ μ) (hSν : MeasurePreserving S ν ν) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : μ ≤ c • ν) {G : Z → ℂ} (hGμ : MemLp G 2 μ) (hGν : MemLp G 2 ν)
    (hs : HasSingularSpectrum (koopman hSν) (hGν.toLp G)) :
    HasSingularSpectrum (koopman hSμ) (hGμ.toLp G) :=
  hasSingularSpectrum_of_poly_le hD hHg hs ENNReal.toReal_nonneg
    (poly_norm_sq_le_of_le_smul hSμ hSν hc hle hGμ hGν)

theorem koopman_iterate_ae_Lp {μ : Measure Z} {S : Z → Z} (hS : MeasurePreserving S μ μ)
    (w : Lp ℂ 2 μ) (k : ℕ) :
    (((⇑(koopman hS))^[k] w : Lp ℂ 2 μ) : Z → ℂ) =ᵐ[μ] (w : Z → ℂ) ∘ S^[k] := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := Lp.coeFn_compMeasurePreserving ((⇑(koopman hS))^[k] w) hS
      have h2 := ih.comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
      refine h1.trans (h2.trans (Eventually.of_forall fun z => ?_))
      simp only [Function.comp_apply]
      rw [Function.iterate_succ_apply]

/-- The Koopman operator of `S^a` is the `a`-th power of the Koopman operator of `S`. -/
theorem koopman_iterate_pow {μ : Measure Z} {S : Z → Z} (hS : MeasurePreserving S μ μ)
    (a n : ℕ) (w : Lp ℂ 2 μ) :
    (⇑(koopman (hS.iterate a)))^[n] w = (⇑(koopman hS))^[a * n] w := by
  refine Lp.ext ?_
  have h2 := koopman_iterate_ae_Lp hS w (a * n)
  rw [Function.iterate_mul S a n] at h2
  exact (koopman_iterate_ae_Lp (hS.iterate a) w n).trans h2.symm

end Koopman

/-- Composition with a factor map intertwines the Koopman operators. -/
theorem compMeasurePreserving_koopman {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {ρ : Measure Y} {ν : Measure X} {π : Y → X} (hπ : MeasurePreserving π ρ ν)
    {T : X → X} (hT : MeasurePreserving T ν ν) {S : Y → Y} (hS : MeasurePreserving S ρ ρ)
    (hcomm : ∀ y, π (S y) = T (π y)) (w : Lp ℂ 2 ν) :
    Lp.compMeasurePreservingₗᵢ ℂ π hπ (koopman hT w) =
      koopman hS (Lp.compMeasurePreservingₗᵢ ℂ π hπ w) := by
  refine Lp.ext ?_
  have a1 := Lp.coeFn_compMeasurePreserving (koopman hT w) hπ
  have a2 := (Lp.coeFn_compMeasurePreserving w hT).comp_tendsto
    hπ.quasiMeasurePreserving.tendsto_ae
  have a3 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ π hπ w) hS
  have a4 := (Lp.coeFn_compMeasurePreserving w hπ).comp_tendsto
    hS.quasiMeasurePreserving.tendsto_ae
  refine (a1.trans a2).trans (EventuallyEq.trans ?_ (a3.trans a4).symm)
  exact Eventually.of_forall fun x => by simp only [Function.comp_apply, hcomm]

theorem measurePreserving_marginal_fst {X : Type*} [MeasurableSpace X] {S T : X → X}
    (hS : Measurable S) (hT : Measurable T) {τ : Measure (X × X)}
    (hτ : MeasurePreserving (Prod.map S T) τ τ) :
    MeasurePreserving S (τ.map Prod.fst) (τ.map Prod.fst) := by
  refine ⟨hS, ?_⟩
  rw [Measure.map_map hS measurable_fst]
  have : S ∘ Prod.fst = Prod.fst ∘ Prod.map S T := rfl
  rw [this, ← Measure.map_map measurable_fst (hS.prodMap hT), hτ.map_eq]

theorem measurePreserving_marginal_snd {X : Type*} [MeasurableSpace X] {S T : X → X}
    (hS : Measurable S) (hT : Measurable T) {τ : Measure (X × X)}
    (hτ : MeasurePreserving (Prod.map S T) τ τ) :
    MeasurePreserving T (τ.map Prod.snd) (τ.map Prod.snd) := by
  refine ⟨hT, ?_⟩
  rw [Measure.map_map hT measurable_snd]
  have : T ∘ Prod.snd = Prod.snd ∘ Prod.map S T := rfl
  rw [this, ← Measure.map_map measurable_snd (hS.prodMap hT), hτ.map_eq]

/-- Paper, proof of d:same-component: in a dominated `T^a × T^b`-invariant
probability, absolutely continuous and singular observables pair to zero. Proved from the
standard spectral statements. -/
theorem crossTypeOrthogonality_of (hS2 : MorphicInputs.LebesgueSpectralDecomposition)
    (hHg : MorphicInputs.HerglotzIsometry) (hD : MorphicInputs.SpectralDomination)
    (hCov : MorphicInputs.CoveringAbsCont) : CrossTypeOrthogonality := by
  intro P μ _ hμ a b ha hb τ _ hτ K hK h1 h2 F G hF hG hFac hGs
  have hTa := P.measurable_iterate_shift a
  have hTb := P.measurable_iterate_shift b
  set τ₁ := τ.map Prod.fst with hτ₁
  set τ₂ := τ.map Prod.snd with hτ₂
  have hT1 : MeasurePreserving (P.orbitShift^[a]) τ₁ τ₁ :=
    measurePreserving_marginal_fst hTa hTb hτ
  have hT2 : MeasurePreserving (P.orbitShift^[b]) τ₂ τ₂ :=
    measurePreserving_marginal_snd hTa hTb hτ
  have hμa := hμ.iterate a
  have hμb := hμ.iterate b
  -- `F`: absolutely continuous for `T^a`, on `L²(μ)` and on `L²(τ₁)`
  have hFa : HasACSpectrum (koopman (hμ.iterate a)) (hF.toLp F) :=
    hFac.of_nsmul ha (fun n => koopman_iterate_pow hμ a n _)
  have hF1 : MemLp F 2 τ₁ := hF.of_measure_le_smul hK h1
  have hFτ₁ : HasACSpectrum (koopman hT1) (hF1.toLp F) :=
    hasACSpectrum_of_le_smul hD hHg hT1 (hμ.iterate a) hK h1 hF1 hF hFa
  -- `G`: singular for `T^b`, on `L²(μ)` and on `L²(τ₂)`
  have hGb : HasSingularSpectrum (koopman (hμ.iterate b)) (hG.toLp G) :=
    hGs.of_nsmul hS2 hHg hCov hb (fun n w => koopman_iterate_pow hμ b n w)
  have hG2 : MemLp G 2 τ₂ := hG.of_measure_le_smul hK h2
  have hGτ₂ : HasSingularSpectrum (koopman hT2) (hG2.toLp G) :=
    hasSingularSpectrum_of_le_smul hD hHg hT2 (hμ.iterate b) hK h2 hG2 hG hGb
  -- pull back to `L²(τ)`
  have hfst : MeasurePreserving Prod.fst τ τ₁ := measurable_fst.measurePreserving τ
  have hsnd : MeasurePreserving Prod.snd τ τ₂ := measurable_snd.measurePreserving τ
  have hf := hFτ₁.of_intertwine (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst hfst)
    (compMeasurePreserving_koopman hfst hT1 hτ fun _ => rfl)
  have hg := hGτ₂.of_intertwine (Lp.compMeasurePreservingₗᵢ ℂ Prod.snd hsnd)
    (compMeasurePreserving_koopman hsnd hT2 hτ fun _ => rfl)
  have h0 := (hS2 _ (koopman hτ)).2 _ _ hf hg
  have hint : ⟪Lp.compMeasurePreservingₗᵢ ℂ Prod.snd hsnd (hG2.toLp G),
      Lp.compMeasurePreservingₗᵢ ℂ Prod.fst hfst (hF1.toLp F)⟫_ℂ =
        ∫ z, F z.1 * conj (G z.2) ∂τ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have e1 : ((Lp.compMeasurePreservingₗᵢ ℂ Prod.fst hfst (hF1.toLp F) : Lp ℂ 2 τ) :
        P.OrbitClosure × P.OrbitClosure → ℂ) =ᵐ[τ] fun z => F z.1 :=
      (Lp.coeFn_compMeasurePreserving (hF1.toLp F) hfst).trans
        ((MemLp.coeFn_toLp hF1).comp_tendsto hfst.quasiMeasurePreserving.tendsto_ae)
    have e2 : ((Lp.compMeasurePreservingₗᵢ ℂ Prod.snd hsnd (hG2.toLp G) : Lp ℂ 2 τ) :
        P.OrbitClosure × P.OrbitClosure → ℂ) =ᵐ[τ] fun z => G z.2 :=
      (Lp.coeFn_compMeasurePreserving (hG2.toLp G) hsnd).trans
        ((MemLp.coeFn_toLp hG2).comp_tendsto hsnd.quasiMeasurePreserving.tendsto_ae)
    filter_upwards [e1, e2] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply, mul_comm]
  rw [← hint, ← inner_conj_symm, h0, map_zero]

end

end GelfondSarnak.Morphic
