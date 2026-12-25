import GelfondSarnak.SharpMaximal.Sharp
import GelfondSarnak.MainTheorems.Main
import GelfondSarnak.MainTheorems.PaperMorphicSpectral.Components
import GelfondSarnak.MainTheorems.PaperMorphicSpectral.ShortAverages
import GelfondSarnak.MorphicSystems.TwoSidedMain
import GelfondSarnak.MorphicSystems.SpectralTransportFull
import GelfondSarnak.MorphicSystems.ErasureFull
import GelfondSarnak.MorphicSystems.CylinderLengths
import GelfondSarnak.SpectralWords.Statements
import GelfondSarnak.SharpMaximal.SecondMoment
import GelfondSarnak.SpectralWords.Nonunit
import GelfondSarnak.SpectralWords.Line
import GelfondSarnak.SpectralWords.WordTransfer
import GelfondSarnak.SpectralWords.Degree
import GelfondSarnak.SpectralGap.AmpMain
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Normed.Group.Ultra
import GelfondSarnak.SharpMaximal.Perron
import GelfondSarnak.SpectralGap.WitRadius
import GelfondSarnak.Spectral.PerronParseval
import GelfondSarnak.SpectralWords.Extras

/-!
# Morphic words and substitution spectra: closing statements

The numbered statements of the sections on morphic words and on substitution spectra and of the
Appendices `app:morphic` and `e:appendix`, without hypotheses, where the proof is spread over
several theorems or where a statement of the paper joins several of them.

* Pairs of speeds: `translationConfigurations`, `neutralMultidepth`, `returnRecoding`,
  `integralPair`, `pisotTrial`, `lowBoundary`, `pisotIntegerChange`, `pisotPair`, `sameComponent`.
* Transfer: `multiplesMarginal`, `acTransfer_factor`, `weightSpectrum`.
* Logarithmic phases: `exponentialPhase`, `orderedLists`, `polynomialPhase`, `logFactors`,
  `logPhase`, `logPhase_twoSided`, `logPhase_twoSided_factor`.
* The rational part of the weight: `heightProjection`, `rationalPairing`.
* Substitution spectra: `strictMoments_singularSpectra`, `pisotSubstitutions`, `pisotFiniteGap`,
  `expandingBlock_no_constant_norm`, `uniformFibres`.

Unless a statement names `MorphicSystems.TwoSided`, the system of a morphic word is its one-sided
orbit closure `P.OrbitClosure`, a compact subset of `ℂ^ℕ`, with the shift `P.orbitShift`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.MorphicSpectral

open Filter Topology MeasureTheory GelfondSarnak.Morphic GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal BoundedContinuousFunction

/-! ### Pairs of speeds -/

/-- `d:neutral-multidepth`. For `ρ = 1` and `h₀ ≤ h ≤ k - l₀` there are two points with the
required margins at depth `k` whose values of `Ψ_k` differ by at least `c₁ h` and at most
`c₂ h`. -/
theorem neutralMultidepth : NeutralMultidepth :=
  neutralMultidepth_of (neutralDiameters_of neutralDiameterLower_holds)

/-- `d:translation-configurations`. For `ρ ≥ 1` every sequence of levels has a subsequence along
which, for given `K`, `ε` and `R`, a fixed depth carries `K` points with the same terminal letters,
local coordinates within `ε`, and pairwise translation differences larger than `R`. -/
theorem translationConfigurations : TranslationConfigurations :=
  translationConfigurations_of
    (returnSeparation_of (returnAsymptotics_of (returnAsymptoticsCore_of returnJordan_holds))
      (secondarySeparation_of (secondarySeparationExpanding_of localModulus_holds)
        neutralMultidepth))

/-- `d:return-recoding`. For `ρ < 1` and Pisot `Λ` the measure is the invariant probability of a
primitive substitution with nonerasing output, whose Perron root is a power `Λ^k` and whose length
column satisfies `(M')^{i₀} f_{Λ^k}(M') u' = 0`. -/
theorem returnRecoding : ReturnRecoding :=
  returnRecoding_of (returnRecodingGaps_of (returnWordSystem_of returnWordSystemFixed_holds))

/-- `d:integral-pair`. The two-speed bound for primitive systems with `M^{i₀}(M - k)u = 0`,
`k ≥ 2` an integer. -/
theorem integralPair : IntegralPair :=
  integralPair_of (integralCenteredApproximation_of traceAddressInteger_holds
    (automaticCenteredApproximation_of (integralCentering_of Automata.twoSlopesGrid_holds)))

/-- `d:pisot-trial`. For primes `p` beyond a threshold depending only on the machine and `β`, and
`1 ≤ q < p` coprime to `p`, finitely many boxes at one coordinate force a contracting class of
word pairs. -/
theorem pisotTrial : Pisot.PisotTrial := Pisot.pisotTrial_of Barge.weakFiniteness_holds

/-- `d:low-boundary`. For a fixed positive integer `a` and a finite set `𝒟` of cuts, the
proportion of the `n < N` with `dist(r₀(an + b), 𝒟) < ε` is at most `η` for small `ε` and large
`N`, uniformly in `b ≥ 0`. -/
theorem lowBoundary {β : ℝ} (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) {a : ℕ} (ha : 0 < a)
    (Dc : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : ℕ,
      (((Finset.range N).filter fun n : ℕ =>
        ∃ d ∈ Dc, |Pisot.rh β ((a * n + b : ℕ) : ℝ) 0 - d| < ε).card : ℝ) ≤ η * N := by
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  exact Pisot.lowBoundary Barge.weakFiniteness_holds hP hint ha Dc hη

/-- `d:pisot-integer-change`. The centered part `F_L - V_L` of a finite table along `pn + b₁` is
asymptotically orthogonal to every table along `qn + b₂`, uniformly in `b₁, b₂` and in linear
phases, for primes `p` beyond a threshold independent of the lists, the cut and the tables. -/
theorem pisotIntegerChange : Pisot.PisotIntegerChange :=
  Pisot.pisotIntegerChange_of Barge.weakFiniteness_holds pisotTrial

/-- The digit tables of a primitive presentation with nonintegral Pisot Perron root. -/
theorem pisotDigitTable : PisotDigitTable :=
  pisotDigitTable_of Pisot.pisotFrameExists_holds Pisot.commonUpperWord_holds pisotIntegerChange
    (Pisot.orbitTableApprox_of Barge.weakFiniteness_holds)

/-- `d:pisot-pair` for joinings whose marginals are dominated by a multiple of `ν`. -/
theorem pisotPair_dominated : PisotPair :=
  pisotPair_of_digits traceAddressPisot_holds pisotDigitTable

/-- The marginals of a `T^a × T^b`-invariant probability are invariant under `T^a` and `T^b`. -/
theorem marginals_invariant {X : Type} [MeasurableSpace X] {T : X → X} (hT : Measurable T)
    {a b : ℕ} {τ : Measure (X × X)}
    (hτ : MeasurePreserving (Prod.map (T^[a]) (T^[b])) τ τ) :
    MeasurePreserving (T^[a]) (τ.map Prod.fst) (τ.map Prod.fst) ∧
      MeasurePreserving (T^[b]) (τ.map Prod.snd) (τ.map Prod.snd) := by
  refine ⟨⟨hT.iterate a, ?_⟩, ⟨hT.iterate b, ?_⟩⟩
  · rw [Measure.map_map (hT.iterate a) measurable_fst]
    conv_rhs => rw [← hτ.map_eq, Measure.map_map measurable_fst hτ.measurable]
    rfl
  · rw [Measure.map_map (hT.iterate b) measurable_snd]
    conv_rhs => rw [← hτ.map_eq, Measure.map_map measurable_snd hτ.measurable]
    rfl

/-- Cauchy–Schwarz for a coupling with marginals `≤ K₁ν` and `≤ K₂ν`. -/
theorem norm_integral_pair_le {X : Type} [MeasurableSpace X] {ν : Measure X}
    {τ : Measure (X × X)} {K₁ K₂ : ℝ≥0∞} (hK₁ : K₁ ≠ ∞) (hK₂ : K₂ ≠ ∞)
    (h₁ : τ.map Prod.fst ≤ K₁ • ν) (h₂ : τ.map Prod.snd ≤ K₂ • ν) (f g : Lp ℂ 2 ν) :
    ‖∫ z, (f : X → ℂ) z.1 * conj ((g : X → ℂ) z.2) ∂τ‖ ≤
      √K₁.toReal * √K₂.toReal * ‖f‖ * ‖g‖ := by
  have hint : ∫ z, (f : X → ℂ) z.1 * conj ((g : X → ℂ) z.2) ∂τ =
      ⟪dPullSnd hK₂ h₂ g, dPullFst hK₁ h₁ f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [dPullFst_ae hK₁ h₁ f, dPullSnd_ae hK₂ h₂ g] with z e1 e2
    rw [e1, e2, RCLike.inner_apply, mul_comm]
  rw [hint]
  have hf : ‖dPullFst hK₁ h₁ f‖ ≤ √K₁.toReal * ‖f‖ := by
    refine le_trans (le_of_eq ?_) (norm_lpRestrict_le hK₁ h₁ f)
    exact (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (measurable_fst.measurePreserving τ)).norm_map _
  have hg : ‖dPullSnd hK₂ h₂ g‖ ≤ √K₂.toReal * ‖g‖ := by
    refine le_trans (le_of_eq ?_) (norm_lpRestrict_le hK₂ h₂ g)
    exact (Lp.compMeasurePreservingₗᵢ ℂ Prod.snd (measurable_snd.measurePreserving τ)).norm_map _
  calc ‖⟪dPullSnd hK₂ h₂ g, dPullFst hK₁ h₁ f⟫_ℂ‖
      ≤ ‖dPullSnd hK₂ h₂ g‖ * ‖dPullFst hK₁ h₁ f‖ := norm_inner_le_norm _ _
    _ ≤ (√K₂.toReal * ‖g‖) * (√K₁.toReal * ‖f‖) := by gcongr
    _ = _ := by ring

/-- Monotonicity of `K • ν` in the constant. -/
theorem smul_measure_mono {X : Type} [MeasurableSpace X] {K K' : ℝ≥0∞} (h : K ≤ K')
    (ν : Measure X) : K • ν ≤ K' • ν :=
  Measure.le_iff.mpr fun s _ => by
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr

/-- `d:pisot-pair`. Let `P` be primitive with nonerasing output and nonintegral Pisot Perron root
`β`, and let its length column satisfy `M^{i₀} f_β(M) u = 0`. There is `p₀`, independent of `D`,
such that for distinct primes `p, q > p₀` every `T^{Dp} × T^{Dq}`-invariant probability `τ`
satisfies `∫ F(x) conj G(y) dτ = ∫ F_pp(x) conj G_pp(y) dτ` for `F, G ∈ L²(ν)`. For continuous
`F, G` the upper limit of the two-speed averages, uniformly in the two points, is at most
`D √(pq) ‖F_pp‖ ‖G_pp‖`. -/
theorem pisotPair (P : MorphicPresentation) (hne : P.Nonerasing) (hprim : P.Primitive) (β : ℝ)
    (hβ : IsPisot β) (hβn : ∀ n : ℤ, (n : ℝ) ≠ β) (hroot : P.PerronRoot β) (i₀ : ℕ)
    (hlen : P.LengthRelation (minpoly ℤ β) i₀) (ν : Measure P.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : MeasurePreserving P.orbitShift ν ν) :
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
      (∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
        MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ →
        ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 ν) (hG : MemLp G 2 ν),
          ∫ z, F z.1 * conj (G z.2) ∂τ =
            ∫ z, (ppProjection (koopman hν) (hF.toLp F) : P.OrbitClosure → ℂ) z.1 *
              conj ((ppProjection (koopman hν) (hG.toLp G) : P.OrbitClosure → ℂ) z.2) ∂τ) ∧
      ∀ (F G : C(P.OrbitClosure, ℂ)) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
        ∀ x y : P.OrbitClosure,
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
              F (P.orbitShift^[D * p * n] x) * conj (G (P.orbitShift^[D * q * n] y))‖ ≤
            D * √(p * q) * ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F)‖ *
              ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ G)‖ + ε := by
  obtain ⟨p₀, h⟩ := pisotPair_dominated P hne hprim β hβ hβn hroot i₀ hlen ν hν
  refine ⟨p₀, fun D hD p q hp hq hpq h1 h2 => ?_⟩
  have hT := hν.measurable
  have hUE : ∀ μ : Measure P.OrbitClosure, IsProbabilityMeasure μ → μ.map P.orbitShift = μ →
      μ = ν := fun μ _ hμ =>
    P.eq_of_invariant_of_primitive hne hprim μ ν ⟨hT, hμ⟩ hν
  -- the marginals are dominated by unique ergodicity
  have hdom : ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ →
        τ.map Prod.fst ≤ ((D * p : ℕ) : ℝ≥0∞) • ν ∧ τ.map Prod.snd ≤ ((D * q : ℕ) : ℝ≥0∞) • ν := by
    intro τ _ hτ
    obtain ⟨hi1, hi2⟩ := marginals_invariant hT hτ
    have hp1 : IsProbabilityMeasure (τ.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have hp2 : IsProbabilityMeasure (τ.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have e1 := le_smul_of_map_iterate_eq hT hUE (Nat.mul_pos hD hp.pos) _ hi1.map_eq
    have e2 := le_smul_of_map_iterate_eq hT hUE (Nat.mul_pos hD hq.pos) _ hi2.map_eq
    rw [measure_univ, mul_one] at e1 e2
    exact ⟨e1, e2⟩
  have hjoin : ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ →
      ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 ν) (hG : MemLp G 2 ν),
        ∫ z, F z.1 * conj (G z.2) ∂τ =
          ∫ z, (ppProjection (koopman hν) (hF.toLp F) : P.OrbitClosure → ℂ) z.1 *
            conj ((ppProjection (koopman hν) (hG.toLp G) : P.OrbitClosure → ℂ) z.2) ∂τ := by
    intro τ _ hτ F G hF hG
    obtain ⟨e1, e2⟩ := hdom τ hτ
    exact h D hD p q hp hq hpq h1 h2 τ hτ (((D * p : ℕ) : ℝ≥0∞) + ((D * q : ℕ) : ℝ≥0∞))
      (by simp [ENNReal.mul_eq_top])
      (e1.trans (smul_measure_mono _root_.le_self_add ν))
      (e2.trans (smul_measure_mono _root_.le_add_self ν)) F G hF hG
  refine ⟨hjoin, fun F G ε hε => ?_⟩
  set B : ℝ := D * √(p * q) * ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F)‖ *
    ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ G)‖ with hB
  have hB0 : 0 ≤ B := by positivity
  by_contra hno
  -- a sequence of bad windows and a limit joining
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hno)
  push Not at hbad
  choose x y hxy using hbad
  have hM1 : ∀ j, 1 ≤ φ j := by
    intro j
    by_contra h0
    have h0' : φ j = 0 := by omega
    have := hxy j
    rw [h0'] at this
    simp only [Nat.cast_zero, inv_zero, zero_mul, norm_zero] at this
    linarith
  set pt : ℕ → ℕ → P.OrbitClosure × P.OrbitClosure := fun j n =>
    (P.orbitShift^[D * p * (n - 1)] (x j), P.orbitShift^[D * q * (n - 1)] (y j)) with hpt
  obtain ⟨ψ, hψ, τ, hτ⟩ := exists_pointLimit φ pt (K := Set.univ) isCompact_univ
    (fun _ _ _ => Set.mem_univ _) hM1
  have := hτ.1
  have hcont : ∀ m, Continuous (P.orbitShift^[m]) := fun m => P.continuous_orbitShift.iterate m
  have hinv : MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ := by
    refine hτ.measurePreserving ((hφ.comp hψ).tendsto_atTop) (fun j => hM1 _)
      ((hcont _).prodMap (hcont _)) fun f ε hε => Eventually.of_forall fun j n hn => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (Finset.mem_Icc.mp hn).1; omega⟩
    have : Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q]) (pt (ψ j) (m + 1)) =
        pt (ψ j) (m + 1 + 1) := by
      simp only [hpt, Prod.map_apply, Nat.add_sub_cancel, ← Function.iterate_add_apply]
      congr 2 <;> ring_nf
    rw [this, sub_self, norm_zero]
    exact hε.le
  set f : (P.OrbitClosure × P.OrbitClosure) →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => F z.1 * conj (G z.2), by fun_prop⟩ with hf
  have hlim := (hτ.2 f).norm
  have hge : ∀ j, B + ε ≤ ‖((Finset.Icc 1 (φ (ψ j))).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (φ (ψ j)), f (pt (ψ j) n)‖ := by
    intro j
    refine (hxy (ψ j)).le.trans (le_of_eq ?_)
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    congr 2
    have hshift := Finset.sum_Ico_add' (fun n => f (pt (ψ j) n)) 0 (φ (ψ j)) 1
    rw [Finset.range_eq_Ico]
    exact hshift
  have hle := ge_of_tendsto' hlim hge
  have hFL : MemLp F 2 ν :=
    F.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGL : MemLp G 2 ν :=
    G.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFe : ContinuousMap.toLp 2 ν ℂ F = hFL.toLp F := by
    refine Lp.ext ((ContinuousMap.coeFn_toLp ν F).trans hFL.coeFn_toLp.symm)
  have hGe : ContinuousMap.toLp 2 ν ℂ G = hGL.toLp G := by
    refine Lp.ext ((ContinuousMap.coeFn_toLp ν G).trans hGL.coeFn_toLp.symm)
  obtain ⟨e1, e2⟩ := hdom τ hinv
  have hbound := norm_integral_pair_le (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _) e1 e2
    (ppProjection (koopman hν) (hFL.toLp F)) (ppProjection (koopman hν) (hGL.toLp G))
  rw [← hjoin τ hinv F G hFL hGL, ← hFe, ← hGe] at hbound
  have hsqrt : √((D * p : ℕ) : ℝ≥0∞).toReal * √((D * q : ℕ) : ℝ≥0∞).toReal = D * √(p * q) := by
    rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    rw [show (D : ℝ) * p * (D * q) = D ^ 2 * (p * q) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsqrt] at hbound
  have : ‖∫ z, f z ∂τ‖ ≤ B := hbound
  linarith

/-- `d:same-component` for joinings whose marginals are dominated by a multiple of `ν`. -/
theorem sameComponentX : SameComponentX :=
  sameComponentX_of lebesgueSpectralDecomposition_holds
    (crossTypeOrthogonality_of lebesgueSpectralDecomposition_holds herglotzIsometry_holds
      spectralDomination_holds coveringAbsCont_holds)
    (returnLengthAlternative_of (returnLengthAlternativeAperiodic_of ergodicLift_holds
      (returnGeometricCase_of lebesgueSpectralDecomposition_holds
        (geometricPairBound_of_decorated
          (geometricMeanBoundDecorated_of birkhoffPointwise_holds
            (geometricPairCore_of (pairConfigurations_of translationConfigurations)))))
      (returnRecodingCase_of returnPerronSimple returnRecoding)))
    integralPair pisotPair_dominated

/-- `d:same-component`. For every ergodic invariant probability `ν` and every `D ≥ 1` there is `p₀`,
independent of the observables and of `τ`, such that for distinct primes `p, q > p₀` and every
`T^{Dp} × T^{Dq}`-invariant probability `τ` with marginals absolutely continuous with respect to
`ν`, `∫ F(x) conj G(y) dτ = 0` for all `F, G ∈ L²(ν)` such that `F` has absolutely continuous
spectral measure. -/
theorem sameComponent (P : MorphicPresentation) (ν : Measure P.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : Ergodic P.orbitShift ν) (D : ℕ) (hD : 1 ≤ D) :
    ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
      ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
        MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ →
        τ.map Prod.fst ≪ ν → τ.map Prod.snd ≪ ν →
        ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 ν), MemLp G 2 ν →
          HasACSpectrum (koopman hν.toMeasurePreserving) (hF.toLp F) →
            ∫ z, F z.1 * conj (G z.2) ∂τ = 0 := by
  obtain ⟨p₀, h⟩ := sameComponentX P D hD ν hν
  refine ⟨p₀, fun p q hp hq hpq h1 h2 τ _ hτ hac1 hac2 F G hF hG hFac => ?_⟩
  obtain ⟨hf1, hf2⟩ := marginals_invariant hν.measurable hτ
  have : IsProbabilityMeasure (τ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (τ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hd1 := MorphicSystems.ergodicDomination_holds _ P.orbitShift (D * p)
    (Nat.mul_pos hD hp.pos) ν _ hν hf1 hac1
  have hd2 := MorphicSystems.ergodicDomination_holds _ P.orbitShift (D * q)
    (Nat.mul_pos hD hq.pos) ν _ hν hf2 hac2
  refine h p q hp hq hpq h1 h2 τ hτ (((D * p : ℕ) : ℝ≥0∞) + ((D * q : ℕ) : ℝ≥0∞))
    (by simp [ENNReal.mul_eq_top]) (hd1.trans ?_) (hd2.trans ?_) F G hF hG hFac
  · exact smul_measure_mono (_root_.le_self_add) ν
  · exact smul_measure_mono (_root_.le_add_self) ν

/-! ### Transfer to multiplicative weights -/

/-- The finite ergodic decomposition of the invariant probabilities of a morphic system. -/
theorem finiteErgodicDecomposition : FiniteErgodicDecomposition :=
  finiteErgodicDecomposition_of finiteErgodicDecompositionStd_holds
    (finitelyManyErgodic_of ergodicLift_holds finitelyManyErgodicDecorated)

/-- `d:multiples-marginal`. For `h` without prime divisors in a finite set, the samples at the
multiples of `h` have the same empirical limit as all samples. -/
theorem multiplesMarginal : MultiplesMarginal :=
  multiplesMarginal_of (densityPower_of finiteErgodicDecomposition
    (rationalPrimes_of (rationalPrimesX_of ergodicLift_holds rationalPrimesDecorated)))

section Factor

variable {P : MorphicPresentation} {Y : Type}

open Classical in
/-- A lift of a tagged array `y(n)` in a factor to the morphic system: along a run
`y(n+1) = (S^D, id) y(n)` the lift follows `T^D`, at a reset it takes any preimage. -/
def liftArray (P : MorphicPresentation) (S : Y → Y) (g : Y → P.OrbitClosure) (D : ℕ)
    (y : ℕ → Y × ℂ) : ℕ → P.SysPoint
  | 0 => (g (y 0).1, (y 0).2)
  | n + 1 => if y (n + 1) = (S^[D] (y n).1, (y n).2) then P.sysStep D (liftArray P S g D y n)
      else (g (y (n + 1)).1, (y (n + 1)).2)

/-- The lift projects to the given array. -/
theorem liftArray_proj {S : Y → Y} {φ : P.OrbitClosure → Y}
    (hcomm : ∀ x, φ (P.orbitShift x) = S (φ x)) {g : Y → P.OrbitClosure} (hg : ∀ y, φ (g y) = y)
    (D : ℕ) (y : ℕ → Y × ℂ) (n : ℕ) :
    (φ (liftArray P S g D y n).1, (liftArray P S g D y n).2) = y n := by
  induction n with
  | zero => simp only [liftArray, hg]
  | succ n ih =>
    rw [liftArray]
    split_ifs with h
    · rw [h, ← ih]
      have hit : φ (P.orbitShift^[D] (liftArray P S g D y n).1) =
          S^[D] (φ (liftArray P S g D y n).1) :=
        (Function.Semiconj.iterate_right (f := φ) hcomm D).eq _
      simp only [MorphicPresentation.sysStep, hit]
    · simp only [hg]

end Factor

open Classical in
/-- `d:ac-transfer` on a continuous factor `(Y, S)` of the morphic system, with a finite tag that is
constant between resets: if the tagged points `y_j(n)` satisfy `y_j(n+1) = (S^D, id) y_j(n)` outside
`o(N_j)` indices, then in every joint empirical limit with uniformly bounded multiplicative weights
`∫ F(x) conj(B(y)) dζ = 0` for every `F ∈ L²` with absolutely continuous spectral measure for `S^D`.
For the morphic system itself this is `MorphicSystems.acTransfer_holds`. -/
theorem acTransfer_factor (P : MorphicPresentation) {Y : Type} [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] (S : Y → Y) (φ : C(P.OrbitClosure, Y)) (hsurj : Function.Surjective φ)
    (hcomm : ∀ x, φ (P.orbitShift x) = S (φ x)) (D : ℕ) (hD : 1 ≤ D) (N lo hi : ℕ → ℕ)
    (y : ℕ → ℕ → Y × ℂ) (b : ℕ → ℕ → ℂ) (hN : Tendsto N atTop atTop) (hlo : ∀ j, 1 ≤ lo j)
    (hhi : ∀ j, hi j ≤ N j)
    (hwin : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * N j ≤ (Finset.Icc (lo j) (hi j)).card)
    (hb : ∃ C : ℝ, ∀ j n, ‖b j n‖ ≤ C) (hmult : ∀ j, CoprimeMultiplicative (b j))
    (hres : Tendsto (fun j => (((Finset.Icc 1 (N j)).filter fun n =>
      y j (n + 1) ≠ (S^[D] (y j n).1, (y j n).2)).card : ℝ) / N j) atTop (𝓝 0))
    (htags : (Set.range fun p : ℕ × ℕ => (y p.1 p.2).2).Finite)
    (ζ : Measure ((Y × ℂ) × Seq2)) [IsProbabilityMeasure ζ]
    (hlim : ∀ f : (Y × ℂ) × Seq2 →ᵇ ℂ, Tendsto (fun j => ((Finset.Icc (lo j) (hi j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (lo j) (hi j), f (y j n, weightPoint (b j) n)) atTop (𝓝 (∫ z, f z ∂ζ)))
    (hR : MeasurePreserving (fun p : Y × ℂ => (S^[D] p.1, p.2)) (ζ.map Prod.fst)
      (ζ.map Prod.fst)) (F : Y × ℂ → ℂ) (hF : MemLp F 2 (ζ.map Prod.fst))
    (hac : HasACSpectrum (koopman hR) (hF.toLp F)) :
    ∫ z, F z.1 * conj (z.2 0) ∂ζ = 0 := by
  set g : Y → P.OrbitClosure := Function.surjInv hsurj with hgdef
  have hg : ∀ y, φ (g y) = y := Function.surjInv_eq hsurj
  set d : EmpiricalData P := ⟨N, lo, hi, fun j => liftArray P S g D (y j), b⟩ with hd
  have hst : d.Standing := ⟨hN, hlo, hhi, hwin, hb, hmult⟩
  have hproj : ∀ j n, (φ (d.point j n).1, (d.point j n).2) = y j n := fun j n =>
    liftArray_proj hcomm hg D (y j) n
  have hres' : d.FewResets D := by
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) hres
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_le]
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨h1, fun h => h2 ?_⟩
    show liftArray P S g D (y j) (n + 1) = _
    rw [liftArray, ite_eq_left h]
  have htag : ∀ j n, (d.point j n).2 = (y j n).2 := fun j n => congrArg Prod.snd (hproj j n)
  have htags' : d.FiniteTags := by
    unfold EmpiricalData.FiniteTags
    simp_rw [htag]
    exact htags
  -- a joint limit of the lifted data along a subsequence, and its image in the factor
  obtain ⟨C, hC⟩ := hb
  have hlen : ∀ᶠ j in atTop, (Finset.Icc (lo j) (hi j)).Nonempty := by
    obtain ⟨c, hc, hcw⟩ := hwin
    filter_upwards [hcw, hN.eventually_ge_atTop 1] with j h1 h2
    rw [← Finset.card_pos]
    have : (0 : ℝ) < c * N j := mul_pos hc (by exact_mod_cast h2)
    exact_mod_cast this.trans_le h1
  obtain ⟨j0, hj0⟩ := hlen.exists_forall_of_atTop
  set χ : ℕ → ℕ := fun j => j + j0 with hχ
  have hχm : StrictMono χ := fun a b h => Nat.add_lt_add_right h j0
  obtain ⟨ψ, hψ, ξ, hξ⟩ := exists_jointLimit_of_bounded (d.reindex χ) (C := C)
    (fun j n => hC _ n) htags'.isCompact (fun j n => ⟨(χ j, n), rfl⟩)
    (fun j => hj0 _ (Nat.le_add_left _ _))
  have hσ : StrictMono (χ ∘ ψ) := hχm.comp hψ
  set d' : EmpiricalData P := d.reindex (χ ∘ ψ) with hd'
  have hξ' : IsJointLimit d' ξ := hξ
  have hst' : d'.Standing := standing_reindex hst hσ
  have hfew : d'.FewResets D := hres'.comp hσ.tendsto_atTop
  have htag' : d'.FiniteTags := htags'.subset (by
    rintro _ ⟨p, rfl⟩
    exact ⟨((χ ∘ ψ) p.1, p.2), rfl⟩)
  have := hξ'.1
  have hJ := jointLimitInvariance P D d' hst' hfew ξ hξ'
  have hRX := measurePreserving_sysStep_of_joint hJ
  have hBX := hξ'.memLp_coord0 hst'
  set Φ₁ : P.SysPoint → Y × ℂ := fun p => (φ p.1, p.2) with hΦ₁
  have hΦ₁c : Continuous Φ₁ := (φ.continuous.comp continuous_fst).prodMk continuous_snd
  set Φ : P.JointPoint → (Y × ℂ) × Seq2 := fun z => (Φ₁ z.1, z.2) with hΦ
  have hΦc : Continuous Φ := (hΦ₁c.comp continuous_fst).prodMk continuous_snd
  have hmap : ξ.map Φ = ζ := by
    have : IsProbabilityMeasure (ξ.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦc.measurable.aemeasurable).mpr inferInstance
    have key : ∀ f : (Y × ℂ) × Seq2 →ᵇ ℂ, ∫ z, f z ∂(ξ.map Φ) = ∫ z, f z ∂ζ := by
      intro f
      rw [integral_map hΦc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      have h1 := hξ'.2 (f.compContinuous ⟨Φ, hΦc⟩)
      have h2 := (hlim f).comp hσ.tendsto_atTop
      refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ => ?_)
      show _ = f (Φ₁ (d'.point j n), weightPoint (d'.weight j) n)
      rw [show Φ₁ (d'.point j n) = y ((χ ∘ ψ) j) n from hproj _ n]
      rfl
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h1 := key (bcfOfReal f)
    have e : ∀ μ : Measure ((Y × ℂ) × Seq2), ∫ z, bcfOfReal f z ∂μ = ((∫ z, f z ∂μ : ℝ) : ℂ) :=
      fun μ => integral_ofReal
    rw [e, e] at h1
    exact_mod_cast h1
  have hmap1 : (ξ.map Prod.fst).map Φ₁ = ζ.map Prod.fst := by
    rw [Measure.map_map hΦ₁c.measurable measurable_fst, ← hmap,
      Measure.map_map measurable_fst hΦc.measurable]
    rfl
  have hΦp : MeasurePreserving Φ₁ (ξ.map Prod.fst) (ζ.map Prod.fst) := ⟨hΦ₁c.measurable, hmap1⟩
  have hFX : MemLp (F ∘ Φ₁) 2 (ξ.map Prod.fst) := hF.comp_measurePreserving hΦp
  -- the spectral type passes to the lift
  have hWF : Lp.compMeasurePreservingₗᵢ ℂ Φ₁ hΦp (hF.toLp F) = hFX.toLp (F ∘ Φ₁) :=
    Lp.toLp_compMeasurePreserving hF hΦp
  have hacX : HasACSpectrum (koopman hRX) (hFX.toLp (F ∘ Φ₁)) := by
    rw [← hWF]
    refine hac.of_intertwine _ fun v => ?_
    have h := compMeasurePreserving_koopman hΦp hR hRX (fun x => ?_) v
    · exact h
    · refine Prod.ext ?_ rfl
      exact (Function.Semiconj.iterate_right (f := φ) hcomm D).eq x.1
  have h0 := MorphicSystems.acTransfer_holds P D hD d' hst' hfew htag' ξ hξ' hRX hBX _ hacX
  rw [inner_pullSnd_pullFst hBX hFX] at h0
  have hmeas : AEStronglyMeasurable (fun z : (Y × ℂ) × Seq2 => F z.1 * conj (z.2 0)) ζ :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurable_fst.measurePreserving ζ).quasiMeasurePreserving).mul
      (Complex.continuous_conj.comp (continuous_coord0.comp continuous_snd)).aestronglyMeasurable
  rw [← hmap] at hmeas ⊢
  rw [integral_map hΦc.measurable.aemeasurable hmeas, ← h0]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact mul_comm _ _

/-- `d:weight-spectrum` on initial intervals. -/
theorem weightSpectrumInitial : WeightSpectrumInitial :=
  weightSpectrumInitial_of herglotzIsometry_holds spectralDomination_holds
    (weightSpectrumOneBounded_of herglotzIsometry_holds spectralDomination_holds
      (oneBoundedCommonModel_of twistChoice_holds
        (projectedFlatnessModel_of projectedFlatnessAtHeight)))

/-- `d:weight-spectrum`. Let `u_j` be uniformly bounded multiplicative functions and let `η` be an
empirical limit of the shifts `S^n u_j`, `n ∈ [lo_j, hi_j] ⊆ [1, N_j]`, over intervals of positive
lower relative length (`lo_j = 1`, `hi_j = N_j` is the first assertion). The spectral measure of
the coordinate is the sum of an absolutely continuous measure and a measure on the rational points
of the circle. -/
theorem weightSpectrum (N lo hi : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (hN : Tendsto N atTop atTop)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, hi j ≤ N j)
    (hwin : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * N j ≤ (Finset.Icc (lo j) (hi j)).card)
    (hu : ∃ C : ℝ, ∀ j n, ‖u j n‖ ≤ C) (hmult : ∀ j, CoprimeMultiplicative (u j))
    (η : Measure Seq2) (hη : IsWeightLimit lo hi u η) (hS : MeasurePreserving shift2 η η)
    (hB : MemLp coord0 2 η) :
    ∃ σac σr : Measure Circle1, IsSpectralMeasure (koopman hS) (hB.toLp coord0) (σac + σr) ∧
      σac ≪ (volume : Measure Circle1) ∧ σr rationalPointsᶜ = 0 := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨c, hc, hcw⟩ := hwin
  have := hη.1
  obtain ⟨j0, hj0⟩ := (hN.eventually_ge_atTop 1).exists_forall_of_atTop
  -- an initial-interval limit along a subsequence dominates `η`
  obtain ⟨φ, hφ, η', hη'⟩ := exists_weightLimit (fun j => N (j + j0)) (fun j => u (j + j0))
    (fun j n => hC _ n) (fun j => hj0 _ (by omega))
  set χ : ℕ → ℕ := fun j => φ j + j0 with hχ
  have hχm : StrictMono χ := fun a b hab => by simp only [hχ]; have := hφ hab; omega
  have hχt : Tendsto χ atTop atTop := hχm.tendsto_atTop
  have := hη'.1
  have hNχ : Tendsto (fun j => N (χ j)) atTop atTop := hN.comp hχt
  have hηχ : IsWeightLimit (fun j => lo (χ j)) (fun j => hi (χ j)) (fun j => u (χ j)) η :=
    ⟨hη.1, fun f => (hη.2 f).comp hχt⟩
  have hS' : MeasurePreserving shift2 η' η' := hη'.measurePreserving_shift2 hNχ
  have hne' : ∀ᶠ j in atTop, (Finset.Icc 1 (N (χ j))).Nonempty :=
    Eventually.of_forall fun j => Finset.nonempty_Icc.mpr (hj0 _ (by simp only [hχ]; omega))
  have hB' : MemLp coord0 2 η' := hη'.memLp_coord0 hne' (fun j n => hC _ n)
  obtain ⟨σac, σr, hσ, hac, hrat⟩ := weightSpectrumInitial (fun j => N (χ j)) (fun j => u (χ j))
    hNχ ⟨C, fun j n => hC _ n⟩ (fun j => hmult _) η' hη' hS' hB'
  have hle : η ≤ ENNReal.ofReal c⁻¹ • η' :=
    weightLimit_le_smul hηχ hη' (fun j => hlo _) (fun j => hhi _) hc (hcw.filter_mono hχt)
  -- the spectral measure for `η` is dominated by the one for `η'`
  obtain ⟨σ, hσ'⟩ := herglotzIsometry_holds _ (koopman hS) (hB.toLp coord0)
  have hdom := MorphicSystems.transportDomination_holds Seq2 shift2 1 le_rfl η' η hS' hS
    (ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top hle coord0 hB' hB (σac + σr) σ hσ hσ'
  have hid : (fun t : Circle1 => 1 • t) = id := by
    funext t
    exact one_smul ℕ t
  rw [hid, Measure.map_id] at hdom
  obtain ⟨τac, τr, hτ, h1, h2⟩ := (((ACRat.of_decomp hac hrat).smul _).mono hdom).decomp
  exact ⟨τac, τr, hτ ▸ hσ', h1, h2⟩

/-! ### Logarithmic phases -/

/-- `d:exponential-phase`. The complete words of an exponential letter have phase sum
`o(L_j(a))` as `L_j(a)/s → ∞`, uniformly in admissible placements. -/
theorem exponentialPhase : ExponentialPhase := exponentialPhase_of perronPositive_holds

/-- `d:ordered-lists`, lists of relative length at least `ε`. -/
theorem orderedListPhase : OrderedListPhase := orderedListPhase_of perronPositive_holds

/-- `d:polynomial-phase`, second assertion, for the words of one letter. -/
theorem polynomialFactorPhase : PolynomialFactorPhase := polynomialFactorPhase_of orderedListPhase

open MorphicPresentation in
/-- `d:ordered-lists`. Let `v` be a polynomial word and let `V` be the concatenation of the words
`U_i(v)` over consecutive indices `i`, in increasing or decreasing order. The phase sum of `V` is
`o(|V|)` if the indices start at zero and `|V|/s → ∞`, or if `|V| ≥ εN`. -/
theorem orderedLists (P : MorphicPresentation) (hne : P.Nonerasing) (hcl : P.OccurrenceClosed)
    (hob : P.OneBounded) (v : List P.Letter) (hv : ∀ c ∈ v, P.IsPolyLetter c) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (N : ℕ → ℕ) (t : ℕ → ℝ) (hNt : ScaleSeq N t) (η : ℝ) (hη : 0 < η) :
    (∃ R : ℝ, ∀ᶠ j in atTop, ∀ m : ℕ,
      (R * ((N j : ℝ) / |t j|) ≤ (P.incList v 0 m).length →
        PhaseBound (t j) δ (N j) (η * (P.incList v 0 m).length) (P.incList v 0 m)) ∧
      (R * ((N j : ℝ) / |t j|) ≤ (P.decList v 0 m).length →
        PhaseBound (t j) δ (N j) (η * (P.decList v 0 m).length) (P.decList v 0 m))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ b m : ℕ,
      (ε * N j ≤ (P.incList v b m).length →
        PhaseBound (t j) δ (N j) (η * (P.incList v b m).length) (P.incList v b m)) ∧
      (ε * N j ≤ (P.decList v b m).length →
        PhaseBound (t j) δ (N j) (η * (P.decList v b m).length) (P.decList v b m)) := by
  refine ⟨?_, fun ε hε => orderedListPhase P hne hcl hob v hv δ hδ hδ1 N t hNt ε η hε hη⟩
  have hW : v = [] ∨ WordData P v δ := by
    by_cases hvne : v = []
    · exact Or.inl hvne
    · exact Or.inr ⟨exists_wordType perronPositive_holds hne hcl hv hvne,
        exists_wordMean perronPositive_holds hne hcl hob hv hvne,
        fourierCS_tileW perronPositive_holds hne hcl hob hv hvne,
        cwBound_word hob fun c hc => cwBound_letter perronPositive_holds hne hcl hob hδ c (hv c hc)⟩
  obtain ⟨R₁, h₁⟩ := initial_bound hδ hob hW false hNt hη
  obtain ⟨R₂, h₂⟩ := initial_bound hδ hob hW true hNt hη
  refine ⟨max R₁ R₂, ?_⟩
  filter_upwards [h₁, h₂] with j h1 h2 m
  have hs : (0 : ℝ) ≤ (N j : ℝ) / |t j| := by positivity
  rw [← ordList_false, ← ordList_true]
  exact ⟨fun h => h1 m ((mul_le_mul_of_nonneg_right (le_max_left _ _) hs).trans h),
    fun h => h2 m ((mul_le_mul_of_nonneg_right (le_max_right _ _) hs).trans h)⟩

open MorphicPresentation in
/-- `d:polynomial-phase`. For a polynomial word `v` the complete words `U_i(v)` have phase sum
`o(L_i(v))` as `L_i(v)/s → ∞`, and every contiguous factor of these words has phase sum `o(N)`,
uniformly in the level, the factor and the placement. -/
theorem polynomialPhase (P : MorphicPresentation) (hne : P.Nonerasing) (hcl : P.OccurrenceClosed)
    (hob : P.OneBounded) (v : List P.Letter) (hv : ∀ c ∈ v, P.IsPolyLetter c) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (N : ℕ → ℕ) (t : ℕ → ℝ) (hNt : ScaleSeq N t) (ε : ℝ) (hε : 0 < ε) :
    (∃ R : ℝ, ∀ᶠ j in atTop, ∀ i : ℕ, R * ((N j : ℝ) / |t j|) ≤ (P.tileW i v).length →
      PhaseBound (t j) δ (N j) (ε * (P.tileW i v).length) (P.tileW i v)) ∧
    ∀ᶠ j in atTop, ∀ i p h : ℕ,
      PhaseBound (t j) δ (N j) (ε * N j) (((P.tileW i v).drop p).take h) := by
  refine ⟨cwBound_word hob (fun c hc => cwBound_letter perronPositive_holds hne hcl hob hδ c
    (hv c hc)) N t hNt ε hε, ?_⟩
  set ε' : ℝ := ε / (v.length + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hall : ∀ᶠ j in atTop, ∀ c : P.Letter, P.IsPolyLetter c → ∀ k p h : ℕ,
      PhaseBound (t j) δ (N j) (ε' * N j) (((P.tile k c).drop p).take h) := by
    refine eventually_all.mpr fun c => ?_
    by_cases hc : P.IsPolyLetter c
    · exact (polynomialFactorPhase P hne hcl hob c hc δ hδ hδ1 N t hNt ε' hε'0).mono
        fun j hj _ => hj
    · exact Eventually.of_forall fun j h => absurd h hc
  filter_upwards [hall] with j hj i p h
  have hflat : P.tileW i v = (v.map (P.tile i)).flatten := by
    rw [MorphicPresentation.tileW, List.flatMap_def]
  have hb : FactorBound (t j) δ (N j) ((v.map (P.tile i)).length * (ε' * N j)) (P.tileW i v) := by
    rw [hflat]
    refine FactorBound.flatten _ fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact fun p h => hj c (hv c hc) i p h
  refine (hb p h).mono ?_
  rw [List.length_map, hε', ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- `d:log-factors`. Every factor of a morphic word with values of modulus at most one, placed at
consecutive points of `[δN, N]`, has phase sum `o(N)`, uniformly over factors and placements. -/
theorem logFactors : LogFactors :=
  logFactors_of (wordGrowthType_of perronPositive_holds) exponentialPhase polynomialFactorPhase
    orderedListPhase

/-- `d:logphase`. If `|t_j| → ∞` and `|t_j|/N_j → 0`, then
`sup |∑_{n ∈ I} n^{it_j} b(n) F(T^{Dn+s} y)| = o(N_j)` over all points `y`, all shifts `s ≥ 0`
and all intervals `I ⊆ [1, N_j]`, for every fixed periodic `b` and continuous `F`; the same holds
on every continuous factor. -/
theorem logPhase (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D) (b : ℕ → ℂ) (q : ℕ) (hq : 1 ≤ q)
    (hb : ∀ n, b (n + q) = b n) (N : ℕ → ℕ) (t : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j => |t j|) atTop atTop)
    (htN : Tendsto (fun j => |t j| / N j) atTop (𝓝 0)) :
    (∀ F : C(P.OrbitClosure, ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ (y : P.OrbitClosure) (s a c : ℕ), 1 ≤ a → c ≤ N j →
        ‖∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
          F (P.orbitShift^[D * n + s] y)‖ ≤ ε * N j) ∧
    ∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(P.OrbitClosure, Y)),
      Function.Surjective φ → (∀ x, φ (P.orbitShift x) = S (φ x)) → ∀ G : C(Y, ℂ),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (y : Y) (s a c : ℕ), 1 ≤ a → c ≤ N j →
          ‖∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
            G (S^[D * n + s] y)‖ ≤ ε * N j := by
  have key : ∀ F : C(P.OrbitClosure, ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ (y : P.OrbitClosure) (s a c : ℕ), 1 ≤ a → c ≤ N j →
        ‖∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
          F (P.orbitShift^[D * n + s] y)‖ ≤ ε * N j := by
    intro F ε hε
    filter_upwards [logPhase_of logFactors cylinderRecoding_holds P D hD b q hq hb F N t hN ht htN
      ε hε] with j hj y s a c ha hc
    have := hj (P.orbitShift^[s] y) a c ha hc
    simpa only [Function.iterate_add_apply] using this
  refine ⟨key, fun Y _ S φ hsurj hcomm G ε hε => ?_⟩
  filter_upwards [key (G.comp φ) ε hε] with j hj y s a c ha hc
  obtain ⟨x, rfl⟩ := hsurj y
  have hit : ∀ m, φ (P.orbitShift^[m] x) = S^[m] (φ x) := fun m =>
    (Function.Semiconj.iterate_right (f := φ) hcomm m).eq x
  have := hj x s a c ha hc
  simpa only [ContinuousMap.comp_apply, hit] using this

/-- `d:logphase` on the two-sided system, with an arbitrary integer shift of the point. -/
theorem logPhase_twoSided (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D) (b : ℕ → ℂ) (q : ℕ)
    (hq : 1 ≤ q) (hb : ∀ n, b (n + q) = b n) (N : ℕ → ℕ) (t : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun j => |t j|) atTop atTop)
    (htN : Tendsto (fun j => |t j| / N j) atTop (𝓝 0)) (F : C(MorphicSystems.TwoSided P, ℂ)) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (x : MorphicSystems.TwoSided P) (s : ℤ) (a c : ℕ), 1 ≤ a → c ≤ N j →
      ‖∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
        F (MorphicSystems.twoShift P (((D * n : ℕ) : ℤ) + s) x)‖ ≤ ε * N j := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n, ‖b n‖ ≤ C := by
    refine ⟨∑ r ∈ Finset.range q, ‖b r‖, fun n => ?_⟩
    have hmod : ∀ k r : ℕ, b (r + q * k) = b r := by
      intro k r
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hb, ih]
    rw [← Nat.mod_add_div n q, hmod]
    exact Finset.single_le_sum (f := fun r => ‖b r‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt n (by omega)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set δ : ℝ := ε / (2 * (C + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨H, F', hF'⟩ := MorphicSystems.exists_window_approx F δ hδ
  filter_upwards [(logPhase P D hD b q hq hb N t hN ht htN).1 F' (ε / 2) (half_pos hε)] with
    j hj x s a c ha hc
  have hone := hj (MorphicSystems.proj H (MorphicSystems.twoShift P s x)) 0 a c ha hc
  have hterm : ∀ n : ℕ, ‖Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
        F (MorphicSystems.twoShift P (((D * n : ℕ) : ℤ) + s) x) -
      Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
        F' (P.orbitShift^[D * n + 0] (MorphicSystems.proj H (MorphicSystems.twoShift P s x)))‖ ≤
          C * δ := by
    intro n
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, add_zero,
      ← MorphicSystems.proj_twoShift_add]
    exact mul_le_mul (hC n) (hF' _) (norm_nonneg _) hC0
  have hcard : ((Finset.Icc a c).card : ℝ) ≤ N j := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : c + 1 - a ≤ N j)
  have hd := MorphicSystems.norm_sum_sub_le_card (s := Finset.Icc a c) hterm
  have htri := norm_sub_norm_le
    (∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
      F (MorphicSystems.twoShift P (((D * n : ℕ) : ℤ) + s) x))
    (∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
      F' (P.orbitShift^[D * n + 0] (MorphicSystems.proj H (MorphicSystems.twoShift P s x))))
  have h3 : ((Finset.Icc a c).card : ℝ) * (C * δ) ≤ N j * (ε / 2) :=
    mul_le_mul hcard (MorphicSystems.mul_delta_le hC0 hε) (by positivity) (Nat.cast_nonneg _)
  linarith

/-- `d:logphase` on the continuous factors of the two-sided system. -/
theorem logPhase_twoSided_factor (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D) (b : ℕ → ℂ)
    (q : ℕ) (hq : 1 ≤ q) (hb : ∀ n, b (n + q) = b n) (N : ℕ → ℕ) (t : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (ht : Tendsto (fun j => |t j|) atTop atTop)
    (htN : Tendsto (fun j => |t j| / N j) atTop (𝓝 0)) {Y : Type*} [TopologicalSpace Y]
    (S : Y → Y) (φ : C(MorphicSystems.TwoSided P, Y)) (hφ : Function.Surjective φ)
    (hS : ∀ x, φ (MorphicSystems.twoShift P 1 x) = S (φ x)) (F : C(Y, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (y : Y) (s a c : ℕ), 1 ≤ a → c ≤ N j →
      ‖∑ n ∈ Finset.Icc a c, Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
        F (S^[D * n + s] y)‖ ≤ ε * N j := by
  have hit : ∀ (m : ℕ) x, φ (MorphicSystems.twoShift P (m : ℤ) x) = S^[m] (φ x) := fun m x => by
    rw [← MorphicSystems.iterate_twoShift_one]
    exact Function.Semiconj.iterate_right hS m x
  filter_upwards [logPhase_twoSided P D hD b q hq hb N t hN ht htN (F.comp φ) ε hε] with
    j hj y s a c ha hc
  obtain ⟨x, rfl⟩ := hφ y
  have h := hj x s a c ha hc
  simp only [ContinuousMap.comp_apply, ← Nat.cast_add, hit] at h
  exact h

/-! ### The rational part of the weight -/

/-- `d:height-projection`, case `τ ≠ 0`: `𝓡B = 0`. -/
theorem twistNonzero : TwistNonzero :=
  twistNonzero_of herglotzIsometry_holds spectralDomination_holds
    (projectedFlatnessModel_of projectedFlatnessAtHeight)

/-- `d:height-projection`, case `τ = 0`: `𝓡B ∈ Z𝓗`, in every stationary extension. -/
theorem twistZero : TwistZero :=
  twistZero_of (extensionShortHeight_of (windowShortHeight_of_sqrt
    (charWindowHeightSqrt_of (zeroFreqHeightSqrt_holds_near mrPretentiousNear_holds))
    residueIndicatorComponents_holds))

/-- `d:height-projection` for joint limits: along a subsequence one of the two cases holds. -/
theorem heightProjectionJoint : HeightProjectionJoint :=
  heightProjectionJoint_of (twistAlternative_of twistChoice_holds twistNonzero twistZero)

/-- `d:height-projection`. On the common model `𝓡A ∈ 𝓗`. For the bounded weight coordinate `B` in a
joint limit over intervals of positive relative length, `𝓡B = 0` if `τ ≠ 0`, and `𝓡B ∈ Z𝓗` if
`τ = 0`; the latter holds in every stationary extension by the height, the residues and the phase
`Z`, and every joint limit has a subsequence to which one of the two cases applies. -/
theorem heightProjection :
    (∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ) (a : ℕ → ℂ), CommonModel N u t τ a →
      ∀ (ψ : ℕ → ℕ) (c' : ℝ) (ξ : Measure ModelPt), IsModelMeasure N u t ψ c' ξ →
        ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ),
          rationalProjection (koopman hS) (hA.toLp modelA) ∈ heightResidueSpace ξ) ∧
      TwistNonzero ∧ TwistZero ∧ HeightProjectionJoint :=
  ⟨fun _ _ _ _ _ hM _ _ _ hξ hS hA => rationalProjection_modelA_mem hM hξ hS hA, twistNonzero,
    twistZero, heightProjectionJoint⟩

/-- `d:rational-pairing`. In the joint limits of `(T^{Dn} y_j, S^n ḡ)` over intervals of positive
lower relative length, `𝓡B` is orthogonal to every square-integrable function of the system. -/
theorem rationalPairing : RationalPairing :=
  rationalPairing_of (logPhase_of logFactors cylinderRecoding_holds) heightProjectionJoint

/-! ### Substitution spectra -/

section Spectral

open GelfondSarnak.Spectral GelfondSarnak.SpectralWords
open GelfondSarnak.SharpMaximal (SharpMomentConclusion sharpMomentConclusion_of)

/-- `master:E`. Every primitive substitution on two letters has purely singular spectrum, for every
nontrivial word output and every invariant probability of the two-sided or one-sided output
system. For a primitive substitution that acts on two letters or is irreducible Pisot, with Perron
value `θ`, the full-torus moment, the word estimates with their exceptional sets, the moments of
the maximal word sums and the common spectral carrier hold with positive savings
(`SubstitutionSpectralConclusion`). With the exponents `ε`, `δ` of the word estimates the moments
of order `0 < s < 2` have the saving `κ_s = min {s ε, (1 - s/2) δ}` (`SharpMomentConclusion`), and
positive rational savings are found by a terminating search for finite certificates
(`EffectiveSavingsConclusion`). -/
theorem strictMoments_singularSpectra :
    (∀ (σ : Substitution (Fin 2)), IsPrimitive σ → ∀ (b : ℕ) (π : WordOutput 2 b),
      NontrivialOutput π →
      (∀ (μ : Measure (ℤ → Fin b)), IsProbabilityMeasure μ → μ (outputSpaceTwo σ π)ᶜ = 0 →
        MeasurePreserving shiftTwo μ μ → HasPurelySingularSpectrum shiftTwo μ) ∧
      ∀ (μ : Measure (ℕ → Fin b)), IsProbabilityMeasure μ → μ (outputSpaceOne σ π)ᶜ = 0 →
        MeasurePreserving shiftOne μ μ → HasPurelySingularSpectrum shiftOne μ) ∧
    ∀ (d : ℕ) (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
      (d = 2 ∨ IrreducibleIncidence σ ∧ PisotIncidence σ θ) →
      SubstitutionSpectralConclusion σ θ ∧
        ∀ (b : ℕ) (π : WordOutput d b), NontrivialOutput π →
          (∃ W : WordSpectralConclusion σ θ π, SharpMomentConclusion W) ∧
            EffectiveSavingsConclusion σ θ π := by
  refine ⟨fun σ hprim b π hπ => ⟨fun μ h1 h2 h3 =>
    primitive_binary_purelySingular_two σ hprim b π hπ μ h1 h2 h3, fun μ h1 h2 h3 =>
    primitive_binary_purelySingular_one σ hprim b π hπ μ h1 h2 h3⟩, ?_⟩
  intro d σ θ hprim hθ hclass
  have hS : SubstitutionSpectralConclusion σ θ := by
    rcases hclass with rfl | ⟨hirr, hpisot⟩
    · have h := masterE_binary σ θ hprim hθ
      exact ⟨h.torus, h.line, h.words⟩
    · exact masterE_pisot σ θ hprim hθ hirr hpisot
  refine ⟨hS, fun b π hπ => ⟨?_, masterE_effective σ θ hprim hθ hclass.symm π hπ⟩⟩
  obtain ⟨W⟩ := hS.words b π hπ
  exact ⟨W, sharpMomentConclusion_of hprim hπ W⟩

/-- `e:pisot`. The same conclusions for primitive substitutions with irreducible incidence
polynomial and Pisot Perron value, together with the pure singularity of the spectrum of every
invariant probability of every nontrivial word output. -/
theorem pisotSubstitutions {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hpisot : PisotIncidence σ θ) :
    SubstitutionSpectralConclusion σ θ ∧
    ∀ (b : ℕ) (π : WordOutput d b), NontrivialOutput π →
      (∀ (μ : Measure (ℤ → Fin b)), IsProbabilityMeasure μ → μ (outputSpaceTwo σ π)ᶜ = 0 →
        MeasurePreserving shiftTwo μ μ → HasPurelySingularSpectrum shiftTwo μ) ∧
      (∀ (μ : Measure (ℕ → Fin b)), IsProbabilityMeasure μ → μ (outputSpaceOne σ π)ᶜ = 0 →
        MeasurePreserving shiftOne μ μ → HasPurelySingularSpectrum shiftOne μ) ∧
      (∃ W : WordSpectralConclusion σ θ π, SharpMomentConclusion W) ∧
      EffectiveSavingsConclusion σ θ π := by
  have h := masterE_pisot σ θ hprim hθ hirr hpisot
  refine ⟨h, fun b π hπ => ?_⟩
  obtain ⟨hw⟩ := h.words b π hπ
  exact ⟨fun μ h1 h2 h3 => wordConclusion_purelySingular_two σ θ π hw μ h1 h2 h3,
    fun μ h1 h2 h3 => wordConclusion_purelySingular_one σ θ π hw μ h1 h2 h3,
    ⟨hw, sharpMomentConclusion_of hprim hπ hw⟩, masterE_effective σ θ hprim hθ (Or.inl ⟨hirr, hpisot⟩) π hπ⟩

/-- `e:pisot-witness`. Every primitive substitution with irreducible Pisot incidence matrix
satisfies the finite-gap condition `e:finite-gap`. -/
theorem pisotFiniteGap {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hpisot : PisotIncidence σ θ) : FiniteGap σ θ :=
  finiteGap_irreducible σ θ hprim hθ hirr (Or.inl hpisot)

/-- `e:operator`. Let `L` act on the orthogonal sum of the finite-dimensional space `X` and `Xᗮ`,
with `‖Ax‖ ≥ (1 + 3κ)‖x‖`, `‖D‖ ≤ 1 - 3κ`, `‖B‖, ‖C‖ ≤ κ`, `0 < κ < 1/6`, for its blocks. If `I` is
Hilbert–Schmidt and `O` is bounded, the Hilbert–Schmidt norm of `O Lⁿ I`, computed in an
orthonormal basis `e`, is not one fixed positive constant for all `n ≥ 1`. -/
theorem expandingBlock_no_constant_norm {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (X : Submodule ℂ E) [FiniteDimensional ℂ X] (L : E →L[ℂ] E) (κ : ℝ) (hκ : 0 < κ)
    (hκ6 : κ < 1 / 6) (hA : ∀ x ∈ X, (1 + 3 * κ) * ‖x‖ ≤ ‖X.starProjection (L x)‖)
    (hB : ∀ y ∈ Xᗮ, ‖X.starProjection (L y)‖ ≤ κ * ‖y‖)
    (hC : ∀ x ∈ X, ‖L x - X.starProjection (L x)‖ ≤ κ * ‖x‖)
    (hD : ∀ y ∈ Xᗮ, ‖L y - X.starProjection (L y)‖ ≤ (1 - 3 * κ) * ‖y‖)
    {ι : Type*} (e : HilbertBasis ι ℂ V) (I : V →L[ℂ] E) (hI : Summable fun j => ‖I (e j)‖ ^ 2)
    (O : E →L[ℂ] V) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → HasSum (fun j => ‖O ((L ^ n) (I (e j)))‖ ^ 2) (c ^ 2) := by
  rintro ⟨c, hc, h⟩
  have hdec : ∀ g : E, L g = L (X.starProjection g) + L (g - X.starProjection g) := fun g => by
    rw [← map_add, add_sub_cancel]
  have hX : ∀ g, X.starProjection g ∈ X := fun g => Submodule.starProjection_apply_mem X g
  have hY : ∀ g, g - X.starProjection g ∈ Xᗮ := fun g =>
    Submodule.sub_starProjection_mem_orthogonal g
  refine OpConeData.no_constant_output ⟨L, X.starProjection, X, inferInstance, hX, κ, hκ, hκ6,
    fun g => ?_, fun g => ?_⟩ O (fun j => I (e j)) hI (c ^ 2) (by positivity) h
  · rw [hdec g, map_add]
    have h1 := hA _ (hX g)
    have h2 := hB _ (hY g)
    have h3 := norm_sub_le (X.starProjection (L (X.starProjection g)) +
      X.starProjection (L (g - X.starProjection g))) (X.starProjection (L (g - X.starProjection g)))
    rw [add_sub_cancel_right] at h3
    linarith
  · have h1 := hC _ (hX g)
    have h2 := hD _ (hY g)
    have e1 : L g - X.starProjection (L g) =
        (L (X.starProjection g) - X.starProjection (L (X.starProjection g))) +
          (L (g - X.starProjection g) - X.starProjection (L (g - X.starProjection g))) := by
      rw [hdec g, map_add]
      abel
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)

/-- `e:uniform-fibres`. For a finite set `Γ` of frequencies and coefficients depending continuously
on a point `y` of a compact space, pointwise strictness `∫ log |D_y| < (1/2) log λ` on the torus
gives `J ≥ 1` and `γ > 0` with `∫ log max(|D_y|, e^{-J}) ≤ (1/2) log λ - 3γ` for every `y`. -/
theorem uniformFibres {m : ℕ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (Λ : ℝ)
    (Γ : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → Y → ℂ) (hc : ∀ k ∈ Γ, Continuous (c k))
    (hpoint : ∀ y, extendedLogMean (letterTorusHaar m) (fun x => ∑ k ∈ Γ, c k y * torusPhase k x) <
      ((Real.log Λ / 2 : ℝ) : EReal)) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ y,
      ∫ x, Real.log (max ‖∑ k ∈ Γ, c k y * torusPhase k x‖ (Real.exp (-J))) ∂letterTorusHaar m ≤
        Real.log Λ / 2 - 3 * γ := by
  have hsum : ∀ y x, ∑ i : Γ, c i.1 y * torusPhase i.1 x = ∑ k ∈ Γ, c k y * torusPhase k x :=
    fun y x => Finset.sum_coe_sort Γ fun k => c k y * torusPhase k x
  obtain ⟨J, hJ, γ, hγ, h⟩ := finitePhase_extendedLogMean_uniform_gap (letterTorusHaar m)
    (fun i : Γ => torusPhase i.1) (fun y i => c i.1 y) (fun i => hc i.1 i.2) (Real.log Λ / 2)
    (fun y => by simpa only [hsum] using hpoint y)
  refine ⟨J, hJ, γ, hγ, fun y => ?_⟩
  have := h y
  simpa only [finitePhaseLogMoment, hsum, truncatedLogValue] using this

end Spectral

end GelfondSarnak.MainTheorems.MorphicSpectral
