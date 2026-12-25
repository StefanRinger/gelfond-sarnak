import GelfondSarnak.Morphic.PairStatements
import GelfondSarnak.Morphic.CrossType
import GelfondSarnak.Morphic.SpectralCalculus

/-!
# The periodic case of d:same-component

Paper, proof of Theorem d:same-component: "The periodic case is immediate." A vector with
absolutely continuous spectral measure that is fixed by a power `U^p` of the Koopman isometry
vanishes: `∫ |e(pt) − 1|² dσ = ‖U^p v − v‖² = 0` puts `σ` on the finite set `e(pt) = 1`, which is
Haar-null. Hence for a periodic ergodic measure all absolutely continuous pairings vanish.

* `eq_zero_of_hasACSpectrum_of_iterate_eq`;
* `acPairsVanish_of_periodic`;
* `ReturnLengthAlternativeAperiodic`: the aperiodic case (proved in `ReturnSpace.lean`);
* `returnLengthAlternative_of : ReturnLengthAlternativeAperiodic → ReturnLengthAlternative`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The points `t` with `e(pt) = 1` are rational. -/
theorem fourier_eq_one_subset_rational (p : ℕ) (hp : 1 ≤ p) :
    {t : Circle1 | fourier (p : ℤ) t = 1} ⊆ Set.range fun q : ℚ => ((q : ℝ) : Circle1) := by
  intro t ht
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h : fourier (p : ℤ) (x : Circle1) = 1 := ht
  rw [fourier_coe_apply, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [Complex.ofReal_one, div_one] at hn
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hx : x = (n : ℝ) / p := by
    have h2 : ((2 * Real.pi * (p : ℝ) * x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hn
    have h3 := mul_right_cancel₀ Complex.I_ne_zero h2
    have h4 : 2 * Real.pi * (p : ℝ) * x = 2 * Real.pi * (n : ℝ) := by exact_mod_cast h3
    field_simp
    nlinarith [Real.pi_pos]
  refine ⟨(n : ℚ) / p, ?_⟩
  simp only [hx]
  push_cast
  rfl

/-- An absolutely continuous vector fixed by a power of the isometry vanishes. -/
theorem eq_zero_of_hasACSpectrum_of_iterate_eq {U : H →ₗᵢ[ℂ] H} {v : H} (hac : HasACSpectrum U v)
    {p : ℕ} (hp : 1 ≤ p) (hv : (⇑U)^[p] v = v) : v = 0 := by
  obtain ⟨σ, hσ, hσac⟩ := hac
  have := hσ.1
  set c : ℕ → ℂ := fun k => (if k = p then 1 else 0) - (if k = 0 then 1 else 0) with hc
  have hpoly := norm_sq_poly_eq_integral hσ (p + 1) c
  have hL : ∑ k ∈ Finset.range (p + 1), c k • (⇑U)^[k] v = 0 := by
    simp only [hc, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_range]
    simp [hv]
  have hR : ∀ t : Circle1, ∑ k ∈ Finset.range (p + 1), c k * fourier (k : ℤ) t =
      fourier (p : ℤ) t - 1 := by
    intro t
    simp only [hc, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_range]
    simp
  rw [hL, norm_zero, zero_pow two_ne_zero] at hpoly
  simp_rw [hR] at hpoly
  have hcont : Continuous fun t : Circle1 => ‖fourier (p : ℤ) t - 1‖ ^ 2 :=
    (((fourier (p : ℤ)).continuous.sub continuous_const).norm).pow 2
  have hint : Integrable (fun t : Circle1 => ‖fourier (p : ℤ) t - 1‖ ^ 2) σ := by
    refine Integrable.mono' (integrable_const (4 : ℝ)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have h1 : ‖fourier (p : ℤ) t - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_fourier_apply, norm_one]; norm_num
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    nlinarith [norm_nonneg (fourier (p : ℤ) t - 1)]
  have hae : ∀ᵐ t ∂σ, fourier (p : ℤ) t = 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun t => by positivity) hint).mp hpoly.symm
    filter_upwards [h0] with t ht
    have ht' : ‖fourier (p : ℤ) t - 1‖ ^ 2 = 0 := ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ht'))
  have hnoat : NullSingletonClass (volume : Measure Circle1) := ⟨volume_singleton_circle⟩
  have hvol : (volume : Measure Circle1) {t | fourier (p : ℤ) t = 1} = 0 :=
    ((Set.countable_range _).mono (fourier_eq_one_subset_rational p hp)).measure_zero _
  have hσS : σ {t | fourier (p : ℤ) t = 1} = 0 := hσac hvol
  have hσc : σ {t | ¬ fourier (p : ℤ) t = 1} = 0 := ae_iff.mp hae
  have hσu : σ Set.univ = 0 := by
    have hu : (Set.univ : Set Circle1) =
        {t | fourier (p : ℤ) t = 1} ∪ {t | ¬ fourier (p : ℤ) t = 1} := by
      ext t
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      exact em _
    rw [hu]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hσS, hσc, add_zero])) bot_le
  have h0 := hσ.2 0
  simp only [Nat.cast_zero, fourier_zero, Function.iterate_zero, id_eq] at h0
  rw [integral_const, measureReal_def, hσu, ENNReal.toReal_zero, zero_smul] at h0
  exact inner_self_eq_zero.mp h0.symm

/-- Paper, proof of d:same-component, periodic case: for an invariant probability carried by
the points of some period `p ≥ 1`, all absolutely continuous pairings vanish. -/
theorem acPairsVanish_of_periodic (P : MorphicPresentation) (μ : Measure P.OrbitClosure)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving P.orbitShift μ μ) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ᵐ x ∂μ, P.orbitShift^[p] x = x) (a b : ℕ) : ACPairsVanish P μ hμ a b := by
  intro τ _ hτ K hK h1 h2 F G hF hG hFac
  set v := hF.toLp F with hvdef
  have hfix : (⇑(koopman hμ))^[p] v = v := by
    refine Lp.ext ?_
    have hc := (hμ.iterate p).quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp
    filter_upwards [koopman_iterate_ae_Lp hμ v p, hc, hper, hF.coeFn_toLp] with x e1 e2 e3 e4
    exact e1.trans (e2.trans ((congrArg F e3).trans e4.symm))
  have hv0 : v = 0 := eq_zero_of_hasACSpectrum_of_iterate_eq hFac hp hfix
  have hF0 : F =ᵐ[μ] 0 := by
    have e := hF.coeFn_toLp
    rw [← hvdef, hv0] at e
    filter_upwards [e, Lp.coeFn_zero ℂ 2 μ] with x e1 e2
    rw [← e1, e2]
  have hac : τ.map Prod.fst ≪ μ := Measure.absolutelyContinuous_of_le_smul h1
  have hz : ∀ᵐ z ∂τ, F z.1 = 0 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le hF0)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with z hz'
  simp [hz']

/-- Statement, proved (`returnLengthAlternativeAperiodic_of` in `ReturnSpace.lean`, from
`ReturnGeometricCase` and `ReturnRecodingCase`). Paper, subsection d:returns, aperiodic case:
`ReturnLengthAlternative` for ergodic probabilities on `X_w` that are not carried by the points of a
fixed period (the periodic case is proved, `acPairsVanish_of_periodic`). Proof in the paper: the
active component of the dominant letter, d:return-space, the return-length recurrence
(d:return-asymptotic, d:return-eigen, d:prefix-error), for `ρ ≥ 1` d:translation-configurations,
d:prefix-graphs, d:local-modulus, d:neutral-diameters, d:neutral-multidepth and
d:geometric-pair-bound, for `ρ < 1` d:return-trace (algebraic part proved,
`isPisot_of_returnRecurrence`), d:active-gaps and d:return-recoding. -/
def ReturnLengthAlternativeAperiodic : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ]
    (hμ : Ergodic P.orbitShift μ),
    (¬ ∃ p : ℕ, 1 ≤ p ∧ ∀ᵐ x ∂μ, P.orbitShift^[p] x = x) →
    (∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, 1 ≤ p → p < q →
      ACPairsVanish P μ hμ.toMeasurePreserving (D * p) (D * q)) ∨
    ∃ (P' : MorphicPresentation) (e : P'.OrbitClosure → P.OrbitClosure)
      (ν : Measure P'.OrbitClosure),
      P'.Nonerasing ∧ P'.Primitive ∧ Continuous e ∧ Function.Injective e ∧
      (∀ x, e (P'.orbitShift x) = P.orbitShift (e x)) ∧ IsProbabilityMeasure ν ∧
      MeasurePreserving P'.orbitShift ν ν ∧ ν.map e = μ ∧
      ((∃ k : ℕ, 2 ≤ k ∧ ∃ i0 : ℕ,
          P'.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) ∨
        (∃ β : ℝ, IsPisot β ∧ (∀ n : ℤ, (n : ℝ) ≠ β) ∧ P'.PerronRoot β ∧
          ∃ i0 : ℕ, P'.LengthRelation (minpoly ℤ β) i0))

/-- Statement, proved: `ReturnLengthAlternative` from its aperiodic case; the periodic case is
`acPairsVanish_of_periodic`. -/
theorem returnLengthAlternative_of (h : ReturnLengthAlternativeAperiodic) :
    ReturnLengthAlternative := by
  intro P μ _ hμ
  by_cases hper : ∃ p : ℕ, 1 ≤ p ∧ ∀ᵐ x ∂μ, P.orbitShift^[p] x = x
  · obtain ⟨p, hp, hpx⟩ := hper
    exact Or.inl fun D _ p' q' _ _ =>
      acPairsVanish_of_periodic P μ hμ.toMeasurePreserving hp hpx _ _
  · exact h P μ hμ hper

end

end GelfondSarnak.Morphic
