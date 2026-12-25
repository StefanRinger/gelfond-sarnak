import GelfondSarnak.PisotNumeration.CQNegKSetup
import GelfondSarnak.PisotNumeration.CCubeLElem

/-!
# Integration and joint offsets for `c:quadratic-cube`

* `cqnk_integrate`: `ccubeL_integrate` for an arbitrary integer function `Z` in place of the
  canonical digit sum (used with the paired digit sum `cqnPair q W s (ccubeZs W)`);
* `cqnk_offset_set`: the joint success set of the offsets of the two readings,
  `{p : p + τ ∈ O, (−1)^{k₀}𝓡 A^{2k₀} p + τ₂ ∈ O}`, is open and its complement has measure
  `≤ 2 vol(Oᶜ)` (`A` and `𝓡` preserve Haar measure). By `cqn_comm` the offset of the second
  reading at the depth `b₂ + h₂` is `(−1)^{k₀}𝓡 A^{2k₀}` of the offset of the first reading at
  `b + h` when `b + K₁ + b₂ + K₂ = 3W + 1`, `K_r = k₀ + h_r`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

section integrate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:quadratic-cube (averaging over the data, for any integer function `Z`). -/
theorem cqnk_integrate {r J : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ)
    (μ : Measure (Fin r → CTorV β)) [IsFiniteMeasure μ]
    (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β))
    [∀ i, IsMarkovKernel (ν i)] {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Bad : Set (Fin r → CTorV β)) (P : (Fin r → CTorV β) → Set ((Fin J → CTorV β) × CTorV β))
    (hPm : ∀ c, MeasurableSet (P c))
    (hinner : ∀ᵐ c ∂μ, c ∉ Bad → ∀ y,
      ‖∫ x, ccubeProd Z θ c y x‖ ≤ A + (volume (Prod.mk y ⁻¹' P c)).toReal)
    (hgood : ∀ c ∉ Bad, (((Measure.pi fun i => ν i c).prod volume) (P c)).toReal ≤ B) :
    ∫ c, ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
      (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := by
  classical
  set Bad' := toMeasurable μ Bad with hBad'
  have hBm : MeasurableSet Bad' := measurableSet_toMeasurable μ Bad
  set h : (Fin r → CTorV β) → ℝ :=
    fun c => ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) with hh
  have hpt : ∀ᵐ c ∂μ, h c ≤ A + B + Bad'.indicator (fun _ => (1 : ℝ)) c := by
    filter_upwards [hinner] with c hc
    by_cases hcb : c ∈ Bad'
    · rw [Set.indicator_of_mem hcb]
      have := (ccube_outer_bounds (Z := Z) θ ν c).2
      linarith
    · rw [Set.indicator_of_notMem hcb, add_zero]
      have hcb' : c ∉ Bad := fun h' => hcb (subset_toMeasurable μ Bad h')
      calc h c ≤ ∫ y, (A + (volume (Prod.mk y ⁻¹' P c)).toReal) ∂(Measure.pi fun i => ν i c) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (ccubeL_slice_integrable _ (hPm c) A)
              (Filter.Eventually.of_forall fun y => hc hcb' y)
        _ = A + (((Measure.pi fun i => ν i c).prod volume) (P c)).toReal := by
            rw [integral_add (integrable_const A)
              ((ccubeL_slice_integrable _ (hPm c) 0).congr
                (Filter.Eventually.of_forall fun y => by simp)), integral_const,
              ccubeL_slice_integral _ (hPm c)]
            simp
        _ ≤ A + B := by linarith [hgood c hcb']
  have hint : Integrable (fun c => A + B + Bad'.indicator (fun _ => (1 : ℝ)) c) μ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hBm)
  calc ∫ c, h c ∂μ ≤ ∫ c, (A + B + Bad'.indicator (fun _ => (1 : ℝ)) c) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun c =>
          (ccube_outer_bounds (Z := Z) θ ν c).1) hint hpt
    _ = (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := by
        rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hBm),
          integral_const, integral_indicator hBm, integral_const]
        simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_one]
        rw [hBad', measure_toMeasurable]
        ring

end integrate

variable (q : CQuadData)

/-- The joint offset map of the second reading. -/
def cqnkOff (k₀ : ℕ) (τ₂ : CTorV q.β) (p : CTorV q.β) : CTorV q.β :=
  ctorEndo (((-1 : ℤ) ^ k₀) • cqnRefl q) ((ctorA q.β)^[2 * k₀] p) + τ₂

theorem cqnk_off_mp (k₀ : ℕ) (τ₂ : CTorV q.β) :
    MeasurePreserving (cqnkOff q k₀ τ₂) volume volume := by
  have h1 := cqn_refl_mp q (ε := (-1) ^ k₀) (by
    rcases neg_one_pow_eq_or ℤ k₀ with h | h <;> simp [h])
  have h2 := ctorTor_endo_iterate_measurePreserving (calgA q.β)
    (ctorTor_calgA_det_ne_zero q.isPisot) (2 * k₀)
  have h3 := measurePreserving_add_right (volume : Measure (CTorV q.β)) τ₂
  exact h3.comp (h1.comp h2)

theorem cqnk_off_continuous (k₀ : ℕ) (τ₂ : CTorV q.β) : Continuous (cqnkOff q k₀ τ₂) :=
  ((ctorEndo_continuous _).comp ((ctorEndo_continuous _).iterate _)).add continuous_const

/-- The joint success set of the offsets of the two readings. -/
def cqnkO (O : Set (CTorV q.β)) (τ τ₂ : CTorV q.β) (k₀ : ℕ) : Set (CTorV q.β) :=
  {p | p + τ ∈ O ∧ cqnkOff q k₀ τ₂ p ∈ O}

theorem cqnk_offset_set {O : Set (CTorV q.β)} (hO : IsOpen O) {a₀ : ℝ}
    (hOc : volume Oᶜ ≤ ENNReal.ofReal (a₀ / 2)) (τ τ₂ : CTorV q.β) (k₀ : ℕ) :
    IsOpen (cqnkO q O τ τ₂ k₀) ∧ volume (cqnkO q O τ τ₂ k₀)ᶜ ≤ ENNReal.ofReal a₀ := by
  refine ⟨(hO.preimage (continuous_id.add continuous_const)).inter
    (hO.preimage (cqnk_off_continuous q k₀ τ₂)), ?_⟩
  have hsub : (cqnkO q O τ τ₂ k₀)ᶜ ⊆ (fun p => p + τ) ⁻¹' Oᶜ ∪ cqnkOff q k₀ τ₂ ⁻¹' Oᶜ := by
    intro p hp
    simp only [cqnkO, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr hp
  have hm : MeasurableSet Oᶜ := hO.isClosed_compl.measurableSet
  calc volume (cqnkO q O τ τ₂ k₀)ᶜ
      ≤ volume ((fun p => p + τ) ⁻¹' Oᶜ ∪ cqnkOff q k₀ τ₂ ⁻¹' Oᶜ) := measure_mono hsub
    _ ≤ volume ((fun p => p + τ) ⁻¹' Oᶜ) + volume (cqnkOff q k₀ τ₂ ⁻¹' Oᶜ) :=
        measure_union_le _ _
    _ = volume Oᶜ + volume Oᶜ := by
        rw [measure_preimage_add_right, (cqnk_off_mp q k₀ τ₂).measure_preimage
          hm.nullMeasurableSet]
    _ ≤ ENNReal.ofReal (a₀ / 2) + ENNReal.ofReal (a₀ / 2) := add_le_add hOc hOc
    _ = ENNReal.ofReal a₀ := by
        by_cases ha : 0 ≤ a₀
        · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        · push Not at ha
          rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos ha.le, add_zero]

end GelfondSarnak.PisotNumeration
