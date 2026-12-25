import GelfondSarnak.Morphic.SpectralCalculus
import GelfondSarnak.MorphicInputs.SpectralStandard

/-!
# Spectral measures that are absolutely continuous plus rational atoms

Paper, proof of Theorem `d:weight-spectrum` (paragraphs "Restoring the twist" and "For a
general bound"): "The subspace of vectors whose spectral measures are dominated by Haar measure
plus a finite measure charging every rational point is closed, being the intersection of kernels
of its null spectral projections." and "bounded periodic multipliers; their finite Fourier series
translate spectra by rational points and preserve the closed subspace just described."

Without a spectral theorem we work with the measures themselves: `ACRat σ` says that `σ` gives
zero mass to every Lebesgue-null Borel set avoiding `ℚ/ℤ`; this is equivalent to `σ` being an
absolutely continuous measure plus a measure carried by `ℚ/ℤ` (`ACRat.decomp`, `ACRat.of_decomp`).
Closedness under sums and `L²` limits follows from the domination `σ_{v+w} ≤ 2(σ_v + σ_w)`
(Fejér–Riesz, the standard statement `SpectralDomination`); translation by a rational point
preserves the class.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal

/-- Spectral class of `d:weight-spectrum`: no mass on Lebesgue-null Borel sets avoiding the
rational points. -/
def ACRat (σ : Measure Circle1) : Prop :=
  ∀ E : Set Circle1, MeasurableSet E → (volume : Measure Circle1) E = 0 →
    Disjoint E rationalPoints → σ E = 0

theorem measurableSet_rationalPoints : MeasurableSet rationalPoints :=
  (Set.countable_range _).measurableSet

theorem ACRat.mono {σ τ : Measure Circle1} (h : ACRat τ) (hle : σ ≤ τ) : ACRat σ :=
  fun E hE h0 hd => le_antisymm ((Measure.le_iff'.mp hle E).trans (le_of_eq (h E hE h0 hd)))
    bot_le

theorem ACRat.add {σ τ : Measure Circle1} (h1 : ACRat σ) (h2 : ACRat τ) : ACRat (σ + τ) :=
  fun E hE h0 hd => by rw [Measure.add_apply, h1 E hE h0 hd, h2 E hE h0 hd, add_zero]

theorem ACRat.smul {σ : Measure Circle1} (h : ACRat σ) (c : ℝ≥0∞) : ACRat (c • σ) :=
  fun E hE h0 hd => by rw [Measure.smul_apply, h E hE h0 hd, smul_zero]

theorem ACRat.of_decomp {σac σr : Measure Circle1} (hac : σac ≪ (volume : Measure Circle1))
    (hr : σr rationalPointsᶜ = 0) : ACRat (σac + σr) := by
  intro E _ h0 hd
  rw [Measure.add_apply, hac h0, measure_mono_null (fun x hx => Set.disjoint_left.mp hd hx) hr,
    add_zero]

/-- `ACRat` measures are an absolutely continuous measure plus a measure on `ℚ/ℤ`. -/
theorem ACRat.decomp {σ : Measure Circle1} (h : ACRat σ) :
    ∃ σac σr : Measure Circle1, σ = σac + σr ∧ σac ≪ (volume : Measure Circle1) ∧
      σr rationalPointsᶜ = 0 := by
  refine ⟨σ.restrict rationalPointsᶜ, σ.restrict rationalPoints, ?_, ?_, ?_⟩
  · rw [add_comm, Measure.restrict_add_restrict_compl measurableSet_rationalPoints]
  · refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
    rw [Measure.restrict_apply hE]
    exact h _ (hE.inter measurableSet_rationalPoints.compl)
      (measure_mono_null Set.inter_subset_left h0)
      (Set.disjoint_left.mpr fun x hx hq => hx.2 hq)
  · rw [Measure.restrict_apply measurableSet_rationalPoints.compl, Set.compl_inter_self,
      measure_empty]

theorem rationalPoints_add {x α : Circle1} (hx : x ∈ rationalPoints) (hα : α ∈ rationalPoints) :
    x + α ∈ rationalPoints := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨q', rfl⟩ := hα
  exact ⟨q + q', by push_cast; rfl⟩

theorem rationalPoints_neg {α : Circle1} (hα : α ∈ rationalPoints) : -α ∈ rationalPoints := by
  obtain ⟨q, rfl⟩ := hα
  exact ⟨-q, by push_cast; rfl⟩

/-- Translation by a rational point preserves the class. -/
theorem ACRat.map_add {σ : Measure Circle1} (h : ACRat σ) {α : Circle1}
    (hα : α ∈ rationalPoints) : ACRat (σ.map (· + α)) := by
  intro E hE h0 hd
  rw [Measure.map_apply (measurable_add_const α) hE]
  refine h _ (measurable_add_const α hE) ?_ ?_
  · rw [measure_preimage_add_right]; exact h0
  · refine Set.disjoint_left.mpr fun x hx hq => ?_
    exact Set.disjoint_left.mp hd hx (rationalPoints_add hq hα)

theorem fourier_add_arg (n : ℤ) (x y : Circle1) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem iterate_add (U : H →ₗᵢ[ℂ] H) (k : ℕ) (v w : H) :
    (⇑U)^[k] (v + w) = (⇑U)^[k] v + (⇑U)^[k] w := by
  induction k generalizing v w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

theorem continuous_poly_sq (K : ℕ) (c : ℕ → ℂ) :
    Continuous fun t : Circle1 => ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 :=
  ((continuous_finsetSum _ fun _ _ => continuous_const.mul (fourier _).continuous).norm).pow 2

theorem integrable_poly_sq (σ : Measure Circle1) [IsFiniteMeasure σ] (K : ℕ) (c : ℕ → ℂ) :
    Integrable (fun t : Circle1 => ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2) σ :=
  (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_poly_sq K c⟩).integrable σ

/-- `σ_{v+w} ≤ 2(σ_v + σ_w)` (Fejér–Riesz). -/
theorem IsSpectralMeasure.le_two_add (hD : MorphicInputs.SpectralDomination)
    {U : H →ₗᵢ[ℂ] H} {v w : H} {σ σ₁ σ₂ : Measure Circle1}
    (h : IsSpectralMeasure U (v + w) σ) (h1 : IsSpectralMeasure U v σ₁)
    (h2 : IsSpectralMeasure U w σ₂) : σ ≤ ENNReal.ofReal 2 • (σ₁ + σ₂) := by
  haveI := h.1; haveI := h1.1; haveI := h2.1
  apply hD σ (σ₁ + σ₂) 2 (by norm_num)
  intro K c
  rw [← norm_sq_poly_eq_integral h K c, integral_add_measure (integrable_poly_sq _ K c)
    (integrable_poly_sq _ K c), ← norm_sq_poly_eq_integral h1 K c,
    ← norm_sq_poly_eq_integral h2 K c]
  have hsplit : ∑ k ∈ Finset.range K, c k • (⇑U)^[k] (v + w) =
      ∑ k ∈ Finset.range K, c k • (⇑U)^[k] v + ∑ k ∈ Finset.range K, c k • (⇑U)^[k] w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [iterate_add, smul_add]
  rw [hsplit]
  set a := ∑ k ∈ Finset.range K, c k • (⇑U)^[k] v
  set b := ∑ k ∈ Finset.range K, c k • (⇑U)^[k] w
  have hn := norm_add_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hab : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The total mass of a spectral measure is `‖v‖²`. -/
theorem IsSpectralMeasure.measure_le {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (h : IsSpectralMeasure U v σ) (E : Set Circle1) : σ E ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  have := h.1
  have h0 := h.2 0
  simp only [Nat.cast_zero, fourier_zero, integral_const,
    Function.iterate_zero, id_eq] at h0
  rw [inner_self_eq_norm_sq_to_K] at h0
  have hre : σ.real Set.univ = ‖v‖ ^ 2 := by
    rw [Complex.real_smul, mul_one] at h0
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h0
  calc σ E ≤ σ Set.univ := measure_mono (Set.subset_univ _)
    _ = ENNReal.ofReal (σ.real Set.univ) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (‖v‖ ^ 2) := by rw [hre]

/-- Spectral measure of a vector whose correlations are those of `v` twisted by `e(nα)`: the
translate of the spectral measure of `v`. -/
theorem IsSpectralMeasure.rotate {U : H →ₗᵢ[ℂ] H} {v w : H} {σ : Measure Circle1}
    (h : IsSpectralMeasure U v σ) (α : Circle1)
    (hw : ∀ n : ℕ, ⟪w, (⇑U)^[n] w⟫_ℂ = fourier (n : ℤ) α * ⟪v, (⇑U)^[n] v⟫_ℂ) :
    IsSpectralMeasure U w (σ.map (· + α)) := by
  haveI := h.1
  refine ⟨inferInstance, fun n => ?_⟩
  rw [integral_map (measurable_add_const α).aemeasurable
    (fourier (n : ℤ)).continuous.aestronglyMeasurable, hw n, ← h.2 n]
  simp only [fourier_add_arg]
  rw [integral_mul_const, mul_comm]

/-- Spectral measure of a scalar multiple. -/
theorem IsSpectralMeasure.smul {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (h : IsSpectralMeasure U v σ) (c : ℂ) :
    IsSpectralMeasure U (c • v) (ENNReal.ofReal (‖c‖ ^ 2) • σ) := by
  have := h.1
  refine ⟨Measure.smul_finite σ ENNReal.ofReal_ne_top, fun n => ?_⟩
  have hit : (⇑U)^[n] (c • v) = c • (⇑U)^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
  rw [hit, inner_smul_left, inner_smul_right, ← h.2 n, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  rw [Complex.real_smul, ← mul_assoc, Complex.conj_mul']
  push_cast
  ring

end Hilbert

/-- Closedness: a vector approximated in norm by vectors of the class is in the class. -/
theorem acRat_of_approx (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (w : H) (τ : Measure Circle1),
      IsSpectralMeasure U w τ ∧ ACRat τ ∧ ‖v - w‖ ^ 2 ≤ ε) : ACRat σ := by
  intro E hE h0 hd
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨w, τ, hτ, hτr, hvw⟩ := happrox ((ε : ℝ) / 2) (by positivity)
  obtain ⟨σ', hσ'⟩ := hH H U (v - w)
  have hsum : IsSpectralMeasure U ((v - w) + w) σ := by rwa [sub_add_cancel]
  have hle := hsum.le_two_add hD hσ' hτ
  have h1 := Measure.le_iff'.mp hle E
  rw [Measure.smul_apply, Measure.add_apply, hτr E hE h0 hd, add_zero] at h1
  have h2 := hσ'.measure_le E
  calc σ E ≤ ENNReal.ofReal 2 * σ' E := h1
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖v - w‖ ^ 2) := by gcongr
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((ε : ℝ) / 2) := by gcongr
    _ = (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      rw [show (2 : ℝ) * ((ε : ℝ) / 2) = (ε : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
    _ = 0 + (ε : ℝ≥0∞) := (zero_add _).symm

/-- Sums of vectors of the class are in the class. -/
theorem acRat_add (hD : MorphicInputs.SpectralDomination) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : H →ₗᵢ[ℂ] H} {v w : H} {σ σ₁ σ₂ : Measure Circle1}
    (h : IsSpectralMeasure U (v + w) σ) (h1 : IsSpectralMeasure U v σ₁)
    (h2 : IsSpectralMeasure U w σ₂) (hr1 : ACRat σ₁) (hr2 : ACRat σ₂) : ACRat σ :=
  ((hr1.add hr2).smul _).mono (h.le_two_add hD h1 h2)

/-! ### Vectors with spectral measure in the class -/

/-- `v` has a spectral measure of the class `ACRat`. -/
def HasACRat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H)
    (v : H) : Prop :=
  ∃ σ : Measure Circle1, IsSpectralMeasure U v σ ∧ ACRat σ

theorem hasACRat_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) : HasACRat U 0 :=
  ⟨0, ⟨inferInstance, fun n => by simp⟩, fun _ _ _ _ => rfl⟩

theorem HasACRat.smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : H →ₗᵢ[ℂ] H} {v : H} (h : HasACRat U v) (c : ℂ) : HasACRat U (c • v) := by
  obtain ⟨σ, hσ, hr⟩ := h
  exact ⟨_, hσ.smul c, hr.smul _⟩

theorem HasACRat.add (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : H →ₗᵢ[ℂ] H} {v w : H} (h1 : HasACRat U v)
    (h2 : HasACRat U w) : HasACRat U (v + w) := by
  obtain ⟨σ₁, hσ₁, hr1⟩ := h1
  obtain ⟨σ₂, hσ₂, hr2⟩ := h2
  obtain ⟨σ, hσ⟩ := hH H U (v + w)
  exact ⟨σ, hσ, acRat_add hD hσ hσ₁ hσ₂ hr1 hr2⟩

/-- Quantitative closedness: `σ_v(E) ≤ 2‖v − w‖²` on Lebesgue-null Borel sets avoiding `ℚ/ℤ`
when `w` has spectral measure in the class. -/
theorem IsSpectralMeasure.measure_le_of_near (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : H →ₗᵢ[ℂ] H} {v w : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ) (hw : HasACRat U w) {E : Set Circle1}
    (hE : MeasurableSet E) (h0 : (volume : Measure Circle1) E = 0)
    (hd : Disjoint E rationalPoints) : σ E ≤ ENNReal.ofReal (2 * ‖v - w‖ ^ 2) := by
  obtain ⟨τ, hτ, hτr⟩ := hw
  obtain ⟨σ', hσ'⟩ := hH H U (v - w)
  have hsum : IsSpectralMeasure U ((v - w) + w) σ := by rwa [sub_add_cancel]
  have hle := hsum.le_two_add hD hσ' hτ
  have h1 := Measure.le_iff'.mp hle E
  rw [Measure.smul_apply, Measure.add_apply, hτr E hE h0 hd, add_zero] at h1
  calc σ E ≤ ENNReal.ofReal 2 * σ' E := h1
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖v - w‖ ^ 2) := by gcongr; exact hσ'.measure_le E
    _ = ENNReal.ofReal (2 * ‖v - w‖ ^ 2) := (ENNReal.ofReal_mul (by norm_num)).symm

end
end GelfondSarnak.Morphic
