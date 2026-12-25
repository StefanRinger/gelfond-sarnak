import GelfondSarnak.Morphic.Spectral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The Riemann–Lebesgue lemma for absolutely continuous spectral measures

Paper, proof of (d:geometric-pair-bound): "The last term tends to zero by the Riemann–Lebesgue
lemma", for `sup_{|d| > R/q} |⟨F_ac ∘ T^d, F_ac⟩|`. Mathlib has the Riemann–Lebesgue lemma for
Fourier integrals on vector spaces (`Mathlib.Analysis.Fourier.RiemannLebesgueLemma`) and
Parseval's identity on the circle, but not the circle version for `L¹`; it is proved here.

* `tendsto_fourierCoeff_of_integrable`: Fourier coefficients of an integrable function on the
  circle tend to zero (approximation in `L¹` by continuous functions, Parseval for those);
* `tendsto_inner_iterate_of_hasACSpectrum`: `⟪v, Uⁿ v⟫ → 0` for a vector with absolutely
  continuous spectral measure (its density is integrable, Radon–Nikodym).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology AddCircle
open scoped InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

theorem volume_circle1 : (volume : Measure Circle1) = haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- The Riemann–Lebesgue lemma on the circle: the Fourier coefficients of an integrable function
tend to zero. -/
theorem tendsto_fourierCoeff_of_integrable (f : Circle1 → ℂ) (hf : Integrable f haarAddCircle) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos hε)
  set g' : C(Circle1, ℂ) := g.toContinuousMap with hg'
  have hs := (hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ g')).summable
  have h0 := hs.tendsto_cofinite_zero
  simp_rw [fourierCoeff_toLp] at h0
  have hev : ∀ᶠ n in cofinite, ‖fourierCoeff g' n‖ ^ 2 < (ε / 2) ^ 2 :=
    h0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with n hn
  have hn' : ‖fourierCoeff g' n‖ < ε / 2 := by
    by_contra hc
    push Not at hc
    have : (ε / 2) ^ 2 ≤ ‖fourierCoeff g' n‖ ^ 2 := by gcongr
    linarith
  have hfour : ∀ t, ‖fourier (-n) t‖ ≤ (1 : ℝ) := fun t =>
    ((fourier (-n)).norm_coe_le_norm t).trans (fourier_norm (T := 1) (-n)).le
  have hfm : AEStronglyMeasurable (fun t => fourier (-n) t) (haarAddCircle : Measure Circle1) :=
    (fourier (-n)).continuous.aestronglyMeasurable
  have hi1 : Integrable (fun t => fourier (-n) t • f t) (haarAddCircle : Measure Circle1) := by
    simp only [smul_eq_mul]
    exact hf.bdd_mul hfm (Eventually.of_forall hfour)
  have hi2 : Integrable (fun t => fourier (-n) t • g' t) (haarAddCircle : Measure Circle1) := by
    simp only [smul_eq_mul]
    exact hgi.bdd_mul hfm (Eventually.of_forall hfour)
  have hdiff : ‖fourierCoeff f n - fourierCoeff g' n‖ ≤ ε / 2 := by
    rw [fourierCoeff, fourierCoeff, ← integral_sub hi1 hi2]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hg)
    refine integral_mono (hi1.sub hi2).norm (hf.sub hgi).norm fun t => ?_
    simp only [← smul_sub, norm_smul]
    have := hfour t
    have h2 : 0 ≤ ‖f t - g' t‖ := norm_nonneg _
    have : ‖fourier (-n) t‖ * ‖f t - g' t‖ ≤ ‖f t - g' t‖ := by nlinarith [norm_nonneg (fourier (-n) t)]
    simpa [hg'] using this
  rw [dist_zero_right]
  have := norm_add_le (fourierCoeff f n - fourierCoeff g' n) (fourierCoeff g' n)
  rw [sub_add_cancel] at this
  linarith

/-- Riemann–Lebesgue for spectral measures: a vector with absolutely continuous spectral measure
has `⟪v, Uⁿ v⟫ → 0`. -/
theorem tendsto_inner_iterate_of_hasACSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : H →ₗᵢ[ℂ] H} {v : H} (h : HasACSpectrum U v) :
    Tendsto (fun n : ℕ => ⟪v, (⇑U)^[n] v⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨σ, ⟨hfin, hσ⟩, hac⟩ := h
  have hac' : σ ≪ (haarAddCircle : Measure Circle1) := by rwa [← volume_circle1]
  set dens : Circle1 → ℂ := fun t => ((σ.rnDeriv haarAddCircle t).toReal : ℂ) with hdens
  have hint : Integrable dens (haarAddCircle : Measure Circle1) :=
    (Measure.integrable_toReal_rnDeriv).ofReal
  have heq : ∀ n : ℕ, ⟪v, (⇑U)^[n] v⟫_ℂ = fourierCoeff dens (-(n : ℤ)) := by
    intro n
    rw [← hσ n, fourierCoeff, ← integral_rnDeriv_smul hac', neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hdens, smul_eq_mul, Complex.real_smul]
    ring
  have ht := tendsto_fourierCoeff_of_integrable dens hint
  have hmap : Tendsto (fun n : ℕ => -(n : ℤ)) atTop cofinite := by
    have hinj : Function.Injective fun n : ℕ => -(n : ℤ) := fun a b hab => by simpa using hab
    exact hinj.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.ge
  simp_rw [heq]
  exact ht.comp hmap

end

end GelfondSarnak.Morphic
