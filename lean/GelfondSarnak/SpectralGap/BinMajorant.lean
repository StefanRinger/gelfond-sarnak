import GelfondSarnak.Spectral.ExtendedLogMean
import GelfondSarnak.Spectral.UniformMargin
import GelfondSarnak.Spectral.TorusAffineIntegration
import GelfondSarnak.Spectral.MatrixFourierTransfer

/-!
# Trigonometric majorants of the truncated logarithm

Paper: e:binary-proof. A strict logarithmic gap, on the full torus or uniformly on a compact
family of parallel circles, gives a real trigonometric polynomial above `log |D|` whose resonant
part stays below the gap.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {d : ℕ}

/-- Uniform approximation of a real continuous function on the torus by real parts of
trigonometric polynomials. -/
theorem bin_trig_approx (f : C((Fin d → FrequencyCircle), ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ∀ z, |f z - ∑ k ∈ S, (c k * torusPhase k z).re| ≤ ε := by
  let F : C((Fin d → FrequencyCircle), ℂ) :=
    ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hF : F ∈ closure ((Submodule.span ℂ (Set.range
      (UnitAddTorus.mFourier (d := Fin d))) : Set C(UnitAddTorus (Fin d), ℂ))) := by
    have h := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin d)
    rw [← Submodule.topologicalClosure_coe, h]
    trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hg
  refine ⟨c.support, c, ?_⟩
  intro z
  have h1 : ‖F z - (c.sum fun i a => a • UnitAddTorus.mFourier i : C(UnitAddTorus (Fin d), ℂ)) z‖
      ≤ ε := by
    rw [← ContinuousMap.sub_apply]
    refine (ContinuousMap.norm_coe_le_norm _ z).trans ?_
    rw [← dist_eq_norm]; exact hdist.le
  have h2 : (c.sum fun i a => a • UnitAddTorus.mFourier i : C(UnitAddTorus (Fin d), ℂ)) z =
      ∑ k ∈ c.support, c k * torusPhase k z := by
    rw [Finsupp.sum, ContinuousMap.sum_apply]
    rfl
  rw [h2] at h1
  have h3 := (Complex.abs_re_le_norm _).trans h1
  rw [Complex.sub_re, Complex.re_sum] at h3
  exact h3

theorem bin_norm_le_exp_trunc (J : ℕ) (w : ℂ) : ‖w‖ ≤ Real.exp (truncatedLogValue J w) := by
  unfold truncatedLogValue
  rw [Real.exp_log ((Real.exp_pos _).trans_le (le_max_right _ _))]
  exact le_max_left _ _

/-- The integral of the real part of a scaled circle character. -/
theorem bin_integral_re_fourier (c : ℂ) (n : ℤ) :
    ∫ t, (c * fourier n t).re ∂circleHaar = if n = 0 then c.re else 0 := by
  have hint : Integrable (fun t => c * (fourier n t : ℂ)) circleHaar :=
    (continuous_const.mul (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_re hint
  simp only [RCLike.re_eq_complex_re] at h
  rw [h, integral_const_mul, integral_fourier_circleHaar]
  split <;> simp

/-- The integral of the real part of a scaled torus character. -/
theorem bin_integral_re_torusPhase (c : ℂ) (k : Fin d → ℤ) :
    ∫ z, (c * torusPhase k z).re ∂letterTorusHaar d = if k = 0 then c.re else 0 := by
  have hint : Integrable (fun z => c * torusPhase k z) (letterTorusHaar d) :=
    (continuous_const.mul (torusPhase k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_re hint
  simp only [RCLike.re_eq_complex_re] at h
  rw [h, integral_const_mul, integral_torusPhase]
  split <;> simp

/-- Paper: e:binary-proof. A trigonometric majorant whose resonant part is below the gap. -/
def BinMajorant (D : (Fin d → FrequencyCircle) → ℂ) (N : (Fin d → ℤ) → Prop)
    (Z : Set (Fin d → FrequencyCircle)) (a : ℝ) : Prop :=
  ∃ (γ b : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), 0 < γ ∧
    (∀ z, ‖D z‖ ≤ Real.exp (b + ∑ k ∈ S, (c k * torusPhase k z).re)) ∧
    ∀ z ∈ Z, b + ∑ k ∈ S, (open Classical in if N k then (c k * torusPhase k z).re else 0) ≤ a - γ

/-- The full torus majorant from the full torus gap. -/
theorem bin_majorant_full (D : C((Fin d → FrequencyCircle), ℂ)) (a : ℝ)
    (hgap : extendedLogMean (letterTorusHaar d) D < (a : EReal)) :
    BinMajorant D (fun k => k = 0) Set.univ a := by
  classical
  obtain ⟨J, hJ⟩ := (extendedLogMean_lt_iff_exists_truncation _ D D.continuous a).mp hgap
  let f : C((Fin d → FrequencyCircle), ℝ) :=
    ⟨fun z => truncatedLogValue J (D z), (continuous_truncatedLogValue J).comp D.continuous⟩
  set I := ∫ z, truncatedLogValue J (D z) ∂letterTorusHaar d with hI
  let ε := (a - I) / 4
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨S, c, hS⟩ := bin_trig_approx f ε hε
  refine ⟨ε, ε, S, c, hε, ?_, ?_⟩
  · intro z
    refine (bin_norm_le_exp_trunc J _).trans (Real.exp_le_exp.mpr ?_)
    have h := (abs_le.mp (hS z)).2
    change truncatedLogValue J (D z) - _ ≤ ε at h
    linarith
  · intro z _
    have hint : ∀ k, Integrable (fun z => (c k * torusPhase k z).re) (letterTorusHaar d) :=
      fun k => (Complex.continuous_re.comp (continuous_const.mul
        (torusPhase k).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h1 : ∑ k ∈ S, (if k = 0 then (c k * torusPhase k z).re else 0) =
        ∫ y, ∑ k ∈ S, (c k * torusPhase k y).re ∂letterTorusHaar d := by
      rw [integral_finsetSum _ (fun k _ => hint k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [bin_integral_re_torusPhase]
      by_cases hk : k = 0
      · subst hk; simp [torusPhase]
      · simp [hk]
    have h2 : ∫ y, ∑ k ∈ S, (c k * torusPhase k y).re ∂letterTorusHaar d ≤ I + ε := by
      have hfi : Integrable (fun y => f y) (letterTorusHaar d) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have : ∫ y, (f y + ε) ∂letterTorusHaar d = I + ε := by
        rw [integral_add hfi (integrable_const _)]
        simp [f, hI]
      rw [← this]
      apply integral_mono (integrable_finsetSum _ (fun k _ => hint k))
        (hfi.add (integrable_const _))
      intro y
      have := (abs_le.mp (hS y)).1
      change _ ≤ f y + ε
      linarith
    have h3 : (∑ k ∈ S, (if k = 0 then (c k * torusPhase k z).re else 0)) ≤ I + ε := by
      rw [h1]; exact h2
    have : I = a - 4 * ε := by simp only [ε]; ring
    convert (show ε + (∑ k ∈ S, (if k = 0 then (c k * torusPhase k z).re else 0)) ≤ a - ε by
      linarith) using 2
    exact Finset.sum_congr rfl (fun k _ => by by_cases h : k = 0 <;> simp [h])

/-- Paper: e:uniform-fibres and e:binary-proof. The uniform majorant on a compact family of
parallel integral circles. -/
theorem bin_majorant_fibre (D : C((Fin d → FrequencyCircle), ℂ)) (a : ℝ) (v : Fin d → ℤ)
    (Y : Set (Fin d → FrequencyCircle)) (hY : IsCompact Y)
    (hgap : ∀ y ∈ Y, extendedLogMean circleHaar (fun t => D (torusAffineLine v y t)) <
      (a : EReal)) :
    BinMajorant D (fun k => integerLineFrequency v k = 0)
      {z | ∃ y ∈ Y, ∃ t, z = torusAffineLine v y t} a := by
  classical
  have hcont : ∀ y, Continuous (fun t => D (torusAffineLine v y t)) := fun y =>
    D.continuous.comp ((continuous_torusAffineLine v).comp (Continuous.prodMk_right y))
  let F : ℕ → (Fin d → FrequencyCircle) → ℝ := fun J y =>
    ∫ t, truncatedLogValue J (D (torusAffineLine v y t)) ∂circleHaar
  have hF : ∀ J, Continuous (F J) := by
    intro J
    have hj : Continuous (fun p : (Fin d → FrequencyCircle) × FrequencyCircle =>
        truncatedLogValue J (D (torusAffineLine v p.1 p.2))) :=
      (continuous_truncatedLogValue J).comp (D.continuous.comp (continuous_torusAffineLine v))
    have h := continuous_parametric_integral_of_continuous (μ := circleHaar)
      (f := fun y t => truncatedLogValue J (D (torusAffineLine v y t)))
      (s := (Set.univ : Set FrequencyCircle)) hj isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have hFint : ∀ J y, Integrable (fun t => truncatedLogValue J (D (torusAffineLine v y t)))
      circleHaar := fun J y => ((continuous_truncatedLogValue J).comp
        (hcont y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨J, γ, _, hγ, hJ⟩ := compact_uniform_margin Y hY F a hF
    (fun y J K hJK => integral_mono (hFint K y) (hFint J y)
      (fun t => truncatedLogValue_antitone _ hJK))
    (fun y hy => (extendedLogMean_lt_iff_exists_truncation _ _ (hcont y) a).mp (hgap y hy))
  let f : C((Fin d → FrequencyCircle), ℝ) :=
    ⟨fun z => truncatedLogValue J (D z), (continuous_truncatedLogValue J).comp D.continuous⟩
  obtain ⟨S, c, hS⟩ := bin_trig_approx f γ hγ
  refine ⟨γ, γ, S, c, hγ, ?_, ?_⟩
  · intro z
    refine (bin_norm_le_exp_trunc J _).trans (Real.exp_le_exp.mpr ?_)
    have h := (abs_le.mp (hS z)).2
    change truncatedLogValue J (D z) - _ ≤ γ at h
    linarith
  · rintro z ⟨y, hy, s, rfl⟩
    have hint : ∀ k, Integrable (fun t => (c k * torusPhase k (torusAffineLine v y t)).re)
        circleHaar := fun k => (Complex.continuous_re.comp (continuous_const.mul
          ((torusPhase k).continuous.comp ((continuous_torusAffineLine v).comp
            (Continuous.prodMk_right y))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h1 : ∑ k ∈ S, (if integerLineFrequency v k = 0 then
        (c k * torusPhase k (torusAffineLine v y s)).re else 0) =
        ∫ t, ∑ k ∈ S, (c k * torusPhase k (torusAffineLine v y t)).re ∂circleHaar := by
      rw [integral_finsetSum _ (fun k _ => hint k)]
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [torusPhase_affineLine, ← mul_assoc]
      rw [bin_integral_re_fourier]
      by_cases hk : integerLineFrequency v k = 0
      · simp [hk]
      · simp [hk]
    have h2 : ∫ t, ∑ k ∈ S, (c k * torusPhase k (torusAffineLine v y t)).re ∂circleHaar ≤
        F J y + γ := by
      have : ∫ t, (truncatedLogValue J (D (torusAffineLine v y t)) + γ) ∂circleHaar =
          F J y + γ := by
        rw [integral_add (hFint J y) (integrable_const _)]
        simp [F]
      rw [← this]
      apply integral_mono (integrable_finsetSum _ (fun k _ => hint k))
        ((hFint J y).add (integrable_const _))
      intro t
      have := (abs_le.mp (hS (torusAffineLine v y t))).1
      change -γ ≤ truncatedLogValue J (D (torusAffineLine v y t)) - _ at this
      change _ ≤ truncatedLogValue J (D (torusAffineLine v y t)) + γ
      linarith
    have h3 := hJ y hy
    have h4 : (∑ k ∈ S, (if integerLineFrequency v k = 0 then
        (c k * torusPhase k (torusAffineLine v y s)).re else 0)) ≤ F J y + γ := by
      rw [h1]; exact h2
    convert (show γ + (∑ k ∈ S, (if integerLineFrequency v k = 0 then
        (c k * torusPhase k (torusAffineLine v y s)).re else 0)) ≤ a - γ by
      linarith) using 2
    exact Finset.sum_congr rfl (fun k _ => by
      by_cases h : integerLineFrequency v k = 0 <;> simp [h])

end GelfondSarnak.Spectral
