import GelfondSarnak.MorphicInputs.SpectralFacts
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Polynomial calculus for spectral measures of isometries

For a linear isometry `U` and a spectral measure `σ` of `v`,
`‖∑_{k<K} c_k Uᵏ v‖² = ∫ |∑_{k<K} c_k e(kt)|² dσ(t)`; a finite measure on the circle is
determined by its nonnegative Fourier coefficients; spectral measures of powers are images
under `t ↦ at`. These are the formal steps of the proof of `d:spectral-transport`
(Section `sec:morphic`) besides the standard facts of `MorphicInputs/SpectralFacts.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_iterate_iterate_same (U : H →ₗᵢ[ℂ] H) (k : ℕ) (x y : H) :
    ⟪(⇑U)^[k] x, (⇑U)^[k] y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      exact U.inner_map_map x y

theorem fourier_sub_eq (k l : ℕ) (t : Circle1) :
    fourier ((l : ℤ) - k) t = conj (fourier (k : ℤ) t) * fourier (l : ℤ) t := by
  rw [sub_eq_neg_add, fourier_add, fourier_neg]

/-- `⟪Uᵏ v, Uˡ v⟫ = ∫ e((l-k)t) dσ`. -/
theorem inner_iterate_eq_integral {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ) (k l : ℕ) :
    ⟪(⇑U)^[k] v, (⇑U)^[l] v⟫_ℂ = ∫ t, fourier ((l : ℤ) - k) t ∂σ := by
  rcases le_total k l with hkl | hlk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    rw [Function.iterate_add_apply, inner_iterate_iterate_same]
    have e : ((k + d : ℕ) : ℤ) - k = (d : ℤ) := by push_cast; ring
    rw [e]
    exact (hσ.2 d).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
    rw [← inner_conj_symm, Function.iterate_add_apply, inner_iterate_iterate_same]
    have e : (l : ℤ) - ((l + d : ℕ) : ℤ) = -(d : ℤ) := by push_cast; ring
    rw [e]
    simp_rw [fourier_neg]
    rw [integral_conj, hσ.2 d]

theorem integrable_fourier_poly (σ : Measure Circle1) [IsFiniteMeasure σ] (g : Circle1 → ℂ)
    (hg : Continuous g) : Integrable g σ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable σ

/-- `‖∑_{k<K} c_k Uᵏ v‖² = ∫ |∑_{k<K} c_k e(kt)|² dσ(t)`. -/
theorem norm_sq_poly_eq_integral {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ) (K : ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range K, c k • (⇑U)^[k] v‖ ^ 2 =
      ∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ := by
  have := hσ.1
  have hcont : ∀ k l : ℕ, Continuous fun t : Circle1 =>
      conj (c k) * c l * fourier ((l : ℤ) - k) t := fun k l =>
    continuous_const.mul (fourier ((l : ℤ) - k)).continuous
  have h1 : ⟪∑ k ∈ Finset.range K, c k • (⇑U)^[k] v, ∑ k ∈ Finset.range K, c k • (⇑U)^[k] v⟫_ℂ =
      ∫ t, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        conj (c k) * c l * fourier ((l : ℤ) - k) t ∂σ := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_iterate_eq_integral hσ]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_fourier_poly σ _ (hcont k l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => integrable_fourier_poly σ _ (hcont k l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_assoc, integral_const_mul]
  have h2 : ∀ t : Circle1, ((‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        conj (c k) * c l * fourier ((l : ℤ) - k) t := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fourier_sub_eq, map_mul]
    ring
  have h3 : ((∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ : ℝ) : ℂ) =
      ∫ t, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        conj (c k) * c l * fourier ((l : ℤ) - k) t ∂σ := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall h2)
  calc ‖∑ k ∈ Finset.range K, c k • (⇑U)^[k] v‖ ^ 2
      = RCLike.re ⟪∑ k ∈ Finset.range K, c k • (⇑U)^[k] v,
          ∑ k ∈ Finset.range K, c k • (⇑U)^[k] v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = Complex.re (((∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ : ℝ)) : ℂ) := by
        rw [h1, h3]; rfl
    _ = _ := Complex.ofReal_re _

/-- A finite measure on the circle is determined by its nonnegative Fourier coefficients. -/
theorem measure_eq_of_fourier_eq {σ₁ σ₂ : Measure Circle1} [IsFiniteMeasure σ₁]
    [IsFiniteMeasure σ₂] (h : ∀ n : ℕ, ∫ t, fourier (n : ℤ) t ∂σ₁ = ∫ t, fourier (n : ℤ) t ∂σ₂) :
    σ₁ = σ₂ := by
  -- all integer frequencies
  have hall : ∀ n : ℤ, ∫ t, fourier n t ∂σ₁ = ∫ t, fourier n t ∂σ₂ := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact h k
    · simp_rw [fourier_neg]
      rw [integral_conj, integral_conj, h k]
  -- the integral as a continuous linear functional on `C(𝕋, ℂ)`
  let L : C(Circle1, ℂ) → ℂ := fun f => ∫ t, f t ∂σ₁ - ∫ t, f t ∂σ₂
  have hint : ∀ (σ : Measure Circle1) [IsFiniteMeasure σ] (f : C(Circle1, ℂ)),
      Integrable f σ := fun σ _ f => integrable_fourier_poly σ f f.continuous
  have hadd : ∀ f g : C(Circle1, ℂ), L (f + g) = L f + L g := by
    intro f g
    simp only [L, ContinuousMap.coe_add, Pi.add_apply]
    rw [integral_add (hint σ₁ f) (hint σ₁ g), integral_add (hint σ₂ f) (hint σ₂ g)]
    ring
  have hsub : ∀ f g : C(Circle1, ℂ), L (f - g) = L f - L g := by
    intro f g
    simp only [L, ContinuousMap.coe_sub, Pi.sub_apply]
    rw [integral_sub (hint σ₁ f) (hint σ₁ g), integral_sub (hint σ₂ f) (hint σ₂ g)]
    ring
  have hsmul : ∀ (a : ℂ) (f : C(Circle1, ℂ)), L (a • f) = a * L f := by
    intro a f
    simp only [L, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul]
    ring
  have hbound : ∀ f : C(Circle1, ℂ),
      ‖L f‖ ≤ ‖f‖ * ((σ₁ Set.univ).toReal + (σ₂ Set.univ).toReal) := by
    intro f
    have e1 : ‖∫ t, f t ∂σ₁‖ ≤ ‖f‖ * (σ₁ Set.univ).toReal := by
      have := norm_integral_le_of_norm_le_const (μ := σ₁) (C := ‖f‖)
        (Eventually.of_forall fun t => f.norm_coe_le_norm t)
      simpa [Measure.real, mul_comm] using this
    have e2 : ‖∫ t, f t ∂σ₂‖ ≤ ‖f‖ * (σ₂ Set.univ).toReal := by
      have := norm_integral_le_of_norm_le_const (μ := σ₂) (C := ‖f‖)
        (Eventually.of_forall fun t => f.norm_coe_le_norm t)
      simpa [Measure.real, mul_comm] using this
    calc ‖L f‖ ≤ ‖∫ t, f t ∂σ₁‖ + ‖∫ t, f t ∂σ₂‖ := norm_sub_le _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add e1 e2
  set M := (σ₁ Set.univ).toReal + (σ₂ Set.univ).toReal with hM
  have hcont : Continuous L := by
    refine continuous_iff_continuousAt.mpr fun f => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun g : C(Circle1, ℂ) => ‖g - f‖ * M) (𝓝 f) (𝓝 0) := by
      have h1 : Tendsto (fun g : C(Circle1, ℂ) => g - f) (𝓝 f) (𝓝 (f - f)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at h1
      simpa using h1.norm.mul_const M
    refine squeeze_zero (fun g => norm_nonneg _) (fun g => ?_) h0
    rw [← hsub]
    exact hbound (g - f)
  -- `L` vanishes on the span of the characters, hence everywhere
  let S : Submodule ℂ C(Circle1, ℂ) :=
    { carrier := {f | L f = 0}
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [hadd, hf, hg, add_zero]
      zero_mem' := by simp [L]
      smul_mem' := by
        intro a f hf
        simp only [Set.mem_ofPred_eq] at hf ⊢
        rw [hsmul, hf, mul_zero] }
  have hclosed : IsClosed (S : Set C(Circle1, ℂ)) := isClosed_eq hcont continuous_const
  have hspan : Submodule.span ℂ (Set.range (@fourier 1)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show L (fourier n) = 0
    simp only [L, sub_eq_zero]
    exact hall n
  have htop : (⊤ : Submodule ℂ C(Circle1, ℂ)) ≤ S := by
    rw [← span_fourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  have hL : ∀ f : C(Circle1, ℂ), ∫ t, f t ∂σ₁ = ∫ t, f t ∂σ₂ := fun f =>
    sub_eq_zero.mp (htop (Submodule.mem_top (x := f)))
  -- real bounded continuous functions
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have := hL ⟨fun t => ((g t : ℝ) : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  simp only [ContinuousMap.coe_mk] at this
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  exact_mod_cast this

/-- Spectral measures of powers: if `U'ⁿ v = U^{an} v` for all `n`, the image of a
spectral measure of `v` for `U` under `t ↦ at` is a spectral measure of `v` for `U'`. -/
theorem isSpectralMeasure_map_nsmul {U U' : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ) (a : ℕ)
    (hpow : ∀ n : ℕ, (⇑U')^[n] v = (⇑U)^[a * n] v) :
    IsSpectralMeasure U' v (σ.map fun t => a • t) := by
  have := hσ.1
  have hmeas : Measurable fun t : Circle1 => a • t := (continuous_const_smul a).measurable
  refine ⟨inferInstance, fun n => ?_⟩
  rw [integral_map hmeas.aemeasurable (fourier (n : ℤ)).continuous.aestronglyMeasurable,
    hpow n, ← hσ.2 (a * n)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [fourier_apply]
  have e1 : (a • t : Circle1) = ((a : ℤ) • t) := by rw [natCast_zsmul]
  have e2 : ((n : ℤ) * (a : ℤ)) • t = (((a * n : ℕ) : ℤ)) • t := by
    congr 1
    push_cast
    ring
  rw [e1, smul_smul, e2]

/-- Domination of the polynomial norms transfers absolute continuity of spectral
measures (via `SpectralDomination`). -/
theorem hasACSpectrum_of_poly_le (hD : MorphicInputs.SpectralDomination)
    (hHg : MorphicInputs.HerglotzIsometry)
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] {U₁ : H₁ →ₗᵢ[ℂ] H₁} {U₂ : H₂ →ₗᵢ[ℂ] H₂} {v₁ : H₁} {v₂ : H₂}
    (h2 : HasACSpectrum U₂ v₂) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ (K : ℕ) (c : ℕ → ℂ), ‖∑ k ∈ Finset.range K, c k • (⇑U₁)^[k] v₁‖ ^ 2 ≤
      C * ‖∑ k ∈ Finset.range K, c k • (⇑U₂)^[k] v₂‖ ^ 2) :
    HasACSpectrum U₁ v₁ := by
  obtain ⟨σ₂, hσ₂, hac⟩ := h2
  obtain ⟨σ₁, hσ₁⟩ := hHg H₁ U₁ v₁
  have := hσ₁.1
  have := hσ₂.1
  refine ⟨σ₁, hσ₁, ?_⟩
  have hdom := hD σ₁ σ₂ C hC fun K c => by
    rw [← norm_sq_poly_eq_integral hσ₁, ← norm_sq_poly_eq_integral hσ₂]
    exact hle K c
  exact (Measure.absolutelyContinuous_of_le_smul hdom).trans hac

end

end GelfondSarnak.Morphic
