import GelfondSarnak.Morphic.FejerTransfer
import GelfondSarnak.Morphic.ProofInputs

/-!
# The centering terms on the spectral side

Paper, proof of Proposition d:projected-flatness, the centering terms: "For
`Q_M(α) = ∑(c_w/w) e(hwα)`, [OAI, Lemma 12.3, (12.10)] gives `∫_𝕋 |Q_M|⁴ ≪ M⁻¹ B₀^{−4+4ε}
(log B₀)⁶`. To transfer this integral to `σ_V`, convolve `|Q_M|⁴` with `2F_{2L} − F_L` …
Partition into arcs of length `1/M` and use (d:arc-mass) … The spectral theorem and Hölder, with
`σ_V` of mass at most four, bound (d:centering-inner) …"

* `exists_trigPoly_of_sum`, `normPow4_trigPoly`: `|Q|⁴` is a trigonometric polynomial with
  frequencies in `[−2K, 2K]` if those of `Q` lie in an interval of length `K`;
* `pow4_norm_integral_le`: `|∫ Q dσ|⁴ ≤ σ(𝕋)³ ∫ |Q|⁴ dσ` (Cauchy–Schwarz twice, in place of
  Hölder);
* `integral_weightedRoughFourier_spectral`: `∫ Q dσ_v = ∑ (c_z/z) ⟨v, U^{hz} v⟩`;
* `norm_rough_inner_pow4_le`: the combination with the Fejér transfer
  (`integral_le_of_arcMass`): `|∑ (c_z/z)⟨v, U^{hz}v⟩|⁴ ≤ ‖v‖⁶ (20h + 2) D m ∫_𝕋 |Q|⁴` for
  `z ∈ [D, 2D)` and arcs of length `1/D` of mass at most `m`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory AddCircle Filter
open scoped BigOperators ComplexConjugate InnerProductSpace
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-! ### Trigonometric polynomials -/

theorem exists_trigPoly_of_sum {ι : Type*} (S : Finset ι) (freq : ι → ℤ) (coeff : ι → ℂ) :
    ∃ b : ℤ → ℂ, ∀ t, ∑ i ∈ S, coeff i * fourier (freq i) t = trigPoly (S.image freq) b t := by
  classical
  refine ⟨fun m => ∑ i ∈ S with freq i = m, coeff i, fun t => ?_⟩
  unfold trigPoly
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := freq) (t := S.image freq)
    (fun i hi => Finset.mem_image_of_mem freq hi)]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

theorem exists_trigPoly_mul (S₁ S₂ : Finset ℤ) (b₁ b₂ : ℤ → ℂ) :
    ∃ b : ℤ → ℂ, ∀ t, trigPoly S₁ b₁ t * trigPoly S₂ b₂ t =
      trigPoly ((S₁ ×ˢ S₂).image (fun p => p.1 + p.2)) b t := by
  obtain ⟨b, hb⟩ := exists_trigPoly_of_sum (S₁ ×ˢ S₂) (fun p => p.1 + p.2)
    (fun p => b₁ p.1 * b₂ p.2)
  refine ⟨b, fun t => ?_⟩
  rw [← hb, trigPoly, trigPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fourier_add]; ring

theorem exists_trigPoly_conj (S : Finset ℤ) (b : ℤ → ℂ) :
    ∃ b' : ℤ → ℂ, ∀ t, conj (trigPoly S b t) = trigPoly (S.image (fun m => -m)) b' t := by
  obtain ⟨b', hb'⟩ := exists_trigPoly_of_sum S (fun m => -m) (fun m => conj (b m))
  refine ⟨b', fun t => ?_⟩
  rw [← hb', trigPoly, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, fourier_neg]

/-- `|Q|⁴` is a trigonometric polynomial of degree at most `2K` if the frequencies of `Q` lie in
`[a, a + K]`. -/
theorem normPow4_trigPoly {S : Finset ℤ} (b : ℤ → ℂ) {a K : ℤ}
    (hS : ∀ m ∈ S, a ≤ m ∧ m ≤ a + K) :
    ∃ (S' : Finset ℤ) (b' : ℤ → ℂ), S' ⊆ Finset.Icc (-(2 * K)) (2 * K) ∧
      ∀ t, ((‖trigPoly S b t‖ ^ 4 : ℝ) : ℂ) = trigPoly S' b' t := by
  obtain ⟨bc, hbc⟩ := exists_trigPoly_conj S b
  obtain ⟨b2, hb2⟩ := exists_trigPoly_mul S (S.image (fun m => -m)) b bc
  set S2 := (S ×ˢ S.image (fun m => -m)).image (fun p => p.1 + p.2) with hS2
  obtain ⟨b4, hb4⟩ := exists_trigPoly_mul S2 S2 b2 b2
  refine ⟨(S2 ×ˢ S2).image (fun p => p.1 + p.2), b4, ?_, fun t => ?_⟩
  · have h2 : ∀ m ∈ S2, -K ≤ m ∧ m ≤ K := by
      intro m hm
      obtain ⟨⟨m1, m2⟩, hp, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      obtain ⟨m3, h3, rfl⟩ := Finset.mem_image.mp h2
      have := hS m1 h1
      have := hS m3 h3
      constructor <;> simp only <;> omega
    intro m hm
    obtain ⟨⟨m1, m2⟩, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2'⟩ := Finset.mem_product.mp hp
    have := h2 m1 h1
    have := h2 m2 h2'
    rw [Finset.mem_Icc]
    constructor <;> simp only <;> omega
  · rw [← hb4, ← hb2, ← hbc, Complex.mul_conj']
    push_cast
    ring

/-! ### Cauchy–Schwarz twice -/

theorem sq_integral_le {μ : Measure Circle1} [IsFiniteMeasure μ] {f : Circle1 → ℝ}
    (hf : Continuous f) : (∫ t, f t ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ t, f t ^ 2 ∂μ := by
  set s := μ.real Set.univ with hs
  set I := ∫ t, f t ∂μ with hI
  set J := ∫ t, f t ^ 2 ∂μ with hJ
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf2i : Integrable (fun t => f t ^ 2) μ := (hf.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  by_cases hμ : μ = 0
  · subst hμ; simp [hI, hs, hJ]
  · have hpos : 0 < s := by
      rw [hs, measureReal_def]
      exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top _ _)
    have key : 0 ≤ ∫ t, (s * f t - I) ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
    have e : ∫ t, (s * f t - I) ^ 2 ∂μ = s * (s * J - I ^ 2) := by
      have e1 : (fun t => (s * f t - I) ^ 2) =
          fun t => s ^ 2 * f t ^ 2 - 2 * s * I * f t + I ^ 2 := funext fun t => by ring
      have i1 : Integrable (fun t => s ^ 2 * f t ^ 2) μ := hf2i.const_mul _
      have i2 : Integrable (fun t => 2 * s * I * f t) μ := hfi.const_mul _
      have i3 : Integrable (fun t => s ^ 2 * f t ^ 2 - 2 * s * I * f t) μ := i1.sub i2
      rw [e1, integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
        integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [e] at key
    have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * (s * J - I ^ 2)) hpos
    nlinarith

/-- `|∫ Q dσ|⁴ ≤ σ(𝕋)³ ∫ |Q|⁴ dσ`. -/
theorem pow4_norm_integral_le {μ : Measure Circle1} [IsFiniteMeasure μ] {Q : Circle1 → ℂ}
    (hQ : Continuous Q) :
    ‖∫ t, Q t ∂μ‖ ^ 4 ≤ (μ.real Set.univ) ^ 3 * ∫ t, ‖Q t‖ ^ 4 ∂μ := by
  set s := μ.real Set.univ
  have hs : 0 ≤ s := measureReal_nonneg
  have h1 : ‖∫ t, Q t ∂μ‖ ≤ ∫ t, ‖Q t‖ ∂μ := norm_integral_le_integral_norm _
  have h2 := sq_integral_le (μ := μ) (f := fun t => ‖Q t‖) hQ.norm
  have h3 := sq_integral_le (μ := μ) (f := fun t => ‖Q t‖ ^ 2) (hQ.norm.pow 2)
  have e4 : ∫ t, (‖Q t‖ ^ 2) ^ 2 ∂μ = ∫ t, ‖Q t‖ ^ 4 ∂μ := by
    congr 1; funext t; ring
  rw [e4] at h3
  have hJ : 0 ≤ ∫ t, ‖Q t‖ ^ 2 ∂μ := integral_nonneg fun t => by positivity
  have hn : 0 ≤ ‖∫ t, Q t ∂μ‖ := norm_nonneg _
  calc ‖∫ t, Q t ∂μ‖ ^ 4 = (‖∫ t, Q t ∂μ‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∫ t, ‖Q t‖ ∂μ) ^ 2) ^ 2 := by
        have : ‖∫ t, Q t ∂μ‖ ^ 2 ≤ (∫ t, ‖Q t‖ ∂μ) ^ 2 := pow_le_pow_left₀ hn h1 2
        exact pow_le_pow_left₀ (by positivity) this 2
    _ ≤ (s * ∫ t, ‖Q t‖ ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = s ^ 2 * (∫ t, ‖Q t‖ ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ s ^ 2 * (s * ∫ t, ‖Q t‖ ^ 4 ∂μ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = s ^ 3 * ∫ t, ‖Q t‖ ^ 4 ∂μ := by ring

/-! ### The spectral identity -/

theorem continuous_weightedRoughFourier (Z : Finset ℕ) (c : ℕ → ℂ) (h : ℕ) :
    Continuous (weightedRoughFourier Z c h) := by
  unfold weightedRoughFourier fourierPolynomial
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (fourier _).continuous

theorem integral_weightedRoughFourier_spectral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ) (Z : Finset ℕ) (c : ℕ → ℂ) (h : ℕ) :
    ∫ t, weightedRoughFourier Z c h t ∂σ =
      ∑ z ∈ Z, c z / (z : ℂ) * ⟪v, (⇑U)^[h * z] v⟫_ℂ := by
  have := hσ.1
  unfold weightedRoughFourier fourierPolynomial
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    beta_reduce
    rw [integral_const_mul]
    have e : ((h : ℤ) * (z : ℤ)) = ((h * z : ℕ) : ℤ) := by push_cast; ring
    rw [e, hσ.2]
  · intro z _
    exact integrable_of_continuous_T (continuous_const.mul (fourier _).continuous) _

theorem measureReal_univ_spectral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1} (hσ : IsSpectralMeasure U v σ) :
    σ.real Set.univ = ‖v‖ ^ 2 := by
  have := hσ.1
  have h := hσ.2 0
  simp only [Nat.cast_zero, fourier_zero, Function.iterate_zero, id_eq] at h
  rw [integral_const] at h
  have h2 := congrArg Complex.re h
  rw [Complex.real_smul, mul_one, Complex.ofReal_re] at h2
  rw [h2]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- (centering terms) For a spectral measure `σ` of `v` whose arcs of length `1/D` have mass at
most `m`, and `Z ⊆ [D, 2D)`:
`|∑_{z∈Z} (c_z/z) ⟨v, U^{hz} v⟩|⁴ ≤ ‖v‖⁶ (20h + 2) D m ∫_𝕋 |Q|⁴`. -/
theorem norm_rough_inner_pow4_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : H →ₗᵢ[ℂ] H} {v : H} {σ : Measure Circle1} (hσ : IsSpectralMeasure U v σ)
    {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {m : ℝ} (hm : 0 ≤ m)
    (harc : ∀ x : ℝ, σ (arc x (1 / D)) ≤ ENNReal.ofReal m)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, D ≤ z ∧ z < 2 * D) (c : ℕ → ℂ) :
    ‖∑ z ∈ Z, c z / (z : ℂ) * ⟪v, (⇑U)^[h * z] v⟫_ℂ‖ ^ 4 ≤
      (‖v‖ ^ 2) ^ 3 * ((20 * h + 2) * D * m *
        ∫ t, ‖weightedRoughFourier Z c h t‖ ^ 4 ∂haarT) := by
  have := hσ.1
  rw [← integral_weightedRoughFourier_spectral hσ, ← measureReal_univ_spectral hσ]
  refine (pow4_norm_integral_le (continuous_weightedRoughFourier Z c h)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- `|Q|⁴` as a trigonometric polynomial of degree at most `2hD`
  obtain ⟨b, hb⟩ := exists_trigPoly_of_sum Z (fun z : ℕ => (h : ℤ) * (z : ℤ)) (fun z => c z / (z : ℂ))
  have hQ : ∀ t, weightedRoughFourier Z c h t =
      trigPoly (Z.image (fun z : ℕ => (h : ℤ) * (z : ℤ))) b t := fun t => by
    rw [← hb]; rfl
  have hfreq : ∀ m ∈ Z.image (fun z : ℕ => (h : ℤ) * (z : ℤ)),
      (h : ℤ) * D ≤ m ∧ m ≤ (h : ℤ) * D + (h : ℤ) * (D - 1) := by
    intro m hm
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2⟩ := hZ z hz
    have h1' : (D : ℤ) ≤ z := by exact_mod_cast h1
    have h2' : (z : ℤ) ≤ 2 * D - 1 := by omega
    have hh0 : (0 : ℤ) ≤ h := by positivity
    constructor
    · exact mul_le_mul_of_nonneg_left h1' hh0
    · nlinarith
  obtain ⟨S', b', hS', hP⟩ := normPow4_trigPoly b hfreq
  set L : ℕ := 2 * h * D with hL
  have hS'L : S' ⊆ Finset.Icc (-(L : ℤ)) L := by
    intro x hx
    have := Finset.mem_Icc.mp (hS' hx)
    rw [Finset.mem_Icc]
    have hb : 2 * ((h : ℤ) * (D - 1)) ≤ (L : ℤ) := by
      rw [hL]; push_cast; nlinarith
    constructor <;> omega
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDL : (D : ℝ) ≤ L := by
    rw [hL]; push_cast
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  have hPeq : ∀ t, ((‖weightedRoughFourier Z c h t‖ ^ 4 : ℝ) : ℂ) = trigPoly S' b' t := by
    intro t; rw [hQ]; exact hP t
  have := integral_le_of_arcMass (σ := σ) hD1 hm harc hDL hS'L b'
    (P := fun t => ‖weightedRoughFourier Z c h t‖ ^ 4) (fun t => by positivity) hPeq
  calc ∫ t, ‖weightedRoughFourier Z c h t‖ ^ 4 ∂σ
      ≤ (10 * L + 2 * D) * m * ∫ t, ‖weightedRoughFourier Z c h t‖ ^ 4 ∂haarT := this
    _ = (20 * h + 2) * D * m * ∫ t, ‖weightedRoughFourier Z c h t‖ ^ 4 ∂haarT := by
        rw [hL]; push_cast; ring

end

end GelfondSarnak.Morphic
