import GelfondSarnak.LocalLaws.BlockCubeCS

/-!
# Block cube: the bound of order one for one defect

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: from the bound of order two
(`bc_two`) and `𝒜₁ ≤ |∫ G| / (2ε) + ε/2` with `ε` the square root of the bound of order two,
`𝔼 𝒜₁(c) ≤ C exp(-(λ/2) ‖θ₀ d‖² W)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

lemma bc_cube3_norm {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ)
    (θ : ι → ℝ) (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (hb : ∀ i v v', ‖b i v v'‖ ≤ 1)
    (c : ι → ℝ) : ‖∫ u in fibCube 3, bcG m F W θ b c u‖ ≤ 1 := by
  have hQ0 : 0 ≤ ∫ x in Set.Ico (0 : ℝ) 1, ‖bcI m F W θ b c x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [bc_cube3_eq m F W θ b hb c, Complex.norm_real, Real.norm_of_nonneg hQ0]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
    (f := fun x => ‖bcI m F W θ b c x‖ ^ 2)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) (fun x _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := bc_I_norm m F W θ b hb c x
      have h0 := norm_nonneg (bcI m F W θ b c x)
      nlinarith)
  rw [bc_vol_Ico, one_mul] at this
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ this)

variable {R : ℕ}

/-- Paper: cllt:blockcube. The bound of order one for one defect. -/
theorem bc_one_defect {m : ℕ} (F : (Fin m → ℕ) → ℤ) (R e : ℕ) (p : BcPar) (B : ℕ)
    (hok : ∀ κ, p.E₁ + 1 ≤ κ → BcOK m p κ) (hB1 : p.E₁ + p.U + 2 * e + 10 ≤ B)
    (hU' : 2 * e + 2 ≤ p.U') (hL : p.U + 2 * e + 1 ≤ p.L)
    (he : (68 : ℝ) / 2 ^ e ≤ 1 / (10 ^ 4 * ((R + 1 : ℕ) : ℝ))) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ M C₁ : ℝ, ∃ C : ℝ, ∀ (W : ℕ) (θ : Fin (R + 1) → ℝ)
      (bb : Fin (R + 1) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ), (∀ s v v', ‖bb s v v'‖ ≤ 1) →
      ∀ (Θ : Type) [MeasurableSpace Θ] (η : Measure Θ) [IsFiniteMeasure η],
        η Set.univ ≤ ENNReal.ofReal M →
      ∀ off : Θ → Fin (R + 1) → ℝ, Measurable off → (∀ᵐ ϑ ∂η, off ϑ 0 = 0) →
        (∀ j : Fin (R + 1), j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
          η {ϑ | Int.fract (off ϑ j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + (φ ^ (3 * W))⁻¹))) →
        ∫ ϑ, bcA1 m F W θ bb (off ϑ) ∂η ≤
          C * Real.exp (-(lam * distZ (θ 0 * (bcDef m F p : ℝ)) ^ 2 * W)) := by
  obtain ⟨lam, hlam, h⟩ := bc_two F R e p B hok hB1 hU' hL he
  refine ⟨lam / 2, by positivity, fun M C₁ => ?_⟩
  obtain ⟨C, hC⟩ := h M C₁
  refine ⟨Real.sqrt (|C| + 1) * (1 + max M 0) / 2,
    fun W θ bb hbb Θ _ η _ hηM off hoff h0 harc => ?_⟩
  set β := distZ (θ 0 * (bcDef m F p : ℝ)) ^ 2 with hβ
  set X := (|C| + 1) * Real.exp (-(lam * β * W)) with hX
  have hXpos : 0 < X := by positivity
  set ε := Real.sqrt X
  have hε : 0 < ε := Real.sqrt_pos.mpr hXpos
  have key := hC W θ bb hbb Θ η hηM off hoff harc
  have hZ : ∀ᵐ ϑ ∂η, bcA1 m F W θ bb (off ϑ) = bcA1 m F W θ bb (bcZ (off ϑ)) := by
    filter_upwards [h0] with ϑ hϑ
    congr 1; funext s; unfold bcZ; split_ifs with hs
    · rw [hs, hϑ]
    · rfl
  rw [integral_congr_ae hZ]
  have hGm : Measurable fun q : Θ × (Fin 3 → ℝ) => bcG m F W θ bb (bcZ (off q.1)) q.2 :=
    bc_G_measurable_comp m F W θ bb (bc_Z_measurable.comp (hoff.comp measurable_fst))
      measurable_snd
  have hNm : Measurable fun ϑ => ‖∫ u in fibCube 3, bcG m F W θ bb (bcZ (off ϑ)) u‖ :=
    (hGm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Fin 3 → ℝ)).restrict (fibCube 3))).measurable.norm
  have hAm : Measurable fun ϑ => bcA1 m F W θ bb (bcZ (off ϑ)) :=
    bc_A1_measurable m F W θ bb (bc_Z_measurable.comp hoff)
  have iN : Integrable (fun ϑ => ‖∫ u in fibCube 3, bcG m F W θ bb (bcZ (off ϑ)) u‖) η :=
    Integrable.of_bound hNm.aestronglyMeasurable 1 (ae_of_all _ fun ϑ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bc_cube3_norm m F W θ bb hbb _)
  have iA : Integrable (fun ϑ => bcA1 m F W θ bb (bcZ (off ϑ))) η :=
    Integrable.of_bound hAm.aestronglyMeasurable 1 (ae_of_all _ fun ϑ => by
      rw [Real.norm_of_nonneg (bc_A1_nonneg m F W θ bb _)]; exact bc_A1_le_one m F W θ bb hbb _)
  have hη : η.real Set.univ ≤ max M 0 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hηM
    rwa [ENNReal.toReal_ofReal'] at this
  have hη0 : 0 ≤ η.real Set.univ := measureReal_nonneg
  calc ∫ ϑ, bcA1 m F W θ bb (bcZ (off ϑ)) ∂η
      ≤ ∫ ϑ, (‖∫ u in fibCube 3, bcG m F W θ bb (bcZ (off ϑ)) u‖ / (2 * ε) + ε / 2) ∂η :=
        integral_mono iA ((iN.div_const _).add (integrable_const _)) fun ϑ =>
          bc_A1_le m F W θ bb hbb _ hε
    _ = (∫ ϑ, ‖∫ u in fibCube 3, bcG m F W θ bb (bcZ (off ϑ)) u‖ ∂η) / (2 * ε) +
          η.real Set.univ * (ε / 2) := by
        rw [integral_add (iN.div_const _) (integrable_const _), integral_div, integral_const,
          smul_eq_mul]
    _ ≤ X / (2 * ε) + max M 0 * (ε / 2) := by
        gcongr
        exact key.trans (mul_le_mul_of_nonneg_right (by
          have := le_abs_self C; linarith) (Real.exp_pos _).le)
    _ = ε * (1 + max M 0) / 2 := by
        have hεX : ε * ε = X := Real.mul_self_sqrt hXpos.le
        field_simp
        nlinarith [hεX]
    _ = Real.sqrt (|C| + 1) * (1 + max M 0) / 2 *
          Real.exp (-(lam / 2 * distZ (θ 0 * (bcDef m F p : ℝ)) ^ 2 * W)) := by
        simp only [ε, hX]
        rw [Real.sqrt_mul (by positivity), ← Real.exp_half, hβ]
        ring_nf

end GelfondSarnak.LocalLaws
