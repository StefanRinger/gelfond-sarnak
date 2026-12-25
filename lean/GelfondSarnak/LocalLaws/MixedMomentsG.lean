import GelfondSarnak.LocalLaws.MixedMomentsF

/-!
# Mixed laws: the moment comparison at one sample size

Paper, Lemma `cllt:jointmom`. `mixed_moment_good` is the comparison for one `X`, under explicit
numerical conditions on `L`, `w`, `K` and `t` (all of them hold for large `X`, see
`MixedMoments.lean`), with the bound
`t A^{t-1}(ε_X + ε₀) + η_A((N_z + N_o) Mass)^t + B_sp`, where `B_sp` is the bound of Lemma
`cllt:sparse` divided by `L^{t/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-- The four smoothing inputs (`MixedMomentsD.lean`) with their constants. -/
def MixedSmoothInputs (C₁ C₂ B₂ C₃ B₃ C₄ : ℝ) : Prop :=
  (∀ (q : ℕ) (b : Bool) (X : ℝ), 2 ≤ X → ∀ h K : ℕ, 3 ≤ h → 2 ≤ K →
    ∀ (η : ℝ) (v : ℕ → ℕ),
      (∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ n, eR ((v n : ℝ) * MixedMode.freq q (zeckMode h k)) ∂(mixedSampleMeasure b X)‖ ≤ η) →
      ∫ n, ‖mixedZeckRd h (mixedZeckPt h (v n)) -
          fejerSmooth K (mixedZeckRd h) (mixedZeckPt h (v n))‖ ∂(mixedSampleMeasure b X) ≤
        C₂ * (B₂ * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η)) ∧
  (∀ (q : ℕ), 1 ≤ q → ∀ (b : Bool) (X : ℝ), 2 ≤ X → ∀ j K : ℕ, 2 ≤ K →
    ∀ (η : ℝ) (v : ℕ → ℕ),
      (∀ c : Fin 1 → ℤ, c ≠ 0 → (∀ i, |c i| ≤ (K : ℤ)) →
        ‖∫ n, eR ((v n : ℝ) * MixedMode.freq q (.ord j (c 0))) ∂(mixedSampleMeasure b X)‖ ≤ η) →
      ∫ n, ‖mixedOrdRd q (mixedOrdPt q j (v n)) -
          fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j (v n))‖ ∂(mixedSampleMeasure b X) ≤
        C₁ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) * η)) ∧
  (∀ h K : ℕ, 3 ≤ h → 2 ≤ K → (K : ℤ) < Nat.fib h →
      ∫ s in Set.Ico (0 : ℝ) 1, ‖mixedZeckRd h (mixedZeckPt0 h s) -
          fejerSmooth K (mixedZeckRd h) (mixedZeckPt0 h s)‖ ≤
        C₃ * (B₃ * (K : ℝ) ^ (-(1 / 8 : ℝ)))) ∧
  (∀ (q : ℕ), 2 ≤ q → ∀ j J K : ℕ, j ≤ J → 2 ≤ K → (K : ℤ) < (q : ℤ) ^ j →
      ∑ V ∈ range (q ^ J), ((q : ℝ) ^ J)⁻¹ * ‖mixedOrdRd q (mixedOrdPt q j V) -
          fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j V)‖ ≤
        C₄ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ))))

theorem mixedSmoothInputs_exists : ∃ C₁ C₂ B₂ C₃ B₃ C₄ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ B₂ ∧
    0 ≤ C₃ ∧ 1 ≤ B₃ ∧ 0 ≤ C₄ ∧ MixedSmoothInputs C₁ C₂ B₂ C₃ B₃ C₄ := by
  obtain ⟨C₂, B₂, h₂, h₂', hS₂⟩ := mixed_zeck_arith_smooth
  obtain ⟨C₁, h₁, hS₁⟩ := mixed_ord_arith_smooth
  obtain ⟨C₃, B₃, h₃, h₃', hS₃⟩ := mixed_zeck_model_smooth
  obtain ⟨C₄, h₄, hS₄⟩ := mixed_ord_model_smooth
  exact ⟨C₁, C₂, B₂, C₃, B₃, C₄, h₁, h₂, h₂', h₃, h₃', h₄, hS₂, hS₁, hS₃, hS₄⟩

/-! ### Small facts -/

theorem mixedTrig_scale (q : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (σ : ℂ) (v : ℕ) :
    mixedTrig q T (fun x => γ x * σ) v = mixedTrig q T γ v * σ := by
  unfold mixedTrig; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring

theorem mixedTrig0_scale (q : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (σ : ℂ) (s : ℝ) (V : ℕ) :
    mixedTrig0 q T (fun x => γ x * σ) s V = mixedTrig0 q T γ s V * σ := by
  unfold mixedTrig0; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring

theorem mixedMuZ_abs_le : |mixedMuZ| ≤ 1 := by
  unfold mixedMuZ
  have h0 : (0 : ℝ) < mixedPhi ^ 2 + 1 := by positivity
  rw [abs_of_pos (by positivity), div_le_one h0]
  nlinarith [sq_nonneg mixedPhi]

theorem mixedMuQ_abs_le (q : ℕ) (hq : 1 ≤ q) : |mixedMuQ q| ≤ q := by
  unfold mixedMuQ
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [abs_le]; constructor <;> linarith

theorem mixed_ord_mean_eq (q : ℕ) (hq : 1 ≤ q) :
    (q : ℂ) * mFourierCoeff (mixedOrdRd q) 0 - (mixedMuQ q : ℂ) = 0 := by
  rw [mixedOrdRd_mean q hq, mixedMuQ]
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  push_cast
  field_simp
  ring

theorem mixed_zeck_mean_err {η L : ℝ} {h : ℕ} (hh : h ∈ zeckRetained η L) (h3 : 3 ≤ h) :
    ‖mFourierCoeff (mixedZeckRd h) 0 - (mixedMuZ : ℂ)‖ ≤ 3 * Real.exp (-mixedW η L) := by
  obtain ⟨i, hi, rfl⟩ := mixed_h_sub h h3
  unfold mixedZeckRd
  rw [show i + 2 - 2 = i by omega, mixed_zeck_mean i hi, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine (mixed_zeck_mean_close i).trans ?_
  have hr := mixed_r_pos
  have hr1 := mixed_r_lt_one
  have h1 : φ⁻¹ ^ (2 * i) ≤ φ⁻¹ ^ i := pow_le_pow_of_le_one hr.le hr1.le (by omega)
  have h2 : φ⁻¹ ^ i = φ ^ 2 * φ⁻¹ ^ (i + 2) := by
    rw [pow_add, show φ ^ 2 * (φ⁻¹ ^ i * φ⁻¹ ^ 2) = φ⁻¹ ^ i * (φ⁻¹ ^ 2 * φ ^ 2) by ring,
      mixed_phi_inv_pow_mul_pow 2, mul_one]
  have h3' := mixed_phi_inv_pow_le hh
  have hφ2 : φ ^ 2 < 3 := by rw [Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
  calc φ⁻¹ ^ (2 * i) ≤ φ ^ 2 * φ⁻¹ ^ (i + 2) := h2 ▸ h1
    _ ≤ 3 * Real.exp (-mixedW η L) :=
        mul_le_mul hφ2.le h3' (by positivity) (by norm_num)

theorem mixed_zeck_coeff0_norm (h : ℕ) (hh : 3 ≤ h) : ‖mFourierCoeff (mixedZeckRd h) 0‖ ≤ 1 :=
  norm_mFourierCoeff_le (mixedZeckRd_norm_le h hh) 0

theorem mixed_ord_coeff0_norm (q : ℕ) (hq : 1 ≤ q) : ‖mFourierCoeff (mixedOrdRd q) 0‖ ≤ 1 :=
  norm_mFourierCoeff_le (mixedOrdRd_norm_le q hq) 0

theorem mixed_sigma_norm {L : ℝ} (hL : 1 ≤ L) : ‖(((Real.sqrt L)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ hs

/-- The total mass of the coefficients. -/
theorem mixedIdx_total_mass (q : ℕ) (hq : 1 ≤ q) (η L : ℝ) (K : ℕ) (a₁ a₂ : ℝ)
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (Mass : ℝ)
    (hMz : 8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2) ≤ Mass)
    (hMo : q * (4 * (1 + Real.log (K + 1))) ≤ Mass) :
    ∑ x ∈ mixedIdxSet (zeckRetained η L) (ordRetained q η L) K, ‖mixedIdxCoeff q K a₁ a₂ x‖ ≤
      ((zeckRetained η L).card + (ordRetained q η L).card) * Mass := by
  unfold mixedIdxSet
  rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product, add_mul]
  refine add_le_add ?_ ?_
  · calc ∑ h ∈ zeckRetained η L, ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0,
          ‖mixedIdxCoeff q K a₁ a₂ (.inl (h, k))‖ ≤ ∑ _h ∈ zeckRetained η L, Mass := by
          refine Finset.sum_le_sum fun h hh => ?_
          calc ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0, ‖mixedIdxCoeff q K a₁ a₂ (.inl (h, k))‖
              ≤ ∑ k ∈ torusBox (ι := Fin 2) K, ‖mFourierCoeff (mixedZeckRd h) k‖ :=
                (Finset.sum_le_sum fun k _ => mixedIdxCoeff_norm_zeck q K a₁ a₂ ha₁ h k).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    fun _ _ _ => norm_nonneg _)
            _ ≤ _ := (mixed_zeck_mass (h - 2) (by have := hZh h hh; omega) K).trans hMz
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · calc ∑ j ∈ ordRetained q η L, ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
          ‖mixedIdxCoeff q K a₁ a₂ (.inr (j, c))‖ ≤ ∑ _j ∈ ordRetained q η L, Mass := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0, ‖mixedIdxCoeff q K a₁ a₂ (.inr (j, c))‖
              ≤ ∑ c ∈ Finset.Icc (-(K : ℤ)) K, q * ‖mFourierCoeff (mixedOrdRd q) (fun _ => c)‖ :=
                (Finset.sum_le_sum fun c _ => mixedIdxCoeff_norm_ord q K a₁ a₂ ha₂ j c).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    fun _ _ _ => by positivity)
            _ = q * ∑ k ∈ torusBox (ι := Fin 1) K, ‖mFourierCoeff (mixedOrdRd q) k‖ := by
                rw [mixed_sum_torusBox_one K (fun k => ‖mFourierCoeff (mixedOrdRd q) k‖),
                  Finset.mul_sum]
            _ ≤ q * (4 * (1 + Real.log (K + 1))) :=
                mul_le_mul_of_nonneg_left (mixedOrdRd_mass q hq K) (Nat.cast_nonneg _)
            _ ≤ Mass := hMo
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end GelfondSarnak.LocalLaws
