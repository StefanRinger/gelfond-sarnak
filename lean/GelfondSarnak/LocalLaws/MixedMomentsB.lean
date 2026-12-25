import GelfondSarnak.LocalLaws.MixedMomentsA
import GelfondSarnak.LocalLaws.FibLinksProof

/-!
# Mixed laws: the smoothed retained sums and the comparison model

Paper, Lemma `cllt:jointmom`, proof: "Replacing `μ_z` by `m_h` and using smoothed digits".
For the retained heights (`Zh`, `Oj`) and the Fejér order `K` this file proves:
* `mixedTrig_eq`, `mixedTrig0_eq`: the trigonometric sums over the mode indices are the
  centred smoothed readouts, at the arithmetic and at the model points;
* `mixedZ_arith_eq`, `mixedZ_model_eq`: the retained sum `Z` through the exact readouts;
* `mixed_diff_le`, `mixed_sup_le`, `mixed_sup_le'`: the replacement error and the sup bounds;
* `mixed_modelMean_eq`: the comparison model `𝔼₀` as the Haar circle times the uniform
  `V < q^J` (`cllt:fibonacci-chain` via `fibMixedLink_holds`, and `finFunctionFinEquiv`);
* `mixedE0_trig_pow`: the model mean of `(∑ γ e(·))^t` is `∑_{lists} ∏γ · 1_{u=0, θ∈ℤ}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-- The smoothed arithmetic sum `∑_x γ_x e(v λ_x)`. -/
def mixedTrig (q : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (v : ℕ) : ℂ :=
  ∑ x ∈ T, γ x * eR ((v : ℝ) * MixedMode.freq q (mixedIdxMode x))

/-- The smoothed model sum `∑_x γ_x e(s u_x + V θ_x)`. -/
def mixedTrig0 (q : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (s : ℝ) (V : ℕ) : ℂ :=
  ∑ x ∈ T, γ x * eR (s * mixedIdxU x + V * mixedIdxTheta q x)

theorem mixed_fejer_zeck (K : ℕ) (hK : 1 ≤ K) (h : ℕ) (hh : 3 ≤ h) (y : UnitAddTorus (Fin 2)) :
    fejerSmooth K (mixedZeckRd h) y - mFourierCoeff (mixedZeckRd h) 0 =
      ∑ k ∈ (torusBox (ι := Fin 2) K).erase 0,
        ((fejerWeight K k : ℂ) * mFourierCoeff (mixedZeckRd h) k) * mFourier k y := by
  rw [fejerSmooth_expand hK (mixedZeckRd_measurable h).aestronglyMeasurable
    (mixedZeckRd_norm_le h hh), ← Finset.sum_erase_add _ _ (zero_mem_torusBox K),
    fejerWeight_zero, mFourier_zero]
  simp

theorem mixed_fejer_ord (q K : ℕ) (hq : 1 ≤ q) (hK : 1 ≤ K) (y : UnitAddTorus (Fin 1)) :
    fejerSmooth K (mixedOrdRd q) y - mFourierCoeff (mixedOrdRd q) 0 =
      ∑ c ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
        ((fejerWeight K (fun _ : Fin 1 => c) : ℂ) * mFourierCoeff (mixedOrdRd q) (fun _ => c)) *
          mFourier (fun _ : Fin 1 => c) y := by
  rw [fejerSmooth_expand hK (mixedOrdRd_measurable q).aestronglyMeasurable
    (mixedOrdRd_norm_le q hq), mixed_sum_torusBox_one K,
    ← Finset.sum_erase_add _ _ (show (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K by simp)]
  have h0 : (fun _ : Fin 1 => (0 : ℤ)) = 0 := rfl
  rw [h0, fejerWeight_zero, mFourier_zero]
  simp

/-- The smoothed arithmetic sum is the centred smoothed readout sum. -/
theorem mixedTrig_eq (q K : ℕ) (hq : 1 ≤ q) (hK : 1 ≤ K) (Zh Oj : Finset ℕ)
    (hZh : ∀ h ∈ Zh, 3 ≤ h) (a₁ a₂ : ℝ) (v : ℕ) :
    mixedTrig q (mixedIdxSet Zh Oj K) (mixedIdxCoeff q K a₁ a₂) v =
      (a₁ : ℂ) * ∑ h ∈ Zh, (fejerSmooth K (mixedZeckRd h) (mixedZeckPt h v) -
          mFourierCoeff (mixedZeckRd h) 0) +
        (a₂ : ℂ) * q * ∑ j ∈ Oj, (fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j v) -
          mFourierCoeff (mixedOrdRd q) 0) := by
  unfold mixedTrig mixedIdxSet
  rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun h hh => ?_
    rw [mixed_fejer_zeck K hK h (hZh h hh), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mixedIdxCoeff, mixedIdxMode]
    rw [mixed_zeck_phase q h (hZh h hh)]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mixed_fejer_ord q K hq hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mixedIdxCoeff, mixedIdxMode]
    rw [mixed_ord_phase]; ring

/-- The smoothed model sum is the centred smoothed readout sum at the model points. -/
theorem mixedTrig0_eq (q K : ℕ) (hq : 1 ≤ q) (hK : 1 ≤ K) (Zh Oj : Finset ℕ)
    (hZh : ∀ h ∈ Zh, 3 ≤ h) (a₁ a₂ : ℝ) (s : ℝ) (V : ℕ) :
    mixedTrig0 q (mixedIdxSet Zh Oj K) (mixedIdxCoeff q K a₁ a₂) s V =
      (a₁ : ℂ) * ∑ h ∈ Zh, (fejerSmooth K (mixedZeckRd h) (mixedZeckPt0 h s) -
          mFourierCoeff (mixedZeckRd h) 0) +
        (a₂ : ℂ) * q * ∑ j ∈ Oj, (fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j V) -
          mFourierCoeff (mixedOrdRd q) 0) := by
  unfold mixedTrig0 mixedIdxSet
  rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun h hh => ?_
    rw [mixed_fejer_zeck K hK h (hZh h hh), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mixedIdxCoeff, mixedIdxU, mixedIdxTheta, mul_zero, add_zero]
    rw [mixed_zeck_phase0 h (hZh h hh)]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mixed_fejer_ord q K hq hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mixedIdxCoeff, mixedIdxU, mixedIdxTheta, Int.cast_zero, mul_zero, zero_add]
    rw [mixed_ord_phase]
    unfold MixedMode.freq; ring

/-! ### The retained sum through the readouts -/

theorem mixedZ_arith_eq (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (v : ℕ) :
    ((mixedZ q η L a₁ a₂ (zeckDigit v) (ordDigit q v) : ℝ) : ℂ) =
      (a₁ : ℂ) * ∑ h ∈ zeckRetained η L, (mixedZeckRd h (mixedZeckPt h v) - mixedMuZ) +
        (a₂ : ℂ) * ∑ j ∈ ordRetained q η L,
          ((q : ℂ) * mixedOrdRd q (mixedOrdPt q j v) - mixedMuQ q) := by
  unfold mixedZ
  push_cast
  congr 2
  · refine Finset.sum_congr rfl fun h hh => ?_
    rw [mixed_zeck_read h (hZh h hh)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mixed_ord_read q hq j (hOj j hj)]

theorem mixedZ_model_eq (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (s : ℝ) (V : ℕ) :
    ((mixedZ q η L a₁ a₂ (fun i => fibCircDigit i s) (ordDigit q V) : ℝ) : ℂ) =
      (a₁ : ℂ) * ∑ h ∈ zeckRetained η L, (mixedZeckRd h (mixedZeckPt0 h s) - mixedMuZ) +
        (a₂ : ℂ) * ∑ j ∈ ordRetained q η L,
          ((q : ℂ) * mixedOrdRd q (mixedOrdPt q j V) - mixedMuQ q) := by
  unfold mixedZ
  push_cast
  congr 2
  · refine Finset.sum_congr rfl fun h hh => ?_
    rw [mixed_zeck_read0 h (hZh h hh)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mixed_ord_read q hq j (hOj j hj)]

/-! ### Replacement error and sup bounds -/

theorem mixed_diff_le (q : ℕ) (a₁ a₂ : ℝ) (h1 : |a₁| ≤ 1) (h2 : |a₂| ≤ 1) (Zh Oj : Finset ℕ)
    (F G m O P : ℕ → ℂ) (mo : ℂ) (μz μq : ℝ) :
    ‖((a₁ : ℂ) * ∑ h ∈ Zh, (F h - μz) + (a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * O j - μq)) -
        ((a₁ : ℂ) * ∑ h ∈ Zh, (G h - m h) + (a₂ : ℂ) * q * ∑ j ∈ Oj, (P j - mo))‖ ≤
      ∑ h ∈ Zh, ‖F h - G h‖ + ∑ h ∈ Zh, ‖m h - μz‖ + q * ∑ j ∈ Oj, ‖O j - P j‖ +
        Oj.card * ‖(q : ℂ) * mo - μq‖ := by
  have e : ((a₁ : ℂ) * ∑ h ∈ Zh, (F h - μz) + (a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * O j - μq)) -
      ((a₁ : ℂ) * ∑ h ∈ Zh, (G h - m h) + (a₂ : ℂ) * q * ∑ j ∈ Oj, (P j - mo)) =
      (a₁ : ℂ) * ∑ h ∈ Zh, ((F h - G h) + (m h - μz)) +
        (a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * (O j - P j) + ((q : ℂ) * mo - μq)) := by
    have hE : (a₁ : ℂ) * ∑ h ∈ Zh, (F h - μz) - (a₁ : ℂ) * ∑ h ∈ Zh, (G h - m h) =
        (a₁ : ℂ) * ∑ h ∈ Zh, ((F h - G h) + (m h - μz)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have hF : (a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * O j - μq) - (a₂ : ℂ) * q * ∑ j ∈ Oj, (P j - mo) =
        (a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * (O j - P j) + ((q : ℂ) * mo - μq)) := by
      rw [mul_assoc, Finset.mul_sum (s := Oj) (a := (q : ℂ)), ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination hE + hF
  have ha1 : ‖(a₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
  have ha2 : ‖(a₂ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖(a₁ : ℂ) * ∑ h ∈ Zh, ((F h - G h) + (m h - μz))‖ ≤
      ∑ h ∈ Zh, ‖F h - G h‖ + ∑ h ∈ Zh, ‖m h - μz‖ := by
    rw [norm_mul, ← Finset.sum_add_distrib]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha1).trans ?_
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => norm_add_le _ _)
  have hB : ‖(a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * (O j - P j) + ((q : ℂ) * mo - μq))‖ ≤
      q * ∑ j ∈ Oj, ‖O j - P j‖ + Oj.card * ‖(q : ℂ) * mo - μq‖ := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha2).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Oj, ‖(q : ℂ) * (O j - P j) + ((q : ℂ) * mo - μq)‖
        ≤ ∑ j ∈ Oj, (q * ‖O j - P j‖ + ‖(q : ℂ) * mo - μq‖) :=
          Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (by
            rw [norm_mul, Complex.norm_natCast])
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem mixed_sup_le (q : ℕ) (a₁ a₂ : ℝ) (h1 : |a₁| ≤ 1) (h2 : |a₂| ≤ 1) (Zh Oj : Finset ℕ)
    (G m P : ℕ → ℂ) (mo : ℂ) (hG : ∀ h ∈ Zh, ‖G h‖ ≤ 1) (hm : ∀ h ∈ Zh, ‖m h‖ ≤ 1)
    (hP : ∀ j ∈ Oj, ‖P j‖ ≤ 1)
    (hmo : ‖mo‖ ≤ 1) :
    ‖(a₁ : ℂ) * ∑ h ∈ Zh, (G h - m h) + (a₂ : ℂ) * q * ∑ j ∈ Oj, (P j - mo)‖ ≤
      2 * Zh.card + 2 * q * Oj.card := by
  have ha1 : ‖(a₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
  have ha2 : ‖(a₂ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h2
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha1).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ Zh, ‖G h - m h‖ ≤ ∑ _h ∈ Zh, (2 : ℝ) :=
          Finset.sum_le_sum fun h hh => (norm_sub_le _ _).trans (by linarith [hG h hh, hm h hh])
      _ = 2 * Zh.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc ‖(a₂ : ℂ)‖ * q * ‖∑ j ∈ Oj, (P j - mo)‖ ≤ 1 * q * ∑ _j ∈ Oj, (2 : ℝ) := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
            (norm_sub_le _ _).trans (by linarith [hP j hj]))
      _ = 2 * q * Oj.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem mixed_sup_le' (q : ℕ) (a₁ a₂ : ℝ) (h1 : |a₁| ≤ 1) (h2 : |a₂| ≤ 1) (Zh Oj : Finset ℕ)
    (F O : ℕ → ℂ) (μz μq : ℝ) (hF : ∀ h ∈ Zh, ‖F h‖ ≤ 1) (hO : ∀ j ∈ Oj, ‖O j‖ ≤ 1) (hμz : |μz| ≤ 1)
    (hμq : |μq| ≤ q) :
    ‖(a₁ : ℂ) * ∑ h ∈ Zh, (F h - μz) + (a₂ : ℂ) * ∑ j ∈ Oj, ((q : ℂ) * O j - μq)‖ ≤
      2 * Zh.card + 2 * q * Oj.card := by
  have ha1 : ‖(a₁ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
  have ha2 : ‖(a₂ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h2
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha1).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ Zh, ‖F h - μz‖ ≤ ∑ _h ∈ Zh, (2 : ℝ) :=
          Finset.sum_le_sum fun h hh => (norm_sub_le _ _).trans (by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hF h hh])
      _ = 2 * Zh.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha2).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Oj, ‖(q : ℂ) * O j - μq‖ ≤ ∑ _j ∈ Oj, (2 * q : ℝ) :=
          Finset.sum_le_sum fun j hj => (norm_sub_le _ _).trans (by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast]
            have := mul_le_mul_of_nonneg_left (hO j hj) (Nat.cast_nonneg (α := ℝ) q)
            linarith)
      _ = 2 * q * Oj.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### The comparison model -/

/-- The comparison model as an iterated mean: Haar `s ∈ [0,1)` and uniform `V < q^J`. -/
def mixedE0 (q J : ℕ) (F : ℝ → ℕ → ℂ) : ℂ :=
  ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℂ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), F s V

theorem mixed_sum_digits (q J : ℕ) (G : (ℕ → ℕ) → ℂ)
    (hG : ∀ d d', (∀ j, j < J → d j = d' j) → G d = G d') :
    ∑ d : Fin J → Fin q, G (fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0) =
      ∑ V ∈ range (q ^ J), G (ordDigit q V) := by
  rw [← Equiv.sum_comp (finFunctionFinEquiv (m := q) (n := J)).symm,
    ← Fin.sum_univ_eq_sum_range (fun V => G (ordDigit q V))]
  refine Finset.sum_congr rfl fun V _ => hG _ _ fun j hj => ?_
  rw [dif_pos hj, finFunctionFinEquiv_symm_apply_val]
  rfl

/-- Paper: the comparison model `𝔼₀` is the Haar circle (`cllt:fibonacci-chain`) times
the uniform integer `V < q^J`, for functions of the indices `1, …, H + 1` and of the positions
`0, …, J - 1`. -/
theorem mixed_modelMean_eq (q H J : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℝ)
    (hFδ : ∀ δ δ' d, (∀ i, 1 ≤ i → i ≤ H + 1 → δ i = δ' i) → F δ d = F δ' d)
    (hFd : ∀ δ d d', (∀ j, j < J → d j = d' j) → F δ d = F δ d') :
    ((mixedModelMean q H J F : ℝ) : ℂ) =
      mixedE0 q J (fun s V => (F (fun i => fibCircDigit i s) (ordDigit q V) : ℂ)) := by
  set G : (ℕ → ℕ) → ℂ := fun δ => ((q : ℂ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), (F δ (ordDigit q V) : ℂ)
  have hG : ∀ δ δ' : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ H + 1 → δ i = δ' i) → G δ = G δ' := by
    intro δ δ' hδ
    simp only [G]
    congr 1
    exact Finset.sum_congr rfl fun V _ => by rw [hFδ δ δ' _ hδ]
  have hlink := fibMixedLink_holds.2.2.2.2 H G hG
  unfold mixedE0
  rw [hlink]
  unfold mixedModelMean
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [G]
  have := mixed_sum_digits q J (fun d => (F (goldenWordDigit w) d : ℂ))
    (fun d d' hd => by rw [hFd _ d d' hd])
  rw [← this, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

theorem mixed_eR_continuous_affine (U θ : ℝ) (V : ℕ) :
    Continuous fun s : ℝ => eR (s * U + V * θ) := by
  unfold eR; fun_prop

theorem mixed_integrableOn_Ico {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} (hb : ∀ s, ‖f s‖ ≤ C) :
    IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
  Measure.integrableOn_of_bounded (M := C)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) hf
    (Filter.Eventually.of_forall hb)

open Classical in
/-- Paper: "In the model the mean factors." The model mean of the `t`-th power of the
smoothed model sum. -/
theorem mixedE0_trig_pow (q J : ℕ) (hq : 1 ≤ q) (T : Finset MixedIdx) (γ : MixedIdx → ℂ)
    (hT : ∀ x ∈ T, ∃ z : ℤ, ((q : ℝ) ^ J) * mixedIdxTheta q x = z) (t : ℕ) :
    mixedE0 q J (fun s V => mixedTrig0 q T γ s V ^ t) =
      ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), (∏ i, γ (l i)) *
        (if (∑ i, mixedIdxU (l i)) = 0 ∧ ∃ z : ℤ, (∑ i, mixedIdxTheta q (l i)) = z
          then 1 else 0) := by
  classical
  have hN : 1 ≤ q ^ J := Nat.one_le_pow _ _ (by omega)
  have hexp : ∀ s V, mixedTrig0 q T γ s V ^ t =
      ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), (∏ i, γ (l i)) *
        eR (s * ((∑ i, mixedIdxU (l i) : ℤ) : ℝ) + V * ∑ i, mixedIdxTheta q (l i)) := by
    intro s V
    unfold mixedTrig0
    rw [mixed_pow_sum_expand]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, ← mixed_eR_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold mixedE0
  simp_rw [hexp]
  have hswap : ∀ s : ℝ, ((q : ℂ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J),
      ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), (∏ i, γ (l i)) *
        eR (s * ((∑ i, mixedIdxU (l i) : ℤ) : ℝ) + V * ∑ i, mixedIdxTheta q (l i)) =
      ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), (∏ i, γ (l i)) *
        (((q ^ J : ℕ) : ℂ)⁻¹ * ∑ V ∈ range (q ^ J),
          eR (s * ((∑ i, mixedIdxU (l i) : ℤ) : ℝ) + V * ∑ i, mixedIdxTheta q (l i))) := by
    intro s
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun V _ => by ring
  simp_rw [hswap]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_const_mul, mixed_model_phase_mean (q ^ J) hN]
    · have hl' := Fintype.mem_piFinset.1 hl
      choose z hz using fun i => hT (l i) (hl' i)
      refine ⟨∑ i, z i, ?_⟩
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hz i
  · intro l _
    refine Integrable.const_mul ?_ _
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun V _ => ?_
    exact mixed_integrableOn_Ico
      (mixed_eR_continuous_affine _ _ V).aestronglyMeasurable (fun s => (ost_eR_norm _).le)

end GelfondSarnak.LocalLaws
