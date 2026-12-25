import GelfondSarnak.LocalLaws.MixedMomentsG

/-!
# Mixed laws: sup bounds and replacement errors at one sample size

Paper, Lemma `cllt:jointmom`, proof: "Replacing `μ_z` by `m_h` and using smoothed digits costs
at most `(C_q √L)^t t(Δ + O(e^{-2w}))` in the normalized moment". The normalized retained sums
`mixedZr` (arithmetic) and `mixedZ0r` (model), their smoothed versions with the coefficients
`mixedGam`, the sup bound `A = 2N_z + 2qN_o` and the mean replacement errors.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-- The normalized arithmetic retained sum `Z/√L` at the completed value `P(n)⁺`. -/
def mixedZr (P : Polynomial ℚ) (q : ℕ) (η L a₁ a₂ : ℝ) (n : ℕ) : ℂ :=
  ((mixedZ q η L a₁ a₂ (zeckDigit (intEval P n).toNat) (ordDigit q (intEval P n).toNat) /
    Real.sqrt L : ℝ) : ℂ)

/-- The normalized model retained sum `Z/√L` at the circle point `s` and the integer `V`. -/
def mixedZ0r (q : ℕ) (η L a₁ a₂ : ℝ) (s : ℝ) (V : ℕ) : ℂ :=
  ((mixedZ q η L a₁ a₂ (fun i => fibCircDigit i s) (ordDigit q V) / Real.sqrt L : ℝ) : ℂ)

/-- The normalized coefficients `γ_x/√L`. -/
def mixedGam (q K : ℕ) (a₁ a₂ L : ℝ) (x : MixedIdx) : ℂ :=
  mixedIdxCoeff q K a₁ a₂ x * (((Real.sqrt L)⁻¹ : ℝ) : ℂ)

/-- The index set at the retained heights. -/
def mixedT (q : ℕ) (η L : ℝ) (K : ℕ) : Finset MixedIdx :=
  mixedIdxSet (zeckRetained η L) (ordRetained q η L) K

/-- The arithmetic smoothing error of one Zeckendorf digit at `v`. -/
def mixedEz (K h v : ℕ) : ℝ :=
  ‖mixedZeckRd h (mixedZeckPt h v) - fejerSmooth K (mixedZeckRd h) (mixedZeckPt h v)‖

/-- The arithmetic smoothing error of one ordinary digit at `v`. -/
def mixedEo (q K j v : ℕ) : ℝ :=
  ‖mixedOrdRd q (mixedOrdPt q j v) - fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j v)‖

/-- The model smoothing error of one Zeckendorf digit at the circle point `s`. -/
def mixedEz0 (K h : ℕ) (s : ℝ) : ℝ :=
  ‖mixedZeckRd h (mixedZeckPt0 h s) - fejerSmooth K (mixedZeckRd h) (mixedZeckPt0 h s)‖

theorem mixedZr_eq (P : Polynomial ℚ) (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (n : ℕ) :
    mixedZr P q η L a₁ a₂ n =
      ((a₁ : ℂ) * ∑ h ∈ zeckRetained η L,
          (mixedZeckRd h (mixedZeckPt h (intEval P n).toNat) - mixedMuZ) +
        (a₂ : ℂ) * ∑ j ∈ ordRetained q η L,
          ((q : ℂ) * mixedOrdRd q (mixedOrdPt q j (intEval P n).toNat) - mixedMuQ q)) *
        (((Real.sqrt L)⁻¹ : ℝ) : ℂ) := by
  unfold mixedZr
  rw [div_eq_mul_inv, Complex.ofReal_mul, mixedZ_arith_eq q hq η L a₁ a₂ hZh hOj]

theorem mixedZ0r_eq (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (s : ℝ) (V : ℕ) :
    mixedZ0r q η L a₁ a₂ s V =
      ((a₁ : ℂ) * ∑ h ∈ zeckRetained η L, (mixedZeckRd h (mixedZeckPt0 h s) - mixedMuZ) +
        (a₂ : ℂ) * ∑ j ∈ ordRetained q η L,
          ((q : ℂ) * mixedOrdRd q (mixedOrdPt q j V) - mixedMuQ q)) *
        (((Real.sqrt L)⁻¹ : ℝ) : ℂ) := by
  unfold mixedZ0r
  rw [div_eq_mul_inv, Complex.ofReal_mul, mixedZ_model_eq q hq η L a₁ a₂ hZh hOj]

theorem mixedZ0r_measurable (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (V : ℕ) :
    AEStronglyMeasurable (fun s => mixedZ0r q η L a₁ a₂ s V) volume := by
  have : (fun s => mixedZ0r q η L a₁ a₂ s V) = fun s =>
      ((a₁ : ℂ) * ∑ h ∈ zeckRetained η L, (mixedZeckRd h (mixedZeckPt0 h s) - mixedMuZ) +
        (a₂ : ℂ) * ∑ j ∈ ordRetained q η L,
          ((q : ℂ) * mixedOrdRd q (mixedOrdPt q j V) - mixedMuQ q)) *
        (((Real.sqrt L)⁻¹ : ℝ) : ℂ) := by
    funext s; exact mixedZ0r_eq q hq η L a₁ a₂ hZh hOj s V
  rw [this]
  refine Measurable.aestronglyMeasurable ?_
  refine ((measurable_const.mul (Finset.measurable_sum _ fun h _ =>
    ((mixedZeckRd_measurable h).comp (mixedZeckPt0_continuous h).measurable).sub
      measurable_const)).add measurable_const).mul measurable_const

theorem mixedEz0_measurable (K h : ℕ) (hK : 1 ≤ K) (hh : 3 ≤ h) :
    AEStronglyMeasurable (mixedEz0 K h) volume := by
  unfold mixedEz0
  refine (Measurable.aestronglyMeasurable ?_)
  refine (((mixedZeckRd_measurable h).comp (mixedZeckPt0_continuous h).measurable).sub
    ((continuous_fejerSmooth hK (mixedZeckRd_measurable h).aestronglyMeasurable
      (mixedZeckRd_norm_le h hh)).comp (mixedZeckPt0_continuous h)).measurable).norm

theorem mixedEz0_le (K h : ℕ) (hK : 1 ≤ K) (hh : 3 ≤ h) (s : ℝ) : mixedEz0 K h s ≤ 2 := by
  unfold mixedEz0
  refine (norm_sub_le _ _).trans ?_
  linarith [mixedZeckRd_norm_le h hh (mixedZeckPt0 h s),
    norm_fejerSmooth_le hK (mixedZeckRd_norm_le h hh) (mixedZeckPt0 h s)]

/-! ### Sup bounds -/

theorem mixedZr_norm_le (P : Polynomial ℚ) (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ) (hL : 1 ≤ L)
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (n : ℕ) :
    ‖mixedZr P q η L a₁ a₂ n‖ ≤
      2 * (zeckRetained η L).card + 2 * q * (ordRetained q η L).card := by
  rw [mixedZr_eq P q hq η L a₁ a₂ hZh hOj, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)).trans ?_
  exact mixed_sup_le' q a₁ a₂ ha₁ ha₂ _ _ _ _ _ _
    (fun h hh => mixedZeckRd_norm_le h (hZh h hh) _)
    (fun j _ => mixedOrdRd_norm_le q hq _) mixedMuZ_abs_le (mixedMuQ_abs_le q hq)

theorem mixedZ0r_norm_le (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ) (hL : 1 ≤ L)
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j)
    (s : ℝ) (V : ℕ) :
    ‖mixedZ0r q η L a₁ a₂ s V‖ ≤
      2 * (zeckRetained η L).card + 2 * q * (ordRetained q η L).card := by
  rw [mixedZ0r_eq q hq η L a₁ a₂ hZh hOj, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)).trans ?_
  exact mixed_sup_le' q a₁ a₂ ha₁ ha₂ _ _ _ _ _ _
    (fun h hh => mixedZeckRd_norm_le h (hZh h hh) _)
    (fun j _ => mixedOrdRd_norm_le q hq _) mixedMuZ_abs_le (mixedMuQ_abs_le q hq)

theorem mixedTrig_norm_le (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ) (hL : 1 ≤ L) (K : ℕ) (hK : 1 ≤ K)
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (v : ℕ) :
    ‖mixedTrig q (mixedT q η L K) (mixedGam q K a₁ a₂ L) v‖ ≤
      2 * (zeckRetained η L).card + 2 * q * (ordRetained q η L).card := by
  unfold mixedGam
  rw [mixedTrig_scale, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)).trans ?_
  unfold mixedT
  rw [mixedTrig_eq q K hq hK _ _ hZh]
  exact mixed_sup_le q a₁ a₂ ha₁ ha₂ _ _ _ _ _ _
    (fun h hh => norm_fejerSmooth_le hK (mixedZeckRd_norm_le h (hZh h hh)) _)
    (fun h hh => mixed_zeck_coeff0_norm h (hZh h hh))
    (fun j _ => norm_fejerSmooth_le hK (mixedOrdRd_norm_le q hq) _) (mixed_ord_coeff0_norm q hq)

theorem mixedTrig0_norm_le (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ) (hL : 1 ≤ L) (K : ℕ) (hK : 1 ≤ K)
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (s : ℝ) (V : ℕ) :
    ‖mixedTrig0 q (mixedT q η L K) (mixedGam q K a₁ a₂ L) s V‖ ≤
      2 * (zeckRetained η L).card + 2 * q * (ordRetained q η L).card := by
  unfold mixedGam
  rw [mixedTrig0_scale, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)).trans ?_
  unfold mixedT
  rw [mixedTrig0_eq q K hq hK _ _ hZh]
  exact mixed_sup_le q a₁ a₂ ha₁ ha₂ _ _ _ _ _ _
    (fun h hh => norm_fejerSmooth_le hK (mixedZeckRd_norm_le h (hZh h hh)) _)
    (fun h hh => mixed_zeck_coeff0_norm h (hZh h hh))
    (fun j _ => norm_fejerSmooth_le hK (mixedOrdRd_norm_le q hq) _) (mixed_ord_coeff0_norm q hq)

/-! ### Pointwise replacement errors -/

theorem mixed_diffX_le (P : Polynomial ℚ) (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ) (hL : 1 ≤ L)
    (K : ℕ) (hK : 1 ≤ K) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j) (n : ℕ) :
    ‖mixedZr P q η L a₁ a₂ n -
        mixedTrig q (mixedT q η L K) (mixedGam q K a₁ a₂ L) (intEval P n).toNat‖ ≤
      ∑ h ∈ zeckRetained η L, mixedEz K h (intEval P n).toNat +
        (zeckRetained η L).card * (3 * Real.exp (-mixedW η L)) +
        q * ∑ j ∈ ordRetained q η L, mixedEo q K j (intEval P n).toNat := by
  unfold mixedGam
  rw [mixedTrig_scale, mixedZr_eq P q hq η L a₁ a₂ hZh hOj, ← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)).trans ?_
  unfold mixedT
  rw [mixedTrig_eq q K hq hK _ _ hZh]
  refine (mixed_diff_le q a₁ a₂ ha₁ ha₂ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [mixed_ord_mean_eq q hq, norm_zero, mul_zero, add_zero]
  unfold mixedEz mixedEo
  have hm : ∑ h ∈ zeckRetained η L, ‖mFourierCoeff (mixedZeckRd h) 0 - (mixedMuZ : ℂ)‖ ≤
      (zeckRetained η L).card * (3 * Real.exp (-mixedW η L)) := by
    calc _ ≤ ∑ _h ∈ zeckRetained η L, 3 * Real.exp (-mixedW η L) :=
          Finset.sum_le_sum fun h hh => mixed_zeck_mean_err hh (hZh h hh)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

theorem mixed_diff0_le (q : ℕ) (hq : 1 ≤ q) (η L a₁ a₂ : ℝ) (hL : 1 ≤ L)
    (K : ℕ) (hK : 1 ≤ K) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) (hOj : ∀ j ∈ ordRetained q η L, 1 ≤ j)
    (s : ℝ) (V : ℕ) :
    ‖mixedZ0r q η L a₁ a₂ s V - mixedTrig0 q (mixedT q η L K) (mixedGam q K a₁ a₂ L) s V‖ ≤
      (∑ h ∈ zeckRetained η L, mixedEz0 K h s +
        (zeckRetained η L).card * (3 * Real.exp (-mixedW η L))) +
        q * ∑ j ∈ ordRetained q η L, mixedEo q K j V := by
  unfold mixedGam
  rw [mixedTrig0_scale, mixedZ0r_eq q hq η L a₁ a₂ hZh hOj, ← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mixed_sigma_norm hL)).trans ?_
  unfold mixedT
  rw [mixedTrig0_eq q K hq hK _ _ hZh]
  refine (mixed_diff_le q a₁ a₂ ha₁ ha₂ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [mixed_ord_mean_eq q hq, norm_zero, mul_zero, add_zero]
  unfold mixedEz0 mixedEo
  have hm : ∑ h ∈ zeckRetained η L, ‖mFourierCoeff (mixedZeckRd h) 0 - (mixedMuZ : ℂ)‖ ≤
      (zeckRetained η L).card * (3 * Real.exp (-mixedW η L)) := by
    calc _ ≤ ∑ _h ∈ zeckRetained η L, 3 * Real.exp (-mixedW η L) :=
          Finset.sum_le_sum fun h hh => mixed_zeck_mean_err hh (hZh h hh)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end GelfondSarnak.LocalLaws
