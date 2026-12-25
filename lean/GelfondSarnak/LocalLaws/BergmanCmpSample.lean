import GelfondSarnak.LocalLaws.BergmanCmpLink

/-!
# From the sample to the Haar measure

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`: "Applying Lemma
`a:readout-smoothing` to each [cell readout] and telescoping replaces each indicator by its
Fejér smoothing … the comparison is then a finite Fourier sum, and every nonzero mode is
`O(exp(−cw))` by Lemma `cllt:blockmodeslemma`."

* `bgcs_tele`: telescoping for products of numbers of modulus at most one;
* `bgcs_sample`: for readouts `F_l` on `𝕋²` (measurable, bounded by one, with a boundary bound
  `B δ`) composed with powers `A^{d_l}` of the level map, the sample mean of the product differs
  from its Haar integral by `j C₀ (B K^{−1/8} + K² η) + (2K + 1)^{2j} η`, as soon as every product
  of characters `∏_l e(k_l · A^{d_l} x)` with `‖k_l‖_∞ ≤ K` and nonzero total frequency has sample
  mean at most `η`. The constant `C₀` is the constant of Lemma `a:readout-smoothing` in
  dimension two (`readoutSmoothing_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration UnitAddTorus

theorem bgcs_volume_univ : (volume : Measure (UnitAddTorus (Fin 2))) Set.univ = 1 := by
  rw [bgct_volume_torus_eq]; exact measure_univ

instance bgcs_isProb : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
  ⟨bgcs_volume_univ⟩

theorem bgcs_norm_prod_le {j : ℕ} (a : Fin j → ℂ) (ha : ∀ l, ‖a l‖ ≤ 1) : ‖∏ l, a l‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun l _ => norm_nonneg _) (fun l _ => ha l)

/-- Paper: `a:readout-smoothing`, telescoping addendum: for numbers of modulus at most one,
`|∏ a_l − ∏ b_l| ≤ ∑ |a_l − b_l|`. -/
theorem bgcs_tele : ∀ {j : ℕ} (a b : Fin j → ℂ), (∀ l, ‖a l‖ ≤ 1) → (∀ l, ‖b l‖ ≤ 1) →
    ‖∏ l, a l - ∏ l, b l‖ ≤ ∑ l, ‖a l - b l‖
  | 0, a, b, _, _ => by simp
  | j + 1, a, b, ha, hb => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := bgcs_tele (fun l => a l.succ) (fun l => b l.succ) (fun l => ha _) (fun l => hb _)
    have hB := bgcs_norm_prod_le (fun l => b l.succ) (fun l => hb _)
    have e : a 0 * ∏ l : Fin j, a l.succ - b 0 * ∏ l : Fin j, b l.succ =
        a 0 * (∏ l : Fin j, a l.succ - ∏ l : Fin j, b l.succ) +
          (a 0 - b 0) * ∏ l : Fin j, b l.succ := by ring
    rw [e]
    have h1 : ‖a 0‖ * ‖∏ l : Fin j, a l.succ - ∏ l : Fin j, b l.succ‖ ≤
        1 * ∑ l : Fin j, ‖a l.succ - b l.succ‖ :=
      mul_le_mul (ha 0) ih (norm_nonneg _) zero_le_one
    have h2 : ‖a 0 - b 0‖ * ‖∏ l : Fin j, b l.succ‖ ≤ ‖a 0 - b 0‖ * 1 :=
      mul_le_mul_of_nonneg_left hB (norm_nonneg _)
    calc _ ≤ ‖a 0‖ * ‖∏ l : Fin j, a l.succ - ∏ l : Fin j, b l.succ‖ +
          ‖a 0 - b 0‖ * ‖∏ l : Fin j, b l.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 1 * (∑ l : Fin j, ‖a l.succ - b l.succ‖) + ‖a 0 - b 0‖ * 1 := add_le_add h1 h2
      _ = _ := by ring

theorem bgcAZ_zero : bgcAZ 0 = 0 := by
  funext i; fin_cases i <;> simp [bgcAZ]

theorem bgcAZ_iterate_zero (n : ℕ) : bgcAZ^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, bgcAZ_zero]

theorem bgcs_prod_mFourier {j : ℕ} (m : Fin j → Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    ∏ l, mFourier (m l) x = mFourier (∑ l, m l) x := by
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, mFourier_add, ih]

theorem bgcs_prod_mFourier_AT {j : ℕ} (d : Fin j → ℕ) (m : Fin j → Fin 2 → ℤ)
    (x : UnitAddTorus (Fin 2)) :
    ∏ l, mFourier (m l) (bgcAT^[d l] x) = mFourier (∑ l, bgcAZ^[d l] (m l)) x := by
  simp_rw [bgct_mFourier_AT_iterate]
  exact bgcs_prod_mFourier _ x

theorem bgcs_meas_comp {G : UnitAddTorus (Fin 2) → ℂ} (hG : Measurable G) (d : ℕ) :
    Measurable fun x => G (bgcAT^[d] x) :=
  hG.comp (bgcAT_iterate_measurable d)

theorem bgcs_integrable {G : UnitAddTorus (Fin 2) → ℂ} (hG : Measurable G) (hG1 : ∀ x, ‖G x‖ ≤ 1) :
    Integrable G := Integrable.of_bound hG.aestronglyMeasurable 1 (Filter.Eventually.of_forall hG1)

/-- Paper: `cllt:bgcompare`, proof, "Applying Lemma `a:readout-smoothing` to each [readout]
and telescoping": the sample mean of a product of `j` readouts at the points `A^{d_l} x_n`
against its Haar integral. -/
theorem bgcs_sample : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {j : ℕ} (F : Fin j → UnitAddTorus (Fin 2) → ℂ)
    (d : Fin j → ℕ) (B : ℝ) (K : ℕ) (η : ℝ) (S : Finset ℕ) (pts : ℕ → UnitAddTorus (Fin 2)),
    (∀ l, Measurable (F l)) → (∀ l x, ‖F l x‖ ≤ 1) → 1 ≤ B →
    (∀ l, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
      volume (Metric.thickening δ (bgcJump (F l))) ≤ ENNReal.ofReal (B * δ)) →
    S.Nonempty → 2 ≤ K → 0 ≤ η →
    (∀ k : Fin j → Fin 2 → ℤ, (∀ l i, |k l i| ≤ (K : ℤ)) → ∑ l, bgcAZ^[d l] (k l) ≠ 0 →
      ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, mFourier (k l) (bgcAT^[d l] (pts n))‖ ≤ η) →
    ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n)) -
        ∫ x, ∏ l, F l (bgcAT^[d l] x)‖ ≤
      j * C₀ * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) +
        (2 * (K : ℝ) + 1) ^ (2 * j) * η := by
  obtain ⟨C₁, hC₁, hsamp⟩ := bgct_readout_finite readoutSmoothing_holds (Fin 2)
  obtain ⟨C₂, hC₂, hhaar⟩ := readoutSmoothing_holds (Fin 2)
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro j F d B K η S pts hF hF1 hB hthick hS hK hη hfour
  set fK : Fin j → UnitAddTorus (Fin 2) → ℂ := fun l => fejerSmooth K (F l) with hfK
  set wt : ℕ → ℝ := fun _ => ((S.card : ℝ))⁻¹ with hwt_def
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hwt : ∀ n ∈ S, 0 ≤ wt n := fun n _ => inv_nonneg.mpr hcard.le
  have hwsum : ∑ n ∈ S, wt n = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hcard.ne'
  set Kr : ℝ := (K : ℝ) ^ (-(1 / 8 : ℝ)) with hKr
  -- single-coordinate Fourier bounds
  have hfour1 : ∀ (l : Fin j) (k : Fin 2 → ℤ), k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      ‖∑ n ∈ S, (wt n : ℂ) * mFourier k (bgcAT^[d l] (pts n))‖ ≤ η := by
    intro l k hk hkK
    have hb : ∀ l' i, |(Pi.single l k : Fin j → Fin 2 → ℤ) l' i| ≤ (K : ℤ) := by
      intro l' i
      by_cases h : l' = l
      · subst h; rw [Pi.single_eq_same]; exact hkK i
      · rw [Pi.single_eq_of_ne h]; simp
    have htot : ∑ l', bgcAZ^[d l'] ((Pi.single l k : Fin j → Fin 2 → ℤ) l') = bgcAZ^[d l] k := by
      rw [Finset.sum_eq_single l]
      · rw [Pi.single_eq_same]
      · intro l' _ h; rw [Pi.single_eq_of_ne h, bgcAZ_iterate_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    have hne : ∑ l', bgcAZ^[d l'] ((Pi.single l k : Fin j → Fin 2 → ℤ) l') ≠ 0 := by
      rw [htot]; intro h; exact hk (bgcAZ_iterate_eq_zero _ h)
    have := hfour _ hb hne
    convert this using 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.prod_eq_single l]
    · rw [Pi.single_eq_same]; simp [wt]
    · intro l' _ h; rw [Pi.single_eq_of_ne h, mFourier_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ l) h
  -- sample readouts
  have hSR : ∀ l : Fin j, (∑ n ∈ S, wt n * ‖F l (bgcAT^[d l] (pts n)) - fK l (bgcAT^[d l] (pts n))‖ ≤
        C₁ * (B * Kr + (K : ℝ) ^ 2 * η)) ∧ (∀ x, ‖fK l x‖ ≤ 1) ∧
      (∀ x, fK l x = ∑ k ∈ torusBox K,
        ((fejerWeight K k : ℂ) * mFourierCoeff (F l) k) * mFourier k x) ∧
      ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * mFourierCoeff (F l) k‖ ≤
        (2 * (K : ℝ) + 1) ^ 2 := by
    intro l
    have := hsamp (F l) B K η S wt (fun n => bgcAT^[d l] (pts n)) (hF l) (hF1 l) hB (hthick l)
      hwt hwsum.le hK (hfour1 l)
    simpa only [Fintype.card_fin] using this
  set c : Fin j → (Fin 2 → ℤ) → ℂ := fun l k => (fejerWeight K k : ℂ) * mFourierCoeff (F l) k
    with hc
  have hfK_cont : ∀ l, Continuous (fK l) := by
    intro l
    have e : fK l = fun x => ∑ k ∈ torusBox K, c l k * mFourier k x := funext (hSR l).2.2.1
    rw [e]
    exact continuous_finset_sum _ fun k _ => continuous_const.mul (mFourier k).continuous
  -- Haar readouts
  have hHR : ∀ l : Fin j, ∫ x, ‖F l (bgcAT^[d l] x) - fK l (bgcAT^[d l] x)‖ ≤ C₂ * (B * Kr) := by
    intro l
    have hmeas := bgcAT_iterate_measurable (d l)
    set ν := Measure.map (bgcAT^[d l]) (volume : Measure (UnitAddTorus (Fin 2)))
    have hν : ν Set.univ ≤ 1 := by
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, bgcs_volume_univ]
    have hfourH : ∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ x, mFourier k x ∂ν‖ ≤ 0 := by
      intro k hk _
      rw [integral_map hmeas.aemeasurable (mFourier k).continuous.aestronglyMeasurable,
        bgct_integral_mFourier_AT, if_neg hk, norm_zero]
    obtain ⟨h1, -⟩ := hhaar (F l) (bgcJump (F l)) B ν K 0 (hF l) (hF1 l) (bgcJump_closed _)
      (bgcJump_const _) hB (hthick l) hν hK hfourH
    have hdm : Measurable fun y => ‖F l y - fK l y‖ :=
      ((hF l).sub (hfK_cont l).measurable).norm
    have e : ∫ y, ‖F l y - fK l y‖ ∂ν = ∫ x, ‖F l (bgcAT^[d l] x) - fK l (bgcAT^[d l] x)‖ :=
      integral_map hmeas.aemeasurable hdm.aestronglyMeasurable
    rw [← e]
    simp only [Fintype.card_fin, mul_zero, add_zero] at h1
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
  -- step 1: sample telescoping
  have hstep1 : ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n)) -
      (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, fK l (bgcAT^[d l] (pts n))‖ ≤
      j * C₁ * (B * Kr + (K : ℝ) ^ 2 * η) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (S.card : ℝ)⁻¹ * ‖∑ n ∈ S, (∏ l, F l (bgcAT^[d l] (pts n)) -
          ∏ l, fK l (bgcAT^[d l] (pts n)))‖ ≤
        (S.card : ℝ)⁻¹ * ∑ n ∈ S, ∑ l, ‖F l (bgcAT^[d l] (pts n)) - fK l (bgcAT^[d l] (pts n))‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (inv_nonneg.mpr hcard.le)
          exact Finset.sum_le_sum fun n _ => bgcs_tele _ _ (fun l => hF1 l _)
            (fun l => (hSR l).2.1 _)
      _ = ∑ l, ∑ n ∈ S, wt n * ‖F l (bgcAT^[d l] (pts n)) - fK l (bgcAT^[d l] (pts n))‖ := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ _l : Fin j, C₁ * (B * Kr + (K : ℝ) ^ 2 * η) :=
          Finset.sum_le_sum fun l _ => (hSR l).1
      _ = j * C₁ * (B * Kr + (K : ℝ) ^ 2 * η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- step 3: Haar telescoping
  have hintF : Integrable fun x => ∏ l, F l (bgcAT^[d l] x) := by
    refine bgcs_integrable (Finset.measurable_prod _ fun l _ => bgcs_meas_comp (hF l) (d l))
      fun x => bgcs_norm_prod_le _ fun l => hF1 l _
  have hintK : Integrable fun x => ∏ l, fK l (bgcAT^[d l] x) := by
    refine bgcs_integrable (Finset.measurable_prod _ fun l _ =>
      bgcs_meas_comp (hfK_cont l).measurable (d l)) fun x => bgcs_norm_prod_le _ fun l =>
        (hSR l).2.1 _
  have hstep3 : ‖(∫ x, ∏ l, fK l (bgcAT^[d l] x)) - ∫ x, ∏ l, F l (bgcAT^[d l] x)‖ ≤
      j * C₂ * (B * Kr) := by
    rw [← integral_sub hintK hintF]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_l : ∀ l : Fin j, Integrable fun x => ‖F l (bgcAT^[d l] x) - fK l (bgcAT^[d l] x)‖ := by
      intro l
      refine Integrable.norm ?_
      exact (bgcs_integrable (bgcs_meas_comp (hF l) (d l)) fun x => hF1 l _).sub
        (bgcs_integrable (bgcs_meas_comp (hfK_cont l).measurable (d l)) fun x => (hSR l).2.1 _)
    calc ∫ x, ‖∏ l, fK l (bgcAT^[d l] x) - ∏ l, F l (bgcAT^[d l] x)‖ ≤
        ∫ x, ∑ l, ‖F l (bgcAT^[d l] x) - fK l (bgcAT^[d l] x)‖ := by
          refine integral_mono (hintK.sub hintF).norm (integrable_finset_sum _ fun l _ => hint_l l)
            fun x => ?_
          rw [norm_sub_rev]
          exact bgcs_tele _ _ (fun l => hF1 l _) (fun l => (hSR l).2.1 _)
      _ = ∑ l, ∫ x, ‖F l (bgcAT^[d l] x) - fK l (bgcAT^[d l] x)‖ :=
          integral_finset_sum _ fun l _ => hint_l l
      _ ≤ ∑ _l : Fin j, C₂ * (B * Kr) := Finset.sum_le_sum fun l _ => hHR l
      _ = j * C₂ * (B * Kr) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- step 2: the Fourier comparison
  set box : Finset (Fin j → Fin 2 → ℤ) := Fintype.piFinset fun _ => torusBox K with hbox
  have hexp : ∀ y : Fin j → UnitAddTorus (Fin 2), ∏ l, fK l (y l) =
      ∑ κ ∈ box, (∏ l, c l (κ l)) * ∏ l, mFourier (κ l) (y l) := by
    intro y
    simp_rw [(hSR _).2.2.1]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← Finset.prod_mul_distrib]
  have hQ : ∀ κ : Fin j → Fin 2 → ℤ, ∀ x, ∏ l, mFourier (κ l) (bgcAT^[d l] x) =
      mFourier (∑ l, bgcAZ^[d l] (κ l)) x := fun κ x => bgcs_prod_mFourier_AT d κ x
  have hsampK : (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, fK l (bgcAT^[d l] (pts n)) =
      ∑ κ ∈ box, (∏ l, c l (κ l)) *
        ((S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, mFourier (κ l) (bgcAT^[d l] (pts n))) := by
    simp_rw [hexp (fun l => bgcAT^[d l] (pts _))]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hintKexp : ∫ x, ∏ l, fK l (bgcAT^[d l] x) =
      ∑ κ ∈ box, (∏ l, c l (κ l)) * (if ∑ l, bgcAZ^[d l] (κ l) = 0 then 1 else 0) := by
    simp_rw [hexp (fun l => bgcAT^[d l] _), hQ]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun κ _ => ?_
      rw [integral_const_mul, bgct_integral_mFourier]
    · intro κ _
      exact (bgcs_integrable (mFourier _).continuous.measurable fun x =>
        ((mFourier _).norm_coe_le_norm x).trans (le_of_eq mFourier_norm)).const_mul _
  have hstep2 : ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, fK l (bgcAT^[d l] (pts n)) -
      ∫ x, ∏ l, fK l (bgcAT^[d l] x)‖ ≤ (2 * (K : ℝ) + 1) ^ (2 * j) * η := by
    rw [hsampK, hintKexp, ← Finset.sum_sub_distrib]
    have hterm : ∀ κ ∈ box, ‖(∏ l, c l (κ l)) *
        ((S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, mFourier (κ l) (bgcAT^[d l] (pts n))) -
        (∏ l, c l (κ l)) * (if ∑ l, bgcAZ^[d l] (κ l) = 0 then 1 else 0)‖ ≤
        (∏ l, ‖c l (κ l)‖) * η := by
      intro κ hκ
      rw [← mul_sub, norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun l _ => norm_nonneg _)
      by_cases h0 : ∑ l, bgcAZ^[d l] (κ l) = 0
      · rw [if_pos h0]
        have : (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, mFourier (κ l) (bgcAT^[d l] (pts n)) = 1 := by
          simp_rw [hQ, h0, mFourier_zero]
          simp only [ContinuousMap.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (by exact_mod_cast hcard.ne')
        rw [this, sub_self, norm_zero]; exact hη
      · rw [if_neg h0, sub_zero]
        refine hfour κ (fun l i => ?_) h0
        have hl := Fintype.mem_piFinset.mp hκ l
        simp only [torusBox, Fintype.mem_piFinset, Finset.mem_Icc] at hl
        exact abs_le.mpr (hl i)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hη
    have hps : ∑ κ ∈ box, ∏ l, ‖c l (κ l)‖ = ∏ l : Fin j, ∑ k ∈ torusBox K, ‖c l k‖ := by
      rw [hbox, Finset.prod_univ_sum]
    rw [hps]
    calc ∏ l : Fin j, ∑ k ∈ torusBox K, ‖c l k‖ ≤ ∏ _l : Fin j, (2 * (K : ℝ) + 1) ^ 2 :=
          Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun k _ => norm_nonneg _)
            fun l _ => (hSR l).2.2.2
      _ = (2 * (K : ℝ) + 1) ^ (2 * j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  -- combination
  have hKr0 : 0 ≤ Kr := by positivity
  have hB0 : 0 ≤ B := by linarith
  have hK2η : 0 ≤ (K : ℝ) ^ 2 * η := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  calc _ ≤ ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, F l (bgcAT^[d l] (pts n)) -
          (S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, fK l (bgcAT^[d l] (pts n))‖ +
        ‖(S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, fK l (bgcAT^[d l] (pts n)) -
          ∫ x, ∏ l, fK l (bgcAT^[d l] x)‖ +
        ‖(∫ x, ∏ l, fK l (bgcAT^[d l] x)) - ∫ x, ∏ l, F l (bgcAT^[d l] x)‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _
          ((S.card : ℂ)⁻¹ * ∑ n ∈ S, ∏ l, fK l (bgcAT^[d l] (pts n))) _).trans ?_
        rw [add_assoc]
        exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ j * C₁ * (B * Kr + (K : ℝ) ^ 2 * η) + (2 * (K : ℝ) + 1) ^ (2 * j) * η +
        j * C₂ * (B * Kr) := add_le_add (add_le_add hstep1 hstep2) hstep3
    _ ≤ j * (C₁ + C₂) * (B * Kr + (K : ℝ) ^ 2 * η) + (2 * (K : ℝ) + 1) ^ (2 * j) * η := by
        have : j * C₂ * (B * Kr) ≤ j * C₂ * (B * Kr + (K : ℝ) ^ 2 * η) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hj0 hC₂)
        nlinarith

end GelfondSarnak.LocalLaws
