import GelfondSarnak.LocalLaws.ToolsReadout

/-!
# Lemma `a:readout-smoothing`, end theorems

Paper, `appendices/tools.tex`, Lemma `a:readout-smoothing`:
`readoutSmoothing_holds : ReadoutSmoothingStatement` (with `δ = K^{−1/8}`; boundedly many
smaller `K` absorbed by the constant) and the telescoping addendum
`readoutProduct_holds : ReadoutProductStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus
open scoped BigOperators

attribute [local instance] isProbabilityMeasure_volume_circle isProbabilityMeasure_volume_torus

/-- Telescoping: `|∏a_i − ∏b_i| ≤ A^{|s|−1}∑|a_i − b_i|` for `|a_i|, |b_i| ≤ A`. -/
theorem norm_prod_sub_prod_le_pow {α : Type} [DecidableEq α] (s : Finset α) (a b : α → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ i ∈ s, ‖b i‖ ≤ A) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ A ^ (s.card - 1) * ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ A := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ A := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih ha' hb'
    have haj := ha j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
      Finset.card_insert_of_notMem hj, Nat.add_sub_cancel]
    have hprodb : ‖∏ i ∈ s, b i‖ ≤ A ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖b i‖ ≤ ∏ _i ∈ s, A :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => hb' i hi
        _ = A ^ s.card := Finset.prod_const A
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    have h1 : ‖a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)‖ ≤
        A ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
      rw [norm_mul]
      calc ‖a j‖ * ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖
          ≤ A * (A ^ (s.card - 1) * ∑ i ∈ s, ‖a i - b i‖) :=
            mul_le_mul haj ih' (norm_nonneg _) hA
        _ ≤ A ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
            rcases Nat.eq_zero_or_pos s.card with h0 | hpos
            · rw [Finset.card_eq_zero.1 h0]; simp
            · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
    have h2 : ‖(a j - b j) * ∏ i ∈ s, b i‖ ≤ A ^ s.card * ‖a j - b j‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hprodb (norm_nonneg _)
    calc ‖a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)‖ + ‖(a j - b j) * ∏ i ∈ s, b i‖ :=
          norm_add_le _ _
      _ ≤ A ^ s.card * ∑ i ∈ s, ‖a i - b i‖ + A ^ s.card * ‖a j - b j‖ := add_le_add h1 h2
      _ = A ^ s.card * (‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖) := by ring

/-- Paper: Lemma `a:readout-smoothing`, telescoping addendum. -/
theorem readoutProduct_holds : ReadoutProductStatement := by
  intro Ω _ ν _ α s f g A hA hfm hgm hfb hgb
  classical
  have hpt : ∀ ω, ‖∏ i ∈ s, f i ω - ∏ i ∈ s, g i ω‖ ≤
      A ^ (s.card - 1) * ∑ i ∈ s, ‖f i ω - g i ω‖ := fun ω =>
    norm_prod_sub_prod_le_pow s (fun i => f i ω) (fun i => g i ω) hA
      (fun i hi => hfb i hi ω) (fun i hi => hgb i hi ω)
  have hint : ∀ i ∈ s, Integrable (fun ω => ‖f i ω - g i ω‖) ν := by
    intro i hi
    refine Integrable.of_bound ((hfm i hi).sub (hgm i hi)).norm (2 * A)
      (ae_of_all _ fun ω => ?_)
    rw [norm_norm]
    calc ‖f i ω - g i ω‖ ≤ ‖f i ω‖ + ‖g i ω‖ := norm_sub_le _ _
      _ ≤ A + A := add_le_add (hfb i hi ω) (hgb i hi ω)
      _ = 2 * A := by ring
  calc ∫ ω, ‖∏ i ∈ s, f i ω - ∏ i ∈ s, g i ω‖ ∂ν
      ≤ ∫ ω, A ^ (s.card - 1) * ∑ i ∈ s, ‖f i ω - g i ω‖ ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _)
          ((integrable_finsetSum _ hint).const_mul _) (ae_of_all _ hpt)
    _ = A ^ (s.card - 1) * ∑ i ∈ s, ∫ ω, ‖f i ω - g i ω‖ ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ hint]

/-- Paper: Lemma `a:readout-smoothing` ("One boundary estimate for bounded readouts"). -/
theorem readoutSmoothing_holds : ReadoutSmoothingStatement := by
  intro ι _ _ _
  set d : ℕ := Fintype.card ι with hd_def
  have hd : 1 ≤ d := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set S₀ : ℝ := max 16 (d : ℝ) with hS₀
  have hS₀16 : (16 : ℝ) ≤ S₀ := le_max_left _ _
  have hS₀d : (d : ℝ) ≤ S₀ := le_max_right _ _
  set C : ℝ := max (16 + d + 9 * 3 ^ d) (4 * S₀) with hC
  refine ⟨C, by positivity, ?_⟩
  intro f Γ B ν K η hfm hfb _ hconst hB hvol hν1 hK hν
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν1 ENNReal.one_lt_top⟩
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hfa : AEStronglyMeasurable f volume := hfm.aestronglyMeasurable
  -- `η ≥ 0`
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  have hη : 0 ≤ η := by
    refine le_trans (norm_nonneg _) (hν (Pi.single i₀ 1) ?_ ?_)
    · intro h; have := congrFun h i₀; simp at this
    · intro i
      by_cases hi : i = i₀
      · subst hi; simp; omega
      · simp [hi]
  refine ⟨?_, fun x => norm_fejerSmooth_le hK1 hfb x, fejerSmooth_expand hK1 hfa hfb,
    coeffMass_fejerSmooth_le hfb⟩
  -- integrability and the crude bound
  have hfKc := continuous_fejerSmooth (K := K) hK1 hfa hfb
  have hdm : Measurable fun x => ‖f x - fejerSmooth K f x‖ :=
    (hfm.sub hfKc.measurable).norm
  have hdint : Integrable (fun x => ‖f x - fejerSmooth K f x‖) ν := by
    refine Integrable.of_bound hdm.aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
    rw [norm_norm]
    calc ‖f x - fejerSmooth K f x‖ ≤ ‖f x‖ + ‖fejerSmooth K f x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hfb x) (norm_fejerSmooth_le hK1 hfb x)
      _ = 2 := by norm_num
  have hfint : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hfb)
  have hfKint : Integrable (fejerSmooth K f) ν :=
    Integrable.of_bound hfKc.aestronglyMeasurable 1
      (ae_of_all _ fun x => norm_fejerSmooth_le hK1 hfb x)
  have hν1' : (ν Set.univ).toReal ≤ 1 := by
    calc (ν Set.univ).toReal ≤ (1 : ENNReal).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top hν1
      _ = 1 := ENNReal.toReal_one
  have hν0' : 0 ≤ (ν Set.univ).toReal := ENNReal.toReal_nonneg
  -- the second term through the first
  have hterm2 : ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ ≤
      (∫ x, ‖f x - fejerSmooth K f x‖ ∂ν) + (2 * (K : ℝ) + 1) ^ d * η := by
    have h1 : ‖(∫ x, f x ∂ν) - ∫ x, fejerSmooth K f x ∂ν‖ ≤
        ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν := by
      rw [← integral_sub hfint hfKint]; exact norm_integral_le_integral_norm _
    have h2 := norm_integral_fejerSmooth_sub_le hK1 hfa hfb ν hη hν
    rw [mFourierCoeff_zero_eq] at h2
    calc ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖
        ≤ ‖(∫ x, f x ∂ν) - ∫ x, fejerSmooth K f x ∂ν‖ +
          ‖(∫ x, fejerSmooth K f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1 h2
  have hT1le2 : ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν ≤ 2 := by
    calc ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν ≤ ∫ _x, (2 : ℝ) ∂ν :=
          integral_mono hdint (integrable_const 2) fun x =>
            (norm_sub_le _ _).trans (by linarith [hfb x, norm_fejerSmooth_le hK1 hfb x])
      _ = 2 * (ν Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ 2 := by linarith
  -- `K^{−1/8} = s^{−1}` with `s^8 = K`
  set s : ℝ := (K : ℝ) ^ ((1 : ℝ) / 8) with hs_def
  have hs0 : 0 < s := Real.rpow_pos_of_pos hK0 _
  have hs8 : s ^ 8 = (K : ℝ) := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow hK1' (by norm_num)
  have hKs : (K : ℝ) ^ (-(1 / 8 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hK0.le]
  rw [hKs]
  have hBs : 0 ≤ B * s⁻¹ := by positivity
  have hKd : 0 ≤ (K : ℝ) ^ d * η := by positivity
  have hCpos : 0 ≤ C := by positivity
  by_cases hsS : S₀ ≤ s
  · -- large `K`
    set δ : ℝ := s⁻¹ with hδ_def
    have hδ : 0 < δ := inv_pos.2 hs0
    have hs16 : 16 ≤ s := le_trans hS₀16 hsS
    have hsd : (d : ℝ) ≤ s := le_trans hS₀d hsS
    have hKδ2 : (K : ℝ) * δ ^ 2 = s ^ 6 := by
      rw [← hs8, hδ_def]; field_simp
    have hs6 : s ≤ s ^ 6 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
    have hKδ : (d : ℝ) / (4 * K * δ ^ 2) ≤ 1 / 2 := by
      rw [show (4 : ℝ) * K * δ ^ 2 = 4 * (K * δ ^ 2) by ring, hKδ2, div_le_iff₀ (by positivity)]
      nlinarith
    have h2δ : 2 * δ ≤ 1 / 8 := by
      rw [hδ_def]
      calc 2 * s⁻¹ ≤ 2 * 16⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact inv_anti₀ (by norm_num) hs16
        _ = 1 / 8 := by norm_num
    -- the mass of `Γ_δ`
    have hmass := measure_thickening_le hK1 hδ hKδ ν hν1 hη hν (Γ := Γ)
    have hvol2 : (volume (Metric.thickening (2 * δ) Γ)).toReal ≤ B * (2 * δ) := by
      have h := hvol (2 * δ) (by positivity) h2δ
      calc (volume (Metric.thickening (2 * δ) Γ)).toReal ≤
            (ENNReal.ofReal (B * (2 * δ))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        _ = B * (2 * δ) := ENNReal.toReal_ofReal (by positivity)
    set W : ℝ := (2 * (K : ℝ) + 1) ^ d * η with hW
    have hW0 : 0 ≤ W := by positivity
    have hmassδ : (ν (Metric.thickening δ Γ)).toReal ≤ 2 * (B * (2 * δ) + W) := by
      linarith
    -- the first term
    have hpt : ∀ x, ‖f x - fejerSmooth K f x‖ ≤
        2 * (Metric.thickening δ Γ).indicator 1 x + 2 * ((d : ℝ) / (4 * K * δ ^ 2)) := by
      intro x
      have hq : 0 ≤ (d : ℝ) / (4 * K * δ ^ 2) := by positivity
      by_cases hx : x ∈ Metric.thickening δ Γ
      · rw [Set.indicator_of_mem hx]
        simp only [Pi.one_apply, mul_one]
        have : ‖f x - fejerSmooth K f x‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hfb x, norm_fejerSmooth_le hK1 hfb x])
        linarith
      · rw [Set.indicator_of_notMem hx, mul_zero, zero_add]
        exact norm_sub_fejerSmooth_le_of_not_mem hK1 hfa hfb hconst hδ hx
    have hmeasT : MeasurableSet (Metric.thickening δ Γ) := Metric.isOpen_thickening.measurableSet
    have hT1 : ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν ≤
        2 * (ν (Metric.thickening δ Γ)).toReal + 2 * ((d : ℝ) / (4 * K * δ ^ 2)) := by
      have hint2 : Integrable (fun x => 2 * (Metric.thickening δ Γ).indicator 1 x +
          2 * ((d : ℝ) / (4 * K * δ ^ 2))) ν :=
        (((integrable_const (1 : ℝ)).indicator hmeasT).const_mul 2).add (integrable_const _)
      calc ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν
          ≤ ∫ x, (2 * (Metric.thickening δ Γ).indicator 1 x +
              2 * ((d : ℝ) / (4 * K * δ ^ 2))) ∂ν := integral_mono hdint hint2 hpt
        _ = 2 * (ν (Metric.thickening δ Γ)).toReal +
              2 * ((d : ℝ) / (4 * K * δ ^ 2)) * (ν Set.univ).toReal := by
            have hi1 : Integrable (fun x => 2 * (Metric.thickening δ Γ).indicator
                (1 : UnitAddTorus ι → ℝ) x) ν :=
              ((integrable_const (1 : ℝ)).indicator hmeasT).const_mul 2
            rw [integral_add hi1 (integrable_const _), integral_const_mul,
              integral_indicator_one hmeasT, integral_const, Measure.real, Measure.real,
              smul_eq_mul, mul_comm ((ν Set.univ).toReal)]
        _ ≤ _ := by
            have : 0 ≤ 2 * ((d : ℝ) / (4 * K * δ ^ 2)) := by positivity
            nlinarith
    -- assemble
    have hdδ : 4 * ((d : ℝ) / (4 * K * δ ^ 2)) ≤ d * δ := by
      rw [show (4 : ℝ) * K * δ ^ 2 = 4 * (K * δ ^ 2) by ring, hKδ2, hδ_def]
      have h : 4 * ((d : ℝ) / (4 * s ^ 6)) = (d : ℝ) / s ^ 6 := by
        field_simp
      rw [h, div_le_iff₀ (by positivity)]
      have : (d : ℝ) * s⁻¹ * s ^ 6 = d * s ^ 5 := by field_simp
      rw [this]
      have hs5 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
      nlinarith
    have hW3 : W ≤ 3 ^ d * ((K : ℝ) ^ d * η) := by
      rw [hW, ← mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_right _ hη
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have htotal : (∫ x, ‖f x - fejerSmooth K f x‖ ∂ν) +
        ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ ≤
        (16 + d) * (B * δ) + 9 * W := by
      have hdB : (d : ℝ) * δ ≤ d * (B * δ) := by
        have : δ ≤ B * δ := le_mul_of_one_le_left hδ.le hB
        exact mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have e1 : (16 + d + 9 * 3 ^ d) * (B * δ + (K : ℝ) ^ d * η) =
        (16 + d) * (B * δ) + 9 * (3 ^ d * ((K : ℝ) ^ d * η)) +
          ((16 + d) * ((K : ℝ) ^ d * η) + 9 * 3 ^ d * (B * δ)) := by ring
    have e2 : 0 ≤ (16 + d) * ((K : ℝ) ^ d * η) + 9 * 3 ^ d * (B * δ) := by positivity
    calc (∫ x, ‖f x - fejerSmooth K f x‖ ∂ν) +
          ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖
        ≤ (16 + d) * (B * δ) + 9 * W := htotal
      _ ≤ (16 + d + 9 * 3 ^ d) * (B * δ + (K : ℝ) ^ d * η) := by
          rw [e1]; linarith [hW3]
      _ ≤ C * (B * δ + (K : ℝ) ^ d * η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- small `K`: the left side is at most `4`
    have hsS' : s < S₀ := lt_of_not_ge hsS
    have hleft : (∫ x, ‖f x - fejerSmooth K f x‖ ∂ν) +
        ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ ≤ 4 := by
      have h1 : ‖∫ x, f x ∂ν‖ ≤ 1 := by
        calc ‖∫ x, f x ∂ν‖ ≤ ∫ _x, (1 : ℝ) ∂ν :=
              norm_integral_le_of_norm_le (integrable_const 1) (ae_of_all _ hfb)
          _ = (ν Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_one]
          _ ≤ 1 := hν1'
      have h2 : ‖∫ x, f x‖ ≤ 1 := by
        calc ‖∫ x, f x‖ ≤ ∫ _x : UnitAddTorus ι, (1 : ℝ) :=
              norm_integral_le_of_norm_le (integrable_const 1) (ae_of_all _ hfb)
          _ = 1 := by simp
      have h3 : ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ ≤ 2 := by
        calc ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖
            ≤ ‖∫ x, f x ∂ν‖ + ‖((ν Set.univ).toReal : ℂ) * ∫ x, f x‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              apply add_le_add h1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0']
              nlinarith [norm_nonneg (∫ x, f x)]
          _ = 2 := by norm_num
      linarith
    have hsinv : S₀⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hsS'.le
    have hS₀pos : 0 < S₀ := by linarith
    calc (∫ x, ‖f x - fejerSmooth K f x‖ ∂ν) +
          ‖(∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x‖
        ≤ 4 := hleft
      _ = 4 * S₀ * S₀⁻¹ := by field_simp
      _ ≤ 4 * S₀ * (B * s⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc S₀⁻¹ ≤ s⁻¹ := hsinv
            _ ≤ B * s⁻¹ := le_mul_of_one_le_left (by positivity) hB
      _ ≤ C * (B * s⁻¹ + (K : ℝ) ^ d * η) := by
          apply mul_le_mul (le_max_right _ _) (by linarith) hBs hCpos

end GelfondSarnak.LocalLaws
