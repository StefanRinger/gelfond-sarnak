import GelfondSarnak.LocalLaws.MixedMomentsB

/-!
# Mixed laws: the deterministic moment comparison

Paper, Lemma `cllt:jointmom`, proof: "Replacing `μ_z` by `m_h` and using smoothed digits
costs at most `(C_q √L)^t t(Δ + O(e^{-2w}))` in the normalized moment, by expansion into at most
`(C_q L)^t` tuples and telescoping in each. For the smoothed products the zero modes agree
exactly when the model is multiplied by `R_b(X)`. The modes with `|S| ≥ e^{-L+w/2}` satisfy
`|S| ≤ e^{-w/2}` [...] For all other nonzero modes bound the arithmetic mean by one".

`mixed_compare` is this argument with the inputs as hypotheses: sup bounds `A`, the mean
replacement errors `ε_X`, `ε₀`, the far-mode bound `η_A`, and the zero-mode criterion. Its
right-hand side is `tA^{t-1}(ε_X + ε₀) + η_A (∑|γ|)^t + (near weight)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-! ### The model mean: linearity and bounds -/

theorem mixedE0_integrable (q J : ℕ) (F : ℝ → ℕ → ℂ)
    (hF : ∀ V, IntegrableOn (fun s => F s V) (Set.Ico (0 : ℝ) 1)) :
    IntegrableOn (fun s => ((q : ℂ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), F s V) (Set.Ico (0 : ℝ) 1) :=
  (integrable_finsetSum _ fun V _ => hF V).const_mul _

theorem mixedE0_sub (q J : ℕ) (F G : ℝ → ℕ → ℂ)
    (hF : ∀ V, IntegrableOn (fun s => F s V) (Set.Ico (0 : ℝ) 1))
    (hG : ∀ V, IntegrableOn (fun s => G s V) (Set.Ico (0 : ℝ) 1)) :
    mixedE0 q J F - mixedE0 q J G = mixedE0 q J (fun s V => F s V - G s V) := by
  unfold mixedE0
  rw [← integral_sub (mixedE0_integrable q J F hF) (mixedE0_integrable q J G hG)]
  congr 1; funext s
  rw [← mul_sub, ← Finset.sum_sub_distrib]

theorem mixedE0_norm_le (q J : ℕ) (H : ℝ → ℕ → ℂ)
    (hH : ∀ V, IntegrableOn (fun s => ‖H s V‖) (Set.Ico (0 : ℝ) 1)) :
    ‖mixedE0 q J H‖ ≤
      ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), ‖H s V‖ := by
  unfold mixedE0
  refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun V _ => hH V).const_mul _)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem mixedE0R_mono (q J : ℕ) (G₁ G₂ : ℝ → ℕ → ℝ)
    (h₁ : ∀ V, IntegrableOn (fun s => G₁ s V) (Set.Ico (0 : ℝ) 1))
    (h₂ : ∀ V, IntegrableOn (fun s => G₂ s V) (Set.Ico (0 : ℝ) 1)) (hle : ∀ s V, G₁ s V ≤ G₂ s V) :
    ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), G₁ s V ≤
      ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), G₂ s V := by
  refine setIntegral_mono ((integrable_finsetSum _ fun V _ => h₁ V).const_mul _)
    ((integrable_finsetSum _ fun V _ => h₂ V).const_mul _) fun s => ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun V _ => hle s V) (by positivity)

theorem mixedE0R_const_mul (q J : ℕ) (c : ℝ) (G : ℝ → ℕ → ℝ) :
    ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), c * G s V =
      c * ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), G s V := by
  rw [← integral_const_mul]
  congr 1; funext s
  rw [← Finset.mul_sum]; ring

theorem mixedTrig0_continuous (q : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (V : ℕ) :
    Continuous fun s => mixedTrig0 q T γ s V := by
  unfold mixedTrig0
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul (mixed_eR_continuous_affine _ _ V)

/-! ### The real expansion -/

theorem mixed_pow_sum_expand_real {α : Type} (T : Finset α) (g : α → ℝ) (t : ℕ) :
    (∑ x ∈ T, g x) ^ t = ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), ∏ i, g (l i) := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]

/-- The arithmetic expansion of the `t`-th power of the smoothed sum. -/
theorem mixedTrig_pow (q : ℕ) (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (t v : ℕ) :
    mixedTrig q T γ v ^ t = ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), (∏ i, γ (l i)) *
      eR ((v : ℝ) * ∑ i, MixedMode.freq q (mixedIdxMode (l i))) := by
  unfold mixedTrig
  rw [mixed_pow_sum_expand]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib, ← mixed_eR_sum, Finset.mul_sum]

/-! ### The comparison -/

open Classical in
/-- Paper, Lemma `cllt:jointmom`, the deterministic core. -/
theorem mixed_compare (q J : ℕ) (hq : 1 ≤ q) (b : Bool) (X : ℝ) (hX : 2 ≤ X)
    (ι : ℕ → ℝ) (hι0 : ∀ n, 0 ≤ ι n) (hι1 : ∀ n, ι n ≤ 1) (v : ℕ → ℕ)
    (T : Finset MixedIdx) (γ : MixedIdx → ℂ) (Zr : ℕ → ℂ) (Z0r : ℝ → ℕ → ℂ)
    (hZ0m : ∀ V, AEStronglyMeasurable (fun s => Z0r s V) volume)
    (A : ℝ) (hA : 0 ≤ A) (hZ : ∀ n, ‖Zr n‖ ≤ A) (hZ' : ∀ n, ‖mixedTrig q T γ (v n)‖ ≤ A)
    (hZ0 : ∀ s V, ‖Z0r s V‖ ≤ A) (hZ0' : ∀ s V, ‖mixedTrig0 q T γ s V‖ ≤ A)
    (εX ε₀ ηA thr : ℝ) (hηA : 0 ≤ ηA)
    (hεX : ∫ n, ‖Zr n - mixedTrig q T γ (v n)‖ ∂(mixedSampleMeasure b X) ≤ εX)
    (hε₀ : ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ *
        ∑ V ∈ range (q ^ J), ‖Z0r s V - mixedTrig0 q T γ s V‖ ≤ ε₀)
    (hT : ∀ x ∈ T, ∃ z : ℤ, ((q : ℝ) ^ J) * mixedIdxTheta q x = z) (t : ℕ)
    (hcrit : ∀ l ∈ Fintype.piFinset (fun _ : Fin t => T),
      ((∑ i, mixedIdxU (l i)) = 0 ∧ ∃ z : ℤ, (∑ i, mixedIdxTheta q (l i)) = z) ↔
        ∑ i, MixedMode.freq q (mixedIdxMode (l i)) = 0)
    (hfar : ∀ l ∈ Fintype.piFinset (fun _ : Fin t => T),
      ∑ i, MixedMode.freq q (mixedIdxMode (l i)) ≠ 0 →
      thr ≤ |∑ i, MixedMode.freq q (mixedIdxMode (l i))| →
        ‖∫ n, (ι n : ℂ) * eR ((v n : ℝ) * ∑ i, MixedMode.freq q (mixedIdxMode (l i)))
          ∂(mixedSampleMeasure b X)‖ ≤ ηA) :
    ‖∫ n, (ι n : ℂ) * Zr n ^ t ∂(mixedSampleMeasure b X) -
        ((∫ n, ι n ∂(mixedSampleMeasure b X) : ℝ) : ℂ) * mixedE0 q J (fun s V => Z0r s V ^ t)‖ ≤
      t * A ^ (t - 1) * (εX + ε₀) + ηA * (∑ x ∈ T, ‖γ x‖) ^ t +
        ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T),
          (if 0 < |∑ i, MixedMode.freq q (mixedIdxMode (l i))| ∧
              |∑ i, MixedMode.freq q (mixedIdxMode (l i))| < thr
            then ∏ i, ‖γ (l i)‖ else 0) := by
  haveI := mixedSampleMeasure_isProbabilityMeasure b hX
  set μ := mixedSampleMeasure b X
  set R : ℝ := ∫ n, ι n ∂μ
  have hR0 : 0 ≤ R := integral_nonneg hι0
  have hR1 : R ≤ 1 := by
    calc R ≤ ∫ _n, (1 : ℝ) ∂μ := integral_mono (mixed_integrable_sampleMeasure b X _)
          (mixed_integrable_sampleMeasure b X _) hι1
      _ = 1 := by simp
  set S : (Fin t → MixedIdx) → ℝ := fun l => ∑ i, MixedMode.freq q (mixedIdxMode (l i))
  set P := Fintype.piFinset (fun _ : Fin t => T)
  -- integrability in the model
  have hint0 : ∀ V, IntegrableOn (fun s => Z0r s V ^ t) (Set.Ico (0 : ℝ) 1) := fun V =>
    mixed_integrableOn_Ico ((hZ0m V).pow t) (C := A ^ t) fun s => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hZ0 s V) t
  have hint0' : ∀ V, IntegrableOn (fun s => mixedTrig0 q T γ s V ^ t) (Set.Ico (0 : ℝ) 1) :=
    fun V => mixed_integrableOn_Ico ((mixedTrig0_continuous q T γ V).pow t).aestronglyMeasurable
      (C := A ^ t) fun s => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hZ0' s V) t
  have hintd : ∀ V, IntegrableOn (fun s => ‖Z0r s V - mixedTrig0 q T γ s V‖)
      (Set.Ico (0 : ℝ) 1) := fun V =>
    mixed_integrableOn_Ico (((hZ0m V).sub
      (mixedTrig0_continuous q T γ V).aestronglyMeasurable).norm) (C := 2 * A) fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hZ0 s V, hZ0' s V])
  -- (1) the arithmetic replacement
  have h1 : ‖∫ n, (ι n : ℂ) * Zr n ^ t ∂μ - ∫ n, (ι n : ℂ) * mixedTrig q T γ (v n) ^ t ∂μ‖ ≤
      t * A ^ (t - 1) * εX := by
    rw [← integral_sub (mixed_integrable_sampleMeasure b X _)
      (mixed_integrable_sampleMeasure b X _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ n, ‖(ι n : ℂ) * Zr n ^ t - (ι n : ℂ) * mixedTrig q T γ (v n) ^ t‖ ∂μ
        ≤ ∫ n, t * A ^ (t - 1) * ‖Zr n - mixedTrig q T γ (v n)‖ ∂μ := by
          refine integral_mono (mixed_integrable_sampleMeasure b X _)
            (mixed_integrable_sampleMeasure b X _) fun n => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hι0 n)]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hι1 n)).trans ?_
          exact mixed_pow_sub_pow_le _ _ hA (hZ n) (hZ' n) t
      _ = t * A ^ (t - 1) * ∫ n, ‖Zr n - mixedTrig q T γ (v n)‖ ∂μ := integral_const_mul _ _
      _ ≤ t * A ^ (t - 1) * εX := mul_le_mul_of_nonneg_left hεX (by positivity)
  -- (2) the model replacement
  have h2 : ‖mixedE0 q J (fun s V => mixedTrig0 q T γ s V ^ t) -
      mixedE0 q J (fun s V => Z0r s V ^ t)‖ ≤ t * A ^ (t - 1) * ε₀ := by
    rw [mixedE0_sub q J _ _ hint0' hint0]
    refine (mixedE0_norm_le q J _ fun V =>
      (hint0' V).sub (hint0 V) |>.norm).trans ?_
    refine (mixedE0R_mono q J _ (fun s V => t * A ^ (t - 1) * ‖Z0r s V - mixedTrig0 q T γ s V‖)
      (fun V => ((hint0' V).sub (hint0 V)).norm) (fun V => (hintd V).const_mul _)
      fun s V => ?_).trans ?_
    · show ‖mixedTrig0 q T γ s V ^ t - Z0r s V ^ t‖ ≤
        t * A ^ (t - 1) * ‖Z0r s V - mixedTrig0 q T γ s V‖
      rw [norm_sub_rev]
      exact mixed_pow_sub_pow_le _ _ hA (hZ0 s V) (hZ0' s V) t
    · refine (le_of_eq (mixedE0R_const_mul q J _
        (fun s V => ‖Z0r s V - mixedTrig0 q T γ s V‖))).trans ?_
      exact mul_le_mul_of_nonneg_left hε₀ (by positivity)
  -- (3) the expansion
  have hexpX : ∫ n, (ι n : ℂ) * mixedTrig q T γ (v n) ^ t ∂μ =
      ∑ l ∈ P, (∏ i, γ (l i)) * ∫ n, (ι n : ℂ) * eR ((v n : ℝ) * S l) ∂μ := by
    have hpt : ∀ n, (ι n : ℂ) * mixedTrig q T γ (v n) ^ t =
        ∑ l ∈ P, (ι n : ℂ) * ((∏ i, γ (l i)) * eR ((v n : ℝ) * S l)) := fun n => by
      rw [mixedTrig_pow, Finset.mul_sum]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun l _ => mixed_integrable_sampleMeasure b X _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_const_mul]
    congr 1; funext n; ring
  have hexp0 := mixedE0_trig_pow q J hq T γ hT t
  have h3 : ‖∫ n, (ι n : ℂ) * mixedTrig q T γ (v n) ^ t ∂μ -
      (R : ℂ) * mixedE0 q J (fun s V => mixedTrig0 q T γ s V ^ t)‖ ≤
      ηA * (∑ x ∈ T, ‖γ x‖) ^ t +
        ∑ l ∈ P, (if 0 < |S l| ∧ |S l| < thr then ∏ i, ‖γ (l i)‖ else 0) := by
    rw [hexpX, hexp0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [mixed_pow_sum_expand_real, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have hγ : ‖∏ i, γ (l i)‖ = ∏ i, ‖γ (l i)‖ := by rw [norm_prod]
    have hγ0 : 0 ≤ ∏ i, ‖γ (l i)‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
    by_cases hS : S l = 0
    · have : ∫ n, (ι n : ℂ) * eR ((v n : ℝ) * S l) ∂μ = (R : ℂ) := by
        simp only [hS, mul_zero, mixed_eR_zero, mul_one]
        exact integral_ofReal
      rw [if_pos ((hcrit l hl).2 hS), this, mul_one, mul_comm (R : ℂ), sub_self,
        norm_zero]
      have : ¬ (0 < |S l| ∧ |S l| < thr) := by rw [hS, abs_zero]; exact fun h => lt_irrefl _ h.1
      rw [if_neg this]
      positivity
    · rw [if_neg (fun h => hS ((hcrit l hl).1 h)), mul_zero, mul_zero, sub_zero, norm_mul, hγ]
      by_cases hthr : thr ≤ |S l|
      · have hnear : ¬ (0 < |S l| ∧ |S l| < thr) := fun h => absurd h.2 (not_lt.2 hthr)
        rw [if_neg hnear, add_zero, mul_comm ηA]
        exact mul_le_mul_of_nonneg_left (hfar l hl hS hthr) hγ0
      · have hnear : 0 < |S l| ∧ |S l| < thr := ⟨abs_pos.2 hS, lt_of_not_ge hthr⟩
        rw [if_pos hnear]
        have hb : ‖∫ n, (ι n : ℂ) * eR ((v n : ℝ) * S l) ∂μ‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ n, ‖(ι n : ℂ) * eR ((v n : ℝ) * S l)‖ ∂μ ≤ ∫ _n, (1 : ℝ) ∂μ := by
                refine integral_mono (mixed_integrable_sampleMeasure b X _)
                  (mixed_integrable_sampleMeasure b X _) fun n => ?_
                rw [norm_mul, ost_eR_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hι0 n)]
                exact hι1 n
            _ = 1 := by simp
        have := mul_le_mul_of_nonneg_left hb hγ0
        nlinarith [mul_nonneg hηA hγ0]
  -- assemble
  have hsplit : ∫ n, (ι n : ℂ) * Zr n ^ t ∂μ - (R : ℂ) * mixedE0 q J (fun s V => Z0r s V ^ t) =
      (∫ n, (ι n : ℂ) * Zr n ^ t ∂μ - ∫ n, (ι n : ℂ) * mixedTrig q T γ (v n) ^ t ∂μ) +
        (∫ n, (ι n : ℂ) * mixedTrig q T γ (v n) ^ t ∂μ -
          (R : ℂ) * mixedE0 q J (fun s V => mixedTrig0 q T γ s V ^ t)) +
        (R : ℂ) * (mixedE0 q J (fun s V => mixedTrig0 q T γ s V ^ t) -
          mixedE0 q J (fun s V => Z0r s V ^ t)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
  have h2' : R * ‖mixedE0 q J (fun s V => mixedTrig0 q T γ s V ^ t) -
      mixedE0 q J (fun s V => Z0r s V ^ t)‖ ≤ t * A ^ (t - 1) * ε₀ :=
    (mul_le_of_le_one_left (norm_nonneg _) hR1).trans h2
  have : t * A ^ (t - 1) * (εX + ε₀) = t * A ^ (t - 1) * εX + t * A ^ (t - 1) * ε₀ := by ring
  linarith

end GelfondSarnak.LocalLaws
