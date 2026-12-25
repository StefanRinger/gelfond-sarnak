import GelfondSarnak.LocalLaws.OstSmallArcA
import GelfondSarnak.LocalLaws.ToolsCentralLarge

/-!
# (cllt:o-small), the central comparison

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "Use
Lemma `a:central-comparison` with `(X, Y, χ, a) = (Y(V), Y(U), e(jz(V)/d), ρ̂_X(j))`,
`Δ_l = O(exp(−c₄(log L)^4))`. Its unweighted even comparison is the same formula at `j = 0`;
`2r ≤ D` for large `L`. [...] The first error regime therefore applies, for any fixed central
width `A√(log L/L)` and `M = 6`."

* `ostSmp`: the uniform probability measure on a finite set of naturals;
* `ost_rhoHat_zero`: `ρ̂_X(0) = 1`;
* `ost_central_apply`: the conclusion of the central comparison
  (`centralComparisonConsequence_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- The uniform probability measure on a finite set of naturals. -/
def ostSmp (S : Finset ℕ) : Measure ℕ := ostPtMeasure S (fun _ => 1 / (S.card : ℝ)) id

theorem ost_smp_prob {S : Finset ℕ} (hS : 0 < S.card) : IsProbabilityMeasure (ostSmp S) := by
  constructor
  unfold ostSmp
  rw [ost_pt_univ S (fun _ _ => by positivity)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self (by exact_mod_cast hS.ne')]
  simp

theorem ost_smp_integrable {E : Type} [NormedAddCommGroup E] (S : Finset ℕ) (f : ℕ → E) :
    Integrable f (ostSmp S) := by
  unfold ostSmp ostPtMeasure
  exact integrable_finsetSum_measure.mpr fun n _ =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem ost_smp_integral_C (S : Finset ℕ) (f : ℕ → ℂ) :
    ∫ x, f x ∂(ostSmp S) = (∑ n ∈ S, f n) / (S.card : ℂ) := by
  unfold ostSmp
  rw [ost_integral_pt S (fun _ _ => by positivity), Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.real_smul]; push_cast; simp [div_eq_inv_mul]

theorem ost_smp_integral_R (S : Finset ℕ) (f : ℕ → ℝ) :
    ∫ x, f x ∂(ostSmp S) = (∑ n ∈ S, f n) / (S.card : ℝ) := by
  unfold ostSmp
  rw [ost_integral_pt S (fun _ _ => by positivity), Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul]; simp [div_eq_inv_mul]

theorem ost_prob_sum_eq (prime : Bool) (X : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hN : 0 < (ostSample prime X).card) :
    ∑ c ∈ range m, ostProb prime X (fun n => n % m = c) = 1 := by
  simp_rw [ost_prob_class]
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (by omega)))]
  exact div_self (by exact_mod_cast hN.ne')

/-- `ρ̂_X(0) = 1`. -/
theorem ost_rhoHat_zero (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ)
    (prime : Bool) (X : ℝ) (hN : 0 < (ostSample prime X).card) :
    ostRhoHat a A P b j₀ rS sS prime X 0 = 1 := by
  have := isProbabilityMeasure_volume_torus (ι := Fin 1)
  have hm : 1 ≤ ostB P * dAlpha a A := Nat.mul_pos (Nat.factorial_pos _) (cost_dAlpha_pos hb)
  rw [ost_rhoHat_eq hb]
  have h1 : ∀ c : ℕ, ∫ x, ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) 0 x = 1 := by
    intro c
    have : ∀ x, ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) 0 x = 1 := by
      intro x; unfold ostArcRd ostArcF eR; simp
    simp_rw [this]
    simp
  simp_rw [h1, mul_one]
  rw [← Complex.ofReal_sum, ost_prob_sum_eq prime X hm hN, Complex.ofReal_one]

/-- The eventual conditions on `L` for the central comparison. -/
theorem ost_central_eventually {Lcc cY CY C₁ : ℝ} (LY : ℕ) (hcY : 0 < cY) (hCY : 0 < CY)
    (hC₁ : 1 ≤ C₁) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → Lcc ≤ L ∧ LY ≤ L ∧ 1 ≤ centralOrder C₁ L ∧
      (centralOrder C₁ L : ℝ) ≤ cY * L ∧ 2 * centralOrder C₁ L ≤ ostDm L ∧ 1 ≤ CY * L := by
  set y₀ := max 1 (max C₁ (2 * (C₁ + 1) / cY))
  refine ⟨max (max ⌈Lcc⌉₊ LY) (max (⌈1 / CY⌉₊ + 1) (⌈Real.exp y₀⌉₊ + 3)), fun L hL => ?_⟩
  have hL1 : ⌈Lcc⌉₊ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : LY ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : ⌈1 / CY⌉₊ + 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL4 : ⌈Real.exp y₀⌉₊ + 3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLe : Real.exp y₀ ≤ L := by
    have := Nat.le_ceil (Real.exp y₀)
    have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
    linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  set y := Real.log L
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hyC : C₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hyc : 2 * (C₁ + 1) / cY ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  refine ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast hL1), hL2, ?_, ?_, ?_, ?_⟩
  · unfold centralOrder
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
  · show (⌈C₁ * y⌉₊ : ℝ) ≤ cY * L
    have hc := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C₁ * y by positivity)).le
    have hq := Real.quadratic_le_exp_of_nonneg (x := y) (by linarith)
    have hLy : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
    have h1 : (C₁ + 1) * 2 ≤ cY * y := by
      have := (div_le_iff₀ hcY).mp hyc; linarith
    have h2 : C₁ * y + 1 ≤ cY * (y ^ 2 / 2) := by nlinarith
    rw [hLy]
    have h3 : cY * (y ^ 2 / 2) ≤ cY * Real.exp y := by
      apply mul_le_mul_of_nonneg_left _ hcY.le; nlinarith
    linarith
  · show 2 * ⌈C₁ * y⌉₊ ≤ 2 * ⌈y ^ 2⌉₊
    have : ⌈C₁ * y⌉₊ ≤ ⌈y ^ 2⌉₊ := Nat.ceil_mono (by nlinarith)
    omega
  · have h := Nat.le_ceil (1 / CY)
    have h2 : ((⌈1 / CY⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈1 / CY⌉₊ ≤ L)
    have : 1 / CY ≤ L := h.trans h2
    rw [div_le_iff₀ hCY] at this
    linarith

/-- Paper: `cllt:o-llt`, proof, Paragraph "Completion of the local law": the central
comparison (`centralComparisonConsequence_holds`) for
`(X, Y, χ, a) = (Y(V), Y(U), e(jz(V)/d), ρ̂_X(j))`, `M = 6`. -/
theorem ost_central_apply (hb : Bounded a A) (hdens : DensityCondition a A)
    {P : Polynomial ℚ} (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {C₀ : ℝ} (hC₀ : 0 < C₀) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) {K : ℝ} (hK : 0 < K) :
    ∃ Acc X₀ : ℝ, 3 ≤ X₀ ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
      ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ j : ℕ, j < dAlpha a A →
      ∀ t : ℝ, |t| ≤ K * Real.sqrt (Real.log (ostCut a P.natDegree X) /
          (ostCut a P.natDegree X : ℝ)) →
        ‖ostMeanC prime X (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) *
            eR (t * ostYV a (ostCut a P.natDegree X) P b n)) -
          ostRhoHat a A P b j₀ rS sS prime X j *
            ((∑ v ∈ range (q a (ostCut a P.natDegree X)),
                eR (t * ostYU a (ostCut a P.natDegree X) v)) /
              (q a (ostCut a P.natDegree X) : ℂ))‖ ≤
          ‖ostMeanC prime X (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A)) -
              ostRhoHat a A P b j₀ rS sS prime X j‖ +
            Acc * |t| * (ostCut a P.natDegree X : ℝ) ^ (-(6 : ℝ)) := by
  obtain ⟨cY, CY, hcY, hCY, LY, hYmom⟩ := ost_YU_moment hb
  obtain ⟨C₁₀, hC₁₀⟩ := centralComparisonConsequence_holds K 6 CY 1 hK (by norm_num) hCY one_pos
  obtain ⟨Acc, Lcc, hcc⟩ := hC₁₀ (max C₁₀ 1) (le_max_left _ _)
  obtain ⟨Xm, hXm3, hmom⟩ := ost_moments_compare hb hdens hPint hP1 hlead hC₀ hRC
  obtain ⟨L₁, hL₁⟩ := ost_central_eventually (Lcc := Lcc) LY hcY hCY (le_max_right C₁₀ 1)
  obtain ⟨X₂, hX₂3, hX₂⟩ := ost_cut_large hb hP1 L₁
  refine ⟨Acc, max Xm X₂, le_trans hXm3 (le_max_left _ _), fun prime X hX b hbX j hj t ht => ?_⟩
  have hXXm : Xm ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans hXm3 hXXm
  have hLL := hX₂ X (le_trans (le_max_right _ _) hX)
  have hmomX := hmom prime X hXXm b hbX
  clear hmom
  generalize hLdef : ostCut a P.natDegree X = L at hLL hmomX ht ⊢
  obtain ⟨hLcc, hLY, hr1, hrc, hrD, hCYL⟩ := hL₁ L hLL
  set r := centralOrder (max C₁₀ 1) (L : ℝ) with hr
  have hNpos : 0 < (ostSample prime X).card := ostSample_card_pos prime (by linarith)
  have hQpos : 0 < (range (q a L)).card := by rw [Finset.card_range]; exact cost_q_pos hb L
  have hP := ost_smp_prob hNpos
  have hQ := ost_smp_prob hQpos
  have hd0 : 0 < dAlpha a A := cost_dAlpha_pos hb
  have hcardQ : ((range (q a L)).card : ℂ) = (q a L : ℂ) := by rw [Finset.card_range]
  have hcardQR : ((range (q a L)).card : ℝ) = (q a L : ℝ) := by rw [Finset.card_range]
  -- the hypotheses of the central comparison
  have hχ : ∀ n, ‖eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A)‖ ≤ 1 :=
    fun n => (ost_eR_norm _).le
  have hρ := ost_rhoHat_norm_le hb P b j₀ rS sS prime X j
  have hYm : (∫ v, |ostYU a L v| ^ (2 * r) ∂(ostSmp (range (q a L)))) ≤
      4 * (CY * L) ^ r * (r.factorial : ℝ) := by
    rw [ost_smp_integral_R, hcardQR]
    exact hYmom L hLY r hr1 hrc
  have hexp1 : ∀ i : ℕ, Real.exp (-(Real.log L ^ 3)) ≤ centralRegimeOne CY 1 L i := by
    intro i
    unfold centralRegimeOne
    have : (1 : ℝ) ≤ (CY * L) ^ i := one_le_pow₀ hCYL
    have h0 : 0 < Real.exp (-1 * Real.log L ^ 3) := Real.exp_pos _
    rw [show -(Real.log L ^ 3) = -1 * Real.log L ^ 3 by ring]
    nlinarith
  have hErr : CentralMomentErrors (ostSmp (ostSample prime X)) (ostSmp (range (q a L)))
      (fun n => ostYV a L P b n) (fun v => ostYU a L v)
      (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A))
      (ostRhoHat a A P b j₀ rS sS prime X j) r (centralRegimeOne CY 1 L) := by
    refine ⟨fun i hi1 hi2 => ?_, ?_⟩
    · rw [ost_smp_integral_C, ost_smp_integral_R, hcardQR]
      have h := hmomX i (by omega) j hj
      unfold ostMeanC at h
      refine le_trans (le_of_eq ?_) (h.trans (hexp1 i))
      congr 2
      push_cast
      rfl
    · rw [ost_smp_integral_R, ost_smp_integral_R, hcardQR]
      have h := hmomX (2 * r) hrD 0 hd0
      rw [ost_rhoHat_zero hb P b j₀ rS sS prime X hNpos] at h
      unfold ostMeanC at h
      refine le_trans (le_of_eq ?_) (h.trans (hexp1 (2 * r)))
      have e0 : ∀ n, eR (((0 : ℕ) : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) = 1 := by
        intro n; unfold eR; simp
      simp_rw [e0, one_mul]
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      push_cast
      ring
  have hres := hcc L hLcc ℕ ℕ (ostSmp (ostSample prime X)) (ostSmp (range (q a L)))
    (fun n => ostYV a L P b n) (fun v => ostYU a L v)
    (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A))
    (ostRhoHat a A P b j₀ rS sS prime X j)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable hχ hρ
    (ost_smp_integrable _ _) (ost_smp_integrable _ _) hYm (Or.inl hErr) t ht
  rw [ost_smp_integral_C, ost_smp_integral_C, ost_smp_integral_C, hcardQ] at hres
  simp only [← eR_eq_e] at hres
  unfold ostMeanC
  exact hres

end GelfondSarnak.LocalLaws
