import GelfondSarnak.LocalLaws.RankPlltAsymp
import GelfondSarnak.LocalLaws.RankPlltMomentStatement
import GelfondSarnak.LocalLaws.ToolsCentralLarge
import GelfondSarnak.LocalLimit.NearZero

/-!
# The central characteristic function (common local inversion, first half)

Paper, Section "The common local inversion": from the moment comparison (cllt:pmom), the
central comparison `a:central-comparison` (first error regime, `M = 10`) and (cllt:pmgf),
`E_X e((l/D + x)z(v)) = E_Xχ(v) e(μ_+Lx) exp(−2π²σ_+²Lx²) + O(w|x|)` for `|x| ≤ T`
(`pllt_central_core`).

The moment comparison is the hypothesis `PlltMomentHyp` (it is (cllt:pmom), proved as
`plltMomentInput_holds` in `RankMomStage2`); the score is compared with the inner sum by
`|z(v) − Y₁(v) − μ_+L| ≤ C_Rw`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory

/-! ### Elementary facts -/

theorem digitAt_le_floor {β : ℝ} (hβ : 1 < β) (x : ℝ) (i : ℕ) : digitAt β x i ≤ ⌊β⌋₊ := by
  unfold digitAt
  set y := x / β ^ (max i (topPlace β x) + 1)
  have hy1 : y < 1 := by
    have hp : 0 < β ^ (max i (topPlace β x) + 1) := pow_pos (by linarith) _
    rw [div_lt_one hp]
    exact (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega))
  have hit : ∀ k : ℕ, (betaMap β)^[k] y < 1 := by
    intro k
    cases k with
    | zero => exact hy1
    | succ k => rw [Function.iterate_succ_apply']; exact betaMap_lt_one β _
  apply Nat.floor_le_floor
  have := hit (max i (topPlace β x) - i)
  nlinarith

theorem wordScore_lowerDigits (β x : ℝ) (h : ℕ) :
    wordScore (lowerDigits β x h) = ∑ i ∈ range h, (digitAt β x i : ℝ) := by
  unfold wordScore lowerDigits
  rw [List.map_map, list_sum_map_range]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.comp_apply]
  congr 2
  have := Finset.mem_range.1 hj
  omega

theorem inner_word_diff {β : ℝ} (hβ : 1 < β) (h w : ℕ) (hw : 2 * w ≤ h) (x : ℝ) :
    |innerModelSum β h w x - wordScore (lowerDigits β x h)| ≤ 2 * w * ⌊β⌋₊ := by
  rw [wordScore_lowerDigits]
  unfold innerModelSum
  have hsplit : ∑ i ∈ range h, (digitAt β x i : ℝ) = ∑ i ∈ range w, (digitAt β x i : ℝ) +
      ∑ i ∈ Ico w (h - w), (digitAt β x i : ℝ) + ∑ i ∈ Ico (h - w) h, (digitAt β x i : ℝ) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : w ≤ h - w),
      Finset.sum_range_add_sum_Ico _ (by omega : h - w ≤ h)]
  rw [hsplit]
  have hb : ∀ i, (digitAt β x i : ℝ) ≤ ⌊β⌋₊ := fun i => by exact_mod_cast digitAt_le_floor hβ x i
  have h1 : ∑ i ∈ range w, (digitAt β x i : ℝ) ≤ w * ⌊β⌋₊ := by
    have := Finset.sum_le_card_nsmul (range w) (fun i => (digitAt β x i : ℝ)) _ fun i _ => hb i
    simpa using this
  have h2 : ∑ i ∈ Ico (h - w) h, (digitAt β x i : ℝ) ≤ w * ⌊β⌋₊ := by
    have := Finset.sum_le_card_nsmul (Ico (h - w) h) (fun i => (digitAt β x i : ℝ)) _
      fun i _ => hb i
    rw [Nat.card_Ico, show h - (h - w) = w by omega] at this
    simpa using this
  have h3 : 0 ≤ ∑ i ∈ range w, (digitAt β x i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h4 : 0 ≤ ∑ i ∈ Ico (h - w) h, (digitAt β x i : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_exp_neg_sub_exp_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (by linarith)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : -(b - a) + 1 ≤ Real.exp (-(b - a)) := Real.add_one_le_exp _
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 < Real.exp (-a) := Real.exp_pos _
  rw [h2]
  nlinarith

/-! ### The sample mean -/

theorem integrable_plawMeasure {G : Type} [NormedAddCommGroup G] (ps : Bool) (X : ℝ) (f : ℕ → G) :
    Integrable f (plawMeasure ps X) := by
  unfold plawMeasure
  refine integrable_finsetSum_measure.2 fun n _ => ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem plawExpect_one (ps : Bool) {X : ℝ} (hX : 2 ≤ X) : plawExpect ps X (fun _ => 1) = 1 := by
  unfold plawExpect
  simp only [mul_one]
  rw [mainSamplingWeight_sum, div_self]
  exact_mod_cast (baseline_pos ps hX).ne'

theorem norm_plawExpect_sub_le (ps : Bool) {X : ℝ} (hX : 2 ≤ X) (f g : ℕ → ℂ) {B : ℝ}
    (hB : ∀ n ∈ Icc 1 ⌊X⌋₊, ‖f n - g n‖ ≤ B) :
    ‖plawExpect ps X f - plawExpect ps X g‖ ≤ B := by
  have hb := baseline_pos ps hX
  unfold plawExpect
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hb]
  calc ‖∑ n ∈ Icc 1 ⌊X⌋₊, (((mainSamplingWeight ps).value n : ℂ) * f n -
          ((mainSamplingWeight ps).value n : ℂ) * g n)‖
      ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (mainSamplingWeight ps).value n * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (weight_nonneg ps n)]
        exact mul_le_mul_of_nonneg_left (hB n hn) (weight_nonneg ps n)
    _ = B * (mainBaseline ⌊X⌋₊ ps : ℝ) := by rw [← Finset.sum_mul, weight_sum, mul_comm]

theorem norm_plawExpect_le (ps : Bool) {X : ℝ} (hX : 2 ≤ X) (f : ℕ → ℂ) {B : ℝ}
    (hB : ∀ n ∈ Icc 1 ⌊X⌋₊, ‖f n‖ ≤ B) : ‖plawExpect ps X f‖ ≤ B := by
  have := norm_plawExpect_sub_le ps hX f (fun _ => 0) (B := B) (by simpa using hB)
  have h0 : plawExpect ps X (fun _ => 0) = 0 := by simp [plawExpect]
  rwa [h0, sub_zero] at this

theorem plawExpect_const_mul (ps : Bool) (X : ℝ) (c : ℂ) (f : ℕ → ℂ) :
    plawExpect ps X (fun n => c * f n) = c * plawExpect ps X f := by
  unfold plawExpect
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-! ### Integrability on the model -/

theorem integrable_model_inner {β : ℝ} (hP : IsPisot β) (h w : ℕ) (hw : 2 * w ≤ h)
    (F : ℝ → ℂ) : Integrable (fun y => F (innerModelSum β h w y)) (modelMeasure β h) := by
  have hI := (model_cylinder hP h
    (fun l => F ((((l.drop w).take (h - 2 * w)).map (fun d : ℕ => (d : ℝ))).sum))).1
  refine integrable_modelMeasure h (hI.congr_fun (fun y _ => ?_) measurableSet_Ico)
  simp only [innerModelSum_eq_segment h w hw y]

theorem integrable_model_inner_real {β : ℝ} (hP : IsPisot β) (h w : ℕ) (hw : 2 * w ≤ h)
    (F : ℝ → ℝ) : Integrable (fun y => F (innerModelSum β h w y)) (modelMeasure β h) := by
  have hI := (model_cylinder_real hP h
    (fun l => F ((((l.drop w).take (h - 2 * w)).map (fun d : ℕ => (d : ℝ))).sum))).1
  refine integrable_modelMeasure_real h (hI.congr_fun (fun y _ => ?_) measurableSet_Ico)
  simp only [innerModelSum_eq_segment h w hw y]

theorem norm_integral_sub_le_prob {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f g : Ω → ℂ} (hf : Integrable f Q) (hg : Integrable g Q) {B : ℝ}
    (hB : ∀ y, ‖f y - g y‖ ≤ B) : ‖(∫ y, f y ∂Q) - ∫ y, g y ∂Q‖ ≤ B := by
  rw [← integral_sub hf hg]
  have := norm_integral_le_of_norm_le_const (μ := Q) (C := B) (Filter.Eventually.of_forall hB)
  simpa using this

/-- `e(μhx)exp(−2π²σ²hx²)` against `e(μLx)exp(−2π²σ²Lx²)` for `|h − L| ≤ 1`, `|x| ≤ 1`. -/
theorem gauss_shift_bound {μ σsq L x : ℝ} {h : ℕ} (hμ : 0 < μ) (hσ : 0 < σsq) (hL : 0 ≤ L)
    (hhL' : |(h : ℝ) - L| ≤ 1) (hx1 : |x| ≤ 1) :
    ‖e (μ * h * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) -
        e (μ * L * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ)‖ ≤
      2 * Real.pi * μ * |x| + 2 * Real.pi ^ 2 * σsq * |x| := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hfac : e (μ * h * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) -
        e (μ * L * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ) =
      (e (μ * h * x) - e (μ * L * x)) *
        (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) +
      e (μ * L * x) * ((Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) -
        (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ)) := by ring
  rw [hfac]
  have hx2 : x ^ 2 ≤ |x| := by
    rw [← sq_abs, sq]; exact mul_le_of_le_one_right hx0 hx1
  have hE1 : ‖((Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2 * Real.pi ^ 2 * σsq * h * x ^ 2 := by positivity
      linarith)
  have hd1 : ‖e (μ * h * x) - e (μ * L * x)‖ ≤ 2 * Real.pi * μ * |x| := by
    refine (GelfondSarnak.LocalLimit.norm_e_sub_e_le _ _).trans ?_
    have e1 : |μ * h * x - μ * L * x| = μ * |x| * |(h : ℝ) - L| := by
      rw [show μ * h * x - μ * L * x = μ * x * ((h : ℝ) - L) by ring, abs_mul, abs_mul,
        abs_of_pos hμ]
    rw [e1]
    have h1 : μ * |x| * |(h : ℝ) - L| ≤ μ * |x| :=
      mul_le_of_le_one_right (by positivity) hhL'
    calc 2 * Real.pi * (μ * |x| * |(h : ℝ) - L|) ≤ 2 * Real.pi * (μ * |x|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Real.pi * μ * |x| := by ring
  have hd2 : ‖((Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℝ) : ℂ) -
      ((Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℝ) : ℂ)‖ ≤
        2 * Real.pi ^ 2 * σsq * |x| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_exp_neg_sub_exp_neg (by positivity) (by positivity)).trans ?_
    have e1 : |2 * Real.pi ^ 2 * σsq * h * x ^ 2 - 2 * Real.pi ^ 2 * σsq * L * x ^ 2| =
        2 * Real.pi ^ 2 * σsq * x ^ 2 * |(h : ℝ) - L| := by
      rw [show 2 * Real.pi ^ 2 * σsq * h * x ^ 2 - 2 * Real.pi ^ 2 * σsq * L * x ^ 2 =
        2 * Real.pi ^ 2 * σsq * x ^ 2 * ((h : ℝ) - L) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
    rw [e1]
    have h1 : 2 * Real.pi ^ 2 * σsq * x ^ 2 * |(h : ℝ) - L| ≤ 2 * Real.pi ^ 2 * σsq * x ^ 2 :=
      mul_le_of_le_one_right (by positivity) hhL'
    have h2 : 2 * Real.pi ^ 2 * σsq * x ^ 2 ≤ 2 * Real.pi ^ 2 * σsq * |x| :=
      mul_le_mul_of_nonneg_left hx2 (by positivity)
    linarith
  calc _ ≤ ‖(e (μ * h * x) - e (μ * L * x)) *
        (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ)‖ +
      ‖e (μ * L * x) * ((Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) -
        (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ))‖ := norm_add_le _ _
    _ ≤ 2 * Real.pi * μ * |x| * 1 + 1 * (2 * Real.pi ^ 2 * σsq * |x|) := by
      rw [norm_mul, norm_mul, norm_e]
      exact add_le_add (mul_le_mul hd1 hE1 (norm_nonneg _) (by positivity))
        (by rw [one_mul, one_mul]; exact hd2)
    _ = _ := by ring

/-! ### The central characteristic function -/

set_option maxHeartbeats 1000000 in
/-- Paper, Section "The common local inversion", the display after (cllt:pmom):
for `|x| ≤ T = K√(t/L)`,
`E_X e((l/D + x)z(v)) = E_Xχ(v) e(μ_+Lx) exp(−2π²σ_+²Lx²) + O(w|x|)`, from the moment
comparison (cllt:pmom) (the hypothesis `PlltMomentHyp`), the score comparison
`z = Y₁ + μ_+L + O(w)`, the central comparison (first regime, `M = 10`), the model moments
(Lemma `a:markov-moments`) and the model characteristic function (cllt:pmgf). The constants
are chosen before `X` and are independent of the sample and of the score; the
additional output `Lmin ≤ L` is used where large `L` is needed. -/
theorem pllt_central_core {β : ℝ} (hP : IsPisot β) {μ σsq : ℝ} (hc : PlltCapConstants β μ σsq)
    (s D : ℕ) (hs : 1 ≤ s) (hD : 1 ≤ D) (cm Cm CR : ℝ) (hcm : 0 < cm) (K : ℝ) (hK : 0 < K)
    (Lmin : ℝ) :
    ∃ A X₀ : ℝ, 0 ≤ A ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      Lmin ≤ plawL β s X ∧ 3 ≤ plawL β s X ∧ 1 ≤ innerT β s X ∧
      ∀ (ps : Bool) (z : ℕ → ℤ) (Y1 : ℕ → ℝ),
      PlltMomentHyp β s D μ cm Cm ps X z Y1 →
      (∀ n ∈ Icc 1 ⌊X⌋₊, |(z n : ℝ) - Y1 n - μ * plawL β s X| ≤ CR * innerW β s X) →
      ∀ l : ℕ, l < D → ∀ x : ℝ, |x| ≤ K * Real.sqrt (Real.log (plawL β s X) / plawL β s X) →
        ‖plawExpect ps X (fun n => plltChi D z l n * e (x * z n)) -
            plawExpect ps X (plltChi D z l) * e (μ * plawL β s X * x) *
              (Real.exp (-(2 * Real.pi ^ 2 * σsq * plawL β s X * x ^ 2)) : ℂ)‖ ≤
          A * innerW β s X * |x| := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hμ : 0 < μ := pllt_mu_pos hP hc
  have hσ : 0 < σsq := pllt_sigma_pos hP hc
  obtain ⟨Cmk, hCmk1, hmom⟩ := model_inner_moments hP hc
  obtain ⟨δ₁, η₁, K₁, hδ₁, hη₁, hK₁, hchar⟩ := model_char hP hc
  obtain ⟨C₁₀, hC₁₀⟩ := centralComparisonConsequence_holds K 10 Cmk 1 hK (by norm_num)
    (by linarith) one_pos
  set C₁ : ℝ := max C₁₀ 1 with hC₁
  obtain ⟨Ac, L₀, hcen⟩ := hC₁₀ C₁ (le_max_left _ _)
  obtain ⟨L₁, hL₁3, hlarge⟩ := pllt_large C₁ μ cm Cm K δ₁ η₁ (max L₀ Lmin) hcm hK hδ₁ hη₁
  set A : ℝ := 2 * Real.pi * max CR 0 + max Ac 0 + 4 * Real.pi * ⌊β⌋₊ + K₁ * (1 + 2 * K ^ 2) +
    2 * Real.pi * μ + 2 * Real.pi ^ 2 * σsq with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, max 2 (β ^ L₁), hA0, le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hXL : L₁ ≤ plawL β s X := by
    have h1 : β ^ L₁ ≤ X := le_trans (le_max_right _ _) hX
    have h2 : L₁ ≤ Real.logb β X := (Real.le_logb_iff_rpow_le hβ (by linarith)).2 h1
    have h3 : 0 ≤ Real.logb β X := Real.logb_nonneg hβ (by linarith)
    have h4 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    unfold plawL
    calc L₁ ≤ Real.logb β X := h2
      _ = 1 * Real.logb β X := (one_mul _).symm
      _ ≤ s * Real.logb β X := mul_le_mul_of_nonneg_right h4 h3
  obtain ⟨hL0m, ht1, htC, hrJ, hwh, hwL, hexp, hTδ, hT1, hTη, htw⟩ := hlarge _ hXL
  have hL3 : 3 ≤ plawL β s X := le_trans hL₁3 hXL
  refine ⟨le_trans (le_max_right _ _) hL0m, hL3, ht1, ?_⟩
  intro ps z Y1 hmomH hzY l hl x hx
  haveI : Fact (2 ≤ X) := ⟨hX2⟩
  simp only [PlltMomentHyp, innerT, innerLen, innerW] at hmomH
  simp only [innerW, innerT] at hzY ⊢
  set L := plawL β s X with hLdef
  set t := Real.log L with htdef
  set h : ℕ := ⌈L⌉₊ with hhdef
  set w : ℕ := ⌈t ^ 9⌉₊ with hwdef
  set T : ℝ := K * Real.sqrt (t / L) with hTdef
  set r : ℕ := centralOrder C₁ L with hrdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hhL : L ≤ (h : ℝ) := Nat.le_ceil L
  have hhL1 : (h : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0.le).le
  have hw1 : (1 : ℝ) ≤ w := le_trans ht1 htw
  have hw2 : 2 * w ≤ h := by omega
  have hr1 : 1 ≤ r := by
    have : 0 < C₁ * t := mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (by linarith)
    exact Nat.ceil_pos.2 this
  haveI hQ : IsProbabilityMeasure (modelMeasure β h) := modelMeasure_isProb hβ0 h
  set P := plawMeasure ps X with hPdef
  set χ : ℕ → ℂ := plltChi D z l with hχdef
  set a : ℂ := plawExpect ps X χ with hadef
  set Y2 : ℝ → ℝ := fun y => innerModelSum β h w y - μ * L with hY2def
  have hχ1 : ∀ n, ‖χ n‖ ≤ 1 := fun n => by simp [hχdef, plltChi]
  have ha1 : ‖a‖ ≤ 1 := norm_plawExpect_le ps hX2 χ fun n _ => hχ1 n
  have haint : (∫ n, χ n ∂P) = a := by rw [hadef, plawExpect_eq_integral]
  -- the model moments
  obtain ⟨hmI, hmB⟩ := hmom h w r L hr1 (by omega) hL1 hhL1 hhL hwL
  have hY2int : Integrable (fun y => Y2 y ^ (2 * r)) (modelMeasure β h) := by
    refine integrable_modelMeasure_real h (hmI.congr_fun (fun y _ => ?_) measurableSet_Ico)
    simp only [hY2def]
    exact (Even.pow_abs ⟨r, by ring⟩ _)
  have hY2m : AEMeasurable Y2 (modelMeasure β h) :=
    (integrable_model_inner_real hP h w hw2 (fun v => v - μ * L)).aemeasurable
  have hmb : (∫ y, |Y2 y| ^ (2 * r) ∂modelMeasure β h) ≤
      4 * (Cmk * L) ^ r * (r.factorial : ℝ) := by
    rw [integral_modelMeasure hβ0, smul_eq_mul]
    exact hmB
  -- the moment errors in the first regime
  have hreg : ∀ j : ℕ, Cm * Real.exp (-cm * t ^ 5) ≤ centralRegimeOne Cmk 1 L j := by
    intro j
    unfold centralRegimeOne
    have h1 : 1 ≤ (Cmk * L) ^ j := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCmk1 hL1)
    have h2 : 0 < Real.exp (-1 * Real.log L ^ 3) := Real.exp_pos _
    calc Cm * Real.exp (-cm * t ^ 5) ≤ Real.exp (-1 * Real.log L ^ 3) := hexp
      _ ≤ (Cmk * L) ^ j * Real.exp (-1 * Real.log L ^ 3) := le_mul_of_one_le_left h2.le h1
  have hmodel : ∀ j : ℕ, (∫ y, Y2 y ^ j ∂modelMeasure β h) =
      (β ^ h)⁻¹ * ∫ y in Set.Ico 0 (β ^ h), (innerModelSum β h w y - μ * L) ^ j := by
    intro j
    rw [integral_modelMeasure hβ0, smul_eq_mul]
  have hmA : ∀ j : ℕ, 1 ≤ j → j < 2 * r →
      ‖(∫ n, χ n * ((Y1 n ^ j : ℝ) : ℂ) ∂P) - a * ((∫ y, Y2 y ^ j ∂modelMeasure β h : ℝ) : ℂ)‖ ≤
        centralRegimeOne Cmk 1 L j := by
    intro j _ hj
    have hjJ : j ≤ 2 * ⌈t ^ 2⌉₊ := by
      have : 2 * r ≤ 2 * ⌈t ^ 2⌉₊ := hrJ
      omega
    have hH := hmomH l j hl hjJ
    rw [hmodel j, hadef, hPdef, ← plawExpect_eq_integral]
    refine le_trans (le_of_eq ?_) (hH.trans (hreg j))
    congr 2
    congr 1; funext n; push_cast; rfl
  have hmB2 : |(∫ n, Y1 n ^ (2 * r) ∂P) - ∫ y, Y2 y ^ (2 * r) ∂modelMeasure β h| ≤
      centralRegimeOne Cmk 1 L (2 * r) := by
    have hH := hmomH 0 (2 * r) (by omega) hrJ
    have hχ0 : plltChi D z 0 = fun _ => (1 : ℂ) := by
      funext n; simp [plltChi]
    rw [hχ0, plawExpect_one ps hX2, one_mul] at hH
    simp only [one_mul] at hH
    rw [hmodel (2 * r)]
    refine le_trans (le_of_eq ?_) (hH.trans (hreg (2 * r)))
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, plawExpect_eq_integral, ← hPdef]
    congr 2
    rw [← integral_complex_ofReal]
    congr 1; funext n; push_cast; rfl
  have hC := hcen L (le_trans (le_max_left _ _) hL0m) ℕ ℝ P (modelMeasure β h) Y1 Y2 χ a
    (integrable_plawMeasure ps X Y1).aemeasurable hY2m
    (integrable_plawMeasure ps X χ).aestronglyMeasurable hχ1 ha1
    (integrable_plawMeasure ps X _) hY2int hmb (Or.inl ⟨hmA, hmB2⟩) x hx
  rw [haint, sub_self, norm_zero, zero_add] at hC
  -- the chain of comparisons
  set I1 : ℂ := plawExpect ps X (fun n => χ n * e (x * Y1 n)) with hI1
  set I2 : ℂ := ∫ y, e (x * Y2 y) ∂modelMeasure β h with hI2
  set I3 : ℂ := ∫ y, e (x * wordScore (lowerDigits β y h)) ∂modelMeasure β h with hI3
  set Gh : ℂ := e (μ * h * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * h * x ^ 2)) : ℂ) with hGh
  set GLx : ℂ := e (μ * L * x) * (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ) with hGL
  have hxT : |x| ≤ T := hx
  have hx1 : |x| ≤ 1 := hxT.trans hT1
  have hxδ : |x| ≤ δ₁ := hxT.trans hTδ
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hxη : (h : ℝ) * |x| ^ 3 ≤ η₁ := by
    have : |x| ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hx0 hxT 3
    exact le_trans (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) hTη
  obtain ⟨hcI, hcB⟩ := hchar h x hxδ hxη
  -- (B1)
  have hB1 : ‖plawExpect ps X (fun n => χ n * e (x * z n)) - e (μ * L * x) * I1‖ ≤
      2 * Real.pi * |x| * (max CR 0 * w) := by
    rw [hI1, ← plawExpect_const_mul]
    refine norm_plawExpect_sub_le ps hX2 _ _ fun n hn => ?_
    have hfac : χ n * e (x * z n) - e (μ * L * x) * (χ n * e (x * Y1 n)) =
        χ n * (e (x * z n) - e (μ * L * x + x * Y1 n)) := by rw [e_add]; ring
    rw [hfac, norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hχ1 n)) ?_
    refine (GelfondSarnak.LocalLimit.norm_e_sub_e_le _ _).trans ?_
    have h1 : |x * z n - (μ * L * x + x * Y1 n)| = |x| * |(z n : ℝ) - Y1 n - μ * L| := by
      rw [← abs_mul]; congr 1; ring
    rw [h1]
    have h2 := hzY n hn
    have h3 : CR * (w : ℝ) ≤ max CR 0 * w :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    have h4 : |x| * |(z n : ℝ) - Y1 n - μ * L| ≤ |x| * (max CR 0 * w) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) hx0
    calc 2 * Real.pi * (|x| * |(z n : ℝ) - Y1 n - μ * L|) ≤
          2 * Real.pi * (|x| * (max CR 0 * w)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Real.pi * |x| * (max CR 0 * w) := by ring
  -- (B2)
  have hB2 : ‖I1 - a * I2‖ ≤ max Ac 0 * |x| := by
    have e1 : I1 = ∫ n, χ n * e (x * Y1 n) ∂P := by rw [hI1, plawExpect_eq_integral]
    rw [e1]
    refine hC.trans ?_
    have h1 : L ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have h2 : 0 ≤ L ^ (-(10 : ℝ)) := Real.rpow_nonneg hL0.le _
    have h3 : Ac * |x| * L ^ (-(10 : ℝ)) ≤ max Ac 0 * |x| * L ^ (-(10 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0) h2
    have h4 : max Ac 0 * |x| * L ^ (-(10 : ℝ)) ≤ max Ac 0 * |x| :=
      mul_le_of_le_one_right (by positivity) h1
    linarith
  -- (B3)
  have hB3 : ‖e (μ * L * x) * I2 - I3‖ ≤ 2 * Real.pi * |x| * (2 * w * ⌊β⌋₊) := by
    have e1 : e (μ * L * x) * I2 = ∫ y, e (x * innerModelSum β h w y) ∂modelMeasure β h := by
      rw [hI2, ← integral_const_mul]
      congr 1; funext y
      rw [← e_add]; congr 1; simp only [hY2def]; ring
    rw [e1, hI3]
    refine norm_integral_sub_le_prob (integrable_model_inner hP h w hw2 (fun v => e (x * v)))
      (integrable_modelMeasure h hcI) fun y => ?_
    refine (GelfondSarnak.LocalLimit.norm_e_sub_e_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    have := inner_word_diff hβ h w hw2 y
    have h5 : |x| * |innerModelSum β h w y - wordScore (lowerDigits β y h)| ≤
        |x| * (2 * w * ⌊β⌋₊) := mul_le_mul_of_nonneg_left this hx0
    calc 2 * Real.pi * (|x| * |innerModelSum β h w y - wordScore (lowerDigits β y h)|) ≤
          2 * Real.pi * (|x| * (2 * w * ⌊β⌋₊)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 * Real.pi * |x| * (2 * w * ⌊β⌋₊) := by ring
  -- (B4)
  have hB4 : ‖I3 - Gh‖ ≤ K₁ * |x| * (1 + h * x ^ 2) := by
    have e1 : I3 = ((β ^ h)⁻¹ : ℂ) * ∫ y in Set.Ico 0 (β ^ h),
        e (x * wordScore (lowerDigits β y h)) := by
      rw [hI3, integral_modelMeasure hβ0, Complex.real_smul]
      push_cast; rfl
    rw [e1]
    exact hcB
  -- (B5)
  have hB5 : ‖Gh - GLx‖ ≤ 2 * Real.pi * μ * |x| + 2 * Real.pi ^ 2 * σsq * |x| :=
    gauss_shift_bound hμ hσ hL0.le (by rw [abs_le]; constructor <;> linarith) hx1
  -- the size of `hx²`
  have hhx : (h : ℝ) * x ^ 2 ≤ 2 * K ^ 2 * w := by
    have hT2 : T ^ 2 = K ^ 2 * (t / L) := by
      rw [hTdef, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL0.le)]
    have hx2 : x ^ 2 ≤ K ^ 2 * (t / L) := by
      rw [← hT2, ← sq_abs]; exact pow_le_pow_left₀ hx0 hxT 2
    have h1 : (h : ℝ) * x ^ 2 ≤ (2 * L) * (K ^ 2 * (t / L)) :=
      mul_le_mul (by linarith) hx2 (sq_nonneg _) (by linarith)
    have h2 : (2 * L) * (K ^ 2 * (t / L)) = 2 * K ^ 2 * t := by field_simp
    have h3 : 2 * K ^ 2 * t ≤ 2 * K ^ 2 * w := mul_le_mul_of_nonneg_left htw (by positivity)
    linarith
  -- assembly
  have hfin : plawExpect ps X (fun n => χ n * e (x * z n)) - a * e (μ * L * x) *
      (Real.exp (-(2 * Real.pi ^ 2 * σsq * L * x ^ 2)) : ℂ) =
      (plawExpect ps X (fun n => χ n * e (x * z n)) - e (μ * L * x) * I1) +
        e (μ * L * x) * (I1 - a * I2) + a * (e (μ * L * x) * I2 - I3) + a * (I3 - Gh) +
          a * (Gh - GLx) := by
    rw [hGL]; ring
  rw [hfin]
  have hn2 : ‖e (μ * L * x) * (I1 - a * I2)‖ ≤ max Ac 0 * |x| := by
    rw [norm_mul, norm_e, one_mul]; exact hB2
  have hn3 : ‖a * (e (μ * L * x) * I2 - I3)‖ ≤ 2 * Real.pi * |x| * (2 * w * ⌊β⌋₊) := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hB3
  have hn4 : ‖a * (I3 - Gh)‖ ≤ K₁ * |x| * (1 + h * x ^ 2) := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hB4
  have hn5 : ‖a * (Gh - GLx)‖ ≤ 2 * Real.pi * μ * |x| + 2 * Real.pi ^ 2 * σsq * |x| := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hB5
  have htot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hB1 hn2)) hn3)) hn4)) hn5)
  refine htot.trans ?_
  have hK1x : K₁ * |x| * (1 + h * x ^ 2) ≤ K₁ * (1 + 2 * K ^ 2) * w * |x| := by
    have : 1 + (h : ℝ) * x ^ 2 ≤ (1 + 2 * K ^ 2) * w := by linarith
    calc K₁ * |x| * (1 + h * x ^ 2) ≤ K₁ * |x| * ((1 + 2 * K ^ 2) * w) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hfl : (0 : ℝ) ≤ ⌊β⌋₊ := Nat.cast_nonneg _
  have e1 : A * w * |x| = 2 * Real.pi * |x| * (max CR 0 * w) + max Ac 0 * w * |x| +
      2 * Real.pi * |x| * (2 * w * ⌊β⌋₊) + K₁ * (1 + 2 * K ^ 2) * w * |x| +
      (2 * Real.pi * μ * w * |x| + 2 * Real.pi ^ 2 * σsq * w * |x|) := by rw [hA]; ring
  rw [e1]
  have h1 : max Ac 0 * |x| ≤ max Ac 0 * w * |x| := by
    have : max Ac 0 * |x| * 1 ≤ max Ac 0 * |x| * w :=
      mul_le_mul_of_nonneg_left hw1 (by positivity)
    linarith
  have h2 : 2 * Real.pi * μ * |x| ≤ 2 * Real.pi * μ * w * |x| := by
    have : 2 * Real.pi * μ * |x| * 1 ≤ 2 * Real.pi * μ * |x| * w :=
      mul_le_mul_of_nonneg_left hw1 (by positivity)
    linarith
  have h3 : 2 * Real.pi ^ 2 * σsq * |x| ≤ 2 * Real.pi ^ 2 * σsq * w * |x| := by
    have : 2 * Real.pi ^ 2 * σsq * |x| * 1 ≤ 2 * Real.pi ^ 2 * σsq * |x| * w :=
      mul_le_mul_of_nonneg_left hw1 (by positivity)
    linarith
  linarith

end GelfondSarnak.LocalLaws
