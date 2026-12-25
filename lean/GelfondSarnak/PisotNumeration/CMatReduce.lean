import GelfondSarnak.PisotNumeration.CMatBasic
import GelfondSarnak.PisotNumeration.CCubeReduce

/-!
# Reduction of `c:matrix-cube` to the canonical window word

Paper, Appendix `pisot.tex`, Theorem `c:matrix-cube`: on the solenoid the coding is unique off
a Haar null set (`c:solenoid-code`), so the entries are functions of the point. At the finite
level `T = K + 2W` the window words of all codings agree off the exceptional set of
`c:window-reading` (a), of measure `O(Q^{−c})`. Hence any measurable selection `sel` of window
words agrees with the canonical word `cmatCan W` there, the two cube integrals differ by at most
`2 · 2^J r · vol(E)` (`cmat_integral_replace`), and `CMatCubeStatementCan β` implies
`CMatCubeStatement β` (`cmat_reduce`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- Pointwise comparison of two cube products whose selections agree off `E`. -/
theorem cmat_prod_sub_le (F : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q))
    {sel sel' : CTorV β → List ℕ} {B : Set (CTorV β)} (hB : ∀ q ∉ B, sel q = sel' q)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    ‖cmatProd F E sel c y x - cmatProd F E sel' c y x‖ ≤
      ∑ ω : Fin J → Bool, ∑ j,
        2 * B.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω + c j)) := by
  classical
  have hnn : ∀ ω' : Fin J → Bool, ∀ j' : Fin r,
      (0 : ℝ) ≤ 2 * B.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω' + c j')) :=
    fun _ _ => mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases h : ∀ ω : Fin J → Bool, ∀ j, x + (ccubeVertex 0 y ω + c j) ∉ B
  · have heq : cmatProd F E sel c y x = cmatProd F E sel' c y x := by
      unfold cmatProd cmatF
      refine Finset.prod_congr rfl fun ω _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ccube_vertex_add, hB _ (h ω j)]
    rw [heq, sub_self, norm_zero]
    exact Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun j _ => hnn ω j
  · push Not at h
    obtain ⟨ω, j, hm⟩ := h
    have h2 : ‖cmatProd F E sel c y x - cmatProd F E sel' c y x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith [cmatProd_norm_le F E sel c y x, cmatProd_norm_le F E sel' c y x]
    refine h2.trans ?_
    calc (2 : ℝ) = 2 * B.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω + c j)) := by
          rw [Set.indicator_of_mem hm]; simp
      _ ≤ ∑ j', 2 * B.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω + c j')) :=
          Finset.single_le_sum (f := fun j' => 2 * B.indicator (1 : CTorV β → ℝ)
            (x + (ccubeVertex 0 y ω + c j'))) (fun j' _ => hnn ω j') (Finset.mem_univ j)
      _ ≤ ∑ ω', ∑ j', 2 * B.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω' + c j')) :=
          Finset.single_le_sum (f := fun ω' => ∑ j', 2 * B.indicator (1 : CTorV β → ℝ)
            (x + (ccubeVertex 0 y ω' + c j'))) (fun ω' _ => Finset.sum_nonneg fun j' _ =>
              hnn ω' j') (Finset.mem_univ ω)

/-- Paper: c:matrix-cube (replacement of the selection). The cube integrals of two selections
agreeing off `B` differ by at most `2 · 2^J · r · vol(B)`. -/
theorem cmat_integral_replace (F : PisotFrame Nm β) {r J : ℕ}
    (E : Fin r → Option (CMatEntry Q)) {sel sel' : CTorV β → List ℕ}
    (hsel : ∀ w : List ℕ, MeasurableSet {q | sel q = w})
    (hsel' : ∀ w : List ℕ, MeasurableSet {q | sel' q = w}) {B : Set (CTorV β)}
    (hB : ∀ q ∉ B, sel q = sel' q) (c : Fin r → CTorV β) (y : Fin J → CTorV β) :
    ‖∫ x, cmatProd F E sel c y x‖ ≤
      ‖∫ x, cmatProd F E sel' c y x‖ + 2 * 2 ^ J * r * (volume B).toReal := by
  classical
  set B' := toMeasurable volume B
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable _ _
  have hB'v : volume B' = volume B := measure_toMeasurable B
  have hB'' : ∀ q ∉ B', sel q = sel' q := fun q hq => hB q fun h => hq (subset_toMeasurable _ _ h)
  have hint : ∀ s₀ : CTorV β → List ℕ, (∀ w : List ℕ, MeasurableSet {q | s₀ q = w}) →
      Integrable (fun x => cmatProd F E s₀ c y x) := fun s₀ h =>
    Integrable.of_bound (cmatProd_measurable F E h measurable_const measurable_id
      measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => cmatProd_norm_le F E s₀ c y x)
  have hind : ∀ s : CTorV β, Integrable fun x => B'.indicator (1 : CTorV β → ℝ) (x + s) := by
    intro s
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · exact ((measurable_const.indicator hB'm).comp (measurable_id.add_const s))
        |>.aestronglyMeasurable
    · simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> simp
  have hval : ∀ s : CTorV β, ∫ x, B'.indicator (1 : CTorV β → ℝ) (x + s) = (volume B).toReal := by
    intro s
    rw [integral_add_right_eq_self (fun x => B'.indicator (1 : CTorV β → ℝ) x) s,
      integral_indicator_one hB'm, Measure.real, hB'v]
  have hdiff : ‖(∫ x, cmatProd F E sel c y x) - ∫ x, cmatProd F E sel' c y x‖ ≤
      2 * 2 ^ J * r * (volume B).toReal := by
    rw [← integral_sub (hint sel hsel) (hint sel' hsel')]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      (integrable_finsetSum _ fun ω _ => integrable_finsetSum _ fun j _ =>
        (hind _).const_mul 2)
      (Filter.Eventually.of_forall fun x => cmat_prod_sub_le F E hB'' c y x)).trans_eq ?_
    rw [integral_finsetSum _ fun ω _ => integrable_finsetSum _ fun j _ => (hind _).const_mul 2]
    simp_rw [integral_finsetSum _ fun j _ => (hind _).const_mul 2, integral_const_mul, hval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
    push_cast
    ring
  have := norm_sub_norm_le (∫ x, cmatProd F E sel c y x) (∫ x, cmatProd F E sel' c y x)
  linarith

/-! ### Measurability and bounds of the integrated cube -/

theorem cmat_inner_le (F : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q))
    (sel : CTorV β → List ℕ) (c : Fin r → CTorV β) (y : Fin J → CTorV β) :
    ‖∫ x, cmatProd F E sel c y x‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖cmatProd F E sel c y x‖ ≤ ∫ _x : CTorV β, (1 : ℝ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x => cmatProd_norm_le F E sel c y x)
    _ = 1 := by simp

theorem cmat_inner_integrable (F : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q))
    {sel : CTorV β → List ℕ} (hsel : ∀ w : List ℕ, MeasurableSet {q | sel q = w})
    (c : Fin r → CTorV β) (π : Measure (Fin J → CTorV β)) [IsProbabilityMeasure π] :
    Integrable (fun y => ‖∫ x, cmatProd F E sel c y x‖) π := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun y => ?_)
  · have hm : Measurable fun q : (Fin J → CTorV β) × CTorV β => cmatProd F E sel c q.1 q.2 :=
      cmatProd_measurable F E hsel measurable_const measurable_snd measurable_fst
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).norm |>.aestronglyMeasurable
  · rw [norm_norm]; exact cmat_inner_le F E sel c y

theorem cmat_outer_sm (F : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q))
    {sel : CTorV β → List ℕ} (hsel : ∀ w : List ℕ, MeasurableSet {q | sel q = w})
    (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) [∀ i, IsMarkovKernel (ν i)] :
    StronglyMeasurable fun c : Fin r → CTorV β =>
      ∫ y, ‖∫ x, cmatProd F E sel c y x‖ ∂(Measure.pi fun i => ν i c) := by
  have hm : Measurable fun q : ((Fin r → CTorV β) × (Fin J → CTorV β)) × CTorV β =>
      cmatProd F E sel q.1.1 q.1.2 q.2 :=
    cmatProd_measurable F E hsel (measurable_fst.comp measurable_fst) measurable_snd
      (measurable_snd.comp measurable_fst)
  have h1 := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).norm
  exact h1.integral_kernel_prod_right' (κ := ccubePiKernel ν)

theorem cmat_outer_bounds (F : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q))
    (sel : CTorV β → List ℕ) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β))
    [∀ i, IsMarkovKernel (ν i)] (c : Fin r → CTorV β) :
    0 ≤ ∫ y, ‖∫ x, cmatProd F E sel c y x‖ ∂(Measure.pi fun i => ν i c) ∧
      ∫ y, ‖∫ x, cmatProd F E sel c y x‖ ∂(Measure.pi fun i => ν i c) ≤ 1 := by
  refine ⟨integral_nonneg fun _ => norm_nonneg _, ?_⟩
  calc ∫ y, ‖∫ x, cmatProd F E sel c y x‖ ∂(Measure.pi fun i => ν i c)
      ≤ ∫ _y, (1 : ℝ) ∂(Measure.pi fun i => ν i c) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun y => cmat_inner_le F E sel c y)
    _ = 1 := by simp

/-! ### The reduction -/

/-- Paper: c:matrix-cube. The statement for the canonical window word implies the statement
for every selection, via `c:window-reading` (a). -/
theorem cmat_reduce (hP : IsPisot β) (hwin : CTorWindowStatement β)
    (hcan : CMatCubeStatementCan β) : CMatCubeStatement β := by
  intro Q _ _ Nm F r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₀, C₀, hc₀, hmain⟩ := hcan Q Nm F r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₁, C₁', hc₁, W₀, hE⟩ := hwin.1 0 le_rfl
  have hβ : 1 < β := hP.2.1
  set M' := max M 0
  set c := min c₀ c₁
  set K := 2 * 2 ^ J * (r : ℝ) * M' * max C₁' 0
  have hc0 : 0 < c := lt_min hc₀ hc₁
  refine ⟨c, max C₀ 0 + K + M' * ((β : ℝ) ^ W₀) ^ c, hc0, ?_⟩
  intro W E E₀ μ ν sel hE₀ hcen hok hμ hν hsel
  have := hμ.1
  have : ∀ i, IsMarkovKernel (ν i) := hν.1
  have hQ : (1 : ℝ) ≤ (β : ℝ) ^ W := one_le_pow₀ hβ.le
  have hQpos : (0 : ℝ) < (β : ℝ) ^ W := by linarith
  have hRpos : 0 < ((β : ℝ) ^ W) ^ (-c) := Real.rpow_pos_of_pos hQpos _
  have hμM : μ.real Set.univ ≤ M' := by
    have := hμ.2.1
    rw [Measure.real]
    exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (this.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  set Fs : (Fin r → CTorV β) → ℝ := fun c' =>
    ∫ y, ‖∫ x, cmatProd F E sel c' y x‖ ∂(Measure.pi fun i => ν i c')
  have hFb := fun c' => cmat_outer_bounds F E sel ν c'
  have hFint : Integrable Fs μ :=
    Integrable.of_bound (cmat_outer_sm F E hsel.1 ν).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun c' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFb c').1]; exact (hFb c').2)
  have hFle : ∫ c', Fs c' ∂μ ≤ M' := by
    calc ∫ c', Fs c' ∂μ ≤ ∫ _c', (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun c' => (hFb c').1)
            (integrable_const _) (Filter.Eventually.of_forall fun c' => (hFb c').2)
      _ = μ.real Set.univ := by simp
      _ ≤ M' := hμM
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hK0 : 0 ≤ K := by positivity
  by_cases hW : W₀ ≤ W
  · obtain ⟨B, hBv, hBq⟩ := hE W hW
    have hselB : ∀ q ∉ B, sel q = cmatCan W q := by
      intro q hq
      obtain ⟨w, hw⟩ := hBq q hq
      obtain ⟨κ₀, hκ₀⟩ := hsel.2 q
      have hall : ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = w :=
        fun κ => hw q (fun i => by simp) κ
      rw [hκ₀, hall κ₀, cmatCan_eq κ₀ hall]
    have hvol : (volume B).toReal ≤ max C₁' 0 * ((β : ℝ) ^ W) ^ (-c₁) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hBv.trans
        (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
    set Gs : (Fin r → CTorV β) → ℝ := fun c' =>
      ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c' y x‖ ∂(Measure.pi fun i => ν i c')
    have hGb := fun c' => cmat_outer_bounds F E (cmatCan W) ν c'
    have hGint : Integrable Gs μ :=
      Integrable.of_bound (cmat_outer_sm F E (cmatCan_fibre W) ν).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun c' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGb c').1]; exact (hGb c').2)
    set err := 2 * 2 ^ J * (r : ℝ) * (volume B).toReal
    have hFG : ∀ c', Fs c' ≤ Gs c' + err := by
      intro c'
      calc Fs c' ≤ ∫ y, (‖∫ x, cmatProd F E (cmatCan W) c' y x‖ + err)
            ∂(Measure.pi fun i => ν i c') :=
            integral_mono (cmat_inner_integrable F E hsel.1 c' _)
              ((cmat_inner_integrable F E (cmatCan_fibre W) c' _).add (integrable_const _))
              fun y => cmat_integral_replace F E hsel.1 (cmatCan_fibre W) hselB c' y
        _ = Gs c' + err := by
            rw [integral_add (cmat_inner_integrable F E (cmatCan_fibre W) c' _)
              (integrable_const _)]
            simp [Gs]
    have h1 : ∫ c', Fs c' ∂μ ≤ ∫ c', Gs c' ∂μ + M' * err := by
      calc ∫ c', Fs c' ∂μ ≤ ∫ c', (Gs c' + err) ∂μ :=
            integral_mono hFint (hGint.add (integrable_const _)) hFG
        _ = ∫ c', Gs c' ∂μ + μ.real Set.univ * err := by
            rw [integral_add hGint (integrable_const _)]; simp
        _ ≤ ∫ c', Gs c' ∂μ + M' * err := by
            have : 0 ≤ err := by positivity
            gcongr
    have h2 := hmain W E E₀ μ ν hE₀ hcen hok hμ hν
    have h2' : ∫ c', Gs c' ∂μ ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c) := by
      refine h2.trans ?_
      calc C₀ * ((β : ℝ) ^ W) ^ (-c₀) ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c₀) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
        _ ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c) :=
            mul_le_mul_of_nonneg_left (ccube_rpow_neg_mono hQ (min_le_left _ _))
              (le_max_right _ _)
    have h3 : M' * err ≤ K * ((β : ℝ) ^ W) ^ (-c) := by
      have hc1 : ((β : ℝ) ^ W) ^ (-c₁) ≤ ((β : ℝ) ^ W) ^ (-c) :=
        ccube_rpow_neg_mono hQ (min_le_right _ _)
      calc M' * err ≤ M' * (2 * 2 ^ J * (r : ℝ) * (max C₁' 0 * ((β : ℝ) ^ W) ^ (-c₁))) := by
            gcongr
            simp only [err]
            gcongr
        _ ≤ M' * (2 * 2 ^ J * (r : ℝ) * (max C₁' 0 * ((β : ℝ) ^ W) ^ (-c))) := by
            gcongr
        _ = K * ((β : ℝ) ^ W) ^ (-c) := by simp only [K]; ring
    have h4 : 0 ≤ M' * ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W) ^ (-c) := by positivity
    show ∫ c', Fs c' ∂μ ≤ _
    nlinarith
  · push Not at hW
    have hlow : 1 ≤ ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W) ^ (-c) := by
      have e1 : ((β : ℝ) ^ W₀) ^ (-c) ≤ ((β : ℝ) ^ W) ^ (-c) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hQpos _)
          (Real.rpow_le_rpow hQpos.le (pow_le_pow_right₀ hβ.le hW.le) hc0.le)
      have e2 : ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W₀) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have : 0 ≤ ((β : ℝ) ^ W₀) ^ c := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hC0 : 0 ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-c) :=
      mul_nonneg (le_max_right _ _) hRpos.le
    show ∫ c', Fs c' ∂μ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hlow hM'0]

/-- Paper: c:matrix-cube. `CMatCubeTheorem` follows from its version for the canonical window
word (window reading (a), `ctor_strandB`). -/
theorem cmat_theorem_of_can
    (h : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CMatCubeStatementCan β) : CMatCubeTheorem := by
  intro hW β _ hP hβ
  exact cmat_reduce hP (ctor_strandB hW hP).2.2.2.2.2.2.2 (h hW β hP hβ)

end GelfondSarnak.PisotNumeration
