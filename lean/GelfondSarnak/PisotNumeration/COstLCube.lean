import GelfondSarnak.PisotNumeration.COstLDom
import GelfondSarnak.PisotNumeration.CLowFHaar

/-!
# Ostrowski local estimate: the differenced retained characters

Paper, c:ostrowski-local (proof): after the differencing, the retained characters of the
distinguished group form the cube product `∏_ξ 𝒞^{|ξ|} B_c(y + ξ·z)` of c:ostrowski-cube along
the common base `y = y₀ + t v`, with increments `z_l = (p_l − p'_l) v`.

* `costl_cube_eq`: the identification of `complexCube` with `costcCubeProd`;
* `costl_cubeProd_fract`: periodicity in the increments;
* `costl_cubeInt_lip`: the base integral of the cube product moves by `O(2^J r q_h J ρ)` when
  the increments move by less than `ρ`;
* `costl_cubeMean_replace`: two bounded functions which agree at all vertices of the cube for most
  bases have close cube means.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

variable {a : ℕ → ℕ} {A : ℕ}

lemma costl_B_add_int (hb : Bounded a A) (h : ℕ) {r : ℕ} (θ c : Fin r → ℝ) (x : ℝ) (m : ℤ) :
    costcB a h θ c (x + m) = costcB a h θ c x := by
  unfold costcB
  refine prod_congr rfl fun j _ => ?_
  rw [show x + m + c j = (x + c j) + m by ring, costk_Z_add_int hb]

/-- Paper, c:ostrowski-local (proof): the differenced retained characters along the flow form
the cube product of c:ostrowski-cube. -/
lemma costl_cube_eq (h : ℕ) {r J : ℕ} (θ c : Fin r → ℝ) (b : Fin J → ℤ) (y₀ v : ℝ) (t : ℤ) :
    complexCube (fun τ : ℤ => costcB a h θ c (y₀ + τ * v)) b t =
      costcCubeProd a h θ c (fun l => (b l : ℝ) * v) (y₀ + t * v) := by
  unfold complexCube costcCubeProd
  refine Fintype.prod_equiv (clowFBoolEquiv J).symm _ _ fun ω => ?_
  rw [clowF_conjugatePow_eq]
  have hw : ccubeWeight ((clowFBoolEquiv J).symm ω) = ω.card := by
    unfold ccubeWeight; congr 1; ext i; simp [clowFBoolEquiv]
  have hs : ∑ l, (if (clowFBoolEquiv J).symm ω l then (b l : ℝ) * v else 0) =
      ∑ i ∈ ω, (b i : ℝ) * v := by
    rw [← sum_filter]; congr 1; ext i; simp [clowFBoolEquiv]
  have harg : y₀ + (((t + ∑ i ∈ ω, b i : ℤ) : ℝ)) * v =
      y₀ + (t : ℝ) * v + ∑ i ∈ ω, (b i : ℝ) * v := by
    push_cast
    rw [← sum_mul]; ring
  dsimp only
  rw [hw, hs, harg]

/-- The cube product is periodic in the increments. -/
lemma costl_cubeProd_fract (hb : Bounded a A) (h : ℕ) {r J : ℕ} (θ c : Fin r → ℝ)
    (z : Fin J → ℝ) (y : ℝ) :
    costcCubeProd a h θ c (fun l => Int.fract (z l)) y = costcCubeProd a h θ c z y := by
  unfold costcCubeProd
  refine prod_congr rfl fun ξ _ => ?_
  congr 1
  have e : ∀ l, (if ξ l then Int.fract (z l) else 0) =
      (if ξ l then z l else 0) + (((if ξ l then -⌊z l⌋ else 0 : ℤ)) : ℝ) := by
    intro l
    split_ifs
    · rw [Int.fract]; push_cast; ring
    · simp
  simp_rw [e, sum_add_distrib, ← add_assoc]
  rw [← Int.cast_sum, costl_B_add_int hb]

lemma costl_cubeProd_meas (hb : Bounded a A) (h : ℕ) {r J : ℕ} (θ c : Fin r → ℝ)
    (z : Fin J → ℝ) : Measurable (costcCubeProd a h θ c z) := by
  exact Measurable.of_uncurry_left (f := costcCubeProd a h θ c)
    (costk_cubeProd_measurable hb (J := J) h θ c)

/-- Paper, c:ostrowski-local (proof): the base integral of the cube product is Lipschitz in the
increments. -/
lemma costl_cubeInt_lip (hb : Bounded a A) (h : ℕ) {r J : ℕ} (θ c : Fin r → ℝ)
    {z z' : Fin J → ℝ} {ρ : ℝ} (hρ : J * ρ ≤ 1) (hzz : ∀ l, |z l - z' l| < ρ) :
    ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z' y‖ ≤
      ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ +
        2 * (2 ^ J * r * (2 * q a h) * (J * ρ)) := by
  set f := costcCubeProd a h θ c z with hf
  set f' := costcCubeProd a h θ c z' with hf'
  have hfm := costl_cubeProd_meas hb h θ c z
  have hfm' := costl_cubeProd_meas hb h θ c z'
  have hint : ∀ g : ℝ → ℂ, Measurable g → (∀ y, ‖g y‖ = 1) →
      Integrable g (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun g hg hg1 =>
    Measure.integrableOn_of_bounded (M := 1) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      hg.aestronglyMeasurable (ae_of_all _ fun y => (hg1 y).le)
  have hsub : ∫ y in Set.Ico (0 : ℝ) 1, f' y = (∫ y in Set.Ico (0 : ℝ) 1, f y) +
      ∫ y in Set.Ico (0 : ℝ) 1, (f' y - f y) := by
    rw [integral_sub (hint f' hfm' (costk_cubeProd_norm h θ c z'))
      (hint f hfm (costk_cubeProd_norm h θ c z))]
    ring
  rw [hsub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  set Bad := Set.Ico (0 : ℝ) 1 ∩ {y | f' y ≠ f y} with hBad
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Bad) measurableSet_Ico
    Set.inter_subset_left (fun y hy => by
      have : ¬ (f' y ≠ f y) := fun hne => hy.2 ⟨hy.1, hne⟩
      push Not at this
      rw [this, sub_self])]
  have hBfin : volume Bad < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  refine (norm_setIntegral_le_of_norm_le_const hBfin (C := 2) fun y _ => ?_).trans ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [costk_cubeProd_norm, costk_cubeProd_norm]; norm_num
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- the bad set lies in the union of the cell-change sets
  set s : (Fin J → Bool) → Fin r → (Fin J → ℝ) → ℝ := fun ξ j w =>
    (∑ l, if ξ l then w l else 0) + c j with hs
  have hcov : Bad ⊆ ⋃ ξ ∈ (univ : Finset (Fin J → Bool)), ⋃ j ∈ (univ : Finset (Fin r)),
      {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a h (y + s ξ j z') ≠ cellIndex a h (y + s ξ j z)}
      := by
    rintro y ⟨hy, hne⟩
    by_contra hc
    simp only [Set.mem_iUnion, mem_univ, exists_true_left, Set.mem_ofPred_eq, not_exists,
      not_and, not_not] at hc
    apply hne
    simp only [hf, hf', costcCubeProd, costcB]
    refine prod_congr rfl fun ξ _ => ?_
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have := costl_Z_of_cell hb (hc ξ j hy)
    simp only [hs, ← add_assoc] at this
    rw [this]
  have hpiece : ∀ ξ j, volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
      cellIndex a h (y + s ξ j z') ≠ cellIndex a h (y + s ξ j z)} ≤
        ENNReal.ofReal (2 * q a h * (J * ρ)) := by
    intro ξ j
    have hd : |s ξ j z' - s ξ j z| ≤ J * ρ := by
      simp only [hs]
      rw [show (∑ l, if ξ l then z' l else 0) + c j - ((∑ l, if ξ l then z l else 0) + c j) =
        ∑ l, ((if ξ l then z' l else 0) - if ξ l then z l else 0) by
          rw [sum_sub_distrib]; ring]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |(if ξ l then z' l else 0) - if ξ l then z l else 0| ≤ ∑ _l : Fin J, ρ :=
            sum_le_sum fun l _ => by
              split_ifs
              · rw [abs_sub_comm]; exact (hzz l).le
              · simp only [sub_self, abs_zero]
                exact le_trans (abs_nonneg _) (hzz l).le
        _ = J * ρ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hconv : ∀ u : ℝ, 0 ≤ u → ((2 * q a h : ℕ) : ENNReal) * ENNReal.ofReal u =
        ENNReal.ofReal (2 * q a h * u) := by
      intro u hu
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast; ring_nf
    rcases le_total (s ξ j z) (s ξ j z') with hle | hle
    · refine (costl_vol_cell_ne hb h hle (by
        linarith [le_abs_self (s ξ j z' - s ξ j z)])).trans ?_
      rw [hconv _ (by linarith)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (le_abs_self _).trans hd
    · have heq : {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
          cellIndex a h (y + s ξ j z') ≠ cellIndex a h (y + s ξ j z)} =
          {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
          cellIndex a h (y + s ξ j z) ≠ cellIndex a h (y + s ξ j z')} := by
        ext y; simp only [Set.mem_ofPred_eq, ne_comm]
      rw [heq]
      refine (costl_vol_cell_ne hb h hle (by
        rw [abs_sub_comm] at hd; linarith [le_abs_self (s ξ j z - s ξ j z')])).trans ?_
      rw [hconv _ (by linarith)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_sub_comm] at hd
      exact (le_abs_self _).trans hd
  have hvol : volume Bad ≤ ENNReal.ofReal (2 ^ J * r * (2 * q a h) * (J * ρ)) := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_sum fun ξ _ => measure_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum fun ξ _ => sum_le_sum fun j _ => hpiece ξ j).trans (le_of_eq ?_)
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast; ring
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have : (0 : ℝ) ≤ J * ρ := by
      have := hzz
      by_cases hJ : J = 0
      · simp [hJ]
      · have hρ0 : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) (hzz ⟨0, by omega⟩)
        positivity
    positivity) hvol

/-- Paper, c:ostrowski-local (proof): two bounded functions which agree at all vertices of the
cube, for all but few bases, have close cube means. -/
lemma costl_cubeMean_replace {J T : ℕ} (f g : ℤ → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1)
    (hg : ∀ y, ‖g y‖ ≤ 1) (b : Fin J → ℤ) :
    ‖cupMean T (complexCube f b) - cupMean T (complexCube g b)‖ ≤
      2 * ∑ ω : Finset (Fin J), (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun n : ℕ =>
        f ((n : ℤ) + ∑ i ∈ ω, b i) ≠ g ((n : ℤ) + ∑ i ∈ ω, b i))).card := by
  classical
  have hcube1 : ∀ (V : ℤ → ℂ), (∀ y, ‖V y‖ ≤ 1) → ∀ y, ‖complexCube V b y‖ ≤ 1 := by
    intro V hV y
    unfold complexCube
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
    rw [cloc_norm_conjugatePow]; exact hV _
  have hpt : ∀ n : ℕ, ‖complexCube f b n - complexCube g b n‖ ≤
      2 * ∑ ω : Finset (Fin J),
        (if f ((n : ℤ) + ∑ i ∈ ω, b i) ≠ g ((n : ℤ) + ∑ i ∈ ω, b i) then (1 : ℝ) else 0) := by
    intro n
    by_cases hall : ∀ ω : Finset (Fin J), f ((n : ℤ) + ∑ i ∈ ω, b i) = g ((n : ℤ) + ∑ i ∈ ω, b i)
    · have : complexCube f b n = complexCube g b n := by
        unfold complexCube
        exact prod_congr rfl fun ω _ => by rw [hall ω]
      rw [this, sub_self, norm_zero]
      positivity
    · push Not at hall
      obtain ⟨ω, hω⟩ := hall
      have h1 : (1 : ℝ) ≤ ∑ ω : Finset (Fin J),
          (if f ((n : ℤ) + ∑ i ∈ ω, b i) ≠ g ((n : ℤ) + ∑ i ∈ ω, b i) then (1 : ℝ) else 0) := by
        have := single_le_sum (s := univ) (f := fun ω : Finset (Fin J) =>
          if f ((n : ℤ) + ∑ i ∈ ω, b i) ≠ g ((n : ℤ) + ∑ i ∈ ω, b i) then (1 : ℝ) else 0)
          (fun ω _ => by split_ifs <;> norm_num) (mem_univ ω)
        simpa [hω] using this
      refine (norm_sub_le _ _).trans ?_
      linarith [hcube1 f hf n, hcube1 g hg n]
  unfold cupMean
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (T : ℝ)⁻¹ * ‖∑ n ∈ Icc 1 T, (complexCube f b n - complexCube g b n)‖ ≤
      (T : ℝ)⁻¹ * ∑ n ∈ Icc 1 T, 2 * ∑ ω : Finset (Fin J),
        (if f ((n : ℤ) + ∑ i ∈ ω, b i) ≠ g ((n : ℤ) + ∑ i ∈ ω, b i) then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun n _ => hpt n))
          (by positivity)
    _ = _ := by
        rw [← mul_sum, sum_comm, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [sum_boole]
        ring

end GelfondSarnak.PisotNumeration.COst
