import GelfondSarnak.LocalLaws.MixedLargeQSZDefs
import GelfondSarnak.PisotNumeration.COstKMeas

/-!
# Mixed character bounds, case Q: the smoothed Zeckendorf lower function

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q: "combine all
Zeckendorf lower windows of each group into one function of the circle coordinate `φv` …
Replace this function by its convolution with the normalized interval of radius `N^{-A_*}`.
The result has modulus at most one and Lipschitz constant `≤ 2N^{A_*}`. It differs only near
`O(φ^{H_z W})` endpoints."

The lower function `x ↦ e(c · z_h(x))` depends only on the level-`h` cell index of `x`
(`costk_Z_eq`), and the level-`h` cells `αu + J_{h,c(u)}`, `u < q_h`, partition the circle
(`cost_partition`). Hence the cell index, and with it `z_h`, is constant on every real interval
`[x, y]` containing no lift `αu + J^+_{h,c(u)} + n` of a right endpoint in `(x, y]`
(`mixedLargeQS2_cellIndex_const`, a version of `PisotNumeration.COst.cost_cellIndex_const` on the real
line without reduction modulo one). This gives the fourth clause of `MixedQZSmoothStatement`;
the other three are general facts about averages of a bounded measurable `1`-periodic function
over intervals of length `2ρ`.

Main result: `mixedQZSmooth_holds : MixedQZSmoothStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst MeasureTheory

/-! ## Cells on the real line -/

/-- A version of `PisotNumeration.COst.cost_cellIndex_const` on the real line: the level-`h` cell index
is constant on `[x, y]` when no lift `αu + J^+_{h,c(u)} + n` of a right cell endpoint lies in
`(x, y]`. Paper: c:ostrowski-arcs (the cells partition the circle). -/
theorem mixedLargeQS2_cellIndex_const {a : ℕ → ℕ} {A : ℕ} (hb : Bounded a A) (h : ℕ)
    {x y : ℝ} (hxy : x ≤ y)
    (hF : ∀ u < q a h, ∀ n : ℤ, ¬ (x < alpha a * u + Jright a h (cflag a h u) + n ∧
      alpha a * u + Jright a h (cflag a h u) + n ≤ y)) :
    cellIndex a h y = cellIndex a h x := by
  obtain ⟨hu, n, hn⟩ := cost_cellIndex_spec hb h x
  obtain ⟨hn1, hn2⟩ := hn
  by_cases hyR : y - alpha a * (cellIndex a h x : ℕ) - n <
      Jright a h (cflag a h (cellIndex a h x))
  · exact cost_cellIndex_eq hb hu ⟨n, by constructor <;> linarith⟩
  · exfalso
    exact hF _ hu n ⟨by linarith, by linarith⟩

/-- `‖y‖ ≤ |y|` for the distance to the nearest integer. -/
theorem mixedLargeQS2_circleNorm_le_abs (y : ℝ) : circleNorm y ≤ |y| := by
  rw [circleNorm_eq_abs_sub_round]
  simpa using round_le y 0

/-- Away from the endpoints the digit sum `z_h` is locally constant: if `x` has circle distance
`> ρ` from all right endpoints `mixedQZBreak h u` (`u < q_h`), then `z_h(t) = z_h(x)` for
`|t - x| ≤ ρ`. -/
theorem mixedLargeQS2_Z_eq_of_far (h : ℕ) {ρ x t : ℝ}
    (hx : ∀ u < q mixedZeckA h, ρ < circleNorm (x - mixedQZBreak h u)) (ht : |t - x| ≤ ρ) :
    costcZ mixedZeckA h t = costcZ mixedZeckA h x := by
  have hb := mixedZeckA_bounded
  rw [costk_Z_eq hb, costk_Z_eq hb]
  have key : ∀ u < q mixedZeckA h, ∀ n : ℤ,
      ρ < |x - (alpha mixedZeckA * u + Jright mixedZeckA h (cflag mixedZeckA h u) + n)| := by
    intro u hu n
    have h1 := hx u hu
    have h2 := mixedLargeQS2_circleNorm_le_abs
      (x - (alpha mixedZeckA * u + Jright mixedZeckA h (cflag mixedZeckA h u) + n))
    have h3 : circleNorm
        (x - (alpha mixedZeckA * u + Jright mixedZeckA h (cflag mixedZeckA h u) + n)) =
        circleNorm (x - mixedQZBreak h u) := by
      rw [show x - (alpha mixedZeckA * u + Jright mixedZeckA h (cflag mixedZeckA h u) + n) =
        (x - mixedQZBreak h u) - n by unfold mixedQZBreak; ring, circleNorm_sub_int]
    linarith
  rcases le_total x t with hxt | htx
  · rw [mixedLargeQS2_cellIndex_const hb h hxt fun u hu n hn => ?_]
    have := key u hu n
    rw [abs_le] at ht
    rw [abs_sub_comm, abs_of_pos (by linarith [hn.1])] at this
    linarith [hn.2]
  · rw [← mixedLargeQS2_cellIndex_const hb h htx fun u hu n hn => ?_]
    have := key u hu n
    rw [abs_le] at ht
    rw [abs_of_nonneg (by linarith [hn.2])] at this
    linarith [hn.1]

/-! ## The lower function -/

theorem mixedLargeQS2_low_norm (c : ℝ) (h : ℕ) (x : ℝ) : ‖mixedQZLow c h x‖ = 1 :=
  costk_norm_eR _

theorem mixedLargeQS2_low_add_one (c : ℝ) (h : ℕ) (x : ℝ) :
    mixedQZLow c h (x + 1) = mixedQZLow c h x := by
  unfold mixedQZLow
  have := costk_Z_add_int mixedZeckA_bounded h x 1
  rw [Int.cast_one] at this
  rw [this]

theorem mixedLargeQS2_low_measurable (c : ℝ) (h : ℕ) : Measurable (mixedQZLow c h) := by
  have hc : Continuous eR := by unfold eR; fun_prop
  exact hc.measurable.comp (measurable_const.mul (costk_Z_measurable mixedZeckA_bounded h))

theorem mixedLargeQS2_low_intervalIntegrable (c : ℝ) (h : ℕ) (a b : ℝ) :
    IntervalIntegrable (mixedQZLow c h) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (mixedLargeQS2_low_measurable c h).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [mixedLargeQS2_low_norm, le_refl]

/-- Interval integrals of the lower function are bounded by the length. -/
theorem mixedLargeQS2_norm_integral_le (c : ℝ) (h : ℕ) (a b : ℝ) :
    ‖∫ t in a..b, mixedQZLow c h t‖ ≤ |b - a| := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := mixedQZLow c h) (a := a) (b := b)
    fun x _ => (mixedLargeQS2_low_norm c h x).le

theorem mixedLargeQS2_norm_inv_two_mul {ρ : ℝ} (hρ : 0 < ρ) :
    ‖(((2 * ρ : ℝ) : ℂ))⁻¹‖ = (2 * ρ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-! ## The four clauses -/

theorem mixedLargeQS2_periodic (c : ℝ) (h : ℕ) (ρ x : ℝ) :
    mixedQZSmooth c h ρ (x + 1) = mixedQZSmooth c h ρ x := by
  unfold mixedQZSmooth
  congr 1
  rw [show x + 1 - ρ = (x - ρ) + 1 by ring, show x + 1 + ρ = (x + ρ) + 1 by ring,
    ← intervalIntegral.integral_comp_add_right]
  simp only [mixedLargeQS2_low_add_one]

theorem mixedLargeQS2_norm_le (c : ℝ) (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ‖mixedQZSmooth c h ρ x‖ ≤ 1 := by
  unfold mixedQZSmooth
  rw [norm_mul, mixedLargeQS2_norm_inv_two_mul hρ]
  have h1 := mixedLargeQS2_norm_integral_le c h (x - ρ) (x + ρ)
  rw [show x + ρ - (x - ρ) = 2 * ρ by ring, abs_of_pos (by positivity)] at h1
  calc (2 * ρ)⁻¹ * ‖∫ t in (x - ρ)..(x + ρ), mixedQZLow c h t‖ ≤ (2 * ρ)⁻¹ * (2 * ρ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem mixedLargeQS2_lipschitz (c : ℝ) (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (x x' : ℝ) :
    ‖mixedQZSmooth c h ρ x - mixedQZSmooth c h ρ x'‖ ≤ ρ⁻¹ * |x - x'| := by
  unfold mixedQZSmooth
  have hI := mixedLargeQS2_low_intervalIntegrable c h
  rw [← mul_sub, intervalIntegral.integral_interval_sub_interval_comm (hI _ _) (hI _ _) (hI _ _),
    norm_mul, mixedLargeQS2_norm_inv_two_mul hρ]
  have h1 := mixedLargeQS2_norm_integral_le c h (x - ρ) (x' - ρ)
  have h2 := mixedLargeQS2_norm_integral_le c h (x + ρ) (x' + ρ)
  rw [show x' - ρ - (x - ρ) = -(x - x') by ring, abs_neg] at h1
  rw [show x' + ρ - (x + ρ) = -(x - x') by ring, abs_neg] at h2
  calc (2 * ρ)⁻¹ * ‖(∫ t in (x - ρ)..(x' - ρ), mixedQZLow c h t) -
        ∫ t in (x + ρ)..(x' + ρ), mixedQZLow c h t‖
      ≤ (2 * ρ)⁻¹ * (|x - x'| + |x - x'|) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = ρ⁻¹ * |x - x'| := by field_simp; ring

theorem mixedLargeQS2_eq_of_far (c : ℝ) (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ)
    (hx : ∀ u < q mixedZeckA h, ρ < circleNorm (x - mixedQZBreak h u)) :
    mixedQZSmooth c h ρ x = mixedQZLow c h x := by
  unfold mixedQZSmooth
  have hcongr : Set.EqOn (mixedQZLow c h) (fun _ => mixedQZLow c h x)
      (Set.uIcc (x - ρ) (x + ρ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht' : |t - x| ≤ ρ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [mixedQZLow, mixedLargeQS2_Z_eq_of_far h hx ht']
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    show x + ρ - (x - ρ) = 2 * ρ by ring, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (by positivity : (2 * ρ : ℝ) ≠ 0)), one_mul]

/-- Paper: `cllt:mixed-translation`, case Q, "The result has modulus at most one and
Lipschitz constant `≤ 2N^{A_*}`. It differs only near … endpoints." (with `ρ = N^{-A_*}`, the
Lipschitz constant here is `ρ⁻¹ = N^{A_*} ≤ 2N^{A_*}`). -/
theorem mixedQZSmooth_holds : MixedQZSmoothStatement := by
  intro c h ρ hρ _
  exact ⟨mixedLargeQS2_periodic c h ρ, mixedLargeQS2_norm_le c h hρ,
    mixedLargeQS2_lipschitz c h hρ, fun x hx => mixedLargeQS2_eq_of_far c h hρ x hx⟩

end GelfondSarnak.LocalLaws
