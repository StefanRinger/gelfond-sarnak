import GelfondSarnak.PisotNumeration.CCubeMeas

/-!
# Replacing the selection `Z` by the canonical digit sum (`c:cube`)

Paper, Appendix `pisot.tex`, proof of `c:cube`: the selected digit sum `Z` and the canonical
one `ccubeZs` (the common digits of all codings) agree off the exceptional set of
`c:window-reading` (a). The cube product only reads `Z` at `2^J r` translates of the Haar
variable `x`, so the two cube integrals differ by at most `2 · 2^J r · vol(E)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Off the exceptional set of `c:window-reading` (a) every selection equals `ccubeZs`. -/
theorem ccube_sel_eq_zs {W : ℕ} {Z : CTorV β → ℤ} (hZ : CCubeDigitSel β W Z) {q : CTorV β}
    {w : List ℕ} (hq : ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = w) : Z q = ccubeZs W q := by
  obtain ⟨κ, hκ⟩ := hZ.2 q
  rw [hκ, ccubeZs_eq_of_agree κ]
  rintro _ ⟨κ', rfl⟩
  rw [hq κ', hq κ]

theorem ccube_vertex_add (x : CTorV β) {J : ℕ} (y : Fin J → CTorV β) (ω : Fin J → Bool)
    (s : CTorV β) : ccubeVertex x y ω + s = x + (ccubeVertex 0 y ω + s) := by
  unfold ccubeVertex; abel

/-- Pointwise comparison of the two cube products. -/
theorem ccube_prod_sub_le {r J : ℕ} {Z Z' : CTorV β → ℤ} {E : Set (CTorV β)}
    (hE : ∀ q ∉ E, Z q = Z' q) (θ : Fin r → ℝ) (c : Fin r → CTorV β) (y : Fin J → CTorV β)
    (x : CTorV β) : ‖ccubeProd Z θ c y x - ccubeProd Z' θ c y x‖ ≤
      ∑ ω : Fin J → Bool, ∑ j,
        2 * E.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω + c j)) := by
  classical
  by_cases h : ∀ ω : Fin J → Bool, ∀ j, x + (ccubeVertex 0 y ω + c j) ∉ E
  · have heq : ccubeProd Z θ c y x = ccubeProd Z' θ c y x := by
      unfold ccubeProd ccubeF
      refine Finset.prod_congr rfl fun ω _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ccube_vertex_add, hE _ (h ω j)]
    rw [heq, sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · push Not at h
    obtain ⟨ω, j, hm⟩ := h
    have h2 : ‖ccubeProd Z θ c y x - ccubeProd Z' θ c y x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [ccubeProd_norm, ccubeProd_norm]; norm_num
    refine h2.trans ?_
    have hnn : ∀ ω' : Fin J → Bool, ∀ j' : Fin r,
        (0 : ℝ) ≤ 2 * E.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω' + c j')) :=
      fun _ _ =>
      mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    calc (2 : ℝ) = 2 * E.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω + c j)) := by
          rw [Set.indicator_of_mem hm]; simp
      _ ≤ ∑ j', 2 * E.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω + c j')) :=
          Finset.single_le_sum (f := fun j' => 2 * E.indicator (1 : CTorV β → ℝ)
            (x + (ccubeVertex 0 y ω + c j'))) (fun j' _ => hnn ω j') (Finset.mem_univ j)
      _ ≤ ∑ ω', ∑ j', 2 * E.indicator (1 : CTorV β → ℝ) (x + (ccubeVertex 0 y ω' + c j')) :=
          Finset.single_le_sum (f := fun ω' => ∑ j', 2 * E.indicator (1 : CTorV β → ℝ)
            (x + (ccubeVertex 0 y ω' + c j'))) (fun ω' _ => Finset.sum_nonneg fun j' _ =>
              hnn ω' j') (Finset.mem_univ ω)

/-- Paper: c:cube (replacement of the selection). The cube integrals of two digit-sum
functions agreeing off `E` differ by at most `2 · 2^J · r · vol(E)`. -/
theorem ccube_integral_replace {r J : ℕ} {Z Z' : CTorV β → ℤ} (hZ : Measurable Z)
    (hZ' : Measurable Z') {E : Set (CTorV β)} (hE : ∀ q ∉ E, Z q = Z' q) (θ : Fin r → ℝ)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) :
    ‖∫ x, ccubeProd Z θ c y x‖ ≤
      ‖∫ x, ccubeProd Z' θ c y x‖ + 2 * 2 ^ J * r * (volume E).toReal := by
  classical
  set E' := toMeasurable volume E
  have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hE'v : volume E' = volume E := measure_toMeasurable E
  have hE'' : ∀ q ∉ E', Z q = Z' q := fun q hq => hE q fun h => hq (subset_toMeasurable _ _ h)
  have hm : ∀ Z₀ : CTorV β → ℤ, Measurable Z₀ → Measurable fun x => ccubeProd Z₀ θ c y x :=
    fun Z₀ h => ccubeProd_measurable h θ measurable_const measurable_id measurable_const
  have hint : ∀ Z₀ : CTorV β → ℤ, Measurable Z₀ → Integrable (fun x => ccubeProd Z₀ θ c y x) :=
    fun Z₀ h => Integrable.of_bound (hm Z₀ h).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (ccubeProd_norm Z₀ θ c y x).le)
  have hind : ∀ s : CTorV β, Integrable fun x => E'.indicator (1 : CTorV β → ℝ) (x + s) := by
    intro s
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · exact ((measurable_const.indicator hE'm).comp (measurable_id.add_const s))
        |>.aestronglyMeasurable
    · simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> simp
  have hval : ∀ s : CTorV β, ∫ x, E'.indicator (1 : CTorV β → ℝ) (x + s) = (volume E).toReal := by
    intro s
    rw [integral_add_right_eq_self (fun x => E'.indicator (1 : CTorV β → ℝ) x) s,
      integral_indicator_one hE'm, Measure.real, hE'v]
  have hdiff : ‖(∫ x, ccubeProd Z θ c y x) - ∫ x, ccubeProd Z' θ c y x‖ ≤
      2 * 2 ^ J * r * (volume E).toReal := by
    rw [← integral_sub (hint Z hZ) (hint Z' hZ')]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      (integrable_finsetSum _ fun ω _ => integrable_finsetSum _ fun j _ =>
        (hind _).const_mul 2)
      (Filter.Eventually.of_forall fun x => ccube_prod_sub_le hE'' θ c y x)).trans_eq ?_
    rw [integral_finsetSum _ fun ω _ => integrable_finsetSum _ fun j _ => (hind _).const_mul 2]
    simp_rw [integral_finsetSum _ fun j _ => (hind _).const_mul 2, integral_const_mul, hval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
    push_cast
    ring
  have := norm_sub_norm_le (∫ x, ccubeProd Z θ c y x) (∫ x, ccubeProd Z' θ c y x)
  linarith

end GelfondSarnak.PisotNumeration
