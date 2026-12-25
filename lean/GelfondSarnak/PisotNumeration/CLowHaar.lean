import GelfondSarnak.PisotNumeration.CLowGrid

/-!
# Haar replacement for cell-wise constant functions

Paper, c:pisot-lower-elimination (proof): "use discrepancy on a grid of denominator
`⌈Q^{15}⌉` … the base point is replaced by Haar measure".

`clow_haar_replace`: for a linear flow `n ↦ π(γ + nθ)` with resonances through `K` at least `δ_r`
and a measurable function `F` bounded by one that is constant on every cell of denominator `N_g`
outside a set `B` of bad cells, the flow mean of `F` over `n < T` differs from its Haar
integral by at most `2 #B N_g^{-|ι|} + N_g^{|ι|} (err + err)`, where `err` is the per-cell
discrepancy of `clow_cell_count`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem clow_cells_cover {N : ℕ} (hN : 0 < N) :
    (Set.univ : Set (UnitAddTorus ι)) = ⋃ g : ι → Fin N, clowCell N g := by
  ext x
  simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
  exact ⟨_, clow_mem_cell_idx hN x⟩


theorem clow_integral_cells {N : ℕ} (hN : 0 < N) (F : UnitAddTorus ι → ℂ)
    (hF : Integrable F) :
    ∫ x, F x = ∑ g : ι → Fin N, ∫ x in clowCell N g, F x := by
  rw [← integral_biUnion_finset (Finset.univ) (fun g _ => clowCell_measurable N g)
    (fun g _ g' _ h => clow_cell_disjoint h) (fun g _ => hF.integrableOn)]
  simp only [Finset.mem_univ, Set.iUnion_true]
  rw [← clow_cells_cover hN, Measure.restrict_univ]


theorem clow_cell_volume_real {N : ℕ} (hN : 0 < N) (g : ι → Fin N) :
    (volume (clowCell N g)).toReal = (1 / (N : ℝ)) ^ Fintype.card ι := by
  rw [clowCell_volume hN g, ENNReal.toReal_ofReal (by positivity)]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): Haar replacement for cell-wise constant
functions along a linear flow. -/
theorem clow_haar_replace {Ng T K : ℕ} (hNg : 0 < Ng) (hT : 0 < T) {δr : ℝ} (hδr : 0 < δr)
    (θ γ : ι → ℝ)
    (hres : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δr ≤ dZ (dotR k θ))
    (F : UnitAddTorus ι → ℂ) (hFm : Measurable F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (B : Finset (ι → Fin Ng))
    (hconst : ∀ g ∉ B, ∀ x ∈ clowCell Ng g, ∀ x' ∈ clowCell Ng g, F x = F x') :
    ‖(T : ℂ)⁻¹ * ∑ n ∈ range T, F (ctorProj fun i => γ i + n * θ i) - ∫ x, F x‖ ≤
      2 * (B.card * (1 / (Ng : ℝ)) ^ Fintype.card ι) + (Ng : ℝ) ^ Fintype.card ι *
        (18 * Fintype.card ι / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δr * T)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set err := 18 * Fintype.card ι / Real.sqrt (K + 1) +
    ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δr * T) with herr
  set v := (1 / (Ng : ℝ)) ^ Fintype.card ι with hv
  have hv0 : 0 ≤ v := by positivity
  have herr0 : 0 ≤ err := by positivity
  set x : ℕ → UnitAddTorus ι := fun n => ctorProj fun i => γ i + n * θ i with hx
  set cnt : (ι → Fin Ng) → ℕ := fun g => ((range T).filter fun n => x n ∈ clowCell Ng g).card
  have hcnt : ∀ g, |(cnt g : ℝ) / T - v| ≤ err := fun g => clow_cell_count hNg hT hδr θ γ hres g
  have hFi : Integrable F := by
    refine Integrable.of_bound hFm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hF1)
  -- the flow sum over cells
  have hsum : ∑ n ∈ range T, F (x n) = ∑ g : ι → Fin Ng,
      ∑ n ∈ (range T).filter (fun n => x n ∈ clowCell Ng g), F (x n) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro hn; exact ⟨_, hn, clow_mem_cell_idx hNg _⟩
      · rintro ⟨_, hn, _⟩; exact hn
    · intro g _ g' _ h
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn hn'
      exact Set.disjoint_left.1 (clow_cell_disjoint h) (Finset.mem_filter.1 hn).2
        (Finset.mem_filter.1 hn').2
  rw [hsum, clow_integral_cells hNg F hFi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- the cell-wise estimate
  have hcell : ∀ g, ‖(T : ℂ)⁻¹ * ∑ n ∈ (range T).filter (fun n => x n ∈ clowCell Ng g), F (x n) -
      ∫ y in clowCell Ng g, F y‖ ≤ (if g ∈ B then 2 * v else 0) + err := by
    intro g
    have hvol : (volume (clowCell Ng g)).toReal = v := clow_cell_volume_real hNg g
    by_cases hg : g ∈ B
    · rw [if_pos hg]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(T : ℂ)⁻¹ * ∑ n ∈ (range T).filter (fun n => x n ∈ clowCell Ng g), F (x n)‖ ≤
          (cnt g : ℝ) / T := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hT0.le
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ (range T).filter (fun n => x n ∈ clowCell Ng g), ‖F (x n)‖
            ≤ ∑ _n ∈ (range T).filter (fun n => x n ∈ clowCell Ng g), (1 : ℝ) :=
              Finset.sum_le_sum fun n _ => hF1 _
          _ = cnt g := by simp [cnt]
      have h2 : ‖∫ y in clowCell Ng g, F y‖ ≤ v := by
        refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
        · exact Filter.Eventually.of_forall hF1
        · rw [Measure.real, Measure.restrict_apply_univ, hvol, one_mul]
      have h3 := (abs_le.1 (hcnt g)).2
      linarith
    · rw [if_neg hg, zero_add]
      -- `F` is constant on the cell
      by_cases hne : (clowCell Ng g).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hFc : ∀ y ∈ clowCell Ng g, F y = F x₀ := fun y hy => hconst g hg y hy x₀ hx₀
        have e1 : ∑ n ∈ (range T).filter (fun n => x n ∈ clowCell Ng g), F (x n) =
            (cnt g : ℂ) * F x₀ := by
          rw [Finset.sum_congr rfl fun n hn => hFc _ (Finset.mem_filter.1 hn).2,
            Finset.sum_const, nsmul_eq_mul]
        have e2 : ∫ y in clowCell Ng g, F y = (v : ℂ) * F x₀ := by
          rw [setIntegral_congr_fun (clowCell_measurable Ng g) hFc, setIntegral_const,
            Measure.real, hvol]
          simp
        rw [e1, e2, ← mul_assoc, ← sub_mul, norm_mul]
        have : ‖(T : ℂ)⁻¹ * (cnt g : ℂ) - (v : ℂ)‖ = |(cnt g : ℝ) / T - v| := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1
          push_cast
          ring
        rw [this]
        calc |(cnt g : ℝ) / T - v| * ‖F x₀‖ ≤ err * 1 :=
              mul_le_mul (hcnt g) (hF1 x₀) (norm_nonneg _) herr0
          _ = err := mul_one _
      · have hempty : clowCell Ng g = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
        have e1 : (range T).filter (fun n => x n ∈ clowCell Ng g) = ∅ := by
          ext n; simp [hempty]
        rw [e1, hempty]
        simp [herr0]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun g _ => hcell g).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (ι → Fin Ng) : ℝ) = (Ng : ℝ) ^ Fintype.card ι := by
    simp [Fintype.card_fun]
  rw [hcard]
  have hB : ∑ g : ι → Fin Ng, (if g ∈ B then 2 * v else 0) = 2 * (B.card * v) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun g => g ∈ B) = B := by ext g; simp
    rw [this]; ring
  rw [hB]

end GelfondSarnak.PisotNumeration
