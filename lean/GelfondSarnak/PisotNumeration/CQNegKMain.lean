import GelfondSarnak.PisotNumeration.CQNegKFinal
import GelfondSarnak.PisotNumeration.CCubeReduce

/-!
# `c:quadratic-cube` (`σ = −1`)

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-cube`: the reduction from a digit-sum selection
`Z` to the canonical digit sum `ccubeZs W`, by `c:window-reading` (a) at `x` and at `Φx` (`Φ` is
Haar measure preserving, `cqn_phi_mp`), as in `ccube_reduce`; together with `cqnk_statementZs`
this gives `cqn_cube_theorem : CQNegCubeTheorem`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

variable (q : CQuadData)

/-- The paired digit sum of a measurable function is measurable. -/
theorem cqnk_pair_measurable (W : ℕ) (s : ℤ) {Z : CTorV q.β → ℤ} (hZ : Measurable Z) :
    Measurable (cqnPair q W s Z) :=
  hZ.add (hZ.comp (cqn_phi_measurable q W s))

/-- The paired digit sums of two functions that agree off `E` agree off a set of measure at most
`2 vol E`. -/
theorem cqnk_pair_replace (W : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) {Z Z' : CTorV q.β → ℤ}
    {E : Set (CTorV q.β)} (hE : ∀ x ∉ E, Z x = Z' x) :
    ∃ E₂ : Set (CTorV q.β), volume E₂ ≤ volume E + volume E ∧
      ∀ x ∉ E₂, cqnPair q W s Z x = cqnPair q W s Z' x := by
  set T := toMeasurable volume E with hT
  refine ⟨E ∪ cqnPhi q W s ⁻¹' T, ?_, fun x hx => ?_⟩
  · refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    rw [(cqn_phi_mp q W hs).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
  · simp only [Set.mem_union, Set.mem_preimage, not_or] at hx
    simp only [cqnPair]
    rw [hE x hx.1, hE _ (fun h => hx.2 (subset_toMeasurable _ _ h))]

/-- Paper: c:quadratic-cube. The statement for the canonical digit sum implies the statement
for every digit-sum selection, via `c:window-reading` (a) at `x` and at `Φx`. -/
theorem cqnk_reduce (hwin : CTorWindowStatement q.β) (hZs : CQNegKStatementZs q) :
    CQNegCubeStatement q := by
  have hP := q.isPisot
  intro r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₀, C₀, hc₀, hmain⟩ := hZs r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₁, C₁', hc₁, W₀, hE⟩ := hwin.1 0 le_rfl
  have hβ : 1 < q.β := hP.2.1
  set M' := max M 0
  set c := min c₀ c₁
  set K := 2 * (2 * 2 ^ J * (r : ℝ) * M' * max C₁' 0)
  refine ⟨c, max C₀ 0 + K + M' * ((q.β : ℝ) ^ W₀) ^ c, lt_min hc₀ hc₁, ?_⟩
  intro W s hs θ μ ν Z hμ hν hZ
  have := hμ.1
  have : ∀ i, IsMarkovKernel (ν i) := hν.1
  set d := distZ ((q.a : ℝ) * θ ⟨0, hr⟩) ^ 2
  have hd0 : 0 ≤ d := sq_nonneg _
  have hd1 : d ≤ 1 := ccube_distZ_sq_le _
  have hQ : (1 : ℝ) ≤ (q.β : ℝ) ^ W := one_le_pow₀ hβ.le
  have hQpos : (0 : ℝ) < (q.β : ℝ) ^ W := by linarith
  have hRpos : 0 < ((q.β : ℝ) ^ W) ^ (-(c * d)) := Real.rpow_pos_of_pos hQpos _
  have hcd : c * d ≤ c := mul_le_of_le_one_right (lt_min hc₀ hc₁).le hd1
  have hμM : μ.real Set.univ ≤ M' := by
    have := hμ.2.1
    rw [Measure.real]
    exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (this.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hZ₂ := cqnk_pair_measurable q W s hZ.1
  have hZs₂ := cqnk_pair_measurable q W s (ccubeZs_measurable (β := q.β) W)
  set F : (Fin r → CTorV q.β) → ℝ := fun c' =>
    ∫ y, ‖∫ x, ccubeProd (cqnPair q W s Z) θ c' y x‖ ∂(Measure.pi fun i => ν i c')
  have hFb := fun c' => ccube_outer_bounds (Z := cqnPair q W s Z) θ ν c'
  have hFint : Integrable F μ :=
    Integrable.of_bound (ccube_outer_sm hZ₂ θ ν).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun c' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFb c').1]; exact (hFb c').2)
  have hFle : ∫ c', F c' ∂μ ≤ M' := by
    calc ∫ c', F c' ∂μ ≤ ∫ _c', (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun c' => (hFb c').1)
            (integrable_const _) (Filter.Eventually.of_forall fun c' => (hFb c').2)
      _ = μ.real Set.univ := by simp
      _ ≤ M' := hμM
  by_cases hW : W₀ ≤ W
  · -- the main case
    obtain ⟨E, hEv, hEq⟩ := hE W hW
    have hZE : ∀ x ∉ E, Z x = ccubeZs W x := by
      intro x hx
      obtain ⟨w, hw⟩ := hEq x hx
      exact ccube_sel_eq_zs hZ (fun κ => hw x (fun i => by simp) κ)
    obtain ⟨E₂, hE₂v, hZE₂⟩ := cqnk_pair_replace q W hs hZE
    have hvol : (volume E₂).toReal ≤ 2 * (max C₁' 0 * ((q.β : ℝ) ^ W) ^ (-c₁)) := by
      have h1 : volume E ≤ ENNReal.ofReal (max C₁' 0 * ((q.β : ℝ) ^ W) ^ (-c₁)) :=
        hEv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hQpos.le _)))
      have h2 := hE₂v.trans (add_le_add h1 h1)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
      have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
      linarith
    set G : (Fin r → CTorV q.β) → ℝ := fun c' =>
      ∫ y, ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c' y x‖ ∂(Measure.pi fun i => ν i c')
    have hGb := fun c' => ccube_outer_bounds (Z := cqnPair q W s (ccubeZs W)) θ ν c'
    have hGint : Integrable G μ :=
      Integrable.of_bound (ccube_outer_sm hZs₂ θ ν).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun c' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGb c').1]; exact (hGb c').2)
    set err := 2 * 2 ^ J * (r : ℝ) * (volume E₂).toReal
    have herr0 : 0 ≤ err := by positivity
    have hFG : ∀ c', F c' ≤ G c' + err := by
      intro c'
      have hint : ∀ Z₀ : CTorV q.β → ℤ, Measurable Z₀ → Integrable
          (fun y => ‖∫ x, ccubeProd Z₀ θ c' y x‖) (Measure.pi fun i => ν i c') := by
        intro Z₀ hZ₀
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun y => ?_)
        · have hm : Measurable fun p : (Fin J → CTorV q.β) × CTorV q.β =>
              ccubeProd Z₀ θ c' p.1 p.2 :=
            ccubeProd_measurable hZ₀ θ measurable_const measurable_snd measurable_fst
          exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).norm
            |>.aestronglyMeasurable
        · rw [norm_norm]; exact ccube_inner_le Z₀ θ c' y
      calc F c' ≤ ∫ y, (‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c' y x‖ + err)
            ∂(Measure.pi fun i => ν i c') :=
            integral_mono (hint _ hZ₂) ((hint _ hZs₂).add (integrable_const _))
              fun y => ccube_integral_replace hZ₂ hZs₂ hZE₂ θ c' y
        _ = G c' + err := by
            rw [integral_add (hint _ hZs₂) (integrable_const _)]
            simp [G]
    have h1 : ∫ c', F c' ∂μ ≤ ∫ c', G c' ∂μ + M' * err := by
      calc ∫ c', F c' ∂μ ≤ ∫ c', (G c' + err) ∂μ :=
            integral_mono hFint (hGint.add (integrable_const _)) hFG
        _ = ∫ c', G c' ∂μ + μ.real Set.univ * err := by
            rw [integral_add hGint (integrable_const _)]; simp
        _ ≤ ∫ c', G c' ∂μ + M' * err := by gcongr
    have h2 := hmain W s hs θ μ ν hμ hν
    have h2' : ∫ c', G c' ∂μ ≤ max C₀ 0 * ((q.β : ℝ) ^ W) ^ (-(c * d)) := by
      refine h2.trans ?_
      calc C₀ * ((q.β : ℝ) ^ W) ^ (-(c₀ * d)) ≤ max C₀ 0 * ((q.β : ℝ) ^ W) ^ (-(c₀ * d)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
        _ ≤ max C₀ 0 * ((q.β : ℝ) ^ W) ^ (-(c * d)) :=
            mul_le_mul_of_nonneg_left (ccube_rpow_neg_mono hQ
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hd0)) (le_max_right _ _)
    have h3 : M' * err ≤ K * ((q.β : ℝ) ^ W) ^ (-(c * d)) := by
      have hc1 : ((q.β : ℝ) ^ W) ^ (-c₁) ≤ ((q.β : ℝ) ^ W) ^ (-(c * d)) :=
        ccube_rpow_neg_mono hQ (hcd.trans (min_le_right _ _))
      have hM'0 : 0 ≤ M' := le_max_right _ _
      calc M' * err ≤ M' * (2 * 2 ^ J * (r : ℝ) *
            (2 * (max C₁' 0 * ((q.β : ℝ) ^ W) ^ (-c₁)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (by positivity)) hM'0
        _ ≤ M' * (2 * 2 ^ J * (r : ℝ) * (2 * (max C₁' 0 * ((q.β : ℝ) ^ W) ^ (-(c * d))))) := by
            gcongr
        _ = K * ((q.β : ℝ) ^ W) ^ (-(c * d)) := by simp only [K]; ring
    have h4 : 0 ≤ M' * ((q.β : ℝ) ^ W₀) ^ c * ((q.β : ℝ) ^ W) ^ (-(c * d)) := by
      have := le_max_right M 0
      positivity
    show ∫ c', F c' ∂μ ≤ _
    nlinarith
  · -- small `W`: the trivial bound
    push Not at hW
    have hQ0 : (1 : ℝ) ≤ (q.β : ℝ) ^ W₀ := one_le_pow₀ hβ.le
    have hlow : 1 ≤ ((q.β : ℝ) ^ W₀) ^ c * ((q.β : ℝ) ^ W) ^ (-(c * d)) := by
      have hc0 : 0 ≤ c := (lt_min hc₀ hc₁).le
      have e1 : ((q.β : ℝ) ^ W) ^ (-(c * d)) ≥ ((q.β : ℝ) ^ W₀) ^ (-c) := by
        calc ((q.β : ℝ) ^ W₀) ^ (-c) ≤ ((q.β : ℝ) ^ W) ^ (-c) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
              exact inv_anti₀ (Real.rpow_pos_of_pos hQpos _)
                (Real.rpow_le_rpow hQpos.le (pow_le_pow_right₀ hβ.le hW.le) hc0)
          _ ≤ ((q.β : ℝ) ^ W) ^ (-(c * d)) := ccube_rpow_neg_mono hQ hcd
      have e2 : ((q.β : ℝ) ^ W₀) ^ c * ((q.β : ℝ) ^ W₀) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
      have : 0 ≤ ((q.β : ℝ) ^ W₀) ^ c := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hK0 : 0 ≤ K := by positivity
    have hC0 : 0 ≤ max C₀ 0 * ((q.β : ℝ) ^ W) ^ (-(c * d)) :=
      mul_nonneg (le_max_right _ _) hRpos.le
    show ∫ c', F c' ∂μ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hlow hM'0]

/-- Paper: c:quadratic-cube, for every quadratic unit of negative norm, with Barge's weak
finiteness as the only hypothesis. -/
theorem cqn_cube_theorem : CQNegCubeTheorem := by
  intro hW q hq
  exact cqnk_reduce q (ctor_strandB hW q.isPisot).2.2.2.2.2.2.2 (cqnk_statementZs q hW hq)

end GelfondSarnak.PisotNumeration
