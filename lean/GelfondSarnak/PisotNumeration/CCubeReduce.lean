import GelfondSarnak.PisotNumeration.CCubeReplace
import GelfondSarnak.PisotNumeration.CTorMain
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Reduction of `c:cube` to the canonical digit sum

`CCubeStatementZs` is `CCubeStatement` with the selection `Z` replaced by the canonical digit sum
`ccubeZs W` (the common digits of all codings on `[W, 2W)`). By `c:window-reading` (a) and
`ccube_integral_replace` the two statements are equivalent up to an error
`≤ 2 · 2^J r M · C Q^{−c}`, which is absorbed in the bound since `‖·‖_ℤ ≤ 1/2`
(`ccube_reduce`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The product kernel of the directions -/

theorem ccube_pi_measurable {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Kernel X (CTorV β)) [∀ i, IsMarkovKernel (ν i)] :
    Measurable fun c : X => Measure.pi fun i => ν i c := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => Kernel.measurable_coe (ν i) (ht i (Set.mem_univ i))

/-- The independent directions `c ↦ ⊗ᵢ ν_i(c)` as a Markov kernel. -/
def ccubePiKernel {X : Type*} [MeasurableSpace X] {J : ℕ} (ν : Fin J → Kernel X (CTorV β))
    [∀ i, IsMarkovKernel (ν i)] : Kernel X (Fin J → CTorV β) :=
  ⟨fun c => Measure.pi fun i => ν i c, ccube_pi_measurable ν⟩

theorem ccubePiKernel_apply {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Kernel X (CTorV β)) [∀ i, IsMarkovKernel (ν i)] (c : X) :
    ccubePiKernel ν c = Measure.pi fun i => ν i c := rfl

instance ccubePiKernel_isMarkov {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Kernel X (CTorV β)) [∀ i, IsMarkovKernel (ν i)] :
    IsMarkovKernel (ccubePiKernel ν) :=
  ⟨fun c => by rw [ccubePiKernel_apply]; infer_instance⟩

/-! ### Measurability of the cube integrand -/

theorem ccube_inner_sm {r J : ℕ} {Z : CTorV β → ℤ} (hZ : Measurable Z) (θ : Fin r → ℝ) :
    StronglyMeasurable fun p : (Fin r → CTorV β) × (Fin J → CTorV β) =>
      ‖∫ x, ccubeProd Z θ p.1 p.2 x‖ := by
  have hm : Measurable fun q : ((Fin r → CTorV β) × (Fin J → CTorV β)) × CTorV β =>
      ccubeProd Z θ q.1.1 q.1.2 q.2 :=
    ccubeProd_measurable hZ θ (measurable_fst.comp measurable_fst) measurable_snd
      (measurable_snd.comp measurable_fst)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).norm

theorem ccube_outer_sm {r J : ℕ} {Z : CTorV β → ℤ} (hZ : Measurable Z) (θ : Fin r → ℝ)
    (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) [∀ i, IsMarkovKernel (ν i)] :
    StronglyMeasurable fun c : Fin r → CTorV β =>
      ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) := by
  have := (ccube_inner_sm (J := J) hZ θ).integral_kernel_prod_right' (κ := ccubePiKernel ν)
  exact this

theorem ccube_inner_le {r J : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) : ‖∫ x, ccubeProd Z θ c y x‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [ccubeProd_norm, integral_const, smul_eq_mul, mul_one, probReal_univ, le_refl]

theorem ccube_outer_bounds {r J : ℕ} {Z : CTorV β → ℤ} (θ : Fin r → ℝ)
    (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) [∀ i, IsMarkovKernel (ν i)]
    (c : Fin r → CTorV β) :
    0 ≤ ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) ∧
      ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c) ≤ 1 := by
  refine ⟨integral_nonneg fun _ => norm_nonneg _, ?_⟩
  calc ∫ y, ‖∫ x, ccubeProd Z θ c y x‖ ∂(Measure.pi fun i => ν i c)
      ≤ ∫ _y, (1 : ℝ) ∂(Measure.pi fun i => ν i c) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun y => ccube_inner_le Z θ c y)
    _ = 1 := by simp

/-! ### The reduction -/

variable (β) in
/-- `c:cube` for the canonical digit sum `ccubeZs W` (the common digits on `[W, 2W)` of all
codings of depth `2W`). -/
def CCubeStatementZs : Prop :=
  ∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ Cdom C₁ CF M : ℝ, ∃ c C : ℝ, 0 < c ∧
      ∀ (W : ℕ) (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV β))
        (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)),
        CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
        ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-(c * distZ ((resonanceD β : ℝ) * θ ⟨0, hr⟩) ^ 2))

theorem ccube_distZ_sq_le (t : ℝ) : distZ t ^ 2 ≤ 1 := by
  have h1 : distZ t ≤ 1 / 2 := abs_sub_round t
  have h0 : 0 ≤ distZ t := abs_nonneg _
  nlinarith

/-- `Q^{−a} ≤ Q^{−b}` for `Q ≥ 1`, `b ≤ a`. -/
theorem ccube_rpow_neg_mono {Q a b : ℝ} (hQ : 1 ≤ Q) (hab : b ≤ a) : Q ^ (-a) ≤ Q ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- Paper: c:cube. The statement for the canonical digit sum implies the statement for every
selection, via `c:window-reading` (a). -/
theorem ccube_reduce (hP : IsPisot β) (hwin : CTorWindowStatement β) (hZs : CCubeStatementZs β) :
    CCubeStatement β := by
  intro r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₀, C₀, hc₀, hmain⟩ := hZs r J hr hJ η hη hη' Cdom C₁ CF M
  obtain ⟨c₁, C₁', hc₁, W₀, hE⟩ := hwin.1 0 le_rfl
  have hβ : 1 < β := hP.2.1
  set M' := max M 0
  set c := min c₀ c₁
  set K := 2 * 2 ^ J * (r : ℝ) * M' * max C₁' 0
  refine ⟨c, max C₀ 0 + K + M' * ((β : ℝ) ^ W₀) ^ c, lt_min hc₀ hc₁, ?_⟩
  intro W θ μ ν Z hμ hν hZ
  have := hμ.1
  have : ∀ i, IsMarkovKernel (ν i) := hν.1
  set d := distZ ((resonanceD β : ℝ) * θ ⟨0, hr⟩) ^ 2
  have hd0 : 0 ≤ d := sq_nonneg _
  have hd1 : d ≤ 1 := ccube_distZ_sq_le _
  have hQ : (1 : ℝ) ≤ (β : ℝ) ^ W := one_le_pow₀ hβ.le
  have hQpos : (0 : ℝ) < (β : ℝ) ^ W := by linarith
  have hRpos : 0 < ((β : ℝ) ^ W) ^ (-(c * d)) := Real.rpow_pos_of_pos hQpos _
  have hcd : c * d ≤ c := mul_le_of_le_one_right (lt_min hc₀ hc₁).le hd1
  have hμM : μ.real Set.univ ≤ M' := by
    have := hμ.2.1
    rw [Measure.real]
    exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (this.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  set F : (Fin r → CTorV β) → ℝ := fun c' =>
    ∫ y, ‖∫ x, ccubeProd Z θ c' y x‖ ∂(Measure.pi fun i => ν i c')
  have hFb := fun c' => ccube_outer_bounds (Z := Z) θ ν c'
  have hFint : Integrable F μ :=
    Integrable.of_bound (ccube_outer_sm hZ.1 θ ν).aestronglyMeasurable 1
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
    have hZE : ∀ q ∉ E, Z q = ccubeZs W q := by
      intro q hq
      obtain ⟨w, hw⟩ := hEq q hq
      exact ccube_sel_eq_zs hZ (fun κ => hw q (fun i => by simp) κ)
    have hvol : (volume E).toReal ≤ max C₁' 0 * ((β : ℝ) ^ W) ^ (-c₁) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hEv.trans
        (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
    set G : (Fin r → CTorV β) → ℝ := fun c' =>
      ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c' y x‖ ∂(Measure.pi fun i => ν i c')
    have hGb := fun c' => ccube_outer_bounds (Z := ccubeZs W) θ ν c'
    have hGint : Integrable G μ :=
      Integrable.of_bound (ccube_outer_sm (ccubeZs_measurable W) θ ν).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun c' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGb c').1]; exact (hGb c').2)
    set err := 2 * 2 ^ J * (r : ℝ) * (volume E).toReal
    have herr0 : 0 ≤ err := by positivity
    have hFG : ∀ c', F c' ≤ G c' + err := by
      intro c'
      have hint : ∀ Z₀ : CTorV β → ℤ, Measurable Z₀ → Integrable
          (fun y => ‖∫ x, ccubeProd Z₀ θ c' y x‖) (Measure.pi fun i => ν i c') := by
        intro Z₀ hZ₀
        refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun y => ?_)
        · have hm : Measurable fun q : (Fin J → CTorV β) × CTorV β =>
              ccubeProd Z₀ θ c' q.1 q.2 :=
            ccubeProd_measurable hZ₀ θ measurable_const measurable_snd measurable_fst
          exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).norm
            |>.aestronglyMeasurable
        · rw [norm_norm]; exact ccube_inner_le Z₀ θ c' y
      calc F c' ≤ ∫ y, (‖∫ x, ccubeProd (ccubeZs W) θ c' y x‖ + err)
            ∂(Measure.pi fun i => ν i c') :=
            integral_mono (hint Z hZ.1) ((hint _ (ccubeZs_measurable W)).add (integrable_const _))
              fun y => ccube_integral_replace hZ.1 (ccubeZs_measurable W) hZE θ c' y
        _ = G c' + err := by
            rw [integral_add (hint _ (ccubeZs_measurable W)) (integrable_const _)]
            simp [G]
    have h1 : ∫ c', F c' ∂μ ≤ ∫ c', G c' ∂μ + M' * err := by
      calc ∫ c', F c' ∂μ ≤ ∫ c', (G c' + err) ∂μ :=
            integral_mono hFint (hGint.add (integrable_const _)) hFG
        _ = ∫ c', G c' ∂μ + μ.real Set.univ * err := by
            rw [integral_add hGint (integrable_const _)]; simp
        _ ≤ ∫ c', G c' ∂μ + M' * err := by gcongr
    have h2 := hmain W θ μ ν hμ hν
    have h2' : ∫ c', G c' ∂μ ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-(c * d)) := by
      refine h2.trans ?_
      calc C₀ * ((β : ℝ) ^ W) ^ (-(c₀ * d)) ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-(c₀ * d)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)
        _ ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-(c * d)) :=
            mul_le_mul_of_nonneg_left (ccube_rpow_neg_mono hQ
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hd0)) (le_max_right _ _)
    have h3 : M' * err ≤ K * ((β : ℝ) ^ W) ^ (-(c * d)) := by
      have hc1 : ((β : ℝ) ^ W) ^ (-c₁) ≤ ((β : ℝ) ^ W) ^ (-(c * d)) :=
        ccube_rpow_neg_mono hQ (hcd.trans (min_le_right _ _))
      have hM'0 : 0 ≤ M' := le_max_right _ _
      calc M' * err ≤ M' * (2 * 2 ^ J * (r : ℝ) * (max C₁' 0 * ((β : ℝ) ^ W) ^ (-c₁))) := by
            gcongr
            simp only [err]
            gcongr
        _ ≤ M' * (2 * 2 ^ J * (r : ℝ) * (max C₁' 0 * ((β : ℝ) ^ W) ^ (-(c * d)))) := by
            gcongr
        _ = K * ((β : ℝ) ^ W) ^ (-(c * d)) := by simp only [K]; ring
    have h4 : 0 ≤ M' * ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W) ^ (-(c * d)) := by
      have := le_max_right M 0
      positivity
    show ∫ c', F c' ∂μ ≤ _
    nlinarith
  · -- small `W`: the trivial bound
    push Not at hW
    have hQ0 : (1 : ℝ) ≤ (β : ℝ) ^ W₀ := one_le_pow₀ hβ.le
    have hlow : 1 ≤ ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W) ^ (-(c * d)) := by
      have hc0 : 0 ≤ c := (lt_min hc₀ hc₁).le
      have e1 : ((β : ℝ) ^ W) ^ (-(c * d)) ≥ ((β : ℝ) ^ W₀) ^ (-c) := by
        calc ((β : ℝ) ^ W₀) ^ (-c) ≤ ((β : ℝ) ^ W) ^ (-c) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
              exact inv_anti₀ (Real.rpow_pos_of_pos hQpos _)
                (Real.rpow_le_rpow hQpos.le (pow_le_pow_right₀ hβ.le hW.le) hc0)
          _ ≤ ((β : ℝ) ^ W) ^ (-(c * d)) := ccube_rpow_neg_mono hQ hcd
      have e2 : ((β : ℝ) ^ W₀) ^ c * ((β : ℝ) ^ W₀) ^ (-c) = 1 := by
        rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
      have : 0 ≤ ((β : ℝ) ^ W₀) ^ c := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hK0 : 0 ≤ K := by positivity
    have hC0 : 0 ≤ max C₀ 0 * ((β : ℝ) ^ W) ^ (-(c * d)) :=
      mul_nonneg (le_max_right _ _) hRpos.le
    show ∫ c', F c' ∂μ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hlow hM'0]

/-- Paper: c:cube. `CCubeTheorem` follows from its version for the canonical digit sum
(window reading (a), `ctor_strandB`). -/
theorem ccube_theorem_of_zs
    (h : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CCubeStatementZs β) : CCubeTheorem := by
  intro hW β _ hP hβ
  exact ccube_reduce hP (ctor_strandB hW hP).2.2.2.2.2.2.2 (h hW β hP hβ)

end GelfondSarnak.PisotNumeration
