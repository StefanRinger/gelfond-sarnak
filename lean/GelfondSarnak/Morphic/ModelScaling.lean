import GelfondSarnak.Morphic.FlatnessReduction

/-!
# Models at all heights along one sequence

Paper, proof of Theorem `d:weight-spectrum`: "Height is uniform on `[0, c]`, and `η_{c'}` is the
normalized restriction of `η_c` to `x ≤ c'`."

For a limit `ξ = η_c` of the samples `1 ≤ n ≤ ⌊cN_j⌋` and `0 < c' ≤ c`, the samples
`1 ≤ n ≤ ⌊c'N_j⌋` converge along the same sequence, to the normalized restriction of `ξ` to
`x ≤ c'` (`IsPointLimit.heightRestrict`). The proof rescales the height by `c⁻¹`, which turns
`η_c` into a common model at height one for the windows `⌊cN_j⌋` (`IsModelLimit.heightLimit_eq`
applies there), and uses that windows differing by a bounded amount, and uniformly close sample
points, give the same limits.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate BoundedContinuousFunction

/-! ### Height scaling -/

/-- Multiplication of the height by `s`. -/
def heightScale (s : ℝ) (ω : ModelPt) : ModelPt := (s * ω.1, ω.2)

theorem continuous_heightScale (s : ℝ) : Continuous (heightScale s) :=
  (continuous_const.mul continuous_fst).prodMk continuous_snd

theorem heightScale_heightScale (s s' : ℝ) (ω : ModelPt) :
    heightScale s (heightScale s' ω) = heightScale (s * s') ω := by
  simp only [heightScale, mul_assoc]

theorem heightScale_inv_cancel {s : ℝ} (hs : s ≠ 0) (ω : ModelPt) :
    heightScale s (heightScale s⁻¹ ω) = ω := by
  rw [heightScale_heightScale, mul_inv_cancel₀ hs]
  simp [heightScale]

/-- Images of point limits under continuous maps. -/
theorem IsPointLimit.map_continuous {M : ℕ → ℕ} {p : ℕ → ℕ → ModelPt} {ξ : Measure ModelPt}
    (h : IsPointLimit M p ξ) {σ : ModelPt → ModelPt} (hσ : Continuous σ) :
    IsPointLimit M (fun j n => σ (p j n)) (ξ.map σ) := by
  haveI := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hσ.aemeasurable).mpr h.1, fun f => ?_⟩
  rw [integral_map hσ.aemeasurable f.continuous.aestronglyMeasurable]
  exact h.2 (f.compContinuous ⟨σ, hσ⟩)

/-- Uniformly close sample points in a compact set have the same limits. -/
theorem IsPointLimit.of_close {M : ℕ → ℕ} {p p' : ℕ → ℕ → ModelPt} {ξ : Measure ModelPt}
    (h : IsPointLimit M p ξ) {K : Set ModelPt} (hK : IsCompact K)
    (hp : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), p j n ∈ K)
    (hp' : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), p' j n ∈ K)
    (hclose : ∀ U ∈ uniformity ModelPt, ∀ᶠ j in atTop, ∀ n ∈ Finset.Icc 1 (M j),
      (p j n, p' j n) ∈ U) :
    IsPointLimit M p' ξ := by
  refine ⟨h.1, fun f => ?_⟩
  have hdiff : Tendsto (fun j => ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), (f (p' j n) - f (p j n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_norm_sub_le_of_uniform hK f hp hp' hclose (ε / 2)
      (by positivity)] with j hj
    rw [dist_zero_right]
    have hle : ‖((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j), (f (p' j n) - f (p j n))‖ ≤ ε / 2 := by
      rcases Nat.eq_zero_or_pos (Finset.Icc 1 (M j)).card with h0 | hpos
      · rw [h0]; simp; positivity
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hc : (0 : ℝ) < (Finset.Icc 1 (M j)).card := by exact_mod_cast hpos
        rw [inv_mul_le_iff₀ hc]
        calc ‖∑ n ∈ Finset.Icc 1 (M j), (f (p' j n) - f (p j n))‖
            ≤ ∑ n ∈ Finset.Icc 1 (M j), ‖f (p' j n) - f (p j n)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 (M j), ε / 2 := Finset.sum_le_sum fun n hn => by
              rw [norm_sub_rev]; exact hj n hn
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have := (h.2 f).add hdiff
  rw [add_zero] at this
  refine this.congr fun j => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Windows differing by a bounded amount have the same limits. -/
theorem IsPointLimit.of_window {M M' : ℕ → ℕ} {p : ℕ → ℕ → ModelPt} {ξ : Measure ModelPt}
    (h : IsPointLimit M p ξ) (hM : Tendsto M atTop atTop) {C : ℕ}
    (hC : ∀ᶠ j in atTop, M j ≤ M' j + C ∧ M' j ≤ M j + C) :
    IsPointLimit M' p ξ := by
  refine ⟨h.1, fun f => ?_⟩
  set F := ‖f‖ with hF
  have hS : ∀ j m, ‖∑ n ∈ Finset.Icc 1 m, f (p j n)‖ ≤ m * F := by
    intro j m
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 m, ‖f (p j n)‖ ≤ ∑ n ∈ Finset.Icc 1 m, F :=
          Finset.sum_le_sum fun n _ => f.norm_coe_le_norm _
      _ = m * F := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  -- the sums over the two windows differ by at most `C F`
  have hIcc : ∀ a b : ℕ, a ≤ b → ∀ j, ∑ n ∈ Finset.Icc 1 b, f (p j n) =
      ∑ n ∈ Finset.Icc 1 a, f (p j n) + ∑ n ∈ Finset.Ioc a b, f (p j n) := by
    intro a b hab j
    have e1 : Finset.Icc 1 b = Finset.Ioc 0 b := by ext n; simp; omega
    have e2 : Finset.Icc 1 a = Finset.Ioc 0 a := by ext n; simp; omega
    rw [e1, e2, Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]
  have hIoc : ∀ a b : ℕ, ∀ j, ‖∑ n ∈ Finset.Ioc a b, f (p j n)‖ ≤ (b - a : ℕ) * F := by
    intro a b j
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc a b, ‖f (p j n)‖ ≤ ∑ n ∈ Finset.Ioc a b, F :=
          Finset.sum_le_sum fun n _ => f.norm_coe_le_norm _
      _ = (b - a : ℕ) * F := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hdiffS : ∀ᶠ j in atTop, ‖∑ n ∈ Finset.Icc 1 (M' j), f (p j n) -
      ∑ n ∈ Finset.Icc 1 (M j), f (p j n)‖ ≤ C * F := by
    filter_upwards [hC] with j hj
    rcases le_total (M j) (M' j) with hle | hle
    · rw [hIcc _ _ hle j, add_sub_cancel_left]
      refine (hIoc _ _ j).trans ?_
      gcongr
      exact_mod_cast (show M' j - M j ≤ C by omega)
    · rw [hIcc _ _ hle j, sub_add_cancel_left, norm_neg]
      refine (hIoc _ _ j).trans ?_
      gcongr
      exact_mod_cast (show M j - M' j ≤ C by omega)
  have hM' : Tendsto M' atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hC, tendsto_atTop.mp hM (b + C)] with j hj hjb
    omega
  have hdiff : Tendsto (fun j => ((Finset.Icc 1 (M' j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M' j), f (p j n) - ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), f (p j n)) atTop (𝓝 0) := by
    have hb : Tendsto (fun j => (2 * C * F) * ((M' j : ℝ))⁻¹) atTop (𝓝 ((2 * C * F) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM'))
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hC, hdiffS, hM.eventually (eventually_ge_atTop 1),
      hM'.eventually (eventually_ge_atTop 1)] with j hj hjS hj1 hj1'
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Icc, Nat.add_sub_cancel]
    have hMp : (0 : ℝ) < M j := by exact_mod_cast hj1
    have hM'p : (0 : ℝ) < M' j := by exact_mod_cast hj1'
    set S := ∑ n ∈ Finset.Icc 1 (M j), f (p j n)
    set S' := ∑ n ∈ Finset.Icc 1 (M' j), f (p j n)
    have e : ((M' j : ℂ))⁻¹ * S' - ((M j : ℂ))⁻¹ * S =
        ((M' j : ℂ))⁻¹ * (S' - S) + (((M j : ℂ) - M' j) * ((M' j : ℂ))⁻¹) * (((M j : ℂ))⁻¹ * S) := by
      have h1 : (M j : ℂ) ≠ 0 := by exact_mod_cast (show M j ≠ 0 by omega)
      have h2 : (M' j : ℂ) ≠ 0 := by exact_mod_cast (show M' j ≠ 0 by omega)
      field_simp
      ring
    rw [e]
    have hMM : |(M j : ℝ) - M' j| ≤ C := by
      rw [abs_le]; constructor
      · have : (M' j : ℝ) ≤ M j + C := by exact_mod_cast hj.2
        linarith
      · have : (M j : ℝ) ≤ M' j + C := by exact_mod_cast hj.1
        linarith
    have hSb : ‖((M j : ℂ))⁻¹ * S‖ ≤ F := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hMp]
      exact hS j _
    calc ‖((M' j : ℂ))⁻¹ * (S' - S) + (((M j : ℂ) - M' j) * ((M' j : ℂ))⁻¹) * (((M j : ℂ))⁻¹ * S)‖
        ≤ ((M' j : ℝ))⁻¹ * (C * F) + (C * ((M' j : ℝ))⁻¹) * F := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_inv, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left hjS (by positivity)
          · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
            have : ‖(M j : ℂ) - M' j‖ ≤ C := by
              rw [show (M j : ℂ) - M' j = (((M j : ℝ) - M' j : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs]
              exact hMM
            gcongr
      _ = (2 * C * F) * ((M' j : ℝ))⁻¹ := by ring
  have := (h.2 f).add hdiff
  rw [add_zero] at this
  exact this.congr fun j => by ring

/-! ### The normalized restriction under a map -/

theorem map_normRestrict {μ : Measure ModelPt} {σ : ModelPt → ModelPt} (hσ : Measurable σ)
    {E : Set ModelPt} (hE : MeasurableSet E) :
    (normRestrict μ (σ ⁻¹' E)).map σ = normRestrict (μ.map σ) E := by
  unfold normRestrict
  rw [Measure.map_smul _ hσ.aemeasurable, ← Measure.restrict_map hσ hE, Measure.map_apply hσ hE]

theorem heightScale_preimage_Iic {c : ℝ} (hc : 0 < c) (c' : ℝ) :
    heightScale c ⁻¹' (Prod.fst ⁻¹' Set.Iic c') = Prod.fst ⁻¹' Set.Iic (c' / c) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, heightScale]
  rw [le_div_iff₀ hc, mul_comm]

/-! ### Models at smaller heights -/

theorem modelPoint_scaled_mem_box {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hu : ∀ j n, ‖u j n‖ ≤ 1) {c : ℝ} (hc : 0 < c) {j n : ℕ}
    (hn : (n : ℝ) ≤ c * N j) (hN : 1 ≤ N j) :
    heightScale c⁻¹ (modelPoint N u t j n) ∈ modelBox 1 := by
  have hbox := modelPoint_mem_modelBox (N := N) t hu (c := c) (j := j) (n := n)
    (by rw [div_le_iff₀ (by exact_mod_cast hN)]; exact hn)
  refine ⟨⟨?_, ?_⟩, hbox.2⟩
  · show 0 ≤ c⁻¹ * ((n : ℝ) / N j); positivity
  · show c⁻¹ * ((n : ℝ) / N j) ≤ 1
    have hN' : (0 : ℝ) < N j := by exact_mod_cast hN
    rw [inv_mul_le_iff₀ hc, mul_one, div_le_iff₀ hN']
    exact hn

/-- The rescaled limit at height `c` is a common model at height one for the windows `⌊cN_j⌋`,
and the samples of the windows `⌊c'N_j⌋`, `c' ≤ c`, are close to its samples. -/
theorem heightScale_close {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {c : ℝ} (hc : 0 < c) {W : ℕ → ℕ} (hW : ∀ j, W j ≤ ⌊c * N j⌋₊) :
    ∀ U ∈ uniformity ModelPt, ∀ᶠ j in atTop, ∀ n ∈ Finset.Icc 1 (W j),
      (heightScale c⁻¹ (modelPoint N u t j n),
        modelPoint (fun j => ⌊c * N j⌋₊) u t j n) ∈ U := by
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := exists_dist_of_mem_uniformity_prod hU
  have hlim : Tendsto (fun j => (c * (N j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc)
  have hM : Tendsto (fun j => ⌊c * N j⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), hM.eventually (eventually_ge_atTop 1)]
    with j hj hj1 n hn
  have hn1 := (Finset.mem_Icc.mp hn).1
  have hnM := (Finset.mem_Icc.mp hn).2.trans (hW j)
  refine hδU _ _ ?_ rfl
  show |c⁻¹ * ((n : ℝ) / N j) - (n : ℝ) / (⌊c * N j⌋₊ : ℕ)| < δ
  have hMpos : (0 : ℝ) < (⌊c * N j⌋₊ : ℕ) := by exact_mod_cast hj1
  have hNpos : (0 : ℝ) < N j := by
    have : (1 : ℝ) ≤ (⌊c * N j⌋₊ : ℕ) := by exact_mod_cast hj1
    by_contra hneg
    have h0 : (N j : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [h0, mul_zero, Nat.floor_zero] at this
    norm_num at this
  set M : ℝ := ((⌊c * N j⌋₊ : ℕ) : ℝ) with hMdef
  have hfl1 : M ≤ c * N j := Nat.floor_le (by positivity)
  have hfl2 : c * N j < M + 1 := Nat.lt_floor_add_one _
  have hnM' : (n : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hnM
  have e : c⁻¹ * ((n : ℝ) / N j) - (n : ℝ) / M = (n : ℝ) * (M - c * N j) / (c * N j * M) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by positivity : 0 < c * N j * M)]
  have hab : |M - c * N j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc (n : ℝ) * |M - c * N j| / (c * N j * M) ≤ M * 1 / (c * N j * M) := by
        gcongr
    _ = (c * (N j : ℝ))⁻¹ := by field_simp
    _ < δ := hj

/-- Paper: "`η_{c'}` is the normalized restriction of `η_c` to `x ≤ c'`". For limits along the
same sequence of the windows `⌊cN_j⌋` and `⌊c'N_j⌋`, `0 < c' ≤ c`, the second is the normalized
restriction of the first. -/
theorem IsPointLimit.heightRestrict_eq {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hu : ∀ j n, ‖u j n‖ ≤ 1) {c c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ c) {ξ ξ' : Measure ModelPt}
    (hξ : IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξ)
    (hξ' : IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t) ξ') :
    ξ' = normRestrict ξ (Prod.fst ⁻¹' Set.Iic c') := by
  have hc : 0 < c := hc'.trans_le hcc
  set M : ℕ → ℕ := fun j => ⌊c * N j⌋₊ with hMdef
  have hM : Tendsto M atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hM.eventually (eventually_ge_atTop 1))
  -- shifted data
  set Ns : ℕ → ℕ := fun j => N (j + j₀) with hNs
  set us : ℕ → ℕ → ℂ := fun j => u (j + j₀) with hus
  set ts : ℕ → ℝ := fun j => t (j + j₀) with hts
  set Ms : ℕ → ℕ := fun j => M (j + j₀) with hMs
  have hNs : Tendsto Ns atTop atTop := hN.comp (tendsto_add_atTop_nat j₀)
  have hMs1 : ∀ j, 1 ≤ Ms j := fun j => hj₀ _ (by omega)
  have hMsT : Tendsto Ms atTop atTop := hM.comp (tendsto_add_atTop_nat j₀)
  have hNs1 : ∀ j, 1 ≤ Ns j := by
    intro j
    by_contra h0
    have : Ns j = 0 := by omega
    have := hMs1 j
    simp only [hMs, hMdef] at this
    rw [show N (j + j₀) = 0 from ‹Ns j = 0›] at this
    simp at this
  have hξs := hξ.shift j₀
  have hξ's := hξ'.shift j₀
  have hscale : ∀ j n, modelPoint N u t (j + j₀) n = modelPoint Ns us ts j n := fun j n => rfl
  -- the rescaled model at height one
  set ζ := ξ.map (heightScale c⁻¹) with hζdef
  have hζ1 : IsPointLimit Ms (fun j n => heightScale c⁻¹ (modelPoint Ns us ts j n)) ζ :=
    hξs.map_continuous (continuous_heightScale _)
  have hbox : ∀ (W : ℕ → ℕ), (∀ j, W j ≤ Ms j) → ∀ j, ∀ n ∈ Finset.Icc 1 (W j),
      heightScale c⁻¹ (modelPoint Ns us ts j n) ∈ modelBox 1 := by
    intro W hW j n hn
    refine modelPoint_scaled_mem_box (fun j n => hu _ n) hc ?_ (hNs1 j)
    have h1 : (n : ℝ) ≤ Ms j := by exact_mod_cast (Finset.mem_Icc.mp hn).2.trans (hW j)
    exact h1.trans (Nat.floor_le (by positivity))
  have hbox' : ∀ (W : ℕ → ℕ), (∀ j, W j ≤ Ms j) → ∀ j, ∀ n ∈ Finset.Icc 1 (W j),
      modelPoint Ms us ts j n ∈ modelBox 1 := by
    intro W hW j n hn
    refine modelPoint_mem_modelBox ts (fun j n => hu _ n) ?_
    have hMp : (0 : ℝ) < Ms j := by exact_mod_cast hMs1 j
    rw [div_le_iff₀ hMp, one_mul]
    exact_mod_cast (Finset.mem_Icc.mp hn).2.trans (hW j)
  have hζ : IsModelLimit Ms us ts ζ :=
    hζ1.of_close (isCompact_modelBox 1) (hbox Ms fun j => le_rfl) (hbox' Ms fun j => le_rfl)
      (heightScale_close hNs hc fun j => le_rfl)
  -- the rescaled limit at height `c'`
  have hW' : ∀ j, ⌊c' * Ns j⌋₊ ≤ Ms j := fun j =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg _))
  have hζ'1 : IsPointLimit (fun j => ⌊c' * Ns j⌋₊)
      (fun j n => heightScale c⁻¹ (modelPoint Ns us ts j n)) (ξ'.map (heightScale c⁻¹)) :=
    hξ's.map_continuous (continuous_heightScale _)
  have hζ'2 : IsPointLimit (fun j => ⌊c' * Ns j⌋₊) (modelPoint Ms us ts)
      (ξ'.map (heightScale c⁻¹)) :=
    hζ'1.of_close (isCompact_modelBox 1) (hbox _ hW') (hbox' _ hW')
      (heightScale_close hNs hc hW')
  have hM'T : Tendsto (fun j => ⌊c' * Ns j⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hNs).const_mul_atTop hc')
  have hζ'3 : IsPointLimit (fun j => ⌊c' / c * Ms j⌋₊) (modelPoint Ms us ts)
      (ξ'.map (heightScale c⁻¹)) := by
    refine hζ'2.of_window hM'T (C := 2) (Eventually.of_forall fun j => ?_)
    have hNj : (0 : ℝ) ≤ Ns j := Nat.cast_nonneg _
    have h1 : (Ms j : ℝ) ≤ c * Ns j := Nat.floor_le (by positivity)
    have h2 : c * Ns j < Ms j + 1 := Nat.lt_floor_add_one _
    have hr : c' / c * Ms j ≤ c' * Ns j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]; nlinarith
    have hr' : c' * Ns j - 1 ≤ c' / c * Ms j := by
      have hcc' : c' / c ≤ 1 := (div_le_one hc).mpr hcc
      have : c' / c * (c * Ns j) = c' * Ns j := by field_simp
      nlinarith
    have f1 : ⌊c' / c * Ms j⌋₊ ≤ ⌊c' * Ns j⌋₊ := Nat.floor_le_floor hr
    have f2 : ⌊c' * Ns j⌋₊ ≤ ⌊c' / c * Ms j⌋₊ + 1 := by
      have h3 : (⌊c' * Ns j⌋₊ : ℝ) ≤ c' * Ns j := Nat.floor_le (by positivity)
      have h4 : c' / c * Ms j < ⌊c' / c * Ms j⌋₊ + 1 := Nat.lt_floor_add_one _
      have : (⌊c' * Ns j⌋₊ : ℝ) < ⌊c' / c * Ms j⌋₊ + 2 := by linarith
      have : ⌊c' * Ns j⌋₊ < ⌊c' / c * Ms j⌋₊ + 2 := by exact_mod_cast this
      omega
    constructor <;> omega
  have heq := hζ.heightLimit_eq hMsT hMs1 (div_pos hc' hc) ((div_le_one hc).mpr hcc) hζ'3
  -- map back
  have hback : ∀ μ : Measure ModelPt, (μ.map (heightScale c⁻¹)).map (heightScale c) = μ := by
    intro μ
    rw [Measure.map_map (continuous_heightScale c).measurable
      (continuous_heightScale c⁻¹).measurable]
    have : heightScale c ∘ heightScale c⁻¹ = id := funext fun ω =>
      heightScale_inv_cancel hc.ne' ω
    rw [this, Measure.map_id]
  have hE : MeasurableSet (Prod.fst ⁻¹' Set.Iic c' : Set ModelPt) :=
    measurable_fst measurableSet_Iic
  calc ξ' = (ξ'.map (heightScale c⁻¹)).map (heightScale c) := (hback ξ').symm
    _ = (normRestrict ζ (Prod.fst ⁻¹' Set.Iic (c' / c))).map (heightScale c) := by rw [heq]
    _ = (normRestrict ζ (heightScale c ⁻¹' (Prod.fst ⁻¹' Set.Iic c'))).map (heightScale c) := by
        rw [heightScale_preimage_Iic hc]
    _ = normRestrict (ζ.map (heightScale c)) (Prod.fst ⁻¹' Set.Iic c') :=
        map_normRestrict (continuous_heightScale c).measurable hE
    _ = normRestrict ξ (Prod.fst ⁻¹' Set.Iic c') := by rw [hζdef, hback]

/-- Existence: the samples of the windows `⌊c'N_j⌋`, `0 < c' ≤ c`, converge along the same
sequence as those of `⌊cN_j⌋`, to the normalized restriction. -/
theorem IsPointLimit.heightRestrict {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hu : ∀ j n, ‖u j n‖ ≤ 1) {c c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ c) {ξ : Measure ModelPt}
    (hξ : IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξ) :
    IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t)
      (normRestrict ξ (Prod.fst ⁻¹' Set.Iic c')) := by
  have hc : 0 < c := hc'.trans_le hcc
  -- along every subsequence a further subsequence converges to the normalized restriction
  have key : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      IsPointLimit (fun j => ⌊c' * N (ψ (φ j))⌋₊) (modelPoint (fun j => N (ψ (φ j)))
        (fun j => u (ψ (φ j))) (fun j => t (ψ (φ j)))) (normRestrict ξ (Prod.fst ⁻¹' Set.Iic c')) := by
    intro ψ hψ
    have hNψ : Tendsto (fun j => N (ψ j)) atTop atTop := hN.comp hψ.tendsto_atTop
    have hM' : Tendsto (fun j => ⌊c' * N (ψ j)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hNψ).const_mul_atTop hc')
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (hM'.eventually (eventually_ge_atTop 1))
    -- compactness for the shifted subsequence
    have hmem : ∀ j, ∀ n ∈ Finset.Icc 1 (⌊c' * N (ψ (j + j₁))⌋₊),
        modelPoint (fun j => N (ψ (j + j₁))) (fun j => u (ψ (j + j₁)))
          (fun j => t (ψ (j + j₁))) j n ∈ modelBox c' := by
      intro j n hn
      refine modelPoint_mem_modelBox _ (fun j n => hu _ n) ?_
      have hn' := (Finset.mem_Icc.mp hn).2
      have hpos : 1 ≤ ⌊c' * N (ψ (j + j₁))⌋₊ := hj₁ _ (by omega)
      have hNp : (0 : ℝ) < N (ψ (j + j₁)) := by
        by_contra h
        have h0 : (N (ψ (j + j₁)) : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
        rw [h0, mul_zero, Nat.floor_zero] at hpos
        omega
      rw [div_le_iff₀ hNp]
      exact ((Nat.cast_le.mpr hn').trans (Nat.floor_le (by positivity)))
    obtain ⟨φ, hφ, ξ'', hξ''⟩ := exists_pointLimit _ _ (isCompact_modelBox c') hmem
      (fun j => hj₁ _ (by omega))
    refine ⟨fun j => φ j + j₁, fun a b hab => by simp only; exact Nat.add_lt_add_right (hφ hab) j₁, ?_⟩
    -- the data along `ψ ∘ (φ + j₁)`
    have hstrict : StrictMono fun j => ψ (φ j + j₁) :=
      hψ.comp fun a b hab => Nat.add_lt_add_right (hφ hab) j₁
    have hξsub := hξ.comp_subseq_model hstrict
    have heq := IsPointLimit.heightRestrict_eq (hN.comp hstrict.tendsto_atTop)
      (fun j n => hu _ n) hc' hcc hξsub hξ''
    rw [← heq]
    exact hξ''
  -- conclude by the subsequence criterion
  obtain ⟨φ₀, hφ₀, hξ₀⟩ := key id strictMono_id
  refine ⟨?_, fun f => ?_⟩
  · exact hξ₀.1
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨θ, hθ, hθs⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨φ, hφ, hlim⟩ := key (ns ∘ θ) hθs
    exact ⟨θ ∘ φ, hlim.2 f⟩

end

end GelfondSarnak.Morphic
