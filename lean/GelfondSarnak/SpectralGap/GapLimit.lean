import GelfondSarnak.SpectralGap.GapKomlos
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing integral inequalities to almost everywhere limits

Paper: e:hellinger, e:overlap-lemma. The upper semicontinuity of `∫ √g` of the paper is
replaced by two elementary facts about almost everywhere limits: a Fatou argument for errors
whose integrals tend to zero, and a truncation argument for lower bounds `∫ f_m ≥ 1` under a
uniform tail bound. Cesàro means of a sequence lie in every convex set containing its terms.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set

/-- Cesàro means. -/
def gapCesaro {V : Type*} [AddCommGroup V] [Module ℝ V] (E : ℕ → V) (N : ℕ) : V :=
  ∑ n ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) • E n

theorem gapCesaro_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V} (hS : Convex ℝ S)
    {E : ℕ → V} {N : ℕ} (h : ∀ n ≤ N, E n ∈ S) : gapCesaro E N ∈ S := by
  apply hS.sum_mem (fun _ _ => by positivity)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
    field_simp
  · intro n hn; exact h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))

theorem gap_hull_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V} (hS : Convex ℝ S)
    {F : ℕ → V} {m : ℕ} (h : ∀ N ≥ m, F N ∈ S) : convexHull ℝ (F '' Ici m) ⊆ S :=
  convexHull_min (by rintro _ ⟨N, hN, rfl⟩; exact h N hN) hS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A nonnegative limit of functions with vanishing integrals vanishes almost everywhere. -/
theorem gap_fatou_zero {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf0 : ∀ m ω, 0 ≤ f m ω)
    (hfi : ∀ m, Integrable (f m) μ) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hfc : ∀ m, ∫ ω, f m ω ∂μ ≤ c m) :
    ∀ᵐ ω ∂μ, g ω = 0 := by
  have hg0 : ∀ᵐ ω ∂μ, 0 ≤ g ω := hlim.mono fun ω h => ge_of_tendsto' h fun m => hf0 m ω
  have hmeas : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (f m ω)) μ := fun m =>
    (hfi m).aemeasurable.ennreal_ofReal
  have hF := lintegral_liminf_le' (u := atTop) hmeas
  have hlimE : ∀ᵐ ω ∂μ, liminf (fun m => ENNReal.ofReal (f m ω)) atTop = ENNReal.ofReal (g ω) :=
    hlim.mono fun ω h => ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq
  have hint : ∀ m, ∫⁻ ω, ENNReal.ofReal (f m ω) ∂μ = ENNReal.ofReal (∫ ω, f m ω ∂μ) := fun m =>
    (ofReal_integral_eq_lintegral_ofReal (hfi m) (Eventually.of_forall (hf0 m))).symm
  simp_rw [hint] at hF
  have hle : liminf (fun m => ENNReal.ofReal (∫ ω, f m ω ∂μ)) atTop = 0 := by
    have : Tendsto (fun m => ENNReal.ofReal (c m)) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hc
      rw [ENNReal.ofReal_zero] at h
      exact h
    refine le_antisymm ?_ zero_le
    calc liminf (fun m => ENNReal.ofReal (∫ ω, f m ω ∂μ)) atTop
        ≤ liminf (fun m => ENNReal.ofReal (c m)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal (hfc m))
      _ = 0 := this.liminf_eq
  rw [hle, lintegral_congr_ae hlimE] at hF
  have hz : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ = 0 := le_antisymm hF zero_le
  have hgm : AEMeasurable (fun ω => ENNReal.ofReal (g ω)) μ := by
    have : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
      (fun m => (hfi m).aemeasurable) hlim
    exact this.ennreal_ofReal
  have := (lintegral_eq_zero_iff' hgm).1 hz
  filter_upwards [this, hg0] with ω h1 h2
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- Paper: e:hellinger. Lower integral bounds pass to almost everywhere limits under a
uniform tail bound. -/
theorem gap_ui_limit {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf0 : ∀ m ω, 0 ≤ f m ω)
    (hfi : ∀ m, Integrable (f m) μ) (hgi : Integrable g μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)))
    (h1 : ∀ m, 1 ≤ ∫ ω, f m ω ∂μ)
    (htail : ∀ ε > 0, ∃ T, ∀ m, ∫ ω, (f m ω - min (f m ω) T) ∂μ ≤ ε) :
    1 ≤ ∫ ω, g ω ∂μ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT⟩ := htail ε hε
  have hmin : ∀ m, Integrable (fun ω => min (f m ω) T) μ := fun m =>
    (hfi m).inf (integrable_const T)
  have hDCT : Tendsto (fun m => ∫ ω, min (f m ω) T ∂μ) atTop (𝓝 (∫ ω, min (g ω) T ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |T|) (fun m => (hmin m).1)
      (integrable_const _) (fun m => Eventually.of_forall fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h0 := hf0 m ω
        have h2 : -|T| ≤ T := neg_abs_le T
        have h3 : -|T| ≤ 0 := by linarith [abs_nonneg T]
        exact le_min (by linarith) h2
      · exact (min_le_right _ _).trans (le_abs_self T)
    · exact hlim.mono fun ω h => h.min tendsto_const_nhds
  have hle : ∀ m, 1 ≤ ∫ ω, min (f m ω) T ∂μ + ε := by
    intro m
    have e : ∫ ω, f m ω ∂μ = ∫ ω, min (f m ω) T ∂μ + ∫ ω, (f m ω - min (f m ω) T) ∂μ := by
      have hsub : Integrable (fun ω => f m ω - min (f m ω) T) μ := (hfi m).sub (hmin m)
      rw [← integral_add (hmin m) hsub]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp)
    linarith [h1 m, hT m]
  have h2 : 1 ≤ ∫ ω, min (g ω) T ∂μ + ε :=
    ge_of_tendsto (hDCT.add_const ε) (Eventually.of_forall hle)
  have h3 : ∫ ω, min (g ω) T ∂μ ≤ ∫ ω, g ω ∂μ :=
    integral_mono (hgi.inf (integrable_const T)) hgi fun ω => min_le_left _ _
  linarith

theorem gap_excess_le_sq {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) : x - min x T ≤ x ^ 2 / T := by
  rcases le_total x T with h | h
  · rw [min_eq_left h, sub_self]; positivity
  · rw [min_eq_right h, le_div_iff₀ hT]; nlinarith

theorem gap_excess_add {x y z T : ℝ} (hxyz : x ≤ y + z) (hz : 0 ≤ z) :
    x - min x T ≤ (y - min y T) + z := by
  rcases le_total x T with h | h <;> rcases le_total y T with h' | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] <;> linarith

/-- Almost everywhere limits of nonnegative functions with bounded integrals are integrable. -/
theorem gap_integrable_of_limit {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf0 : ∀ m ω, 0 ≤ f m ω)
    (hfi : ∀ m, Integrable (f m) μ) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)))
    {C : ℝ} (hC : ∀ m, ∫ ω, f m ω ∂μ ≤ C) : Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ C := by
  have hg0 : ∀ᵐ ω ∂μ, 0 ≤ g ω := hlim.mono fun ω h => ge_of_tendsto' h fun m => hf0 m ω
  have hgm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun m => (hfi m).1) hlim
  have hmeas : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (f m ω)) μ := fun m =>
    (hfi m).aemeasurable.ennreal_ofReal
  have hF := lintegral_liminf_le' (u := atTop) hmeas
  have hlimE : ∀ᵐ ω ∂μ, liminf (fun m => ENNReal.ofReal (f m ω)) atTop = ENNReal.ofReal (g ω) :=
    hlim.mono fun ω h => ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq
  have hint : ∀ m, ∫⁻ ω, ENNReal.ofReal (f m ω) ∂μ = ENNReal.ofReal (∫ ω, f m ω ∂μ) := fun m =>
    (ofReal_integral_eq_lintegral_ofReal (hfi m) (Eventually.of_forall (hf0 m))).symm
  simp_rw [hint] at hF
  rw [lintegral_congr_ae hlimE] at hF
  have hle : liminf (fun m => ENNReal.ofReal (∫ ω, f m ω ∂μ)) atTop ≤ ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun m => ENNReal.ofReal_le_ofReal (hC m))
  have hL : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal C := hF.trans hle
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hg0]
    exact lt_of_le_of_lt hL ENNReal.ofReal_lt_top
  refine ⟨hgi, ?_⟩
  have hC0 : 0 ≤ C := (integral_nonneg (hf0 0)).trans (hC 0)
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, ofReal_integral_eq_lintegral_ofReal hgi hg0]
  exact hL

/-- The truncation tail of an integrable function is small. -/
theorem gap_tail_integrable {a : Ω → ℝ} (ha0 : ∀ ω, 0 ≤ a ω) (hai : Integrable a μ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ A : ℝ, 0 < A ∧ ∫ ω, (a ω - min (a ω) A) ∂μ ≤ δ := by
  have hT : Tendsto (fun n : ℕ => ∫ ω, (a ω - min (a ω) ((n : ℝ) + 1)) ∂μ) atTop (𝓝 0) := by
    have : (0 : ℝ) = ∫ ω, (0 : ℝ) ∂μ := by simp
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fun ω => a ω)
      (fun n => (hai.sub (hai.inf (integrable_const _))).1) hai
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [min_le_left (a ω) ((n : ℝ) + 1)])]
      have := ha0 ω
      have : 0 ≤ min (a ω) ((n : ℝ) + 1) := le_min this (by positivity)
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈a ω⌉₊] with n hn
      have : a ω ≤ (n : ℝ) + 1 := by
        have := Nat.le_ceil (a ω)
        have : (⌈a ω⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [min_eq_left this, sub_self]
  obtain ⟨n, hn⟩ := (hT.eventually (Iic_mem_nhds hδ)).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

theorem gap_excess_pointwise {x a g A T η : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hA : 0 < A) (hT : 0 < T) (hη : 0 < η) (hxag : x ^ 2 ≤ a * g) :
    x - min x T ≤ 2 * A * g / T + (a - min a A) / η + η * g / 2 := by
  have h1 : 0 ≤ 2 * A * g / T := by positivity
  have h3 : 0 ≤ η * g / 2 := by positivity
  rcases le_total a (2 * A) with h | h
  · have h2 : 0 ≤ (a - min a A) / η := div_nonneg (by linarith [min_le_left a A]) hη.le
    have := gap_excess_le_sq hx hT
    have : x ^ 2 / T ≤ 2 * A * g / T := by
      apply div_le_div_of_nonneg_right _ hT.le
      nlinarith
    linarith
  · have hmin : min a A = A := min_eq_right (by linarith)
    rw [hmin]
    have hxle : x - min x T ≤ x := by
      have : 0 ≤ min x T := le_min hx hT.le
      linarith
    -- `x ≤ √(a g) ≤ a/(2η) + η g/2 ≤ (a - A)/η + η g/2`
    have hamgm : x ≤ a / (2 * η) + η * g / 2 := by
      have hsq : x ^ 2 ≤ (a / (2 * η) + η * g / 2) ^ 2 := by
        have : (a / (2 * η) + η * g / 2) ^ 2 - a * g = (a / (2 * η) - η * g / 2) ^ 2 := by
          field_simp; ring
        nlinarith [sq_nonneg (a / (2 * η) - η * g / 2)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have : a / (2 * η) ≤ (a - A) / η := by
      rw [div_le_div_iff₀ (by positivity) hη]; nlinarith
    linarith

/-- Paper: e:hellinger. A uniform tail bound for square roots of products. -/
theorem gap_tail_of_product {f g : ℕ → Ω → ℝ} {a : Ω → ℝ} (hf0 : ∀ m ω, 0 ≤ f m ω)
    (hfi : ∀ m, Integrable (f m) μ) (ha0 : ∀ ω, 0 ≤ a ω) (hai : Integrable a μ)
    (hg0 : ∀ m ω, 0 ≤ g m ω) (hgi : ∀ m, Integrable (g m) μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hgC : ∀ m, ∫ ω, g m ω ∂μ ≤ C) (hfg : ∀ m ω, f m ω ^ 2 ≤ a ω * g m ω) :
    ∀ ε > 0, ∃ T, ∀ m, ∫ ω, (f m ω - min (f m ω) T) ∂μ ≤ ε := by
  intro ε hε
  set η := ε / (C + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨A, hA, hAt⟩ := gap_tail_integrable ha0 hai (δ := η * ε / 4) (by positivity)
  set T := 8 * A * (C + 1) / ε with hTdef
  have hT : 0 < T := by positivity
  refine ⟨T, fun m => ?_⟩
  have hex : Integrable (fun ω => f m ω - min (f m ω) T) μ :=
    (hfi m).sub ((hfi m).inf (integrable_const T))
  have hai' : Integrable (fun ω => a ω - min (a ω) A) μ := hai.sub (hai.inf (integrable_const A))
  have hR : Integrable (fun ω => 2 * A * g m ω / T + (a ω - min (a ω) A) / η + η * g m ω / 2) μ :=
    ((((hgi m).const_mul (2 * A)).div_const T).add (hai'.div_const η)).add
      (((hgi m).const_mul η).div_const 2)
  calc ∫ ω, (f m ω - min (f m ω) T) ∂μ
      ≤ ∫ ω, (2 * A * g m ω / T + (a ω - min (a ω) A) / η + η * g m ω / 2) ∂μ :=
        integral_mono hex hR fun ω =>
          gap_excess_pointwise (hf0 m ω) (ha0 ω) (hg0 m ω) hA hT hη0 (hfg m ω)
    _ = 2 * A * (∫ ω, g m ω ∂μ) / T + (∫ ω, (a ω - min (a ω) A) ∂μ) / η +
          η * (∫ ω, g m ω ∂μ) / 2 := by
        have i1 : Integrable (fun ω => 2 * A * g m ω / T) μ := ((hgi m).const_mul (2 * A)).div_const T
        have i2 : Integrable (fun ω => (a ω - min (a ω) A) / η) μ := hai'.div_const η
        have i3 : Integrable (fun ω => η * g m ω / 2) μ := ((hgi m).const_mul η).div_const 2
        have i12 : Integrable (fun ω => 2 * A * g m ω / T + (a ω - min (a ω) A) / η) μ := i1.add i2
        rw [integral_add i12 i3, integral_add i1 i2,
          integral_div, integral_div, integral_div, integral_const_mul, integral_const_mul]
    _ ≤ 2 * A * C / T + (η * ε / 4) / η + η * C / 2 := by
        gcongr
        · exact hgC m
        · exact hgC m
    _ ≤ ε := by
        have e1 : 2 * A * C / T ≤ ε / 4 := by
          rw [div_le_iff₀ hT, hTdef]
          have : ε / 4 * (8 * A * (C + 1) / ε) = 2 * A * (C + 1) := by field_simp; ring
          rw [this]; nlinarith
        have e2 : (η * ε / 4) / η = ε / 4 := by field_simp
        have e3 : η * C / 2 ≤ ε / 2 := by
          rw [hη, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

end GelfondSarnak.Spectral
