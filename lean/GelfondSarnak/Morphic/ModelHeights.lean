import GelfondSarnak.Morphic.CommonModelAssembly
import GelfondSarnak.Morphic.RationalRestrict

/-!
# Models at all heights and Proposition d:projected-flatness in the paper's form

Paper, proof of Theorem `d:weight-spectrum`, "A common model and removal of a moving twist":
"For every `c > 0` take simultaneous limits of normalized samples `1 ≤ n ≤ cN_j` [...]. Height is
uniform on `[0,c]`, and `η_{c'}` is the normalized restriction of `η_c` to `x ≤ c'`. [...] `𝓡_c`
[...] commutes with height restriction", and Proposition d:projected-flatness: "For every `c > 0`
and every fixed `h ≥ 1`, `E_c(conj(A°) S^h A°) = 0`."

The model at height `c` is a limit of the empirical measures of the samples `1 ≤ n ≤ ⌊cN_j⌋`
(`IsPointLimit (fun j => ⌊c N_j⌋₊) (modelPoint N u t)`). For `0 < c ≤ 1` it is the normalized
restriction of the model at height one to `x ≤ c` (`IsModelLimit.heightLimit_eq`). With the
commutation of the rational projection with restriction (`RationalRestrict.lean`) this transports
the paper's form `ProjectedFlatnessAtHeight` of the proposition to the form
`ProjectedFlatnessModel` used in "Restoring the twist" (`projectedFlatnessModel_of`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-! ### A right cutoff -/

/-- `1` on `(-∞, c]`, `0` on `[c + 1/k, ∞)`, linear in between. -/
def cutoffRight (c k : ℝ) (s : ℝ) : ℝ := max 0 (min 1 (1 - k * (s - c)))

theorem continuous_cutoffRight (c k : ℝ) : Continuous (cutoffRight c k) := by
  unfold cutoffRight; fun_prop

theorem cutoffRight_nonneg (c k s : ℝ) : 0 ≤ cutoffRight c k s := le_max_left _ _

theorem cutoffRight_le_one (c k s : ℝ) : cutoffRight c k s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoffRight_of_le {c k s : ℝ} (hk : 0 ≤ k) (h : s ≤ c) : cutoffRight c k s = 1 := by
  unfold cutoffRight
  have : 1 ≤ 1 - k * (s - c) := by nlinarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem cutoffRight_of_ge {c k s : ℝ} (hk : 0 < k) (h : c + 1 / k ≤ s) :
    cutoffRight c k s = 0 := by
  unfold cutoffRight
  have h1 : 1 ≤ k * (s - c) := by
    have : 1 / k ≤ s - c := by linarith
    rwa [div_le_iff₀ hk, mul_comm] at this
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-! ### The height law at every level -/

theorem IsModelLimit.measure_Iic {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) {c : ℝ} (hc : 0 ≤ c) :
    ξ (Prod.fst ⁻¹' Set.Iic c) = ENNReal.ofReal (min c 1) := by
  rw [← Measure.map_apply measurable_fst measurableSet_Iic, h.map_height hN hN1,
    Measure.restrict_apply measurableSet_Iic]
  have e : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min c 1) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  rw [e, Real.volume_Icc, sub_zero]

/-! ### Restricted averages -/

/-- Averages over `1 ≤ n ≤ ⌊cN_j⌋`, normalized by `N_j`, converge to the integral over `x ≤ c`. -/
theorem IsModelLimit.tendsto_restricted {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (g : ModelPt →ᵇ ℝ) :
    Tendsto (fun j => ((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c * N j⌋₊, g (modelPoint N u t j n))
      atTop (𝓝 (∫ ω in Prod.fst ⁻¹' Set.Iic c, g ω ∂ξ)) := by
  haveI := h.1
  set E : Set ModelPt := Prod.fst ⁻¹' Set.Iic c with hEdef
  have hEm : MeasurableSet E := measurable_fst measurableSet_Iic
  set L := ∫ ω in E, g ω ∂ξ with hL
  set M := ‖g‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * (M + 1) / ε)
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hMk : M / k < ε / 6 := by
    rw [div_lt_iff₀ hkpos]
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  set φ := cutoffRight c k with hφ
  set G : ModelPt →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => g ω * φ ω.1) (g.continuous.mul ((continuous_cutoffRight c k).comp continuous_fst))
    M (fun ω => by
      rw [norm_mul, Real.norm_eq_abs (φ ω.1), abs_of_nonneg (cutoffRight_nonneg _ _ _)]
      calc ‖g ω‖ * φ ω.1 ≤ M * 1 := mul_le_mul (g.norm_coe_le_norm ω)
            (cutoffRight_le_one _ _ _) (cutoffRight_nonneg _ _ _) hM0
        _ = M := mul_one M) with hG
  have hb := IsPointLimit.tendsto_real h G
  -- the integral of `G` is close to `L`
  have hGL : |∫ ω, G ω ∂ξ - L| ≤ M / k := by
    have hsub : ∫ ω, G ω ∂ξ - L = ∫ ω, (G ω - E.indicator g ω) ∂ξ := by
      rw [hL, ← integral_indicator hEm, integral_sub (G.integrable ξ)
        ((g.integrable ξ).indicator hEm)]
    rw [hsub]
    set B : Set ModelPt := Prod.fst ⁻¹' Set.Icc c (c + 1 / k) with hB
    have hBm : MeasurableSet B := measurable_fst measurableSet_Icc
    have hpt : ∀ ω, ‖G ω - E.indicator g ω‖ ≤ M * B.indicator 1 ω := by
      intro ω
      by_cases h1 : ω.1 ≤ c
      · have hωE : ω ∈ E := h1
        rw [Set.indicator_of_mem hωE]
        show ‖g ω * φ ω.1 - g ω‖ ≤ _
        rw [hφ, cutoffRight_of_le hkpos.le h1, mul_one, sub_self, norm_zero]
        exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      · push_neg at h1
        have hωE : ω ∉ E := fun h' => not_le.mpr h1 h'
        rw [Set.indicator_of_notMem hωE, sub_zero]
        by_cases h2 : ω.1 ≤ c + 1 / k
        · have hωB : ω ∈ B := ⟨h1.le, h2⟩
          rw [Set.indicator_of_mem hωB, Pi.one_apply, mul_one]
          exact G.norm_coe_le_norm ω |>.trans (le_of_eq rfl) |>.trans le_rfl |>.trans
            (by
              show ‖G‖ ≤ M
              exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM0 _)
        · push_neg at h2
          show ‖g ω * φ ω.1‖ ≤ _
          rw [hφ, cutoffRight_of_ge hkpos h2.le, mul_zero, norm_zero]
          exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hBint : Integrable (fun ω => M * B.indicator (1 : ModelPt → ℝ) ω) ξ :=
      ((integrable_const (1 : ℝ)).indicator hBm).const_mul M
    have h1 := norm_integral_le_of_norm_le hBint (Eventually.of_forall hpt)
    rw [integral_const_mul, integral_indicator_one hBm] at h1
    have hBle : ξ.real B ≤ 1 / k := by
      have := h.measure_Icc_le hN hN1 (a := c) (b := c + 1 / k)
        (by have : (0 : ℝ) ≤ 1 / k := by positivity
            linarith)
      rw [add_sub_cancel_left] at this
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    rw [← Real.norm_eq_abs]
    calc ‖∫ ω, (G ω - E.indicator g ω) ∂ξ‖ ≤ M * ξ.real B := h1
      _ ≤ M * (1 / k) := mul_le_mul_of_nonneg_left hBle hM0
      _ = M / k := by ring
  -- the averages are close to those of `G`
  have hab : ∀ j, |((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c * N j⌋₊, g (modelPoint N u t j n) -
      ((Finset.Icc 1 (N j)).card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), G (modelPoint N u t j n)| ≤
      M / k + M / N j := by
    intro j
    have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
    have hcard : ((Finset.Icc 1 (N j)).card : ℝ) = N j := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hfl : ⌊c * N j⌋₊ ≤ N j := by
      have : c * (N j : ℝ) ≤ N j := by nlinarith
      exact (Nat.floor_le_floor this).trans (by rw [Nat.floor_natCast])
    have hfilt : (Finset.Icc 1 (N j)).filter (fun n => n ≤ ⌊c * N j⌋₊) =
        Finset.Icc 1 ⌊c * N j⌋₊ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hfl⟩, h3⟩
    rw [hcard, ← hfilt, Finset.sum_filter, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.Icc 1 (N j),
        |(if n ≤ ⌊c * N j⌋₊ then g (modelPoint N u t j n) else 0) - G (modelPoint N u t j n)| ≤
          M * (if c < (n : ℝ) / N j ∧ (n : ℝ) / N j < c + 1 / k then 1 else 0) := by
      intro n _
      have hGp : G (modelPoint N u t j n) = g (modelPoint N u t j n) * φ ((n : ℝ) / N j) := rfl
      rw [hGp]
      by_cases hn : n ≤ ⌊c * N j⌋₊
      · have hle : (n : ℝ) / N j ≤ c := by
          rw [div_le_iff₀ hNpos]
          exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
        rw [if_pos hn, hφ, cutoffRight_of_le hkpos.le hle, mul_one, sub_self, abs_zero]
        split_ifs <;> simp [hM0]
      · rw [if_neg hn, zero_sub, abs_neg]
        have hgt : c < (n : ℝ) / N j := by
          rw [lt_div_iff₀ hNpos]
          have := Nat.lt_floor_add_one (c * N j)
          have h2 : ((⌊c * N j⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (not_le.mp hn)
          linarith
        by_cases h2 : (n : ℝ) / N j < c + 1 / k
        · rw [if_pos ⟨hgt, h2⟩, mul_one, abs_mul, abs_of_nonneg (cutoffRight_nonneg _ _ _)]
          calc |g (modelPoint N u t j n)| * φ ((n : ℝ) / N j) ≤ M * 1 :=
                mul_le_mul (by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _)
                  (cutoffRight_le_one _ _ _) (cutoffRight_nonneg _ _ _) hM0
            _ = M := mul_one M
        · push_neg at h2
          rw [hφ, cutoffRight_of_ge hkpos h2, mul_zero, abs_zero]
          exact mul_nonneg hM0 (by split_ifs <;> norm_num)
    have hsum : |∑ n ∈ Finset.Icc 1 (N j), ((if n ≤ ⌊c * N j⌋₊ then g (modelPoint N u t j n)
        else 0) - G (modelPoint N u t j n))| ≤ M * (N j * (1 / k) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, Finset.sum_boole]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      have := card_filter_Icc_div_le (N j) (hN1 j) (α := c) (β := c + 1 / k)
        (by have : (0 : ℝ) ≤ 1 / k := by positivity
            linarith)
      rw [add_sub_cancel_left] at this
      exact this
    rw [abs_mul, abs_inv, Nat.abs_cast]
    calc ((N j : ℝ))⁻¹ * |∑ n ∈ Finset.Icc 1 (N j), ((if n ≤ ⌊c * N j⌋₊ then
          g (modelPoint N u t j n) else 0) - G (modelPoint N u t j n))|
        ≤ ((N j : ℝ))⁻¹ * (M * (N j * (1 / k) + 1)) := by gcongr
      _ = M / k + M / N j := by field_simp
  -- conclusion
  have hb' := Metric.tendsto_atTop.mp hb (ε / 3) (by positivity)
  have hNlim : Tendsto (fun j => M / (N j : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat.comp hN).const_mul M
    rw [mul_zero] at this
    refine this.congr fun j => ?_
    simp only [Function.comp_apply]
    ring
  have hN' := Metric.tendsto_atTop.mp hNlim (ε / 3) (by positivity)
  obtain ⟨j₁, hj₁⟩ := hb'
  obtain ⟨j₂, hj₂⟩ := hN'
  refine ⟨max j₁ j₂, fun j hj => ?_⟩
  have e1 := hj₁ j (le_of_max_le_left hj)
  have e2 := hj₂ j (le_of_max_le_right hj)
  rw [Real.dist_eq] at e1 e2 ⊢
  rw [sub_zero, abs_of_nonneg (by have := hN1 j; positivity)] at e2
  have e3 := hab j
  calc |((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c * N j⌋₊, g (modelPoint N u t j n) - L|
      ≤ |((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c * N j⌋₊, g (modelPoint N u t j n) -
          ((Finset.Icc 1 (N j)).card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
            G (modelPoint N u t j n)| +
        |((Finset.Icc 1 (N j)).card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
            G (modelPoint N u t j n) - ∫ ω, G ω ∂ξ| + |∫ ω, G ω ∂ξ - L| := by
          have := abs_sub_le (((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c * N j⌋₊,
            g (modelPoint N u t j n)) (((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 (N j), G (modelPoint N u t j n)) L
          have h' := abs_sub_le (((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 (N j), G (modelPoint N u t j n)) (∫ ω, G ω ∂ξ) L
          linarith
    _ < (M / k + M / N j) + ε / 3 + M / k := by
          have := e1
          linarith
    _ < ε := by linarith

/-- The model at height `c ∈ (0, 1]` is the normalized restriction of the model at height one
("`η_{c'}` is the normalized restriction of `η_c` to `x ≤ c'`"). -/
theorem IsModelLimit.heightLimit_eq {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ ξc : Measure ModelPt} (h : IsModelLimit N u t ξ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξc) :
    ξc = normRestrict ξ (Prod.fst ⁻¹' Set.Iic c) := by
  haveI := h.1
  haveI := hc.1
  set E : Set ModelPt := Prod.fst ⁻¹' Set.Iic c with hEdef
  have hEc : ξ E = ENNReal.ofReal c := by
    rw [hEdef, h.measure_Iic hN hN1 hc0.le, min_eq_left hc1]
  have hE0 : ξ E ≠ 0 := by rw [hEc]; exact (ENNReal.ofReal_pos.mpr hc0).ne'
  haveI := isProbabilityMeasure_normRestrict (ξ := ξ) hE0
  refine (ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_)
  have hR : ∫ ω, g ω ∂(normRestrict ξ E) = c⁻¹ * ∫ ω in E, g ω ∂ξ := by
    rw [normRestrict, integral_smul_measure, hEc, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hc0.le, smul_eq_mul]
  rw [hR]
  refine tendsto_nhds_unique (IsPointLimit.tendsto_real hc g) ?_
  -- `⌊cN_j⌋/N_j → c`
  have hfl : Tendsto (fun j => (⌊c * N j⌋₊ : ℝ) / N j) atTop (𝓝 c) := by
    have hup : ∀ j, (⌊c * N j⌋₊ : ℝ) / N j ≤ c := fun j => by
      have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
      rw [div_le_iff₀ hNpos]; exact Nat.floor_le (by positivity)
    have hlo : ∀ j, c - 1 / N j ≤ (⌊c * N j⌋₊ : ℝ) / N j := fun j => by
      have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
      have := Nat.lt_floor_add_one (c * N j)
      rw [le_div_iff₀ hNpos, sub_mul, one_div, inv_mul_cancel₀ hNpos.ne']
      linarith
    have hlim : Tendsto (fun j => c - 1 / (N j : ℝ)) atTop (𝓝 c) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat.comp hN).const_sub c
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlo hup
  have hinv : Tendsto (fun j => ((⌊c * N j⌋₊ : ℝ) / N j)⁻¹) atTop (𝓝 c⁻¹) :=
    hfl.inv₀ hc0.ne'
  have hprod := hinv.mul (h.tendsto_restricted hN hN1 hc0 hc1 g)
  refine hprod.congr' ?_
  have hev : ∀ᶠ j in atTop, 1 ≤ ⌊c * N j⌋₊ := by
    have h1 : Tendsto (fun j => c * (N j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc0
    exact (tendsto_nat_floor_atTop.comp h1).eventually (eventually_ge_atTop 1)
  filter_upwards [hev] with j hj
  have hNpos : (0 : ℝ) < N j := by exact_mod_cast hN1 j
  have hfpos : (0 : ℝ) < ⌊c * N j⌋₊ := by exact_mod_cast hj
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  field_simp

/-! ### Proposition d:projected-flatness in the paper's form -/

/-- Statement, proved (`projectedFlatnessAtHeight_of` in `FlatnessReduction.lean`) from
`ProjectedFlatnessConvergent`. Paper: d:projected-flatness, "For every `c > 0` and every fixed
`h ≥ 1`, `E_c(conj(A°) S^h A°) = 0`", for the common model `η_c` at height `c` (limit of the
normalized samples `1 ≤ n ≤ ⌊cN_j⌋`), `A° = A − 𝓡_c A` with the projection `𝓡_c` onto all
rational eigenspaces of `η_c`; data: one-bounded multiplicative `u_j` with `u_j(1) = 1`,
twists with `t_j/N_j → τ` and equation (d:unique-twist). The proof of the paper uses
d:short-projected, d:short-arcs, (d:projected-multiplicativity) and the divisor graph. -/
def ProjectedFlatnessAtHeight : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ c : ℝ, 0 < c → ∀ ξ : Measure ModelPt,
      IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξ →
      ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ), ∀ k : ℕ, 1 ≤ k →
        ∫ ω, conj ((hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA)) ω) *
          (hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA))
            (modelShift^[k] ω) ∂ξ = 0

theorem modelShift_preimage_height (c : ℝ) :
    modelShift ⁻¹' (Prod.fst ⁻¹' Set.Iic c) = Prod.fst ⁻¹' Set.Iic c := rfl

/-- Paper: d:projected-flatness in the form used in "Restoring the twist", from the paper's
form at every height (normalized restriction of the models, `𝓡_c` commutes with height
restriction). This proves `ProjectedFlatnessModel` from
`ProjectedFlatnessAtHeight`. -/
theorem projectedFlatnessModel_of (hF : ProjectedFlatnessAtHeight) : ProjectedFlatnessModel := by
  intro N u t τ hN hN1 hb hu h1 ht hU ξ hξ h k hk c hc
  haveI := h.prob
  set E : Set ModelPt := Prod.fst ⁻¹' Set.Iic c with hEdef
  have hEm : MeasurableSet E := measurable_fst measurableSet_Iic
  show ∫ ω in E, conj (h.projCoord ω) * h.projCoord (modelShift^[k] ω) ∂ξ = 0
  rcases le_or_gt 1 c with hc1 | hc1
  · -- the whole space
    have hEξ : ξ E = 1 := by
      rw [hEdef, hξ.measure_Iic hN hN1 hc.le, min_eq_right hc1, ENNReal.ofReal_one]
    have hfull : ξ.restrict E = ξ := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have := (prob_compl_eq_zero_iff hEm).mpr hEξ
      exact this
    rw [hfull]
    have hξ1 : IsPointLimit (fun j => ⌊1 * (N j : ℝ)⌋₊) (modelPoint N u t) ξ := by
      have e : (fun j => ⌊1 * (N j : ℝ)⌋₊) = N := funext fun j => by simp
      rw [e]; exact hξ
    exact hF N u t τ hN hN1 hb hu h1 ht hU 1 one_pos ξ hξ1 h.mp h.memLp_A k hk
  · -- pass to the model at height `c`
    have hev : ∀ᶠ j in atTop, 1 ≤ ⌊c * N j⌋₊ := by
      have h1' : Tendsto (fun j => c * (N j : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc
      exact (tendsto_nat_floor_atTop.comp h1').eventually (eventually_ge_atTop 1)
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hev
    have hsh : StrictMono fun j => j + j₀ := fun a b hab => Nat.add_lt_add_right hab j₀
    have hmem : ∀ j, ∀ n ∈ Finset.Icc 1 ⌊c * N (j + j₀)⌋₊,
        modelPoint N u t (j + j₀) n ∈ modelBox c := by
      intro j n hn
      refine modelPoint_mem_modelBox t hb ?_
      have hNpos : (0 : ℝ) < N (j + j₀) := by exact_mod_cast hN1 _
      rw [div_le_iff₀ hNpos]
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    obtain ⟨ψ, hψ, ξc, hξc⟩ := exists_pointLimit (fun j => ⌊c * N (j + j₀)⌋₊)
      (fun j => modelPoint N u t (j + j₀)) (isCompact_modelBox c) hmem
      (fun j => hj₀ (j + j₀) (by omega))
    have hφ : StrictMono fun j => ψ j + j₀ := hsh.comp hψ
    have hξφ := hξ.comp hφ
    have hNφ : Tendsto (fun j => N (ψ j + j₀)) atTop atTop := hN.comp hφ.tendsto_atTop
    have hξc' : IsPointLimit (fun j => ⌊c * N (ψ j + j₀)⌋₊)
        (modelPoint (fun j => N (ψ j + j₀)) (fun j => u (ψ j + j₀)) (fun j => t (ψ j + j₀)))
        ξc := hξc
    have heq := hξφ.heightLimit_eq hNφ (fun j => hN1 _) hc hc1.le hξc'
    have hEξ : ξ E = ENNReal.ofReal c := by
      rw [hEdef, hξ.measure_Iic hN hN1 hc.le, min_eq_left hc1.le]
    have hE0 : ξ E ≠ 0 := by rw [hEξ]; exact (ENNReal.ofReal_pos.mpr hc).ne'
    subst heq
    haveI := isProbabilityMeasure_normRestrict (ξ := ξ) hE0
    have hSν := measurePreserving_normRestrict h.mp hEm (modelShift_preimage_height c)
    have hAν : MemLp modelA 2 (normRestrict ξ E) :=
      MemLp.of_bound h.meas_A.aestronglyMeasurable 1 (Eventually.of_forall h.norm_A)
    have hflat := hF (fun j => N (ψ j + j₀)) (fun j => u (ψ j + j₀)) (fun j => t (ψ j + j₀)) τ
      hNφ (fun j => hN1 _) (fun j n => hb _ _) (fun j => hu _) (fun j => h1 _)
      (ht.comp hφ.tendsto_atTop) (hU.comp hφ) c hc (normRestrict ξ E) hξc' hSν hAν k hk
    -- the projected coordinate of the restriction is the restriction of the projected coordinate
    set Φ := lpRestrict (ENNReal.inv_ne_top.mpr hE0) (normRestrict_le_smul ξ E) with hΦ
    have hproj : hAν.toLp modelA - rationalProjection (koopman hSν) (hAν.toLp modelA) =
        Φ h.projCoord := by
      have e1 : Φ (h.memLp_A.toLp modelA) = hAν.toLp modelA :=
        lpRestrict_toLp _ _ h.memLp_A hAν
      rw [IsTwistModel.projCoord, map_sub, e1, ← rationalProjection_lpRestrict hE0 hEm
        (modelShift_preimage_height c) h.mp hSν, e1]
    rw [hproj] at hflat
    have hae : (Φ h.projCoord : ModelPt → ℂ) =ᵐ[normRestrict ξ E] h.projCoord :=
      lpRestrict_ae _ _ _
    have haeS : (Φ h.projCoord : ModelPt → ℂ) ∘ modelShift^[k] =ᵐ[normRestrict ξ E]
        (h.projCoord : ModelPt → ℂ) ∘ modelShift^[k] :=
      hae.comp_tendsto (hSν.iterate k).quasiMeasurePreserving.tendsto_ae
    have hint : ∫ ω, conj ((Φ h.projCoord : ModelPt → ℂ) ω) *
        (Φ h.projCoord : ModelPt → ℂ) (modelShift^[k] ω) ∂(normRestrict ξ E) =
        ((ξ E)⁻¹).toReal • ∫ ω in E, conj (h.projCoord ω) * h.projCoord (modelShift^[k] ω) ∂ξ := by
      rw [← integral_smul_measure]
      refine integral_congr_ae ?_
      filter_upwards [hae, haeS] with ω h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, h2]
    rw [hint] at hflat
    have hc' : ((ξ E)⁻¹).toReal ≠ 0 := by
      rw [hEξ, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le]
      exact inv_ne_zero hc.ne'
    exact (smul_eq_zero.mp hflat).resolve_left hc'

end
end GelfondSarnak.Morphic
