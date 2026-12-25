import GelfondSarnak.Morphic.CenteringInner
import GelfondSarnak.Morphic.CenteringAlgebra

/-!
# The centering terms: assembly

Paper, proof of Proposition d:projected-flatness: "Expand the centering product and remove its
leading term. … Restrict to multiples of `u` and use (d:projected-multiplicativity), with total
replacement error `O(L₀J/P₀)`. For fixed `u` put `M = H/u`; the remaining expression is bounded
by the modulus of (d:centering-inner) … Summing the `u` weights gives `o(L₀/B₀)` for all
centering terms."

This file proves `CenteringNegligible` from `ShortArcsCutoff` (d:short-arcs for `V = w_u A°`), the
`LambertDigits` theorems `QualitativeRoughFourierStatement` and `PrimeReciprocalInput` (OAI Lemma
12.3 with (12.10)) and the standard statement `HerglotzIsometry`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate InnerProductSpace
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-! ### Expansion of one graph term -/

theorem abs_cutoffF_le_one {φ : ℝ → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (B : ℝ) (d : ℕ)
    (ω : ModelPt) : |cutoffF φ B d ω| ≤ 1 := by
  have := hφ01 ((coreCountF B d ω - coreMass B) / Real.sqrt (coreMass B))
  rw [abs_le]; unfold cutoffF; constructor <;> linarith [this.1, this.2]

theorem abs_divF_mul_le {φ : ℝ → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (B : ℝ) (q d : ℕ)
    (ω : ModelPt) : |divF q ω * cutoffF φ B d ω| ≤ 2 := by
  rw [abs_mul]
  have h1 := abs_divF_le q ω
  have h2 : |cutoffF φ B d ω| ≤ 1 := abs_cutoffF_le_one hφ01 B d ω
  calc |divF q ω| * |cutoffF φ B d ω| ≤ 2 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

/-- (centering terms) The summand of `d` expands into the terms `u = d/w_W`. -/
theorem integral_graphTerm_center_expand {M N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} [IsFiniteMeasure ξ] (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hM : ∀ᶠ j in atTop, 1 ≤ M j) (hS : MeasurePreserving modelShift ξ ξ) {B : ℝ} {d : ℕ}
    (hd : Squarefree d) (hband : ∀ p ∈ d.primeFactors, p ∈ bandSet B) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (k : ℕ) {F G : ModelPt → ℂ}
    (hF : AEStronglyMeasurable F ξ) (hG : AEStronglyMeasurable G ξ)
    (hFb : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ 2) (hGb : ∀ᵐ ω ∂ξ, ‖G ω‖ ≤ 2) :
    ∫ ω, graphTerm (fun ω => (centerF B d ω - divF d ω) * cutoffF φ B d ω) (cutoffF φ B d)
        (k * d) F G ω ∂ξ =
      ∑ W ∈ centerIdx B d, (centerCoeff W : ℂ) *
        ∫ ω, graphTerm (fun ω => divF (d / wOf W) ω * cutoffF φ B d ω) (cutoffF φ B d)
          (k * d) F G ω ∂ξ := by
  have hae := ae_centerF_sub_divF hξ hM hd hband
  have hpt : ∀ᵐ ω ∂ξ, graphTerm (fun ω => (centerF B d ω - divF d ω) * cutoffF φ B d ω)
      (cutoffF φ B d) (k * d) F G ω =
      ∑ W ∈ centerIdx B d, (centerCoeff W : ℂ) *
        graphTerm (fun ω => divF (d / wOf W) ω * cutoffF φ B d ω) (cutoffF φ B d)
          (k * d) F G ω := by
    filter_upwards [hae] with ω h
    simp only [graphTerm]
    rw [h]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun W _ => by ring
  have hwc := continuous_cutoffF hφ B d
  rw [integral_congr_ae hpt, integral_finsetSum]
  · exact Finset.sum_congr rfl fun W _ => integral_const_mul _ _
  · intro W _
    exact (integrable_graphTerm hS ((continuous_divF _).mul hwc).measurable hwc.measurable
      (abs_divF_mul_le hφ01 B _ d) (abs_cutoffF_le_one hφ01 B d) (k * d) hF hG hFb hGb).const_mul _

/-! ### Regrouping -/

theorem sum_regroup {α : Type*} [DecidableEq α] (X : Finset α) (f g : α → ℕ)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → g x = g y → x = y) (F : ℕ → ℕ → ℂ) :
    ∑ x ∈ X, F (f x) (g x) =
      ∑ a ∈ X.image f, ∑ b ∈ (X.filter (fun x => f x = a)).image g, F a b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := X.image f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  · intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact hinj x hx'.1 y hy'.1 (hx'.2.trans hy'.2.symm) hxy

/-! ### Asymptotics -/

theorem one_sub_oaiEps_eq : (1 - oaiEps) = 9999 / 10000 := by unfold oaiEps; norm_num

/-- `B^p / P₀ → 0`. -/
theorem tendsto_rpow_div_oaiP0 (p : ℝ) : Tendsto (fun B : ℝ => B ^ p / oaiP0 B) atTop (𝓝 0) := by
  set e := 1 - oaiEps with he
  have he0 : 0 < e := one_sub_oaiEps_pos
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / e) 1 one_pos).comp
    (tendsto_rpow_atTop he0)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  simp only [Function.comp_apply, oaiP0, neg_mul, one_mul]
  rw [← Real.rpow_mul hB.le, mul_div_cancel₀ _ he0.ne', Real.exp_neg, div_eq_mul_inv]

/-- `(log B)⁴ B^{−r} → 0` for `r > 0`. -/
theorem tendsto_log_pow_four_mul_rpow_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun B : ℝ => Real.log B ^ 4 * B ^ (-r)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hr).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl : 0 ≤ Real.log B := Real.log_nonneg hB.le
  rw [Real.rpow_neg (by linarith), div_eq_mul_inv]
  congr 1
  exact_mod_cast Real.rpow_natCast (Real.log B) 4

/-- The replacement error: `B (5/4)^{C₀ log B + 1} 16 (C₀ log B + 1)/P₀ → 0`. -/
theorem eventually_centerErr_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℝ in atTop, B * ((5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) *
      (16 * ((C₀ * Real.log B + 1) / oaiP0 B))) ≤ δ := by
  set s := C₀ * Real.log (5 / 4) with hs
  have hK : 0 < 20 * (C₀ + 1) := by positivity
  have h := (tendsto_order.1 (tendsto_rpow_div_oaiP0 (s + 2))).2 (δ / (20 * (C₀ + 1)))
    (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with B hB hB1
  have hB0 : 0 < B := by linarith
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have e1 : (5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) = 5 / 4 * B ^ s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num),
      Real.rpow_def_of_pos hB0, hs]
    ring_nf
  have e2 : B ^ (s + 2) = B ^ s * B ^ 2 := by
    rw [Real.rpow_add hB0, Real.rpow_two]
  have hl : C₀ * Real.log B + 1 ≤ (C₀ + 1) * B := by
    have := Real.log_le_sub_one_of_pos hB0
    nlinarith
  have hl0 : 0 ≤ C₀ * Real.log B + 1 := by
    have := Real.log_nonneg hB1; positivity
  have hBs : 0 ≤ B ^ s := Real.rpow_nonneg hB0.le _
  calc B * ((5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) * (16 * ((C₀ * Real.log B + 1) / oaiP0 B)))
      = 20 * B * B ^ s * (C₀ * Real.log B + 1) / oaiP0 B := by rw [e1]; field_simp; try ring
    _ ≤ 20 * B * B ^ s * ((C₀ + 1) * B) / oaiP0 B := by
        gcongr
    _ = 20 * (C₀ + 1) * (B ^ (s + 2) / oaiP0 B) := by rw [e2]; field_simp; try ring
    _ ≤ 20 * (C₀ + 1) * (δ / (20 * (C₀ + 1))) := mul_le_mul_of_nonneg_left hB.le hK.le
    _ = δ := by field_simp

/-- The main term: `K (B^e/2)^{−1/100} (log B/B^e)⁴ ≤ (δ/B)⁴` for large `B`. -/
theorem eventually_centerMain_le {K : ℝ} (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℝ in atTop, K * ((B ^ (1 - oaiEps) / 2) ^ (-(1 / 100 : ℝ)) *
      (Real.log B / B ^ (1 - oaiEps)) ^ 4) ≤ (δ / B) ^ 4 := by
  set e := 1 - oaiEps with he
  have he1 : e = 9999 / 10000 := one_sub_oaiEps_eq
  set r := 4 * e + e / 100 - 4 with hr
  have hr0 : 0 < r := by rw [hr, he1]; norm_num
  have h := (tendsto_order.1 (tendsto_log_pow_four_mul_rpow_neg hr0)).2
    (δ ^ 4 / (K * 2 ^ (1 / 100 : ℝ) + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 1] with B hB hB1
  have hB0 : 0 < B := by linarith
  have hBe : 0 < B ^ e := Real.rpow_pos_of_pos hB0 _
  have e1 : (B ^ e / 2) ^ (-(1 / 100 : ℝ)) = 2 ^ (1 / 100 : ℝ) * B ^ (-(e / 100)) := by
    rw [Real.div_rpow hBe.le (by norm_num), ← Real.rpow_mul hB0.le, Real.rpow_neg (by norm_num),
      div_inv_eq_mul]
    ring_nf
  have e2 : (Real.log B / B ^ e) ^ 4 * B ^ 4 = Real.log B ^ 4 * B ^ (4 - 4 * e) := by
    have : (B ^ e) ^ 4 = B ^ (4 * e) := by
      rw [← Real.rpow_mul_natCast hB0.le]; ring_nf
    rw [div_pow, this, Real.rpow_sub hB0, Real.rpow_mul hB0.le]
    have h4 : (B ^ (4 : ℝ)) = B ^ 4 := by exact_mod_cast Real.rpow_natCast B 4
    rw [← Real.rpow_mul hB0.le, h4]
    field_simp
  have e3 : B ^ (-(e / 100)) * B ^ (4 - 4 * e) = B ^ (-r) := by
    rw [← Real.rpow_add hB0]; congr 1; rw [hr]; ring
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB1.le
  have hmain : K * ((B ^ e / 2) ^ (-(1 / 100 : ℝ)) * (Real.log B / B ^ e) ^ 4) * B ^ 4 =
      K * 2 ^ (1 / 100 : ℝ) * (Real.log B ^ 4 * B ^ (-r)) := by
    rw [e1, mul_assoc, mul_assoc, e2, ← e3]; ring
  have hB4 : 0 < B ^ 4 := by positivity
  rw [show (δ / B) ^ 4 = δ ^ 4 / B ^ 4 from div_pow δ B 4, le_div_iff₀ hB4, hmain]
  have hK2 : 0 ≤ K * 2 ^ (1 / 100 : ℝ) := by positivity
  have hx : 0 ≤ Real.log B ^ 4 * B ^ (-r) := by positivity
  calc K * 2 ^ (1 / 100 : ℝ) * (Real.log B ^ 4 * B ^ (-r))
      ≤ (K * 2 ^ (1 / 100 : ℝ) + 1) * (δ ^ 4 / (K * 2 ^ (1 / 100 : ℝ) + 1)) := by
        apply mul_le_mul (by linarith) hB.le hx (by positivity)
    _ = δ ^ 4 := by field_simp

theorem eventually_P0_large : ∀ᶠ B : ℝ in atTop,
    6 ≤ oaiP0 B ∧ 2 * Real.log 2 ≤ B ^ (1 - oaiEps) := by
  have hy := tendsto_rpow_atTop one_sub_oaiEps_pos
  have hP : Tendsto oaiP0 atTop atTop := Real.tendsto_exp_atTop.comp hy
  exact (hP.eventually_ge_atTop 6).and (hy.eventually_ge_atTop _)

theorem isFiniteMeasure_normRestrict' {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    (E : Set ModelPt) : IsFiniteMeasure (normRestrict ξ E) := by
  refine ⟨?_⟩
  rw [normRestrict, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  by_cases h : ξ E = 0
  · rw [h, mul_zero]; exact ENNReal.zero_lt_top
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]; exact ENNReal.one_lt_top

theorem card_primeFactors_le_of {B C₀ : ℝ} {d : ℕ}
    (hJ : (d.primeFactors.card : ℤ) ≤ ⌈C₀ * Real.log B⌉) :
    (d.primeFactors.card : ℝ) ≤ C₀ * Real.log B + 1 := by
  have h1 : ((d.primeFactors.card : ℤ) : ℝ) ≤ (⌈C₀ * Real.log B⌉ : ℝ) := by exact_mod_cast hJ
  have h2 := Int.ceil_lt_add_one (C₀ * Real.log B)
  push_cast at h1
  linarith

theorem mem_bandSet_of_mem_centerIdx {B : ℝ} {d : ℕ} {W : Finset ℕ} (hW : W ∈ centerIdx B d)
    {p : ℕ} (hp : p ∈ W) : p ∈ centerBand B :=
  (Finset.mem_inter.mp (subset_of_mem_centerIdx hW hp)).2

theorem oaiP0_lt_of_mem_centerBand {B : ℝ} {p : ℕ} (hp : p ∈ centerBand B) : oaiP0 B < p := by
  obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  unfold oaiP0
  calc Real.exp (B ^ (1 - oaiEps)) < Real.exp (Real.log p) := Real.exp_lt_exp.mpr h1
    _ = p := Real.exp_log hp0

/-- (d:centering-inner) The inner sum for one fixed `u`: Hölder, the Fejér transfer with arcs of
length `1/M` and OAI Lemma 12.3 with (12.10) give the bound `o(1/B₀)`. -/
theorem norm_centerInner_le (hH : HerglotzIsometry) {ξ : Measure ModelPt}
    [IsProbabilityMeasure ξ] (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ)
    {w : ModelPt → ℝ} (hw : Continuous w) (hw01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) {C : ℝ}
    (hC : 0 ≤ C)
    (harc : ∀ V : Lp ℂ 2 ξ, (V : ModelPt → ℂ) =ᵐ[ξ]
        (fun ω => (w ω : ℂ) * projCoordFun ξ hS hA ω) →
      ∀ σ : Measure Circle1, IsSpectralMeasure (koopman hS) V σ →
      ∀ M : ℝ, 3 ≤ M → ∀ x : ℝ,
        σ (arc x (1 / M)) ≤ ENNReal.ofReal (C * Real.log M ^ (-(1 / 100 : ℝ))))
    {k : ℕ} (hk : 1 ≤ k) {B Vq δ : ℝ} (hVq : 0 ≤ Vq)
    (hQB : ∀ D : ℕ, (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      (∫ θ, ‖weightedRoughFourier Z c k θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        Vq / (D : ℝ) * (Real.log B / B ^ (9999 / 10000 : ℝ)) ^ 4)
    (hP0 : 6 ≤ oaiP0 B) (hlog2 : 2 * Real.log 2 ≤ B ^ (1 - oaiEps)) (hδB : 0 ≤ δ / B)
    (hmain : 64 * (20 * (k : ℝ) + 2) * C * Vq * ((B ^ (1 - oaiEps) / 2) ^ (-(1 / 100 : ℝ)) *
      (Real.log B / B ^ (1 - oaiEps)) ^ 4) ≤ (δ / B) ^ 4)
    {H τ' : ℝ} (hτ' : τ' < 2) (hH0 : 0 < H) {v : ℕ} (hv : 1 ≤ v) (Z : Finset ℕ)
    (hZne : Z.Nonempty)
    (hZ : ∀ z ∈ Z, H < (v : ℝ) * z ∧ (v : ℝ) * z ≤ τ' * H ∧ oaiP0 B < z ∧
      HasNoPrimeFactorBelow (oaiP0 B) z)
    (c : ℕ → ℂ) (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1) :
    ‖∑ z ∈ Z, c z / (z : ℂ) * ∫ ω, (w ω : ℂ) * conj (projCoordFun ξ hS hA ω) *
        ((w (modelShift^[k * z] ω) : ℂ) * projCoordFun ξ hS hA (modelShift^[k * z] ω)) ∂ξ‖
      ≤ δ / B := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  set D₀ := ⌈H / v⌉₊ with hD₀
  have hz1 : ∀ z ∈ Z, D₀ ≤ z ∧ z < 2 * D₀ := by
    intro z hz
    obtain ⟨h1, h2, -, -⟩ := hZ z hz
    constructor
    · rw [hD₀, Nat.ceil_le, div_le_iff₀ hv0]; linarith
    · have hle : H / v ≤ D₀ := Nat.le_ceil _
      have h3 : (z : ℝ) ≤ τ' * (H / v) := by
        rw [mul_div_assoc', le_div_iff₀ hv0]; linarith
      have h4 : τ' * (H / v) < 2 * (H / v) := mul_lt_mul_of_pos_right hτ' (div_pos hH0 hv0)
      have : (z : ℝ) < 2 * D₀ := by linarith
      exact_mod_cast this
  obtain ⟨z₀, hz₀⟩ := hZne
  have hD₀P : oaiP0 B / 2 < D₀ := by
    have h1 := (hZ z₀ hz₀).2.2.1
    have h2 : ((z₀ : ℕ) : ℝ) < 2 * D₀ := by exact_mod_cast (hz1 z₀ hz₀).2
    linarith
  have hD₀3 : 3 ≤ D₀ := by
    have : (3 : ℝ) < D₀ := by linarith
    exact_mod_cast this.le
  have hD₀pos : (0 : ℝ) < D₀ := by linarith
  have he : (9999 / 10000 : ℝ) = 1 - oaiEps := one_sub_oaiEps_eq.symm
  have hP0def : oaiP0 B = Real.exp (B ^ (1 - oaiEps)) := rfl
  have hint := hQB D₀ (by rw [he, ← hP0def]; linarith) Z c
    (fun z hz => ⟨(hz1 z hz).1, by have := (hz1 z hz).2; omega,
      by rw [he, ← hP0def]; exact (hZ z hz).2.2.2⟩) hc
  rw [he] at hint
  set y := B ^ (1 - oaiEps) with hy
  have hlog2pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hy0 : 0 < y / 2 := by linarith
  have hlogD : y / 2 ≤ Real.log D₀ := by
    have h1 : Real.log (oaiP0 B / 2) ≤ Real.log D₀ :=
      Real.log_le_log (by linarith) hD₀P.le
    rw [Real.log_div (ne_of_gt (by linarith)) (by norm_num), hP0def, Real.log_exp] at h1
    linarith
  have hrp : Real.log D₀ ^ (-(1 / 100 : ℝ)) ≤ (y / 2) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hy0 hlogD (by norm_num)
  have hL0 : 0 ≤ Real.log D₀ ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg (hy0.le.trans hlogD) _
  have hbound := norm_centerInner_pow4_le hH hS hA hw hw01 hC harc hD₀3 hk Z hz1 c
  have hX : 0 ≤ (20 * (k : ℝ) + 2) * D₀ * (C * Real.log D₀ ^ (-(1 / 100 : ℝ))) :=
    mul_nonneg (mul_nonneg (by positivity) hD₀pos.le) (mul_nonneg hC hL0)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hδB ?_
  refine hbound.trans (le_trans ?_ hmain)
  calc 64 * ((20 * (k : ℝ) + 2) * D₀ * (C * Real.log D₀ ^ (-(1 / 100 : ℝ))) *
        ∫ t, ‖weightedRoughFourier Z c k t‖ ^ 4 ∂haarT)
      ≤ 64 * ((20 * (k : ℝ) + 2) * D₀ * (C * Real.log D₀ ^ (-(1 / 100 : ℝ))) *
        (Vq / D₀ * (Real.log B / y) ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint hX) (by norm_num)
    _ = 64 * (20 * (k : ℝ) + 2) * C * Vq *
        (Real.log D₀ ^ (-(1 / 100 : ℝ)) * (Real.log B / y) ^ 4) := by
        field_simp
    _ ≤ 64 * (20 * (k : ℝ) + 2) * C * Vq * ((y / 2) ^ (-(1 / 100 : ℝ)) * (Real.log B / y) ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrp (by positivity))
          (by positivity)

theorem sum_inv_primeFactors_mono {v d : ℕ} (hd : d ≠ 0) (hvd : v ∣ d) :
    ∑ p ∈ v.primeFactors, (1 : ℝ) / p ≤ ∑ p ∈ d.primeFactors, (1 : ℝ) / p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hvd hd)
    fun p _ _ => by positivity

/-- The replacement error for one `d`: `∑_W |c_W| u⁻¹ |E_{d,W}| ≤ (5/4)^J · 16 (J/P₀) / d`. -/
theorem sum_centerErr_le {B C₀ : ℝ} (hB : 1 ≤ B) (hC₀ : 0 ≤ C₀) {d : ℕ} (hd : Squarefree d)
    (hband : ∀ p ∈ d.primeFactors, p ∈ bandSet B)
    (hJ : (d.primeFactors.card : ℤ) ≤ ⌈C₀ * Real.log B⌉) (E : Finset ℕ → ℂ)
    (hE : ∀ W ∈ centerIdx B d,
      ‖E W‖ ≤ 16 * ∑ p ∈ (d / wOf W).primeFactors, (1 : ℝ) / p) :
    ∑ W ∈ centerIdx B d, ‖(centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * E W)‖ ≤
      (5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) * (16 * ((C₀ * Real.log B + 1) / oaiP0 B)) / d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  set S := ∑ p ∈ d.primeFactors, (1 : ℝ) / p with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => by positivity
  have hSle : S ≤ (C₀ * Real.log B + 1) / oaiP0 B := sum_inv_primeFactors_le hB hband hJ
  have hterm : ∀ W ∈ centerIdx B d,
      ‖(centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * E W)‖ ≤ oaiTheta ^ W.card * (16 * S / d) := by
    intro W hW
    have hWp := prime_of_mem_centerIdx hW
    have hWsub : W ⊆ d.primeFactors :=
      fun p hp => (Finset.mem_inter.mp (subset_of_mem_centerIdx hW hp)).1
    have hmd := wOf_mul_div hd hWsub
    have hw0 : (0 : ℝ) < wOf W := by exact_mod_cast wOf_pos hWp
    have hv0 : d / wOf W ≠ 0 := by
      intro h; rw [h, zero_mul] at hmd; exact hd0 hmd.symm
    have hvpos : (0 : ℝ) < (d / wOf W : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hv0
    have hdcast : ((d / wOf W : ℕ) : ℝ) * wOf W = d := by exact_mod_cast hmd
    have hEW : ‖E W‖ ≤ 16 * S :=
      (hE W hW).trans (mul_le_mul_of_nonneg_left
        (sum_inv_primeFactors_mono hd0 ⟨wOf W, hmd.symm⟩) (by norm_num))
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_centerCoeff hWp,
      Complex.norm_natCast]
    calc oaiTheta ^ W.card / (wOf W : ℝ) * (((d / wOf W : ℕ) : ℝ)⁻¹ * ‖E W‖)
        ≤ oaiTheta ^ W.card / (wOf W : ℝ) * (((d / wOf W : ℕ) : ℝ)⁻¹ * (16 * S)) := by
          gcongr
          · unfold oaiTheta; positivity
      _ = oaiTheta ^ W.card * (16 * S / d) := by
          rw [← hdcast]; field_simp
  have hθ : (0 : ℝ) ≤ oaiTheta := by unfold oaiTheta; norm_num
  have hcard : (d.primeFactors.card : ℝ) ≤ C₀ * Real.log B + 1 := card_primeFactors_le_of hJ
  have hpow : (1 + oaiTheta) ^ d.primeFactors.card ≤ (5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) := by
    have e : (1 + oaiTheta) = 5 / 4 := by unfold oaiTheta; norm_num
    rw [e, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard
  calc ∑ W ∈ centerIdx B d, ‖(centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * E W)‖
      ≤ ∑ W ∈ centerIdx B d, oaiTheta ^ W.card * (16 * S / d) := Finset.sum_le_sum hterm
    _ = (∑ W ∈ centerIdx B d, oaiTheta ^ W.card) * (16 * S / d) := by rw [Finset.sum_mul]
    _ ≤ (5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) * (16 * S / d) :=
        mul_le_mul_of_nonneg_right ((sum_theta_pow_le B d).trans hpow) (by positivity)
    _ ≤ (5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) * (16 * ((C₀ * Real.log B + 1) / oaiP0 B) / d) := by
        gcongr
    _ = _ := by ring

/-- Facts on one pair `(d, W)`: `d = u w_W`, `w_W > P₀` and `w_W` has no prime factor below `P₀`. -/
theorem center_pair_facts {B : ℝ} {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ∈ centerIdx B d) :
    d / wOf W * wOf W = d ∧ oaiP0 B < wOf W ∧ HasNoPrimeFactorBelow (oaiP0 B) (wOf W) ∧
      (wOf W).primeFactors = W := by
  have hWp := prime_of_mem_centerIdx hW
  have hWsub : W ⊆ d.primeFactors :=
    fun p hp => (Finset.mem_inter.mp (subset_of_mem_centerIdx hW hp)).1
  have hpf : (wOf W).primeFactors = W := Nat.primeFactors_prod hWp
  have hw0 := wOf_pos hWp
  refine ⟨wOf_mul_div hd hWsub, ?_, ?_, hpf⟩
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hW).1
    have h1 := oaiP0_lt_of_mem_centerBand (mem_bandSet_of_mem_centerIdx hW hp)
    have h2 : p ≤ wOf W := Nat.le_of_dvd hw0 (Finset.dvd_prod_of_mem _ hp)
    have h3 : (p : ℝ) ≤ wOf W := by exact_mod_cast h2
    linarith
  · intro q hq hlt hdvd
    have hqW : q ∈ W := hpf ▸ Nat.mem_primeFactors.mpr ⟨hq, hdvd, hw0.ne'⟩
    have := oaiP0_lt_of_mem_centerBand (mem_bandSet_of_mem_centerIdx hW hqW)
    linarith

/-- Regrouping the pairs `(d, W)` by `u = d / w_W`. -/
theorem sum_sigma_regroup (D : Finset ℕ) (I : ℕ → Finset (Finset ℕ))
    (hinj : ∀ x ∈ D.sigma I, ∀ y ∈ D.sigma I,
      x.1 / wOf x.2 = y.1 / wOf y.2 → wOf x.2 = wOf y.2 → x = y) (F : ℕ → ℕ → ℂ) :
    ∑ d ∈ D, ∑ W ∈ I d, F (d / wOf W) (wOf W) =
      ∑ v ∈ (D.sigma I).image (fun x : (_ : ℕ) × Finset ℕ => x.1 / wOf x.2),
        ∑ z ∈ ((D.sigma I).filter (fun x : (_ : ℕ) × Finset ℕ => x.1 / wOf x.2 = v)).image
          (fun x : (_ : ℕ) × Finset ℕ => wOf x.2), F v z := by
  rw [Finset.sum_sigma' D I (fun d W => F (d / wOf W) (wOf W))]
  exact sum_regroup _ (fun x : (_ : ℕ) × Finset ℕ => x.1 / wOf x.2)
    (fun x : (_ : ℕ) × Finset ℕ => wOf x.2) hinj F

/-- Statement, proved: the centering terms are negligible (proof of d:projected-flatness,
"Summing the `u` weights gives `o(L₀/B₀)` for all centering terms"), from d:short-arcs for the
cutoff coordinates (`ShortArcsCutoff`), OAI Lemma 12.3 with (12.10) (the `LambertDigits` theorems
`QualitativeRoughFourierStatement`, `PrimeReciprocalInput`) and `HerglotzIsometry`. -/
theorem centeringNegligible_of (hSA : ShortArcsCutoff) (hQ : QualitativeRoughFourierStatement)
    (hP : PrimeReciprocalInput) (hH : HerglotzIsometry) : CenteringNegligible := by
  intro N u t τ hN hN1 hu hmult hu1 ht hU a ha hs c hc k hk τ' hτ1 hτ2 T₀ hT0 C₀ hC₀ ε hε
  obtain ⟨Carc, hCarc, harcs⟩ := hSA N u t τ hN hN1 hu hmult hu1 ht hU a ha hs T₀ hT0
  obtain ⟨Uq, Vq, hUq, hVq, hQev⟩ := hQ hP
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [hQev, eventually_centerErr_le (by linarith : (0 : ℝ) ≤ C₀) hε2,
    eventually_centerMain_le (K := 64 * (20 * (k : ℝ) + 2) * Carc * Vq) (by positivity) hε2,
    eventually_P0_large, eventually_ge_atTop 1]
    with B hQB hB1 hB2 hB3 hB
  intro H D hD ψ hψ ξ' hξ' hM1 hS' hA'
  obtain ⟨hH1, -, hDd⟩ := hD
  have hNψ : Tendsto (fun j => N (ψ j)) atTop atTop := hN.comp hψ.tendsto_atTop
  have huψ : ∀ j n, ‖u (ψ j) n‖ ≤ 1 := fun j n => hu (ψ j) n
  have hmultψ : ∀ j, CoprimeMultiplicative (u (ψ j)) := fun j => hmult (ψ j)
  have hH0 : 0 < H := by linarith
  have hHc : 0 < H * c := mul_pos hH0 hc
  have hM : Tendsto (fun j => ⌊H * c * N (ψ j)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hNψ).const_mul_atTop hHc)
  haveI := hξ'.1
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hL0 : 0 ≤ oaiL0 B := by
    unfold oaiL0
    have : 0 ≤ oaiA := (Real.exp_pos _).le
    exact mul_nonneg (Finset.prod_nonneg fun p _ => by positivity)
      (Finset.prod_nonneg fun p _ => by positivity)
  have hφc : Continuous (trapezoid T₀) := continuous_trapezoid T₀
  have hφ01 : ∀ x, 0 ≤ trapezoid T₀ x ∧ trapezoid T₀ x ≤ 1 := trapezoid_mem T₀
  -- the models at the heights `Hc/v`
  set xi : ℕ → Measure ModelPt := fun v => normRestrict ξ' (Prod.fst ⁻¹' Set.Iic (H * c / v))
    with hxi
  have hxiS : ∀ v, MeasurePreserving modelShift (xi v) (xi v) := fun v =>
    measurePreserving_normRestrict hS' (measurable_fst measurableSet_Iic)
      (modelShift_preimage_height _)
  have hxiF : ∀ v, IsFiniteMeasure (xi v) := fun v => isFiniteMeasure_normRestrict' _
  have hxiA : ∀ v, MemLp modelA 2 (xi v) := fun v => @memLp_modelA_of (xi v) (hxiF v)
  have hxiP : ∀ v : ℕ, 1 ≤ v →
      IsPointLimit (fun j => ⌊H * c * N (ψ j)⌋₊ / v)
        (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) (xi v) ∧
      IsPointLimit (fun j => ⌊H * c / v * N (ψ j)⌋₊)
        (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) (xi v) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
    have hcd : H * c / v ≤ H * c := div_le_self hHc.le (by exact_mod_cast hv)
    have h0 := hξ'.heightRestrict hNψ huψ (by positivity) hcd
    refine ⟨?_, h0⟩
    have hfloor : (fun j => ⌊H * c / v * (N (ψ j) : ℝ)⌋₊) =
        fun j => ⌊H * c * N (ψ j)⌋₊ / v := by
      funext j; rw [← Nat.floor_div_natCast]; congr 1; ring
    rw [← hfloor]; exact h0
  set A := projCoordFun ξ' hS' hA' with hAdef
  set Corr : ℕ → ℕ → ℂ := fun v n =>
    ∫ ω, (cutoffF (trapezoid T₀) B v ω : ℂ) * conj (projCoordFun (xi v) (hxiS v) (hxiA v) ω) *
      ((cutoffF (trapezoid T₀) B v (modelShift^[n] ω) : ℂ) *
        projCoordFun (xi v) (hxiS v) (hxiA v) (modelShift^[n] ω)) ∂(xi v) with hCorr
  have hAm : AEStronglyMeasurable A ξ' := (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hAc : AEStronglyMeasurable (fun ω => conj (A ω)) ξ' :=
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  have hAb : ∀ᵐ ω ∂ξ', ‖A ω‖ ≤ 2 := ae_norm_projCoord_le hS' hA'
  have hAcb : ∀ᵐ ω ∂ξ', ‖conj (A ω)‖ ≤ 2 := hAb.mono fun ω h => by rwa [Complex.norm_conj]
  -- step 1: expansion of each summand
  set T : ℕ → Finset ℕ → ℂ := fun d W =>
    ∫ ω, graphTerm (fun ω => divF (d / wOf W) ω * cutoffF (trapezoid T₀) B d ω)
      (cutoffF (trapezoid T₀) B d) (k * d) (fun ω => conj (A ω)) A ω ∂ξ' with hT
  have hexp : graphSumW ξ' (fun d ω => centerF B d ω - divF d ω) (trapezoid T₀) B k D
      (fun ω => conj (A ω)) A =
      ∑ d ∈ D, ((oaiA ^ omegaCore B d : ℝ) : ℂ) *
        ∑ W ∈ centerIdx B d, (centerCoeff W : ℂ) * T d W := by
    unfold graphSumW
    refine Finset.sum_congr rfl fun d hdD => ?_
    obtain ⟨hsq, hpS, -⟩ := hDd d hdD
    congr 1
    exact integral_graphTerm_center_expand hξ' (hM.eventually_ge_atTop 1) hS' hsq hpS hφc hφ01 k
      hAc hAm hAcb hAb
  -- step 2: evaluation on multiples of `u = d / w_W`
  have hcoup : ∀ d ∈ D, ∀ W ∈ centerIdx B d,
      ‖((d / wOf W : ℕ) : ℂ) * T d W -
        ((‖a (d / wOf W)‖ ^ 2 : ℝ) : ℂ) * Corr (d / wOf W) (k * wOf W)‖ ≤
        16 * ∑ p ∈ (d / wOf W).primeFactors, (1 : ℝ) / p := by
    intro d hdD W hW
    obtain ⟨hsq, -, hd1, -⟩ := hDd d hdD
    have hmd := (center_pair_facts hsq hW).1
    have hv1 : 1 ≤ d / wOf W := by
      rcases Nat.eq_zero_or_pos (d / wOf W) with h | h
      · rw [h, zero_mul] at hmd; omega
      · exact h
    have e1 : k * d = k * wOf W * (d / wOf W) := by
      conv_lhs => rw [← hmd]
      ring
    have hT' : T d W = ∫ ω, graphTerm
        (fun ω => divF (d / wOf W) ω * cutoffF (trapezoid T₀) B (d / wOf W) ω)
        (cutoffF (trapezoid T₀) B (d / wOf W)) (k * wOf W * (d / wOf W))
        (fun ω => conj (A ω)) A ω ∂ξ' := by
      show (∫ ω, graphTerm (fun ω => divF (d / wOf W) ω * cutoffF (trapezoid T₀) B d ω)
        (cutoffF (trapezoid T₀) B d) (k * d) (fun ω => conj (A ω)) A ω ∂ξ') = _
      rw [e1, cutoffF_div_wOf (trapezoid T₀) hsq hW]
    rw [hT']
    exact norm_corr_multiple_cut_sub_le hM hv1 hξ' (hxiP _ hv1).1 hS' (hxiS _) hA' (hxiA _)
      huψ hmultψ ((ha (d / wOf W)).comp hψ.tendsto_atTop) hφc hφ01 B (k * wOf W)
  -- step 3: split into main and error terms
  set Aℂ : ℕ → ℂ := fun d => ((oaiA ^ omegaCore B d : ℝ) : ℂ) with hAℂ
  set r : ℕ → ℝ := fun v => ‖a v‖ ^ 2 with hr
  set cz : ℕ → ℂ := fun z => (((-oaiTheta) ^ z.primeFactors.card : ℝ) : ℂ) with hcz
  set F : ℕ → ℕ → ℂ := fun v z => Aℂ v * ((v : ℂ)⁻¹ * (r v : ℂ)) * (cz z / (z : ℂ) * Corr v (k * z))
    with hF
  set Er : ℕ → Finset ℕ → ℂ := fun d W => ((d / wOf W : ℕ) : ℂ) * T d W -
      ((r (d / wOf W) : ℝ) : ℂ) * Corr (d / wOf W) (k * wOf W) with hEr
  have hsplit : graphSumW ξ' (fun d ω => centerF B d ω - divF d ω) (trapezoid T₀) B k D
      (fun ω => conj (A ω)) A =
      (∑ d ∈ D, ∑ W ∈ centerIdx B d, F (d / wOf W) (wOf W)) +
      ∑ d ∈ D, Aℂ d * ∑ W ∈ centerIdx B d,
        (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W) := by
    rw [hexp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hdD => ?_
    obtain ⟨hsq, -, hd1, -⟩ := hDd d hdD
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W hW => ?_
    obtain ⟨hmd, -, -, hpf⟩ := center_pair_facts hsq hW
    have hv0 : ((d / wOf W : ℕ) : ℂ) ≠ 0 := by
      have : d / wOf W ≠ 0 := by
        intro h; rw [h, zero_mul] at hmd; omega
      exact_mod_cast this
    have hw0 : ((wOf W : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (wOf_pos (prime_of_mem_centerIdx hW)).ne'
    have hTd : T d W = ((d / wOf W : ℕ) : ℂ)⁻¹ *
        (((r (d / wOf W) : ℝ) : ℂ) * Corr (d / wOf W) (k * wOf W)) +
        ((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W := by
      simp only [hEr]
      field_simp
      ring
    have hcW : (centerCoeff W : ℂ) = cz (wOf W) / (wOf W : ℂ) := by
      simp only [hcz, centerCoeff, hpf]
      push_cast
      ring
    rw [hTd, hcW]
    simp only [hF, hAℂ, omegaCore_div_wOf hsq hW]
    ring
  -- step 4: the error terms
  have hB0 : 0 < B := by linarith
  have hθ0 : (0 : ℝ) ≤ oaiTheta := by unfold oaiTheta; norm_num
  have hA0 : (0 : ℝ) ≤ oaiA := (Real.exp_pos _).le
  have hnormA : ∀ d, ‖Aℂ d‖ = oaiA ^ omegaCore B d := fun d => by
    simp only [hAℂ, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (pow_nonneg hA0 _)
  set X : ℝ := (5 / 4 : ℝ) ^ (C₀ * Real.log B + 1) * (16 * ((C₀ * Real.log B + 1) / oaiP0 B))
    with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ C₀ * Real.log B + 1 := by
      have := Real.log_nonneg hB
      nlinarith
    positivity
  have hXle : X ≤ ε / 2 / B := by
    rw [le_div_iff₀ hB0, mul_comm]; exact hB1
  have hErr : ‖∑ d ∈ D, Aℂ d * ∑ W ∈ centerIdx B d,
      (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W)‖ ≤ oaiL0 B * (ε / 2 / B) := by
    have hd : ∀ d ∈ D, ‖Aℂ d * ∑ W ∈ centerIdx B d,
        (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W)‖ ≤
          oaiA ^ omegaCore B d / d * X := by
      intro d hdD
      obtain ⟨hsq, hpS, -, -, -, hJ⟩ := hDd d hdD
      rw [norm_mul, hnormA]
      have h1 := norm_sum_le (centerIdx B d)
        (fun W => (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W))
      have h2 := sum_centerErr_le hB (by linarith) hsq hpS hJ (Er d)
        (fun W hW => hcoup d hdD W hW)
      calc oaiA ^ omegaCore B d * ‖∑ W ∈ centerIdx B d,
            (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W)‖
          ≤ oaiA ^ omegaCore B d * (X / d) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hA0 _)
        _ = oaiA ^ omegaCore B d / d * X := by ring
    calc ‖∑ d ∈ D, Aℂ d * ∑ W ∈ centerIdx B d,
          (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W)‖
        ≤ ∑ d ∈ D, ‖Aℂ d * ∑ W ∈ centerIdx B d,
          (centerCoeff W : ℂ) * (((d / wOf W : ℕ) : ℂ)⁻¹ * Er d W)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ D, oaiA ^ omegaCore B d / d * X := Finset.sum_le_sum hd
      _ = (∑ d ∈ D, oaiA ^ omegaCore B d / (d : ℝ)) * X := by rw [Finset.sum_mul]
      _ ≤ oaiL0 B * X := mul_le_mul_of_nonneg_right
          (sum_oaiA_div_le_oaiL0 D fun d hd => ⟨(hDd d hd).1, (hDd d hd).2.1⟩) hX0
      _ ≤ oaiL0 B * (ε / 2 / B) := mul_le_mul_of_nonneg_left hXle hL0
  -- step 5: regrouping by `u` and the inner sums
  have hinj : ∀ x ∈ (D.sigma (centerIdx B)), ∀ y ∈ (D.sigma (centerIdx B)),
      x.1 / wOf x.2 = y.1 / wOf y.2 → wOf x.2 = wOf y.2 → x = y := by
    intro x hx y hy h1 h2
    obtain ⟨hxD, hxW⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hyD, hyW⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hmx, -, -, hpx⟩ := center_pair_facts (hDd _ hxD).1 hxW
    obtain ⟨hmy, -, -, hpy⟩ := center_pair_facts (hDd _ hyD).1 hyW
    have e1 : x.1 = y.1 := by
      calc x.1 = x.1 / wOf x.2 * wOf x.2 := hmx.symm
        _ = y.1 / wOf y.2 * wOf y.2 := by rw [h1, h2]
        _ = y.1 := hmy
    have e2 : x.2 = y.2 := by
      calc x.2 = (wOf x.2).primeFactors := hpx.symm
        _ = (wOf y.2).primeFactors := by rw [h2]
        _ = y.2 := hpy
    exact Sigma.ext e1 (heq_of_eq e2)
  have hmainEq := sum_sigma_regroup D (centerIdx B) hinj F
  have hMain : ‖∑ d ∈ D, ∑ W ∈ centerIdx B d, F (d / wOf W) (wOf W)‖ ≤
      oaiL0 B * (ε / 2 / B) := by
    rw [hmainEq]
    set U := (D.sigma (centerIdx B)).image (fun x => x.1 / wOf x.2) with hU
    have hUfacts : ∀ v ∈ U, 1 ≤ v ∧ Squarefree v ∧ ∀ p ∈ v.primeFactors, p ∈ bandSet B := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hxD, hxW⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hsq, hpS, hd1, -⟩ := hDd _ hxD
      have hWsub : x.2 ⊆ x.1.primeFactors :=
        fun p hp => (Finset.mem_inter.mp (subset_of_mem_centerIdx hxW hp)).1
      have hmd := (center_pair_facts hsq hxW).1
      refine ⟨?_, squarefree_div_wOf hsq hWsub, fun p hp => ?_⟩
      · rcases Nat.eq_zero_or_pos (x.1 / wOf x.2) with h | h
        · rw [h, zero_mul] at hmd; omega
        · exact h
      · rw [primeFactors_div_wOf hsq hWsub] at hp
        exact hpS p (Finset.mem_sdiff.mp hp).1
    have hinner : ∀ v ∈ U,
        ‖∑ z ∈ ((D.sigma (centerIdx B)).filter (fun x => x.1 / wOf x.2 = v)).image (fun x => wOf x.2),
          cz z / (z : ℂ) * Corr v (k * z)‖ ≤ ε / 2 / B := by
      intro v hv
      have hv1 := (hUfacts v hv).1
      haveI := (hxiP v hv1).1.1
      have hvpos : (0 : ℝ) < v := by exact_mod_cast hv1
      refine norm_centerInner_le hH (hxiS v) (hxiA v) (continuous_cutoffF hφc B v)
        (fun ω => hφ01 _) hCarc.le
        (harcs ψ hψ (H * c / v) (div_pos hHc hvpos) (xi v) (hxiP v hv1).2 (hxiS v) (hxiA v) B v)
        hk hVq.le (fun D₀ hD₀ Z c' h1 h2 => (hQB D₀ k hD₀ (by omega) Z c' h1 h2).2) hB3.1 hB3.2
        (by positivity) hB2 hτ2 hH0 hv1 _ ?_ ?_ cz ?_
      · obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
        exact ⟨wOf x.2, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxv⟩, rfl⟩⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hx, hxv⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxD, hxW⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hsq, -, -, hHd, hdτ, -⟩ := hDd _ hxD
        obtain ⟨hmd, hP, hno, -⟩ := center_pair_facts hsq hxW
        have hcast : (v : ℝ) * ((wOf x.2 : ℕ) : ℝ) = x.1 := by
          rw [← hxv]; exact_mod_cast hmd
        refine ⟨?_, ?_, hP, hno⟩
        · rw [hcast]; exact hHd
        · rw [hcast]; exact hdτ
      · intro z _
        simp only [hcz]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg hθ0]
        exact pow_le_one₀ hθ0 (by unfold oaiTheta; norm_num)
    have hα : ∀ v ∈ U, ‖Aℂ v * ((v : ℂ)⁻¹ * (r v : ℂ))‖ ≤ oaiA ^ omegaCore B v / v := by
      intro v hv
      have hv1 := (hUfacts v hv).1
      have hvpos : (0 : ℝ) < v := by exact_mod_cast hv1
      have hr1 : r v ≤ 1 := by
        have := norm_le_of_tendsto_aArr hu (ha v)
        simp only [hr]
        exact pow_le_one₀ (norm_nonneg _) this
      have hr0 : 0 ≤ r v := by simp only [hr]; positivity
      rw [norm_mul, norm_mul, hnormA, norm_inv, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr0]
      calc oaiA ^ omegaCore B v * ((v : ℝ)⁻¹ * r v)
          ≤ oaiA ^ omegaCore B v * ((v : ℝ)⁻¹ * 1) := by
            gcongr
        _ = oaiA ^ omegaCore B v / v := by ring
    calc ‖∑ v ∈ U, ∑ z ∈ ((D.sigma (centerIdx B)).filter (fun x => x.1 / wOf x.2 = v)).image (fun x => wOf x.2),
          F v z‖
        ≤ ∑ v ∈ U, ‖∑ z ∈ ((D.sigma (centerIdx B)).filter (fun x => x.1 / wOf x.2 = v)).image (fun x => wOf x.2),
          F v z‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ U, oaiA ^ omegaCore B v / v * (ε / 2 / B) := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [hF]
          rw [← Finset.mul_sum, norm_mul]
          exact mul_le_mul (hα v hv) (hinner v hv) (norm_nonneg _) (by positivity)
      _ = (∑ v ∈ U, oaiA ^ omegaCore B v / (v : ℝ)) * (ε / 2 / B) := by rw [Finset.sum_mul]
      _ ≤ oaiL0 B * (ε / 2 / B) := mul_le_mul_of_nonneg_right
          (sum_oaiA_div_le_oaiL0 U fun v hv => ⟨(hUfacts v hv).2.1, (hUfacts v hv).2.2⟩)
          (by positivity)
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hMain hErr).trans (le_of_eq ?_))
  ring

end

end GelfondSarnak.Morphic
