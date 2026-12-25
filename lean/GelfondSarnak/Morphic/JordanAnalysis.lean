import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Analytic lemmas for the Jordan analysis of the return-length recurrence

Paper, subsection d:returns, the paragraph "On `𝓡*` consider `U` …": the asymptotics of
exponential polynomials `Σ_{α,j} C(m,j)α^{m−j}c_{α,j}`.

* `geomAvg`, `tendsto_geomAvg_of_ne_one`: Cesàro means of `w^m` for `|w| = 1`, `w ≠ 1`;
* `coeff_eq_of_tendsto`: if `Σ_i c_iζ_i^m → L` for distinct unimodular `ζ_i`, then
  `c_j = 0` for `ζ_j ≠ 1` and `c_j = L` for `ζ_j = 1` (independence of distinct characters);
* `tendsto_choose_div_pow`: `C(m,h)h!/m^h → 1`;
* `tendsto_term_lower`: `C(m,j)α^{m−j}/(C(m,H)R^m) → 0` when `|α| < R`, or `|α| = R`
  and `j < H`.
-/

set_option autoImplicit false

open Filter Topology Finset

namespace GelfondSarnak.Morphic

noncomputable section

/-- The Cesàro mean `N⁻¹ Σ_{m<N} w^m`. -/
def geomAvg (w : ℂ) (N : ℕ) : ℂ := ((N : ℝ)⁻¹ : ℝ) • ∑ m ∈ range N, w ^ m

theorem tendsto_geomAvg_of_ne_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    Tendsto (geomAvg w) atTop (𝓝 0) := by
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hpos : 0 < ‖w - 1‖ := norm_pos_iff.mpr hne
  have hbound : ∀ N : ℕ, ‖geomAvg w N‖ ≤ (2 / ‖w - 1‖) * (N : ℝ)⁻¹ := by
    intro N
    unfold geomAvg
    rw [geom_sum_eq hw1, norm_smul, norm_div, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have h1 : ‖w ^ N - 1‖ ≤ 2 := by
      calc ‖w ^ N - 1‖ ≤ ‖w ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num
    have h2 : ‖w ^ N - 1‖ / ‖w - 1‖ ≤ 2 / ‖w - 1‖ := div_le_div_of_nonneg_right h1 hpos.le
    calc (N : ℝ)⁻¹ * (‖w ^ N - 1‖ / ‖w - 1‖) ≤ (N : ℝ)⁻¹ * (2 / ‖w - 1‖) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = _ := by ring
  refine squeeze_zero_norm hbound ?_
  have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ‖w - 1‖)
  simpa using this

theorem geomAvg_one {N : ℕ} (hN : 1 ≤ N) : geomAvg 1 N = 1 := by
  unfold geomAvg
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [Complex.real_smul]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast
  exact inv_mul_cancel₀ this

/-- Paper, subsection d:returns, independence of distinct characters: if
`Σ_i c_iζ_i^m → L` for distinct unimodular `ζ_i`, then `c_j = 0` when `ζ_j ≠ 1` and `c_j = L`
when `ζ_j = 1`. -/
theorem coeff_eq_of_tendsto {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (hinj : Function.Injective ζ) {c : Fin n → ℂ} {L : ℂ}
    (h : Tendsto (fun m : ℕ => ∑ i, c i * ζ i ^ m) atTop (𝓝 L)) (j : Fin n) :
    c j = if ζ j = 1 then L else 0 := by
  set w : Fin n → ℂ := fun i => ζ i * (starRingEnd ℂ) (ζ j) with hw
  have hwnorm : ∀ i, ‖w i‖ = 1 := fun i => by
    simp [hw, norm_mul, hζ i, hζ j]
  have hwj : w j = 1 := by
    rw [hw]
    simp only
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ j]
    norm_num
  have hwne : ∀ i, i ≠ j → w i ≠ 1 := by
    intro i hij heq
    apply hij
    apply hinj
    have hne : (starRingEnd ℂ) (ζ j) ≠ 0 := by
      rw [map_ne_zero]
      intro h0
      have := hζ j
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have h1 : ζ j * (starRingEnd ℂ) (ζ j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ j]
      norm_num
    have : ζ i * (starRingEnd ℂ) (ζ j) = ζ j * (starRingEnd ℂ) (ζ j) := by
      rw [h1]
      exact heq
    exact mul_right_cancel₀ hne this
  -- the averaged sequence
  set A : ℕ → ℂ := fun N => ((N : ℝ)⁻¹ : ℝ) •
    ∑ m ∈ range N, ((starRingEnd ℂ) (ζ j)) ^ m * ∑ i, c i * ζ i ^ m with hA
  have hAeq : ∀ N, A N = ∑ i, c i * geomAvg (w i) N := by
    intro N
    simp only [hA, geomAvg, hw, mul_pow, Complex.real_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  -- `A_N → c_j`
  have hA1 : Tendsto A atTop (𝓝 (c j)) := by
    have hterms : ∀ i, Tendsto (fun N => c i * geomAvg (w i) N) atTop
        (𝓝 (if i = j then c j else 0)) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        refine (tendsto_const_nhds (x := c i)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [hwj, geomAvg_one hN, mul_one]
      · rw [if_neg hij]
        have := (tendsto_geomAvg_of_ne_one (hwnorm i) (hwne i hij)).const_mul (c i)
        rwa [mul_zero] at this
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hterms i
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this.congr fun N => (hAeq N).symm
  -- `A_N → L·[ζ_j = 1]`
  have hconjnorm : ‖(starRingEnd ℂ) (ζ j)‖ = 1 := by rw [Complex.norm_conj, hζ j]
  have hA2 : Tendsto A atTop (𝓝 (L * if (starRingEnd ℂ) (ζ j) = 1 then 1 else 0)) := by
    have hnull : Tendsto (fun m : ℕ => ((starRingEnd ℂ) (ζ j)) ^ m * ∑ i, c i * ζ i ^ m -
        ((starRingEnd ℂ) (ζ j)) ^ m * L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ∑ i, c i * ζ i ^ m - L) atTop (𝓝 0) := by
        have := h.sub_const L
        rwa [sub_self] at this
      refine squeeze_zero_norm (fun m => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h1)
      rw [← mul_sub, norm_mul, norm_pow, hconjnorm, one_pow, one_mul]
    have hces := hnull.cesaro_smul
    have hgeo : Tendsto (fun N : ℕ => L * geomAvg ((starRingEnd ℂ) (ζ j)) N) atTop
        (𝓝 (L * if (starRingEnd ℂ) (ζ j) = 1 then 1 else 0)) := by
      by_cases h1 : (starRingEnd ℂ) (ζ j) = 1
      · rw [if_pos h1]
        refine (tendsto_const_nhds (x := L * 1)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [h1, geomAvg_one hN]
      · rw [if_neg h1]
        exact (tendsto_geomAvg_of_ne_one hconjnorm h1).const_mul L
    have hsum := hces.add hgeo
    rw [zero_add] at hsum
    refine hsum.congr fun N => ?_
    simp only [hA, geomAvg, Complex.real_smul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hlim := tendsto_nhds_unique hA1 hA2
  rw [hlim]
  have hiff : (starRingEnd ℂ) (ζ j) = 1 ↔ ζ j = 1 := by
    constructor
    · intro h1
      have := congrArg (starRingEnd ℂ) h1
      simpa using this
    · intro h1
      rw [h1, map_one]
  by_cases h1 : ζ j = 1
  · rw [if_pos (hiff.mpr h1), if_pos h1, mul_one]
  · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1, mul_zero]

/-- `m(m−1)⋯(m−H+1)/m^H → 1`. -/
theorem tendsto_descFactorial_div_pow (H : ℕ) :
    Tendsto (fun m : ℕ => ((m.descFactorial H : ℕ) : ℝ) / (m : ℝ) ^ H) atTop (𝓝 1) := by
  have hg : Tendsto (fun m : ℕ => (1 + (1 - (H : ℝ)) * (m : ℝ)⁻¹) ^ H) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (1 - (H : ℝ)) * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 - (H : ℝ))
      simpa using this
    have h2 := (h1.const_add 1).pow H
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (H + 1)] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlow := Nat.pow_sub_le_descFactorial m H
    have hcast : ((m + 1 - H : ℕ) : ℝ) = (m : ℝ) + 1 - H := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have h3 : (1 + (1 - (H : ℝ)) * (m : ℝ)⁻¹) = ((m + 1 - H : ℕ) : ℝ) / m := by
      rw [hcast]
      field_simp
      ring
    rw [h3, div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlow) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) ^ H := by
      have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      positivity
    rw [div_le_one hm0]
    exact_mod_cast Nat.descFactorial_le_pow m H

/-- `C(m,H)/m^H → 1/H!`. -/
theorem tendsto_choose_div_pow (H : ℕ) :
    Tendsto (fun m : ℕ => ((m.choose H : ℕ) : ℝ) / (m : ℝ) ^ H) atTop
      (𝓝 (1 / (H.factorial : ℝ))) := by
  have hf : (H.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos H).ne'
  have := (tendsto_descFactorial_div_pow H).div_const (H.factorial : ℝ)
  refine this.congr fun m => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem choose_le_pow_real (m j : ℕ) : ((m.choose j : ℕ) : ℝ) ≤ (m : ℝ) ^ j := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) j m
  have hf : (1 : ℝ) ≤ (j.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_pos j).ne'
  have h2 : (m : ℝ) ^ j / (j.factorial : ℝ) ≤ (m : ℝ) ^ j := div_le_self (by positivity) hf
  exact h1.trans h2

/-- One term of the leading-term asymptotics of an exponential polynomial:
`C(m,j)α^{m−j}c/(m^HR^m) − [|α| = R, j = H](α/R)^m c/(α^H H!) → 0`. -/
theorem tendsto_term {α c : ℂ} {j H : ℕ} {R : ℝ} (hR : 0 < R) (hmod : c ≠ 0 → ‖α‖ ≤ R)
    (hdeg : ‖α‖ = R → c ≠ 0 → j ≤ H) :
    Tendsto (fun m : ℕ => ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * c / ((m : ℂ) ^ H * (R : ℂ) ^ m) -
      (if ‖α‖ = R ∧ j = H then (α / R) ^ m * (c / (α ^ H * (H.factorial : ℂ))) else 0))
      atTop (𝓝 0) := by
  by_cases hc : c = 0
  · refine tendsto_const_nhds.congr fun m => ?_
    subst hc
    split_ifs <;> simp
  have hαR := hmod hc
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rcases hαR.lt_or_eq with hlt | heq
  · -- `|α| < R`
    have hne : ¬ (‖α‖ = R ∧ j = H) := fun h => hlt.ne h.1
    simp only [hne, ite_false, sub_zero]
    by_cases hα0 : α = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with m hm
      subst hα0
      rw [zero_pow (by omega)]
      simp
    have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
    have hq : |‖α‖ / R| < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one hR]
      exact hlt
    have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j hq).const_mul (‖c‖ / ‖α‖ ^ j)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (j + 1)] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ H := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
    have hpow : ‖α‖ ^ (m - j) = ‖α‖ ^ m / ‖α‖ ^ j := by
      rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hch := choose_le_pow_real m j
    have hRm : 0 < R ^ m := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc ((m.choose j : ℕ) : ℝ) * (‖α‖ ^ m / ‖α‖ ^ j) * ‖c‖
        ≤ (m : ℝ) ^ j * (‖α‖ ^ m / ‖α‖ ^ j) * ‖c‖ := by gcongr
      _ ≤ (m : ℝ) ^ j * (‖α‖ ^ m / ‖α‖ ^ j) * ‖c‖ * (m : ℝ) ^ H := by
          have : 0 ≤ (m : ℝ) ^ j * (‖α‖ ^ m / ‖α‖ ^ j) * ‖c‖ := by positivity
          nlinarith
      _ = ‖c‖ / ‖α‖ ^ j * ((m : ℝ) ^ j * (‖α‖ / R) ^ m) * ((m : ℝ) ^ H * R ^ m) := by
          rw [div_pow]
          field_simp
  · -- `|α| = R`
    have hjH := hdeg heq hc
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at heq
      exact hR.ne heq
    rcases hjH.lt_or_eq with hjlt | hjeq
    · have hne : ¬ (‖α‖ = R ∧ j = H) := fun h => hjlt.ne h.2
      simp only [hne, ite_false, sub_zero]
      have hlim : Tendsto (fun m : ℕ => ‖c‖ / R ^ j * ((m : ℝ) ^ (H - j))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => ((m : ℝ) ^ (H - j))⁻¹) atTop (𝓝 0) := by
          have := tendsto_pow_atTop (α := ℝ) (n := H - j) (by omega)
          exact (tendsto_inv_atTop_zero.comp (this.comp tendsto_natCast_atTop_atTop))
        have := h1.const_mul (‖c‖ / R ^ j)
        rwa [mul_zero] at this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (H + 1)] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
      rw [heq]
      have hch := choose_le_pow_real m j
      have hpow : R ^ (m - j) = R ^ m / R ^ j := by
        rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
      have hmH : (m : ℝ) ^ H = (m : ℝ) ^ j * (m : ℝ) ^ (H - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjlt.le]
      rw [hpow, div_le_iff₀ (by positivity)]
      calc ((m.choose j : ℕ) : ℝ) * (R ^ m / R ^ j) * ‖c‖
          ≤ (m : ℝ) ^ j * (R ^ m / R ^ j) * ‖c‖ := by gcongr
        _ = ‖c‖ / R ^ j * ((m : ℝ) ^ (H - j))⁻¹ * ((m : ℝ) ^ H * R ^ m) := by
            rw [hmH]
            field_simp
    · subst hjeq
      have hif : ‖α‖ = R ∧ j = j := ⟨heq, rfl⟩
      simp only [hif, and_self, ite_true]
      have hlim := (tendsto_choose_div_pow j).sub_const (1 / (j.factorial : ℝ))
      rw [sub_self] at hlim
      have hlim2 := (continuous_abs.tendsto 0).comp hlim
      rw [abs_zero] at hlim2
      have hlim3 := hlim2.const_mul ‖c / α ^ j‖
      rw [mul_zero] at hlim3
      refine squeeze_zero_norm' ?_ hlim3
      filter_upwards [eventually_ge_atTop (j + 1)] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      have hpow : α ^ (m - j) = α ^ m / α ^ j := by
        rw [eq_div_iff (pow_ne_zero _ hα0), ← pow_add, Nat.sub_add_cancel (by omega)]
      have hexpr : ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * c / ((m : ℂ) ^ j * (R : ℂ) ^ m) -
          (α / R) ^ m * (c / (α ^ j * (j.factorial : ℂ))) =
          (α / R) ^ m * (c / α ^ j) *
            ((((m.choose j : ℕ) : ℝ) / (m : ℝ) ^ j - 1 / (j.factorial : ℝ) : ℝ) : ℂ) := by
        rw [hpow, div_pow]
        push_cast
        field_simp
      rw [hexpr, norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, heq, div_self hR.ne', one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      simp only [Function.comp]
      exact le_rfl

/-- The leading term of an exponential polynomial `Σ_{α∈S} Σ_{j<D} C(m,j)α^{m−j}c_{α,j}`: if all
nonzero coefficients have `|α| ≤ R` and degree at most `H` on `|α| = R`, then after division by
`m^HR^m` it is `Σ_{|α|=R}(α/R)^m c_{α,H}/(α^H H!) + o(1)`. -/
theorem leading_term {S : Finset ℂ} {D H : ℕ} {R : ℝ} (hR : 0 < R) (c : ℂ → ℕ → ℂ)
    (hmod : ∀ α ∈ S, ∀ j < D, c α j ≠ 0 → ‖α‖ ≤ R)
    (hdeg : ∀ α ∈ S, ‖α‖ = R → ∀ j < D, c α j ≠ 0 → j ≤ H) (hHD : H < D) :
    Tendsto (fun m : ℕ =>
      (∑ α ∈ S, ∑ j ∈ range D, ((m.choose j : ℕ) : ℂ) * α ^ (m - j) * c α j) /
        ((m : ℂ) ^ H * (R : ℂ) ^ m) -
      ∑ α ∈ S, (if ‖α‖ = R then (α / R) ^ m * (c α H / (α ^ H * (H.factorial : ℂ))) else 0))
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum S fun α hα => tendsto_finsetSum (range D) fun j hj =>
    tendsto_term (α := α) (c := c α j) (j := j) (H := H) hR (hmod α hα j (mem_range.mp hj))
      (fun h1 h2 => hdeg α hα h1 j (mem_range.mp hj) h2)
  simp only [Finset.sum_const_zero] at h
  refine h.congr fun m => ?_
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => by rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  have e : ∀ j, (if ‖α‖ = R ∧ j = H then (α / R) ^ m * (c α j / (α ^ H * (H.factorial : ℂ)))
      else 0) = if j = H then (if ‖α‖ = R then (α / R) ^ m * (c α H / (α ^ H *
        (H.factorial : ℂ))) else 0) else 0 := by
    intro j
    by_cases hj : j = H
    · subst hj
      simp
    · simp [hj]
  simp only [e]
  rw [Finset.sum_ite_eq' (range D) H, if_pos (mem_range.mpr hHD)]

end

end GelfondSarnak.Morphic
