import GelfondSarnak.Morphic.LogFactorsGood
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Growth limits `f(j) / (j^d λ^j) → c`

Analytic toolkit for the growth types `d:word-growth-type` (Paper, Appendix E): sums, lower
types, index shifts, power sums `∑_{i<j} i^e ∼ j^{e+1}/(e+1)` and the Cesàro step
`s_j / j^e → σ ⇒ (∑_{i<j} s_i)/j^{e+1} → σ/(e+1)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- `f(j) / (j^d λ^j) → c`. -/
def GrowthLim (f : ℕ → ℝ) (d : ℕ) (lam c : ℝ) : Prop :=
  Tendsto (fun j : ℕ => f j / ((j : ℝ) ^ d * lam ^ j)) atTop (𝓝 c)

section GrowthLim

variable {f g : ℕ → ℝ} {d : ℕ} {lam c c' : ℝ}

theorem GrowthLim.add (hf : GrowthLim f d lam c) (hg : GrowthLim g d lam c') :
    GrowthLim (fun j => f j + g j) d lam (c + c') := by
  unfold GrowthLim at *
  simpa [add_div] using hf.add hg

theorem GrowthLim.const_mul (hf : GrowthLim f d lam c) (k : ℝ) :
    GrowthLim (fun j => k * f j) d lam (k * c) := by
  unfold GrowthLim at *
  simpa [mul_div_assoc] using hf.const_mul k

theorem GrowthLim.congr (hf : GrowthLim f d lam c) (h : ∀ j, f j = g j) : GrowthLim g d lam c := by
  unfold GrowthLim at *
  simpa [h] using hf

theorem growthLim_finsetSum {κ : Type} (s : Finset κ) (F : κ → ℕ → ℝ) (C : κ → ℝ)
    (h : ∀ k ∈ s, GrowthLim (F k) d lam (C k)) :
    GrowthLim (fun j => ∑ k ∈ s, F k j) d lam (∑ k ∈ s, C k) := by
  unfold GrowthLim at *
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s h

theorem growthLim_zero : GrowthLim (fun _ => 0) d lam 0 := by
  unfold GrowthLim; simp

theorem tendsto_div_lower {d d' : ℕ} {lam lam' : ℝ} (hlam : 0 < lam)
    (hlt : lam < lam' ∨ (lam = lam' ∧ d < d')) :
    Tendsto (fun j : ℕ => ((j : ℝ) ^ d * lam ^ j) / ((j : ℝ) ^ d' * lam' ^ j)) atTop (𝓝 0) := by
  rcases hlt with hlt | ⟨rfl, hd⟩
  · have hlam' : 0 < lam' := lt_trans hlam hlt
    have hr : |lam / lam'| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one hlam']; exact hlt
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one d hr
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ h0
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : (1 : ℝ) ≤ (j : ℝ) ^ d' := one_le_pow₀ hj'
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (j : ℝ) ^ d * (lam ^ j / lam' ^ j) * ((j : ℝ) ^ d' * lam' ^ j) =
        (j : ℝ) ^ d * lam ^ j * (j : ℝ) ^ d' := by
      field_simp
    rw [this]
    exact le_mul_of_one_le_right (by positivity) h1
  · have h0 : Tendsto (fun j : ℕ => 1 / (j : ℝ) ^ (d' - d)) atTop (𝓝 0) := by
      have := tendsto_pow_atTop (α := ℝ) (Nat.sub_ne_zero_of_lt hd)
      have h := (this.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      refine h.congr' (Eventually.of_forall fun j => ?_)
      simp [Function.comp_def]
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have e : (j : ℝ) ^ d' = (j : ℝ) ^ d * (j : ℝ) ^ (d' - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hd.le]
    rw [e]
    field_simp

/-- A growth limit of a lower type vanishes at a higher type. -/
theorem GrowthLim.lower (hf : GrowthLim f d lam c) (hlam : 0 < lam) {d' : ℕ} {lam' : ℝ}
    (hlt : lam < lam' ∨ (lam = lam' ∧ d < d')) : GrowthLim f d' lam' 0 := by
  unfold GrowthLim at *
  have h := hf.mul (tendsto_div_lower hlam hlt)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hlam' : 0 < lam' := by
    rcases hlt with h | ⟨rfl, -⟩
    · exact lt_trans hlam h
    · exact hlam
  field_simp

theorem tendsto_succ_div_pow (d : ℕ) :
    Tendsto (fun j : ℕ => (((j : ℝ) + 1) / j) ^ d) atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => 1 + 1 / (j : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h
  have := h.pow d
  rw [one_pow] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  congr 1
  field_simp

/-- Shifting the index multiplies the limit by `λ`. -/
theorem GrowthLim.shift (hf : GrowthLim f d lam c) (hlam : 0 < lam) :
    GrowthLim (fun j => f (j + 1)) d lam (c * lam) := by
  unfold GrowthLim at *
  have h1 := hf.comp (tendsto_add_atTop_nat 1)
  have h2 := (h1.mul (tendsto_succ_div_pow d)).mul_const lam
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  simp only [Function.comp_apply]
  push_cast
  rw [div_pow, pow_succ]
  field_simp

/-- Unshifting the index divides the limit by `λ`. -/
theorem GrowthLim.unshift (hf : GrowthLim (fun j => f (j + 1)) d lam c) (hlam : 0 < lam) :
    GrowthLim f d lam (c / lam) := by
  unfold GrowthLim at *
  rw [← tendsto_add_atTop_iff_nat 1]
  have h0 : Tendsto (fun j : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ d) atTop (𝓝 1) := by
    have h : Tendsto (fun j : ℕ => (j : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    simpa using h.pow d
  have h2 := (hf.mul h0).div_const lam
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  push_cast
  rw [div_pow, pow_succ]
  field_simp

/-- A sequence `≥ 1` with a positive growth limit has `λ ≥ 1`. -/
theorem GrowthLim.one_le_lam (hf : GrowthLim f d lam c) (hlam : 0 < lam)
    (h1 : ∀ j, 1 ≤ f j) : 1 ≤ lam := by
  by_contra hl
  push Not at hl
  have h0 : Tendsto (fun j : ℕ => (j : ℝ) ^ d * lam ^ j) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one d (by rw [abs_of_pos hlam]; exact hl)
  have h2 := hf.mul h0
  rw [mul_zero] at h2
  have h3 : Tendsto f atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have : (0 : ℝ) < (j : ℝ) ^ d * lam ^ j := by positivity
    field_simp
  have h4 : ∀ᶠ j in atTop, f j < 1 := h3.eventually (gt_mem_nhds one_pos)
  obtain ⟨j, hj⟩ := h4.exists
  exact absurd (h1 j) (not_le.mpr hj)

/-- Two-sided bound for the power sum `∑_{i<j} i^e` by `j^{e+1}/(e+1)`. -/
theorem powSum_bounds (e j : ℕ) :
    (j : ℝ) ^ (e + 1) / (e + 1) - (j : ℝ) ^ e ≤ ∑ i ∈ range j, (i : ℝ) ^ e ∧
      ∑ i ∈ range j, (i : ℝ) ^ e ≤ (j : ℝ) ^ (e + 1) / (e + 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ e) (Set.Icc ((0 : ℕ) : ℝ) ((j : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    have hx0 : (0 : ℝ) ≤ x := by simpa using hx.1
    exact pow_le_pow_left₀ hx0 hxy e
  have hint : ∫ x in ((0 : ℕ) : ℝ)..((j : ℕ) : ℝ), x ^ e = (j : ℝ) ^ (e + 1) / (e + 1) := by
    rw [integral_pow]; simp
  have h1 := hmono.sum_le_integral_Ico (Nat.zero_le j)
  have h2 := hmono.integral_le_sum_Ico (Nat.zero_le j)
  rw [hint, ← Finset.range_eq_Ico] at h1 h2
  refine ⟨?_, h1⟩
  have h3 : ∑ i ∈ range j, (((i + 1 : ℕ) : ℝ)) ^ e ≤ ∑ i ∈ range j, (i : ℝ) ^ e + (j : ℝ) ^ e := by
    have := Finset.sum_range_succ' (fun i : ℕ => (i : ℝ) ^ e) j
    have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ e := by positivity
    rw [Finset.sum_range_succ] at this
    push_cast at this ⊢
    linarith
  linarith

/-- `∑_{i<j} i^e / j^{e+1} → 1/(e+1)`. -/
theorem tendsto_powSum_div (e : ℕ) :
    Tendsto (fun j : ℕ => (∑ i ∈ range j, (i : ℝ) ^ e) / (j : ℝ) ^ (e + 1)) atTop
      (𝓝 (1 / ((e : ℝ) + 1))) := by
  have hlow : Tendsto (fun j : ℕ => 1 / ((e : ℝ) + 1) - 1 / (j : ℝ)) atTop
      (𝓝 (1 / ((e : ℝ) + 1) - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    obtain ⟨h1, -⟩ := powSum_bounds e j
    rw [le_div_iff₀ (by positivity)]
    have e1 : (1 / ((e : ℝ) + 1) - 1 / (j : ℝ)) * (j : ℝ) ^ (e + 1) =
        (j : ℝ) ^ (e + 1) / (e + 1) - (j : ℝ) ^ e := by
      rw [pow_succ]; field_simp
    rw [e1]; exact h1
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    obtain ⟨-, h2⟩ := powSum_bounds e j
    rw [div_le_iff₀ (by positivity)]
    have e1 : 1 / ((e : ℝ) + 1) * (j : ℝ) ^ (e + 1) = (j : ℝ) ^ (e + 1) / (e + 1) := by ring
    rw [e1]; exact h2

/-- Cesàro step: `s_i / i^e → σ` implies `(∑_{i<j} s_i) / j^{e+1} → σ/(e+1)`. -/
theorem tendsto_sum_div_pow {s : ℕ → ℝ} {e : ℕ} {σ : ℝ}
    (hs : Tendsto (fun i : ℕ => s i / (i : ℝ) ^ e) atTop (𝓝 σ)) :
    Tendsto (fun j : ℕ => (∑ i ∈ range j, s i) / (j : ℝ) ^ (e + 1)) atTop
      (𝓝 (σ / ((e : ℝ) + 1))) := by
  set g : ℕ → ℝ := fun i => (i : ℝ) ^ e with hg
  set f : ℕ → ℝ := fun i => s i - σ * g i with hf
  have hP := tendsto_powSum_div e
  have hPinf : Tendsto (fun j : ℕ => ∑ i ∈ range j, g i) atTop atTop := by
    have h := Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < 1 / ((e : ℝ) + 1)) hP
      ((tendsto_pow_atTop (Nat.succ_ne_zero e)).comp tendsto_natCast_atTop_atTop)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    simp only [Function.comp_apply, hg]
    field_simp
  have hfo : f =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h := hs.sub_const σ
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with i hi
      have hi' : (0 : ℝ) < i := by exact_mod_cast hi
      simp only [hf, hg]
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with i hi h0
      have hi' : (0 : ℝ) < i := by exact_mod_cast hi
      exact absurd h0 (by simp only [hg]; positivity)
  have hsum := (hfo.sum_range (fun i => by simp only [hg]; positivity) hPinf).tendsto_div_nhds_zero
  have h := (hsum.mul hP).add (hP.const_mul σ)
  rw [zero_mul, zero_add] at h
  have e1 : σ * (1 / ((e : ℝ) + 1)) = σ / ((e : ℝ) + 1) := by ring
  rw [e1] at h
  refine h.congr' ?_
  filter_upwards [hPinf.eventually_gt_atTop 0, eventually_ge_atTop 1] with j hj hj1
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj1
  have hsplit : ∑ i ∈ range j, s i = ∑ i ∈ range j, f i + σ * ∑ i ∈ range j, g i := by
    simp only [hf, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [hsplit]
  simp only [hg] at hj ⊢
  field_simp

end GrowthLim

end

end GelfondSarnak.Morphic
