import GelfondSarnak.Morphic.ZeroFreqModel

/-!
# Frequency zero of Lemma d:short-projected: regularity of the height function

Paper, proof of Lemma d:short-projected, second assertion: "the approximant is then a fixed
continuous function of `x` on this closed band. Cover `(0,c]` by disjoint dyadic bands". The
height function `φ = ∑_{m ≤ K} χ_m φ_m` of the proof is built from ramps `χ_m` supported away from
height zero and the band approximants `φ_m(x) = x^{iT_m} w_m`, written with `log max(x, a_{m+1})`.
This file proves that such a function is Lipschitz, bounded and vanishes near height zero, so
that the height functions of the second assertion can be taken admissible.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Real Finset
open scoped NNReal

/-! ### Lipschitz combinators -/

theorem lipschitz_of_bound {f : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) : ∃ K : ℝ≥0, LipschitzWith K f := by
  refine ⟨Real.toNNReal L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
  exact h x y

theorem lipschitz_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, ∃ K : ℝ≥0, LipschitzWith K (F i)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using LipschitzWith.const (0 : ℂ)⟩
  | insert a s ha ih =>
      obtain ⟨K, hK⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨K', hK'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      refine ⟨K + K', ?_⟩
      have := hK.add hK'
      simpa only [Finset.sum_insert ha] using this

/-- A product of a bounded real Lipschitz function and a bounded complex Lipschitz function. -/
theorem lipschitz_ofReal_mul {f : ℝ → ℝ} {g : ℝ → ℂ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f)
    (hg : LipschitzWith Kg g) {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => (f x : ℂ) * g x) := by
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf 0)
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hBg 0)
  refine lipschitz_of_bound (L := Bf * Kg + Bg * Kf) (by positivity) fun x y => ?_
  have e : (f x : ℂ) * g x - (f y : ℂ) * g y = (f x : ℂ) * (g x - g y) + ((f x - f y : ℝ) : ℂ) * g y := by
    push_cast; ring
  have h1 : ‖g x - g y‖ ≤ Kg * |x - y| := by
    have := hg.dist_le_mul x y
    rwa [dist_eq_norm, Real.dist_eq] at this
  have h2 : |f x - f y| ≤ Kf * |x - y| := by
    have := hf.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at this
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |f x| * ‖g x - g y‖ + |f x - f y| * ‖g y‖
      ≤ Bf * (Kg * |x - y|) + (Kf * |x - y|) * Bg := by
        gcongr
        · exact hBf x
        · exact hBg y
    _ = (Bf * Kg + Bg * Kf) * |x - y| := by ring

theorem regular_zero : ((∃ K : ℝ≥0, LipschitzWith K (fun _ : ℝ => (0 : ℂ))) ∧
    (∃ B : ℝ, ∀ x : ℝ, ‖(fun _ : ℝ => (0 : ℂ)) x‖ ≤ B) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → (fun _ : ℝ => (0 : ℂ)) x = 0) :=
  ⟨⟨0, LipschitzWith.const 0⟩, ⟨0, fun _ => by simp⟩, 1, one_pos, fun _ _ => rfl⟩

/-! ### Ramps -/

theorem lipschitz_ramp {a b : ℝ} (hab : a < b) : ∃ K : ℝ≥0, LipschitzWith K (ramp a b) := by
  have hba : 0 < b - a := by linarith
  refine ⟨Real.toNNReal (1 / (b - a)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  unfold ramp
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 ((x - a) / (b - a))) 1
    (max 0 ((y - a) / (b - a)))
  have h2 := abs_max_sub_max_le_max (0 : ℝ) ((x - a) / (b - a)) 0 ((y - a) / (b - a))
  simp only [sub_self, abs_zero] at h1 h2
  have e : (x - a) / (b - a) - (y - a) / (b - a) = (x - y) / (b - a) := by ring
  rw [e, abs_div, abs_of_pos hba] at h2
  have h3 : max 0 |max 0 ((x - a) / (b - a)) - max 0 ((y - a) / (b - a))| =
      |max 0 ((x - a) / (b - a)) - max 0 ((y - a) / (b - a))| := max_eq_right (abs_nonneg _)
  have h4 : max 0 (|x - y| / (b - a)) = |x - y| / (b - a) := max_eq_right (by positivity)
  rw [h3] at h1
  rw [h4] at h2
  calc |min 1 (max 0 ((x - a) / (b - a))) - min 1 (max 0 ((y - a) / (b - a)))|
      ≤ |x - y| / (b - a) := h1.trans h2
    _ = 1 / (b - a) * |x - y| := by ring

theorem lipschitz_rampSeq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (rampSeq c k) := by
  cases k with
  | zero => exact ⟨0, LipschitzWith.const 0⟩
  | succ k => exact lipschitz_ramp (grid_succ_lt hc k)

theorem lipschitz_chiPart {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (chiPart c m) := by
  obtain ⟨K, hK⟩ := lipschitz_rampSeq hc (m + 1)
  obtain ⟨K', hK'⟩ := lipschitz_rampSeq hc m
  exact ⟨K + K', hK.sub hK'⟩

theorem grid_anti {c : ℝ} (hc : 0 < c) {m k : ℕ} (h : m ≤ k) : grid c k ≤ grid c m := by
  unfold grid
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hc.le

theorem rampSeq_of_le {c : ℝ} (hc : 0 < c) (k : ℕ) {x : ℝ} (hx : x ≤ grid c k) :
    rampSeq c k x = 0 := by
  cases k with
  | zero => rfl
  | succ k => exact ramp_of_le (grid_succ_lt hc k) hx

theorem chiPart_of_le {c : ℝ} (hc : 0 < c) (m : ℕ) {x : ℝ} (hx : x ≤ grid c (m + 1)) :
    chiPart c m x = 0 := by
  unfold chiPart
  rw [rampSeq_of_le hc (m + 1) hx, rampSeq_of_le hc m (hx.trans (grid_anti hc (by omega))),
    sub_zero]

theorem abs_chiPart_le {c : ℝ} (hc : 0 < c) (m : ℕ) (x : ℝ) : |chiPart c m x| ≤ 1 := by
  rw [abs_of_nonneg (chiPart_nonneg hc m x)]
  exact chiPart_le_one hc m x

/-! ### The height function -/

/-- `φ = ∑_{m ≤ K} χ_m φ_m` is Lipschitz, bounded and vanishes below `a_{K+1}`, when every `φ_m`
is Lipschitz and bounded by `2`. -/
theorem partFun_regular {c : ℝ} (hc : 0 < c) (K : ℕ) {φm : ℕ → ℝ → ℂ}
    (hL : ∀ m, ∃ L : ℝ≥0, LipschitzWith L (φm m)) (hb : ∀ m x, ‖φm m x‖ ≤ 2) :
    (∃ L : ℝ≥0, LipschitzWith L (partFun c K φm)) ∧
      (∃ B : ℝ, ∀ x, ‖partFun c K φm x‖ ≤ B) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → partFun c K φm x = 0 := by
  refine ⟨?_, ⟨2 * (K + 1), fun x => ?_⟩, grid c (K + 1), grid_pos hc _, fun x hx => ?_⟩
  · refine lipschitz_sum _ _ fun m _ => ?_
    obtain ⟨Kχ, hKχ⟩ := lipschitz_chiPart hc m
    obtain ⟨Kφ, hKφ⟩ := hL m
    exact lipschitz_ofReal_mul hKχ hKφ (abs_chiPart_le hc m) (hb m)
  · unfold partFun
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range (K + 1), ‖(chiPart c m x : ℂ) * φm m x‖
        ≤ ∑ _m ∈ Finset.range (K + 1), (2 : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |chiPart c m x| * ‖φm m x‖ ≤ 1 * 2 :=
                mul_le_mul (abs_chiPart_le hc m x) (hb m x) (norm_nonneg _) zero_le_one
            _ = 2 := one_mul 2
      _ = 2 * (K + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · unfold partFun
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmK : m ≤ K := by have := Finset.mem_range.mp hm; omega
    rw [chiPart_of_le hc m (hx.trans (grid_anti hc (by omega))), Complex.ofReal_zero, zero_mul]

/-! ### The band approximants -/

theorem abs_log_sub_log_le_of_ge {u v δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / δ := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rcases le_total v u with h | h
  · have e : Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu0.ne' hv0.ne').symm
    have h0 : 0 ≤ Real.log (u / v) := Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith)
    have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ u - v)]
    calc Real.log (u / v) ≤ u / v - 1 := h1
      _ = (u - v) / v := by field_simp
      _ ≤ (u - v) / δ := div_le_div_of_nonneg_left (by linarith) hδ hv
  · have e : Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv0.ne' hu0.ne').symm
    have h0 : 0 ≤ Real.log (v / u) := Real.log_nonneg (by rw [le_div_iff₀ hu0]; linarith)
    have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [abs_sub_comm, e, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ v - u)]
    calc Real.log (v / u) ≤ v / u - 1 := h1
      _ = (v - u) / u := by field_simp
      _ ≤ (v - u) / δ := div_le_div_of_nonneg_left (by linarith) hδ hu

/-- `x ↦ e^{iT log max(x, a)} w` is Lipschitz for `a > 0`. -/
theorem lipschitz_bandPhase (T : ℝ) {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun x => Complex.exp (((T * Real.log (max x a) : ℝ) : ℂ) * Complex.I) * w) := by
  refine lipschitz_of_bound (L := ‖w‖ * |T| / a) (by positivity) fun x y => ?_
  rw [← sub_mul, norm_mul, mul_comm]
  have h1 := norm_exp_sub_exp_le (T * Real.log (max x a)) (T * Real.log (max y a))
  have h2 := abs_log_sub_log_le_of_ge ha (le_max_right x a) (le_max_right y a)
  have h3 := abs_max_sub_max_le_abs x y a
  rw [← mul_sub, abs_mul] at h1
  calc ‖w‖ * ‖Complex.exp (((T * Real.log (max x a) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((T * Real.log (max y a) : ℝ) : ℂ) * Complex.I)‖
      ≤ ‖w‖ * (|T| * (|x - y| / a)) := by
        gcongr
        refine h1.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = ‖w‖ * |T| / a * |x - y| := by ring

end

end GelfondSarnak.Morphic
