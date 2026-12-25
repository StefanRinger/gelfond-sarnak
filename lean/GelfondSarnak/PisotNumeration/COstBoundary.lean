import GelfondSarnak.PisotNumeration.COstCellShape
import GelfondSarnak.PisotNumeration.COstMarkov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ostrowski two-torus cells: thickened boundaries

Paper: c:ostrowski-detection: "Their thickened boundary has area `O((q_h/q_a)δ)` at thickness
`δ`." In the coordinates `(H_h, K_h)` (the inverse of `(v, u) ↦ v b_h + u l_h`, a linear map of
determinant `±1`) a cell is a rectangle of size `R × |J_{h,c}|`, and a `δ`-neighbourhood in `ℝ²`
becomes a `(2 q_h δ) × (2δ/q_h)`-neighbourhood; its boundary neighbourhood is covered by four
boxes of total area `O(δ)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory Matrix

variable {a : ℕ → ℕ} {A : ℕ}

/-- The second inverse coordinate `K_h(y) = (-1)^{h-1}(e_{h-1} y₁ - e_h y₀)`. -/
def Kform (a : ℕ → ℕ) (h : ℕ) (y : Fin 2 → ℝ) : ℝ :=
  -(-1) ^ h * (ePrev a h * y 1 - e a h * y 0)

lemma cost_key_det (h : ℕ) : (q a h : ℝ) * ePrev a h - qPrev a h * e a h = -(-1) ^ h := by
  have h1 := cost_Hform_b (a := a) h
  simp only [Hform, bvec, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have hs : ((-1 : ℝ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1 : ℝ) ^ h) * h1 - ((q a h : ℝ) * ePrev a h - qPrev a h * e a h) * hs

lemma cost_HK_recon (h : ℕ) (y : Fin 2 → ℝ) :
    y = Hform a h y • bvec a h + Kform a h y • lvec a h := by
  have hD := cost_key_det (a := a) h
  have hs : ((-1 : ℝ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  funext i
  fin_cases i
  · simp only [Hform, Kform, bvec, lvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
    linear_combination ((-1 : ℝ) ^ h * y 0) * hD - y 0 * hs
  · simp only [Hform, Kform, bvec, lvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
    linear_combination ((-1 : ℝ) ^ h * y 1) * hD - y 1 * hs

lemma cost_K_lin (h : ℕ) (v u : ℝ) : Kform a h (v • bvec a h + u • lvec a h) = u := by
  have hD := cost_key_det (a := a) h
  have hs : ((-1 : ℝ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  simp only [Kform, bvec, lvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp
  linear_combination (-(-1 : ℝ) ^ h * u) * hD + u * hs

lemma cost_H_cont (h : ℕ) : Continuous (Hform a h) := by unfold Hform; fun_prop
lemma cost_K_cont (h : ℕ) : Continuous (Kform a h) := by unfold Kform; fun_prop

lemma cost_cell_iff {lo h M : ℕ} (y : Fin 2 → ℝ) :
    y ∈ torusCell a lo h M ↔ ((M : ℝ) - 1 / 2 ≤ Hform a h y ∧
      Hform a h y < M + lowerCount a lo M - 1 / 2) ∧ Kform a h y ∈ J a h (cflag a h M) := by
  constructor
  · rintro ⟨v, u, hv1, hv2, hu, rfl⟩
    rw [(cost_Hform_lin h v u 0 0).2, cost_K_lin]; exact ⟨⟨hv1, hv2⟩, hu⟩
  · rintro ⟨⟨hv1, hv2⟩, hu⟩
    exact ⟨_, _, hv1, hv2, hu, cost_HK_recon h y⟩

/-- Points of the frontier of a cell lie on the boundary of its coordinate rectangle. -/
lemma cost_frontier_cell {lo h M : ℕ} {y : Fin 2 → ℝ} (hy : y ∈ frontier (torusCell a lo h M)) :
    ((M : ℝ) - 1 / 2 ≤ Hform a h y ∧ Hform a h y ≤ M + lowerCount a lo M - 1 / 2 ∧
      Jleft a h (cflag a h M) ≤ Kform a h y ∧ Kform a h y ≤ Jright a h (cflag a h M)) ∧
    (Hform a h y = M - 1 / 2 ∨ Hform a h y = M + lowerCount a lo M - 1 / 2 ∨
      Kform a h y = Jleft a h (cflag a h M) ∨ Kform a h y = Jright a h (cflag a h M)) := by
  set v1 : ℝ := M - 1 / 2
  set v2 : ℝ := M + lowerCount a lo M - 1 / 2
  set u1 := Jleft a h (cflag a h M)
  set u2 := Jright a h (cflag a h M)
  have hcl : closure (torusCell a lo h M) ⊆
      {y | v1 ≤ Hform a h y ∧ Hform a h y ≤ v2 ∧ u1 ≤ Kform a h y ∧ Kform a h y ≤ u2} := by
    refine closure_minimal (fun y hy => ?_) ?_
    · rw [cost_cell_iff] at hy
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
      exact ⟨h1, h2.le, h3, h4.le⟩
    · have c1 := cost_H_cont (a := a) h
      have c2 := cost_K_cont (a := a) h
      exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
        ((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const)))
  have hint : {y | v1 < Hform a h y ∧ Hform a h y < v2 ∧ u1 < Kform a h y ∧ Kform a h y < u2} ⊆
      interior (torusCell a lo h M) := by
    refine interior_maximal (fun y hy => ?_) ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hy
      rw [cost_cell_iff]; exact ⟨⟨h1.le, h2⟩, h3.le, h4⟩
    · have c1 := cost_H_cont (a := a) h
      have c2 := cost_K_cont (a := a) h
      exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
        ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const)))
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨a1, a2, a3, a4⟩ := hcl hy1
  refine ⟨⟨a1, a2, a3, a4⟩, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨b1, b2, b3, b4⟩ := hne
  exact hy2 (hint ⟨lt_of_le_of_ne a1 (Ne.symm b1), lt_of_le_of_ne a2 b2,
    lt_of_le_of_ne a3 (Ne.symm b3), lt_of_le_of_ne a4 b4⟩)

lemma cost_box_volume (l0 h0 l1 h1 : ℝ) (h0' : l0 ≤ h0) :
    volume (Set.Icc (![l0, l1] : Fin 2 → ℝ) ![h0, h1]) =
      ENNReal.ofReal ((h0 - l0) * (h1 - l1)) := by
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ENNReal.ofReal_mul (by linarith)]

lemma cost_mem_box {l0 h0 l1 h1 : ℝ} {z : Fin 2 → ℝ} :
    z ∈ Set.Icc (![l0, l1] : Fin 2 → ℝ) ![h0, h1] ↔ (l0 ≤ z 0 ∧ z 0 ≤ h0) ∧ (l1 ≤ z 1 ∧ z 1 ≤ h1) := by
  simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

/-- The linear map `y ↦ (H_h y, K_h y)`. -/
def psiLin (a : ℕ → ℕ) (h : ℕ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![-(-1) ^ h * (q a h : ℝ), (-1) ^ h * (qPrev a h : ℝ);
    (-1) ^ h * e a h, -(-1) ^ h * ePrev a h]

lemma cost_psi_apply (h : ℕ) (y : Fin 2 → ℝ) : psiLin a h y = ![Hform a h y, Kform a h y] := by
  funext i
  fin_cases i <;> simp [psiLin, Hform, Kform, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma cost_psi_det (h : ℕ) : LinearMap.det (psiLin a h) = -(-1) ^ h := by
  have hD := cost_key_det (a := a) h
  have hs : ((-1 : ℝ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  rw [psiLin, LinearMap.det_toLin', Matrix.det_fin_two_of]
  linear_combination ((-1 : ℝ) ^ h * (-1) ^ h) * hD - (-1) ^ h * hs

lemma cost_psi_preimage_volume (h : ℕ) (S : Set (Fin 2 → ℝ)) :
    volume (psiLin a h ⁻¹' S) = volume S := by
  have hdet : LinearMap.det (psiLin a h) ≠ 0 := by rw [cost_psi_det]; simp
  rw [Measure.addHaar_preimage_linearMap _ hdet, cost_psi_det]
  have : |(-(-1 : ℝ) ^ h)⁻¹| = 1 := by simp
  rw [this]; simp

/-- Folding to the torus does not increase measure. -/
lemma cost_fold_le {X : Set (Fin 2 → ℝ)} (hX : MeasurableSet X) :
    volume {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ n, y - castZ2 n ∈ X} ≤ volume X := by
  set U := {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1}
  have hU : MeasurableSet U := by
    have : U = Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 := by ext y; simp [U]
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hset : {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ n, y - castZ2 n ∈ X} =
      ⋃ n : Fin 2 → ℤ, (fun y => y + (-castZ2 n)) ⁻¹' (X ∩ ((fun y => y + castZ2 n) ⁻¹' U)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨hy, n, hn⟩
      refine ⟨n, by rwa [← sub_eq_add_neg], ?_⟩
      simpa [U] using hy
    · rintro ⟨n, hn, hy⟩
      refine ⟨by simpa [U] using hy, n, by rwa [sub_eq_add_neg]⟩
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  simp_rw [measure_preimage_add_right]
  rw [← measure_iUnion (fun n n' hne => ?_) (fun n => hX.inter (hU.preimage (by fun_prop)))]
  · exact measure_mono (Set.iUnion_subset fun n => Set.inter_subset_left)
  · rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨-, hy⟩ ⟨-, hy'⟩
    apply hne
    funext i
    have h1 := hy i
    have h2 := hy' i
    simp only [Pi.add_apply, castZ2, Set.mem_Ico] at h1 h2
    have r1 : ((n i - n' i : ℤ) : ℝ) < 1 := by push_cast; linarith
    have r2 : (-1 : ℝ) < ((n i - n' i : ℤ) : ℝ) := by push_cast; linarith
    have z1 : n i - n' i < 1 := by exact_mod_cast r1
    have z2 : -1 < n i - n' i := by exact_mod_cast r2
    omega

lemma cost_H_diff (h : ℕ) (z y : Fin 2 → ℝ) :
    |Hform a h z - Hform a h y| ≤ q a h * |z 0 - y 0| + qPrev a h * |z 1 - y 1| := by
  have e1 : Hform a h z - Hform a h y =
      -(-1) ^ h * ((q a h : ℝ) * (z 0 - y 0) - qPrev a h * (z 1 - y 1)) := by unfold Hform; ring
  rw [e1, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q a h)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (qPrev a h))]

lemma cost_K_diff (hb : Bounded a A) (h : ℕ) (z y : Fin 2 → ℝ) :
    |Kform a h z - Kform a h y| ≤ tPrev a h * |z 1 - y 1| + t a h * |z 0 - y 0| := by
  have e1 : Kform a h z - Kform a h y =
      -(-1) ^ h * (ePrev a h * (z 1 - y 1) - e a h * (z 0 - y 0)) := by unfold Kform; ring
  rw [e1, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, cost_abs_ePrev hb, cost_abs_e hb]

/-- The `δ`-thickened frontier of one cell has area at most `88 δ` (for `δ ≤ 1`). -/
lemma cost_thick_frontier_vol (hb : Bounded a A) {lo h M : ℕ}
    (hR : (lowerCount a lo M : ℝ) ≤ q a h) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume (Metric.thickening δ (frontier (torusCell a lo h M))) ≤ ENNReal.ofReal (88 * δ) := by
  have hq := cost_q_pos_real hb h
  have hqP : (qPrev a h : ℝ) ≤ q a h := by exact_mod_cast cost_qPrev_le hb h
  have htP := cost_tPrev_le hb h
  have ht := cost_t_le_inv_q hb h
  have htP0 := cost_tPrev_pos hb h
  have ht0 := cost_t_pos hb h
  set v1 : ℝ := M - 1 / 2
  set v2 : ℝ := M + lowerCount a lo M - 1 / 2
  set u1 := Jleft a h (cflag a h M)
  set u2 := Jright a h (cflag a h M)
  set εH : ℝ := 2 * q a h * δ
  set εK : ℝ := 2 * δ / q a h
  have hεK : 2 * δ / q a h = 2 / q a h * δ := by ring
  have hJ : u2 - u1 ≤ 2 / (q a h : ℝ) := cost_J_len_real hb h _
  have hJ0 : 0 ≤ u2 - u1 := by
    rw [cost_Jright_sub_Jleft]
    have := cost_cflag_le (a := a) h M
    have : (cflag a h M : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith
  have hv : v2 - v1 = lowerCount a lo M := by ring
  have hR0 : (0 : ℝ) ≤ lowerCount a lo M := Nat.cast_nonneg _
  have hεH0 : 0 ≤ εH := by positivity
  have hεK0 : 0 ≤ εK := by positivity
  let B : ℝ → ℝ → ℝ → ℝ → Set (Fin 2 → ℝ) := fun l0 h0 l1 h1 => Set.Icc ![l0, l1] ![h0, h1]
  have hsub : Metric.thickening δ (frontier (torusCell a lo h M)) ⊆ psiLin a h ⁻¹'
      ((B (v1 - εH) (v1 + εH) (u1 - εK) (u2 + εK) ∪ B (v2 - εH) (v2 + εH) (u1 - εK) (u2 + εK)) ∪
       (B (v1 - εH) (v2 + εH) (u1 - εK) (u1 + εK) ∪ B (v1 - εH) (v2 + εH) (u2 - εK) (u2 + εK))) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz
    obtain ⟨⟨a1, a2, a3, a4⟩, hcase⟩ := cost_frontier_cell hy
    have d0 : |z 0 - y 0| ≤ δ := by
      have := dist_le_pi_dist z y 0; rw [Real.dist_eq] at this; linarith
    have d1 : |z 1 - y 1| ≤ δ := by
      have := dist_le_pi_dist z y 1; rw [Real.dist_eq] at this; linarith
    have hH : |Hform a h z - Hform a h y| ≤ εH := by
      refine (cost_H_diff h z y).trans ?_
      have := mul_le_mul_of_nonneg_left d0 hq.le
      have := mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg (α := ℝ) (qPrev a h))
      have : (qPrev a h : ℝ) * δ ≤ q a h * δ := mul_le_mul_of_nonneg_right hqP hδ0.le
      simp only [εH]; linarith
    have hK : |Kform a h z - Kform a h y| ≤ εK := by
      refine (cost_K_diff hb h z y).trans ?_
      have := mul_le_mul_of_nonneg_left d1 htP0.le
      have := mul_le_mul_of_nonneg_left d0 ht0.le
      have := mul_le_mul_of_nonneg_right htP hδ0.le
      have := mul_le_mul_of_nonneg_right ht hδ0.le
      have : 2 / (q a h : ℝ) * δ = 1 / q a h * δ + 1 / q a h * δ := by ring
      simp only [εK]; rw [hεK]; linarith
    rw [abs_le] at hH hK
    obtain ⟨hH1, hH2⟩ := hH
    obtain ⟨hK1, hK2⟩ := hK
    have ev1 : v1 = M - 1 / 2 := rfl
    have ev2 : v2 = M + lowerCount a lo M - 1 / 2 := rfl
    have eu1 : u1 = Jleft a h (cflag a h M) := rfl
    have eu2 : u2 = Jright a h (cflag a h M) := rfl
    simp only [Set.mem_preimage, cost_psi_apply, Set.mem_union, B, cost_mem_box,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hcase with e | e | e | e
    · left; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · left; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine (measure_mono hsub).trans ?_
  rw [cost_psi_preimage_volume]
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  simp only [B]
  rw [cost_box_volume _ _ _ _ (by linarith), cost_box_volume _ _ _ _ (by linarith),
    cost_box_volume _ _ _ _ (by linarith), cost_box_volume _ _ _ _ (by linarith)]
  have k1 : (v1 + εH - (v1 - εH)) * (u2 + εK - (u1 - εK)) ≤ 24 * δ := by
    have : (v1 + εH - (v1 - εH)) * (u2 + εK - (u1 - εK)) = 4 * δ * (q a h * (u2 - u1)) +
        16 * δ * δ := by simp only [εH, εK]; field_simp; ring
    rw [this]
    have : (q a h : ℝ) * (u2 - u1) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hJ hq.le; rwa [mul_div_cancel₀ _ hq.ne'] at this
    nlinarith
  have k2 : (v2 + εH - (v2 - εH)) * (u2 + εK - (u1 - εK)) ≤ 24 * δ := by
    have : (v2 + εH - (v2 - εH)) * (u2 + εK - (u1 - εK)) =
        (v1 + εH - (v1 - εH)) * (u2 + εK - (u1 - εK)) := by ring
    rw [this]; exact k1
  have k3 : ∀ u : ℝ, (v2 + εH - (v1 - εH)) * (u + εK - (u - εK)) ≤ 20 * δ := by
    intro u
    have : (v2 + εH - (v1 - εH)) * (u + εK - (u - εK)) =
        4 * δ * ((lowerCount a lo M : ℝ) / q a h) + 16 * δ * δ := by
      simp only [εH, εK]; rw [← hv]; field_simp; ring
    rw [this]
    have : (lowerCount a lo M : ℝ) / q a h ≤ 1 := (div_le_one hq).mpr hR
    nlinarith
  calc ENNReal.ofReal ((v1 + εH - (v1 - εH)) * (u2 + εK - (u1 - εK))) +
        ENNReal.ofReal ((v2 + εH - (v2 - εH)) * (u2 + εK - (u1 - εK))) +
      (ENNReal.ofReal ((v2 + εH - (v1 - εH)) * (u1 + εK - (u1 - εK))) +
        ENNReal.ofReal ((v2 + εH - (v1 - εH)) * (u2 + εK - (u2 - εK))))
      ≤ ENNReal.ofReal (24 * δ) + ENNReal.ofReal (24 * δ) +
        (ENNReal.ofReal (20 * δ) + ENNReal.ofReal (20 * δ)) := by
        exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal k1) (ENNReal.ofReal_le_ofReal k2))
          (add_le_add (ENNReal.ofReal_le_ofReal (k3 u1)) (ENNReal.ofReal_le_ofReal (k3 u2)))
    _ = ENNReal.ofReal (88 * δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- Paper: c:ostrowski-detection, the thickened boundaries of the cells of the words on
`[lo, h)` have total area `O((q_h/q_lo) δ)` on `𝕋²`. -/
theorem cost_cell_boundary (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    {δ : ℝ} (hδ0 : 0 < δ) :
    volume {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ M ∈ topWords a lo h,
          ∃ n, y - castZ2 n ∈ Metric.thickening δ (frontier (torusCell a lo h M))} ≤
        ENNReal.ofReal ((88 * (A + 7) + 1) * (q a h / q a lo) * δ) := by
  have hqh := cost_q_pos_real hb h
  have hqlo := cost_q_pos_real hb lo
  have hqloh : (q a lo : ℝ) ≤ q a h := by exact_mod_cast cost_q_mono hb hloh.le
  have hratio : 1 ≤ (q a h : ℝ) / q a lo := (one_le_div hqlo).mpr hqloh
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  rcases le_or_gt 1 δ with hδ | hδ
  · -- large thickness: the whole fundamental square has area one
    refine (measure_mono (fun y hy => (show y ∈ Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 from
      fun i _ => hy.1 i))).trans ?_
    rw [Real.volume_pi_Ico]
    simp only [sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ (88 * (A + 7) + 1 : ℝ) := by linarith
    have := mul_le_mul this hratio zero_le_one (by linarith)
    nlinarith
  set S := (range (q a h)).image (topVal a lo h)
  have hT := cost_topWords_eq (a := a) lo h
  set X := ⋃ M ∈ S, Metric.thickening δ (frontier (torusCell a lo h M))
  have hXm : MeasurableSet X :=
    MeasurableSet.biUnion (S.countable_toSet) fun _ _ => Metric.isOpen_thickening.measurableSet
  have hsub : {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ M ∈ topWords a lo h,
      ∃ n, y - castZ2 n ∈ Metric.thickening δ (frontier (torusCell a lo h M))} ⊆
      {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ n, y - castZ2 n ∈ X} := by
    rintro y ⟨hy, M, hM, n, hn⟩
    rw [hT] at hM
    exact ⟨hy, n, Set.mem_biUnion hM hn⟩
  refine (measure_mono hsub).trans ((cost_fold_le hXm).trans ?_)
  refine (measure_biUnion_finset_le S _).trans ?_
  have hcell : ∀ M ∈ S, volume (Metric.thickening δ (frontier (torusCell a lo h M))) ≤
      ENNReal.ofReal (88 * δ) := by
    intro M _
    refine cost_thick_frontier_vol hb ?_ hδ0 hδ.le
    have := cost_lowerCount_le hb lo M
    have : (lowerCount a lo M : ℝ) ≤ q a lo := by exact_mod_cast this
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ hcell).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (S.card : ℝ) ≤ (A + 7 : ℝ) * q a h / q a lo := by
    have := (cost_cell_shape hb hlo hloh).2
    rwa [hT, Set.ncard_coe_finset] at this
  have : (A + 7 : ℝ) * q a h / q a lo = (A + 7) * (q a h / q a lo) := by ring
  rw [this] at hcard
  have hr0 : 0 ≤ (q a h : ℝ) / q a lo := by positivity
  nlinarith

end GelfondSarnak.PisotNumeration.COst
