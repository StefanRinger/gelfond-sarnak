import GelfondSarnak.Morphic.OrdPhaseDeriv

/-!
# Normalized Fourier sums of concatenations

Tools for the profiles of polynomial words (Paper, Appendix E, "For a recurrent polynomial
letter of degree `d > 0`, each side … has at most two partial pieces …"; "Transient letters and
fixed concatenations follow by their limiting length proportions"). Instead of the limiting
profile itself, the proof of Lemma `d:ordered-lists` only needs that consecutive complete words
have close normalized Fourier sums, uniformly for bounded frequencies (`FourierCS`):
* `norm_fourierMean_le_one`, `norm_fourierMean_sub_le` (`|Φ_w(y) − Φ_w(y')| ≤ |y − y'|`);
* `fourierMean_append`: `Φ_{V₁V₂}(y) = q Φ_{V₁}(yq) + (1−q) e^{iyq} Φ_{V₂}(y(1−q))`;
* `FourierCS.append`: closeness passes to concatenations with converging proportions;
* `norm_fourierMean_perturb_le`: adding a prefix and a suffix of relative length `ρ` moves
  `Φ` by at most `(2 + 2|y|)ρ` (recurrent letters, `U_{i+1}(a) = U_i(v)U_i(a)U_i(w)`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset Complex

theorem norm_fourierMean_le_one {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (y : ℝ) :
    ‖fourierMean w y‖ ≤ 1 := by
  unfold fourierMean
  by_cases hne : w = []
  · subst hne; simp
  have hl0 : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
  rw [norm_div, Complex.norm_natCast, div_le_one hl0]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ range w.length, ‖w.getD r 0 * exp (((y * r / w.length : ℝ) : ℂ) * I)‖
      ≤ ∑ r ∈ range w.length, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact norm_getD_le hw r
    _ = w.length := by simp

theorem norm_fourierMean_sub_le {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (y y' : ℝ) :
    ‖fourierMean w y - fourierMean w y'‖ ≤ |y - y'| := by
  unfold fourierMean
  by_cases hne : w = []
  · subst hne; simp
  have hl0 : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hl0]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ range w.length, ‖w.getD r 0 * exp (((y * r / w.length : ℝ) : ℂ) * I) -
        w.getD r 0 * exp (((y' * r / w.length : ℝ) : ℂ) * I)‖
      ≤ ∑ r ∈ range w.length, |y - y'| := Finset.sum_le_sum fun r hr => by
        have hr' : (r : ℝ) ≤ w.length := by exact_mod_cast (Finset.mem_range.mp hr).le
        rw [← mul_sub, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_getD_le hw r)).trans ?_
        refine (norm_cexp_sub_le _ _).trans ?_
        rw [show y * r / w.length - y' * r / w.length = (y - y') * (r / w.length) by ring,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / w.length)]
        exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hl0).mpr hr')
    _ = |y - y'| * w.length := by simp [mul_comm]

/-- Splitting a weighted sum over a concatenation. -/
theorem sum_range_getD_mul_append (V W : List ℂ) (g : ℕ → ℂ) :
    ∑ r ∈ range (V ++ W).length, (V ++ W).getD r 0 * g r =
      ∑ r ∈ range V.length, V.getD r 0 * g r +
        ∑ r ∈ range W.length, W.getD r 0 * g (V.length + r) := by
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun r hr => by
      rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hr)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- `Φ_{V₁V₂}(y) = q Φ_{V₁}(yq) + (1−q) e^{iyq} Φ_{V₂}(y(1−q))` with `q = |V₁|/|V₁V₂|`. -/
theorem fourierMean_append {V W : List ℂ} (hV : V ≠ []) (hW : W ≠ []) (y : ℝ) :
    fourierMean (V ++ W) y =
      ((V.length / (V ++ W).length : ℝ) : ℂ) *
          fourierMean V (y * (V.length / (V ++ W).length)) +
        ((W.length / (V ++ W).length : ℝ) : ℂ) *
          exp (((y * (V.length / (V ++ W).length) : ℝ) : ℂ) * I) *
          fourierMean W (y * (W.length / (V ++ W).length)) := by
  have hl1 : (0 : ℝ) < V.length := by exact_mod_cast List.length_pos_iff.mpr hV
  have hl2 : (0 : ℝ) < W.length := by exact_mod_cast List.length_pos_iff.mpr hW
  have hl : ((V ++ W).length : ℝ) = V.length + W.length := by rw [List.length_append]; push_cast; ring
  have hl0 : (0 : ℝ) < (V ++ W).length := by rw [hl]; linarith
  unfold fourierMean
  rw [sum_range_getD_mul_append]
  have h1c : (V.length : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
  have h2c : (W.length : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
  have hlc : ((V ++ W).length : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hs1 : ∑ r ∈ range V.length, V.getD r 0 *
      exp (((y * (V.length / (V ++ W).length) * r / V.length : ℝ) : ℂ) * I) =
      ∑ r ∈ range V.length, V.getD r 0 * exp (((y * r / (V ++ W).length : ℝ) : ℂ) * I) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have : y * (V.length / (V ++ W).length) * r / V.length = y * r / (V ++ W).length := by
      field_simp
    rw [this]
  have hs2 : ∑ r ∈ range W.length, W.getD r 0 *
      exp (((y * ((V.length + r : ℕ) : ℝ) / (V ++ W).length : ℝ) : ℂ) * I) =
      exp (((y * (V.length / (V ++ W).length) : ℝ) : ℂ) * I) *
        ∑ r ∈ range W.length, W.getD r 0 *
          exp (((y * (W.length / (V ++ W).length) * r / W.length : ℝ) : ℂ) * I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : y * ((V.length + r : ℕ) : ℝ) / (V ++ W).length =
        y * (V.length / (V ++ W).length) + y * (W.length / (V ++ W).length) * r / W.length := by
      push_cast
      field_simp
    rw [this, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [hs1, hs2]
  generalize (∑ r ∈ range V.length, V.getD r 0 *
    exp (((y * r / (V ++ W).length : ℝ) : ℂ) * I)) = A
  generalize (∑ r ∈ range W.length, W.getD r 0 *
    exp (((y * (W.length / (V ++ W).length) * r / W.length : ℝ) : ℂ) * I)) = B
  generalize exp (((y * (V.length / (V ++ W).length) : ℝ) : ℂ) * I) = E
  push_cast
  field_simp

/-- Consecutive normalized Fourier sums are close, uniformly for bounded frequencies. -/
def FourierCS (W : ℕ → List ℂ) : Prop :=
  ∀ Y ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y : ℝ, |y| ≤ Y →
    ‖fourierMean (W (i + 1)) y - fourierMean (W i) y‖ ≤ ε

/-- Closeness of consecutive Fourier sums passes to concatenations with converging
proportions. -/
theorem FourierCS.append {V W : ℕ → List ℂ} (hV : FourierCS V) (hW : FourierCS W)
    (hbV : ∀ i, ∀ z ∈ V i, ‖z‖ ≤ 1) (hbW : ∀ i, ∀ z ∈ W i, ‖z‖ ≤ 1)
    (hneV : ∀ i, V i ≠ []) (hneW : ∀ i, W i ≠ []) {q : ℝ}
    (hq : Tendsto (fun i => ((V i).length : ℝ) / (V i ++ W i).length) atTop (𝓝 q)) :
    FourierCS fun i => V i ++ W i := by
  intro Y ε hε
  set Y' : ℝ := |Y| + 1 with hY'
  set ε' : ℝ := ε / (4 * (3 * |Y| + 2)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hcauchy : ∀ᶠ i in atTop, |((V (i + 1)).length : ℝ) / (V (i + 1) ++ W (i + 1)).length -
      ((V i).length : ℝ) / (V i ++ W i).length| ≤ ε' := by
    have h1 := hq.comp (tendsto_add_atTop_nat 1)
    have h2 := (h1.sub hq)
    rw [sub_self] at h2
    filter_upwards [h2.eventually (Metric.closedBall_mem_nhds 0 hε'0)] with i hi
    simp only [Real.dist_eq, sub_zero,
      Function.comp_apply] at hi
    exact hi
  filter_upwards [hV Y' (ε / 4) (by positivity), hW Y' (ε / 4) (by positivity), hcauchy]
    with i hi1 hi2 hi3 y hy
  -- proportions
  set q' : ℝ := ((V (i + 1)).length : ℝ) / (V (i + 1) ++ W (i + 1)).length with hq'
  set q0 : ℝ := ((V i).length : ℝ) / (V i ++ W i).length with hq0
  have hprop : ∀ k, ((V k).length : ℝ) / (V k ++ W k).length ∈ Set.Icc (0 : ℝ) 1 ∧
      ((W k).length : ℝ) / (V k ++ W k).length = 1 - ((V k).length : ℝ) / (V k ++ W k).length := by
    intro k
    have hl1 : (0 : ℝ) < (V k).length := by exact_mod_cast List.length_pos_iff.mpr (hneV k)
    have hl2 : (0 : ℝ) < (W k).length := by exact_mod_cast List.length_pos_iff.mpr (hneW k)
    have hl : ((V k ++ W k).length : ℝ) = (V k).length + (W k).length := by
      rw [List.length_append]; push_cast; ring
    rw [hl]
    refine ⟨⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring
  obtain ⟨⟨hq'0, hq'1⟩, hW'⟩ := hprop (i + 1)
  obtain ⟨⟨hq00, hq01⟩, hW0⟩ := hprop i
  rw [fourierMean_append (hneV _) (hneW _), fourierMean_append (hneV _) (hneW _), hW', hW0]
  rw [← hq', ← hq0]
  have hyq : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → |y * x| ≤ Y' := by
    intro x hx
    rw [abs_mul, abs_of_nonneg hx.1, hY']
    have : |y| ≤ |Y| := hy.trans (le_abs_self Y)
    nlinarith [hx.2, abs_nonneg y]
  have hΔ : |q' - q0| ≤ ε' := hi3
  -- the four Fourier values
  set a1 := fourierMean (V (i + 1)) (y * q') with ha1
  set a0 := fourierMean (V i) (y * q0) with ha0
  set b1 := fourierMean (W (i + 1)) (y * (1 - q')) with hb1
  set b0 := fourierMean (W i) (y * (1 - q0)) with hb0
  have ha : ‖a1 - a0‖ ≤ ε / 4 + |y| * ε' := by
    have e1 := hi1 (y * q') (hyq q' ⟨hq'0, hq'1⟩)
    have e2 := norm_fourierMean_sub_le (hbV i) (y * q') (y * q0)
    have e3 : |y * q' - y * q0| ≤ |y| * ε' := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg y)
    calc ‖a1 - a0‖ ≤ ‖a1 - fourierMean (V i) (y * q')‖ + ‖fourierMean (V i) (y * q') - a0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 4 + |y| * ε' := add_le_add e1 (e2.trans e3)
  have hb : ‖b1 - b0‖ ≤ ε / 4 + |y| * ε' := by
    have e1 := hi2 (y * (1 - q')) (hyq (1 - q') ⟨by linarith, by linarith⟩)
    have e2 := norm_fourierMean_sub_le (hbW i) (y * (1 - q')) (y * (1 - q0))
    have e3 : |y * (1 - q') - y * (1 - q0)| ≤ |y| * ε' := by
      rw [show y * (1 - q') - y * (1 - q0) = y * (q0 - q') by ring, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg y)
    calc ‖b1 - b0‖ ≤ ‖b1 - fourierMean (W i) (y * (1 - q'))‖ +
          ‖fourierMean (W i) (y * (1 - q')) - b0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 4 + |y| * ε' := add_le_add e1 (e2.trans e3)
  have ha1n : ‖a1‖ ≤ 1 := norm_fourierMean_le_one (hbV _) _
  have hb1n : ‖b1‖ ≤ 1 := norm_fourierMean_le_one (hbW _) _
  have hexp : ‖exp (((y * q' : ℝ) : ℂ) * I) - exp (((y * q0 : ℝ) : ℂ) * I)‖ ≤ |y| * ε' := by
    refine (norm_cexp_sub_le _ _).trans ?_
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg y)
  have hq'n : ‖((q' : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq'0]; exact hq'1
  have hq0n : ‖((q0 : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq00]; exact hq01
  have h1q0n : ‖(((1 - q0) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hΔc : ‖((q' : ℝ) : ℂ) - ((q0 : ℝ) : ℂ)‖ ≤ ε' := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hΔ
  have hΔc' : ‖(((1 - q') : ℝ) : ℂ) - (((1 - q0) : ℝ) : ℂ)‖ ≤ ε' := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 1 - q' - (1 - q0) = -(q' - q0) by ring, abs_neg]; exact hΔ
  have hE1 : ‖exp (((y * q' : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hE0 : ‖exp (((y * q0 : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- assemble
  have key : ((q' : ℝ) : ℂ) * a1 + (((1 - q') : ℝ) : ℂ) * exp (((y * q' : ℝ) : ℂ) * I) * b1 -
      (((q0 : ℝ) : ℂ) * a0 + (((1 - q0) : ℝ) : ℂ) * exp (((y * q0 : ℝ) : ℂ) * I) * b0) =
      (((q' : ℝ) : ℂ) - ((q0 : ℝ) : ℂ)) * a1 + ((q0 : ℝ) : ℂ) * (a1 - a0) +
        ((((1 - q') : ℝ) : ℂ) - (((1 - q0) : ℝ) : ℂ)) * exp (((y * q' : ℝ) : ℂ) * I) * b1 +
        (((1 - q0) : ℝ) : ℂ) * (exp (((y * q' : ℝ) : ℂ) * I) - exp (((y * q0 : ℝ) : ℂ) * I)) * b1 +
        (((1 - q0) : ℝ) : ℂ) * exp (((y * q0 : ℝ) : ℂ) * I) * (b1 - b0) := by ring
  rw [key]
  have t1 : ‖(((q' : ℝ) : ℂ) - ((q0 : ℝ) : ℂ)) * a1‖ ≤ ε' := by
    rw [norm_mul]; exact (mul_le_mul hΔc ha1n (norm_nonneg _) hε'0.le).trans (by rw [mul_one])
  have t2 : ‖((q0 : ℝ) : ℂ) * (a1 - a0)‖ ≤ ε / 4 + |y| * ε' := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq0n).trans ha
  have t3 : ‖((((1 - q') : ℝ) : ℂ) - (((1 - q0) : ℝ) : ℂ)) * exp (((y * q' : ℝ) : ℂ) * I) * b1‖ ≤
      ε' := by
    rw [norm_mul, norm_mul, hE1, mul_one]
    exact (mul_le_mul hΔc' hb1n (norm_nonneg _) hε'0.le).trans (by rw [mul_one])
  have t4 : ‖(((1 - q0) : ℝ) : ℂ) * (exp (((y * q' : ℝ) : ℂ) * I) -
      exp (((y * q0 : ℝ) : ℂ) * I)) * b1‖ ≤ |y| * ε' := by
    rw [norm_mul, norm_mul]
    calc ‖(((1 - q0) : ℝ) : ℂ)‖ * ‖exp (((y * q' : ℝ) : ℂ) * I) - exp (((y * q0 : ℝ) : ℂ) * I)‖ *
          ‖b1‖ ≤ 1 * (|y| * ε') * 1 := by gcongr
      _ = |y| * ε' := by ring
  have t5 : ‖(((1 - q0) : ℝ) : ℂ) * exp (((y * q0 : ℝ) : ℂ) * I) * (b1 - b0)‖ ≤
      ε / 4 + |y| * ε' := by
    rw [norm_mul, norm_mul, hE0, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1q0n).trans hb
  have hyY : |y| ≤ |Y| := hy.trans (le_abs_self Y)
  have hfin : ε' * (3 * |y| + 2) ≤ ε / 4 := by
    rw [hε']
    have : 3 * |y| + 2 ≤ 3 * |Y| + 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg Y, abs_nonneg y]
  calc _ ≤ ε' + (ε / 4 + |y| * ε') + ε' + |y| * ε' + (ε / 4 + |y| * ε') :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3))
          t4)) t5)
    _ = ε / 2 + ε' * (3 * |y| + 2) := by ring
    _ ≤ ε := by linarith

/-- Adding a nonempty prefix moves `Φ` by at most `(2 + 2|y|)` times its relative length. -/
theorem norm_fourierMean_prefix_le {X W : List ℂ} (hX : ∀ z ∈ X, ‖z‖ ≤ 1)
    (hW : ∀ z ∈ W, ‖z‖ ≤ 1) (hne : W ≠ []) (y : ℝ) :
    ‖fourierMean (X ++ W) y - fourierMean W y‖ ≤ (2 + 2 * |y|) * (X.length / W.length) := by
  by_cases hXe : X = []
  · subst hXe; simp
  have hl1 : (0 : ℝ) < X.length := by exact_mod_cast List.length_pos_iff.mpr hXe
  have hl2 : (0 : ℝ) < W.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hl : ((X ++ W).length : ℝ) = X.length + W.length := by rw [List.length_append]; push_cast; ring
  set q : ℝ := X.length / (X ++ W).length with hq
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ X.length / W.length := by
    rw [hq, hl]; exact div_le_div_of_nonneg_left hl1.le hl2 (by linarith)
  have hWq : (W.length : ℝ) / (X ++ W).length = 1 - q := by rw [hq, hl]; field_simp; ring
  rw [fourierMean_append hXe hne, hWq, ← hq]
  have hq1 : q ≤ 1 := by rw [hq, hl, div_le_one (by linarith)]; linarith
  have e1 : ‖((q : ℝ) : ℂ) * fourierMean X (y * q)‖ ≤ q := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact mul_le_of_le_one_right hq0 (norm_fourierMean_le_one hX _)
  have key : (((1 - q) : ℝ) : ℂ) * exp (((y * q : ℝ) : ℂ) * I) * fourierMean W (y * (1 - q)) -
      fourierMean W y = -(((q : ℝ) : ℂ)) * exp (((y * q : ℝ) : ℂ) * I) *
        fourierMean W (y * (1 - q)) + (exp (((y * q : ℝ) : ℂ) * I) - 1) *
        fourierMean W (y * (1 - q)) + (fourierMean W (y * (1 - q)) - fourierMean W y) := by
    push_cast; ring
  have hF := norm_fourierMean_le_one hW (y * (1 - q))
  have e2 : ‖-(((q : ℝ) : ℂ)) * exp (((y * q : ℝ) : ℂ) * I) * fourierMean W (y * (1 - q))‖ ≤ q := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_right hq0 hF
  have e3 : ‖(exp (((y * q : ℝ) : ℂ) * I) - 1) * fourierMean W (y * (1 - q))‖ ≤ |y| * q := by
    rw [norm_mul]
    have : ‖exp (((y * q : ℝ) : ℂ) * I) - 1‖ ≤ |y| * q := by
      have h := norm_cexp_sub_le (y * q) 0
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h
      rw [abs_mul, abs_of_nonneg hq0] at h
      exact h
    exact (mul_le_mul this hF (norm_nonneg _) (by positivity)).trans (by rw [mul_one])
  have e4 : ‖fourierMean W (y * (1 - q)) - fourierMean W y‖ ≤ |y| * q := by
    refine (norm_fourierMean_sub_le hW _ _).trans (le_of_eq ?_)
    rw [show y * (1 - q) - y = -(y * q) by ring, abs_neg, abs_mul, abs_of_nonneg hq0]
  calc ‖((q : ℝ) : ℂ) * fourierMean X (y * q) + (((1 - q) : ℝ) : ℂ) * exp (((y * q : ℝ) : ℂ) * I) *
        fourierMean W (y * (1 - q)) - fourierMean W y‖
      = ‖((q : ℝ) : ℂ) * fourierMean X (y * q) + ((((1 - q) : ℝ) : ℂ) *
          exp (((y * q : ℝ) : ℂ) * I) * fourierMean W (y * (1 - q)) - fourierMean W y)‖ := by
        rw [add_sub_assoc]
    _ ≤ q + (q + |y| * q + |y| * q) := by
        rw [key]
        exact (norm_add_le _ _).trans (add_le_add e1 ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add e2 e3)) e4)))
    _ = (2 + 2 * |y|) * q := by ring
    _ ≤ (2 + 2 * |y|) * (X.length / W.length) :=
        mul_le_mul_of_nonneg_left hqle (by positivity)

/-- Adding a nonempty suffix moves `Φ` by at most `(2 + 2|y|)` times its relative length. -/
theorem norm_fourierMean_suffix_le {W Z : List ℂ} (hW : ∀ z ∈ W, ‖z‖ ≤ 1)
    (hZ : ∀ z ∈ Z, ‖z‖ ≤ 1) (hne : W ≠ []) (y : ℝ) :
    ‖fourierMean (W ++ Z) y - fourierMean W y‖ ≤ (2 + 2 * |y|) * (Z.length / W.length) := by
  by_cases hZe : Z = []
  · subst hZe; simp
  have hl1 : (0 : ℝ) < W.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hl2 : (0 : ℝ) < Z.length := by exact_mod_cast List.length_pos_iff.mpr hZe
  have hl : ((W ++ Z).length : ℝ) = W.length + Z.length := by rw [List.length_append]; push_cast; ring
  set q : ℝ := Z.length / (W ++ Z).length with hq
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ Z.length / W.length := by
    rw [hq, hl]; exact div_le_div_of_nonneg_left hl2.le hl1 (by linarith)
  have hWq : (W.length : ℝ) / (W ++ Z).length = 1 - q := by rw [hq, hl]; field_simp; ring
  rw [fourierMean_append hne hZe, hWq, ← hq]
  have hF := norm_fourierMean_le_one hW (y * (1 - q))
  have key : (((1 - q) : ℝ) : ℂ) * fourierMean W (y * (1 - q)) + ((q : ℝ) : ℂ) *
      exp (((y * (1 - q) : ℝ) : ℂ) * I) * fourierMean Z (y * q) - fourierMean W y =
      -(((q : ℝ) : ℂ)) * fourierMean W (y * (1 - q)) + ((q : ℝ) : ℂ) *
        exp (((y * (1 - q) : ℝ) : ℂ) * I) * fourierMean Z (y * q) +
        (fourierMean W (y * (1 - q)) - fourierMean W y) := by
    push_cast; ring
  rw [key]
  have e1 : ‖-(((q : ℝ) : ℂ)) * fourierMean W (y * (1 - q))‖ ≤ q := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact mul_le_of_le_one_right hq0 hF
  have e2 : ‖((q : ℝ) : ℂ) * exp (((y * (1 - q) : ℝ) : ℂ) * I) * fourierMean Z (y * q)‖ ≤ q := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_right hq0 (norm_fourierMean_le_one hZ _)
  have e3 : ‖fourierMean W (y * (1 - q)) - fourierMean W y‖ ≤ |y| * q := by
    refine (norm_fourierMean_sub_le hW _ _).trans (le_of_eq ?_)
    rw [show y * (1 - q) - y = -(y * q) by ring, abs_neg, abs_mul, abs_of_nonneg hq0]
  calc _ ≤ q + q + |y| * q := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add e1 e2)) e3)
    _ ≤ (2 + 2 * |y|) * q := by nlinarith [abs_nonneg y]
    _ ≤ (2 + 2 * |y|) * (Z.length / W.length) :=
        mul_le_mul_of_nonneg_left hqle (by positivity)

/-- Adding a prefix `X` and a suffix `Z` to `W` moves `Φ` by at most `(2 + 2|y|)ρ`, with
`ρ = (|X| + |Z|)/|W|`. -/
theorem norm_fourierMean_perturb_le {X W Z : List ℂ} (hX : ∀ z ∈ X, ‖z‖ ≤ 1)
    (hW : ∀ z ∈ W, ‖z‖ ≤ 1) (hZ : ∀ z ∈ Z, ‖z‖ ≤ 1) (hne : W ≠ []) (y : ℝ) :
    ‖fourierMean (X ++ W ++ Z) y - fourierMean W y‖ ≤
      (2 + 2 * |y|) * ((X.length + Z.length : ℝ) / W.length) := by
  have hWZ : ∀ z ∈ W ++ Z, ‖z‖ ≤ 1 := fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · exact hW z h
    · exact hZ z h
  have hneWZ : W ++ Z ≠ [] := by simp [hne]
  have h1 := norm_fourierMean_prefix_le hX hWZ hneWZ y
  have h2 := norm_fourierMean_suffix_le hW hZ hne y
  have hl1 : (0 : ℝ) < W.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hle : (X.length : ℝ) / (W ++ Z).length ≤ X.length / W.length := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl1 ?_
    rw [List.length_append]; push_cast; linarith [(Nat.cast_nonneg Z.length : (0 : ℝ) ≤ _)]
  rw [List.append_assoc]
  calc ‖fourierMean (X ++ (W ++ Z)) y - fourierMean W y‖
      ≤ ‖fourierMean (X ++ (W ++ Z)) y - fourierMean (W ++ Z) y‖ +
          ‖fourierMean (W ++ Z) y - fourierMean W y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 + 2 * |y|) * (X.length / W.length) + (2 + 2 * |y|) * (Z.length / W.length) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hle (by positivity))) h2
    _ = (2 + 2 * |y|) * ((X.length + Z.length : ℝ) / W.length) := by ring

end

end GelfondSarnak.Morphic
