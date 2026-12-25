import GelfondSarnak.Morphic.ExpPhaseProof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The phase derivative bound

Paper, Appendix E, equation `d:phase-derivative`:
`|(x^{it})'| ≤ (δs)^{-1}` and `|∑_{r<H} (A+r)^{it}| ≪_δ s + H/s`, "by comparison with the
integral, with error `O_δ(H/s)`, and its primitive `x^{1+it}/(1+it)`".

Here, for `A > 0` and `t ≠ 0`:
* `norm_sum_phase_le`: `|∑_{r<H} (A+r)^{it}| ≤ (2A + H)/|t| + H|t|/A`;
* `norm_phaseSum_sub_mean_le`: replacing the letters of a word by its mean costs at most
  `2|t| l²/A` ("by the zero sum of the differences and the derivative bound");
* `phaseSum_flatMap`: the phase sum of a concatenation is the sum of the phase sums of its
  pieces at their starts.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset Complex

theorem phase_eq_cpow (t : ℝ) {x : ℝ} (hx : 0 < x) : phase t x = (x : ℂ) ^ ((t : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  unfold phase
  congr 1
  push_cast
  ring

/-- The derivative bound `|(x^{it})'| ≤ |t|/x`, integrated. -/
theorem norm_phase_sub_le (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖phase t y - phase t x‖ ≤ |t| * ((y - x) / x) := by
  unfold phase
  refine (norm_cexp_sub_le _ _).trans ?_
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  have h1 : Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy.ne' hx.ne').symm
  have h2 : 1 ≤ y / x := by rw [le_div_iff₀ hx]; linarith
  rw [h1, abs_of_nonneg (Real.log_nonneg h2)]
  calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (y - x) / x := by field_simp

theorem continuousOn_phase (t : ℝ) : ContinuousOn (phase t) (Set.Ioi 0) := by
  unfold phase
  refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const)
  refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
  exact Real.continuousOn_log.mono fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)

/-- Paper, Appendix E, equation `d:phase-derivative`, second bound:
`|∑_{r<H} (A+r)^{it}| ≤ (2A + H)/|t| + H|t|/A`. -/
theorem norm_sum_phase_le (t A : ℝ) (hA : 0 < A) (ht : t ≠ 0) (H : ℕ) :
    ‖∑ r ∈ range H, phase t (A + r)‖ ≤ (2 * A + H) / |t| + H * |t| / A := by
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have ht0 : 0 < |t| := abs_pos.mpr ht
  have hsub : ∀ a b : ℝ, A ≤ a → A ≤ b → Set.uIcc a b ⊆ Set.Ioi 0 := by
    intro a b ha hb x hx
    have := Set.mem_uIcc.mp hx
    rcases this with h | h
    · exact lt_of_lt_of_le hA (ha.trans h.1)
    · exact lt_of_lt_of_le hA (hb.trans h.1)
  have hii : ∀ a b : ℝ, A ≤ a → A ≤ b → IntervalIntegrable (phase t) MeasureTheory.volume a b :=
    fun a b ha hb => ((continuousOn_phase t).mono (hsub a b ha hb)).intervalIntegrable
  -- the integral and its primitive
  have hint : ∫ x in A..(A + H), phase t x =
      (((A + H : ℝ) : ℂ) ^ ((t : ℂ) * I + 1) - (A : ℂ) ^ ((t : ℂ) * I + 1)) /
        ((t : ℂ) * I + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => (x : ℂ) ^ ((t : ℂ) * I))]
    · exact integral_cpow (Or.inl (by simp))
    · intro x hx
      exact phase_eq_cpow t (hsub A (A + H) le_rfl (by linarith) hx)
  have hint_norm : ‖∫ x in A..(A + H), phase t x‖ ≤ (2 * A + H) / |t| := by
    rw [hint, norm_div]
    have hden : |t| ≤ ‖(t : ℂ) * I + 1‖ := by
      have : ((t : ℂ) * I + 1) = ⟨1, t⟩ := by apply Complex.ext <;> simp
      rw [this, Complex.norm_eq_sqrt_sq_add_sq]
      rw [show |t| = Real.sqrt (t ^ 2) from (Real.sqrt_sq_eq_abs t).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hre : ((t : ℂ) * I + 1).re = 1 := by simp
    have hnum : ‖((A + H : ℝ) : ℂ) ^ ((t : ℂ) * I + 1) - (A : ℂ) ^ ((t : ℂ) * I + 1)‖ ≤
        2 * A + H := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.norm_cpow_eq_rpow_re_of_pos hA, hre, Real.rpow_one, Real.rpow_one]
      linarith
    calc ‖((A + H : ℝ) : ℂ) ^ ((t : ℂ) * I + 1) - (A : ℂ) ^ ((t : ℂ) * I + 1)‖ /
          ‖(t : ℂ) * I + 1‖ ≤ (2 * A + H) / ‖(t : ℂ) * I + 1‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ (2 * A + H) / |t| := div_le_div_of_nonneg_left (by positivity) ht0 hden
  -- the sum of the unit integrals
  have hsplit : ∑ r ∈ range H, ∫ x in (A + r)..(A + (r + 1 : ℕ)), phase t x =
      ∫ x in A..(A + H), phase t x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := phase t)
      (a := fun r : ℕ => A + r) (n := H) (fun r _ => hii _ _ (by
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith) (by
        have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith))
    simpa using this
  have hpiece : ∀ r ∈ range H, ‖phase t (A + r) -
      ∫ x in (A + r)..(A + (r + 1 : ℕ)), phase t x‖ ≤ |t| / A := by
    intro r _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hconst : phase t (A + r) = ∫ _ in (A + r)..(A + (r + 1 : ℕ)), phase t (A + r) := by
      rw [intervalIntegral.integral_const]
      push_cast
      simp
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hii _ _ (by linarith) (by push_cast; linarith))]
    have hb : ‖∫ x in (A + r)..(A + (r + 1 : ℕ)), (phase t (A + r) - phase t x)‖ ≤
        |t| / A * |(A + (r + 1 : ℕ)) - (A + r)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le (by push_cast; linarith)] at hx
      obtain ⟨hx1, hx2⟩ := hx
      push_cast at hx2
      rw [norm_sub_rev]
      refine (norm_phase_sub_le t (by linarith) hx1.le).trans ?_
      calc |t| * ((x - (A + r)) / (A + r)) ≤ |t| * (1 / A) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            rw [div_le_div_iff₀ (by linarith) hA]
            nlinarith
        _ = |t| / A := by ring
    refine hb.trans (le_of_eq ?_)
    push_cast
    rw [show A + (r + 1) - (A + r) = (1 : ℝ) by ring, abs_one, mul_one]
  calc ‖∑ r ∈ range H, phase t (A + r)‖
      = ‖∑ r ∈ range H, (phase t (A + r) - ∫ x in (A + r)..(A + (r + 1 : ℕ)), phase t x) +
          ∫ x in A..(A + H), phase t x‖ := by
        rw [Finset.sum_sub_distrib, hsplit, sub_add_cancel]
    _ ≤ ∑ r ∈ range H, ‖phase t (A + r) - ∫ x in (A + r)..(A + (r + 1 : ℕ)), phase t x‖ +
          ‖∫ x in A..(A + H), phase t x‖ := (norm_add_le _ _).trans
        (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ ∑ r ∈ range H, |t| / A + (2 * A + H) / |t| :=
        add_le_add (Finset.sum_le_sum hpiece) hint_norm
    _ = (2 * A + H) / |t| + H * |t| / A := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Replacing the letters of a word by its mean costs at most `2|t| l²/A`. -/
theorem norm_phaseSum_sub_mean_le (t A : ℝ) (hA : 0 < A) {w : List ℂ}
    (hw : ∀ z ∈ w, ‖z‖ ≤ 1) :
    ‖phaseSum t A w - (w.sum / w.length) * ∑ r ∈ range w.length, phase t (A + r)‖ ≤
      2 * |t| * (w.length : ℝ) ^ 2 / A := by
  by_cases hne : w = []
  · subst hne; simp
  have hl0 : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
  set m : ℂ := w.sum / w.length with hm
  have hm1 : ‖m‖ ≤ 1 := by
    rw [hm, norm_div, Complex.norm_natCast, div_le_one hl0, ← sum_range_getD_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ range w.length, ‖w.getD r 0‖ ≤ ∑ r ∈ range w.length, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => norm_getD_le hw r
      _ = w.length := by simp
  have hzero : ∑ r ∈ range w.length, (w.getD r 0 - m) = 0 := by
    rw [Finset.sum_sub_distrib, sum_range_getD_eq_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hm]
    have hl0' : (w.length : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
    rw [mul_div_cancel₀ _ hl0', sub_self]
  have heq : phaseSum t A w - m * ∑ r ∈ range w.length, phase t (A + r) =
      ∑ r ∈ range w.length, (w.getD r 0 - m) * (phase t (A + r) - phase t A) := by
    have : ∑ r ∈ range w.length, (w.getD r 0 - m) * (phase t (A + r) - phase t A) =
        ∑ r ∈ range w.length, (w.getD r 0 - m) * phase t (A + r) -
          (∑ r ∈ range w.length, (w.getD r 0 - m)) * phase t A := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [this, hzero, zero_mul, sub_zero, phaseSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ range w.length, ‖(w.getD r 0 - m) * (phase t (A + r) - phase t A)‖ ≤
      2 * (|t| * (w.length / A)) := by
    intro r hr
    have hr' : (r : ℝ) ≤ w.length := by exact_mod_cast (Finset.mem_range.mp hr).le
    rw [norm_mul]
    have h1 : ‖w.getD r 0 - m‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [norm_getD_le hw r])
    have h2 : ‖phase t (A + r) - phase t A‖ ≤ |t| * (w.length / A) := by
      refine (norm_phase_sub_le t hA (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      rw [show A + r - A = (r : ℝ) by ring]
      exact div_le_div_of_nonneg_right hr' hA.le
    exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem length_flatMap_range (f : ℕ → List ℂ) (K : ℕ) :
    (((List.range K).flatMap f).length : ℝ) = ∑ k ∈ range K, ((f k).length : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.cast_add, ih,
      Finset.sum_range_succ]
    simp

/-- The phase sum of a concatenation of pieces. -/
theorem phaseSum_flatMap (t A : ℝ) (f : ℕ → List ℂ) (K : ℕ) :
    phaseSum t A ((List.range K).flatMap f) =
      ∑ k ∈ range K, phaseSum t (A + ∑ k' ∈ range k, ((f k').length : ℝ)) (f k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, phaseSum_append, ih, Finset.sum_range_succ]
    rw [length_flatMap_range]
    simp

end

end GelfondSarnak.Morphic
