import GelfondSarnak.SpectralGap.GapFamK

/-!
# `L¹` bounds for the family of `K_n`

Paper: e:parseval. The coordinates of the kernel family of `K_n` are bounded in `L¹`
uniformly in `n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d))

theorem continuous_gapCK_entry (θ : ℝ) (n : ℕ) (a a' : GapS σ → ℕ) (i j : Fin d) :
    Continuous fun z => gapCK σ θ n a a' z i j := by
  simp only [gapCK, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, gapYK]
  exact (continuous_const (y := ((θ ^ n)⁻¹ : ℝ))).smul (continuous_finset_sum _ fun l _ =>
    (Complex.continuous_conj.comp (continuous_gapTay σ n _ a l i)).mul
      (continuous_gapTay σ n _ a' l j))

theorem continuous_gapCK_trace (θ : ℝ) (n : ℕ) (a : GapS σ → ℕ) :
    Continuous fun z => (Matrix.trace (gapCK σ θ n a a z)).re := by
  simp_rw [gapCK_trace]
  exact continuous_const.mul (continuous_gapF2_gapTay σ n _ a)

theorem integral_gapCK_trace_le (θ : ℝ) (hθ : 0 < θ) (C : ℝ)
    (hC : ∀ n, gapLen σ n ≤ C * θ ^ n) (n : ℕ) (a : GapS σ → ℕ) :
    ∫ z, (Matrix.trace (gapCK σ θ n a a z)).re ∂letterTorusHaar d ≤ C * gapWt (gapRK σ) a ^ 2 := by
  simp_rw [gapCK_trace]
  rw [integral_const_mul]
  have h := integral_gapF2_gapTay_le (σ := σ) (n := n) (gapVelK σ n) (gapRK_nonneg σ)
    (fun i r α hr => gapVelK_le σ n i r α hr) a
  have hθn : 0 < θ ^ n := by positivity
  calc (θ ^ n)⁻¹ * ∫ u, gapF2 (gapYK σ n a u) ∂letterTorusHaar d
      ≤ (θ ^ n)⁻¹ * (gapLen σ n * gapWt (gapRK σ) a ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (θ ^ n)⁻¹ * (C * θ ^ n * gapWt (gapRK σ) a ^ 2) := by gcongr; exact hC n
    _ = C * gapWt (gapRK σ) a ^ 2 := by field_simp

/-- The `L¹` bounds of the coordinates of the family of `K_n`. -/
def gapBndK (C : ℝ) : GapCoordIdx d (GapS σ) → ℝ
  | Sum.inl (a, a', _, _, _) => C * (gapWt (gapRK σ) a ^ 2 + gapWt (gapRK σ) a' ^ 2) / 2
  | Sum.inr ρ => C * ∑' a : GapS σ → ℕ, (ρ : ℝ) ^ gapDeg a * gapWt (gapRK σ) a ^ 2

theorem gapEK_bnd_entry (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n)
    (n : ℕ) (a a' : GapS σ → ℕ) (i j : Fin d) (f : ℂ → ℝ) (hf : Continuous f)
    (hfle : ∀ x, |f x| ≤ ‖x‖) :
    Integrable (fun z => f (gapCK σ θ n a a' z i j)) (letterTorusHaar d) ∧
      ∫ z, |f (gapCK σ θ n a a' z i j)| ∂letterTorusHaar d ≤
        C * (gapWt (gapRK σ) a ^ 2 + gapWt (gapRK σ) a' ^ 2) / 2 := by
  have it1 := gap_integrable_cont (continuous_gapCK_trace σ θ n a)
  have it2 := gap_integrable_cont (continuous_gapCK_trace σ θ n a')
  have hle : ∀ z, |f (gapCK σ θ n a a' z i j)| ≤ ((Matrix.trace (gapCK σ θ n a a z)).re +
      (Matrix.trace (gapCK σ θ n a' a' z)).re) / 2 := by
    intro z
    refine (hfle _).trans ((gap_entry_le (gapCK_psd σ θ hθ n) z a a' i j).trans ?_)
    have h1 := gapCK_trace_nonneg σ θ hθ n a z
    have h2 := gapCK_trace_nonneg σ θ hθ n a' z
    simp only [gapEK] at *
    generalize (Matrix.trace (gapCK σ θ n a a z)).re = x at h1 ⊢
    generalize (Matrix.trace (gapCK σ θ n a' a' z)).re = y at h2 ⊢
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (x - y)]
  have hint := gap_integrable_cont (hf.comp (continuous_gapCK_entry σ θ n a a' i j))
  refine ⟨hint, ?_⟩
  calc ∫ z, |f (gapCK σ θ n a a' z i j)| ∂letterTorusHaar d
      ≤ ∫ z, ((Matrix.trace (gapCK σ θ n a a z)).re +
          (Matrix.trace (gapCK σ θ n a' a' z)).re) / 2 ∂letterTorusHaar d :=
        integral_mono hint.abs ((it1.add it2).div_const 2) hle
    _ = ((∫ z, (Matrix.trace (gapCK σ θ n a a z)).re ∂letterTorusHaar d) +
          ∫ z, (Matrix.trace (gapCK σ θ n a' a' z)).re ∂letterTorusHaar d) / 2 := by
        rw [integral_div, integral_add it1 it2]
    _ ≤ _ := by
        have := integral_gapCK_trace_le σ θ hθ C hC n a
        have := integral_gapCK_trace_le σ θ hθ C hC n a'
        linarith

theorem gapEK_bnd_delta (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n)
    (n : ℕ) (ρ : ℕ) :
    Integrable (fun z => (gapEK σ θ n).2 ρ z) (letterTorusHaar d) ∧
      ∫ z, |(gapEK σ θ n).2 ρ z| ∂letterTorusHaar d ≤
        C * ∑' a : GapS σ → ℕ, (ρ : ℝ) ^ gapDeg a * gapWt (gapRK σ) a ^ 2 := by
  set W := fun a : GapS σ → ℕ => gapWt (gapRK σ) a
  have hsW := summable_gapWt (ι := GapS σ) (gapRK σ) (gapRK_nonneg σ) ρ (by positivity)
  set F : (GapS σ → ℕ) → GapT d → ℝ := fun a u =>
    (ρ : ℝ) ^ gapDeg a * ((θ ^ n)⁻¹ * gapF2 (gapYK σ n a u))
  set u : (GapS σ → ℕ) → ℝ := fun a =>
    (ρ : ℝ) ^ gapDeg a * ((θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * (gapLen σ n * W a) ^ 2))
  have hu : Summable u := by
    have := hsW.mul_left ((θ ^ n)⁻¹ * ((d : ℝ) ^ 2 * gapLen σ n ^ 2))
    exact this.congr fun a => by simp only [u, W]; ring
  have hFnn : ∀ a x, 0 ≤ F a x := fun a x =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (gapF2_nonneg _))
  have hF : ∀ a x, |F a x| ≤ u a := by
    intro a x
    rw [abs_of_nonneg (hFnn a x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gapF2_gapTay_le _
      (gapRK_nonneg σ) (fun i r α hr => gapVelK_le σ n i r α hr) a x) (by positivity))
      (by positivity)
  have hδ : (fun z => (gapEK σ θ n).2 ρ z) = fun x => ∑' a, F a x := by
    funext z; simp only [gapEK, gapCK_trace, F]
  have hFc : ∀ a, Continuous (F a) := fun a =>
    continuous_const.mul (continuous_const.mul (continuous_gapF2_gapTay σ n _ a))
  have hcont : Continuous fun x => ∑' a, F a x :=
    continuous_tsum hFc hu (fun a x => by rw [Real.norm_eq_abs]; exact hF a x)
  rw [hδ]
  refine ⟨gap_integrable_cont hcont, ?_⟩
  have hnn : ∀ x, 0 ≤ ∑' a, F a x := fun x => tsum_nonneg fun a => hFnn a x
  rw [show (fun z => |(gapEK σ θ n).2 ρ z|) = fun x => ∑' a, F a x from
    funext fun x => by rw [congrFun hδ x]; exact abs_of_nonneg (hnn x)]
  have hFi : ∀ a, Integrable (F a) (letterTorusHaar d) := fun a => gap_integrable_cont (hFc a)
  have hFb : ∀ a, ∫ x, F a x ∂letterTorusHaar d ≤ (ρ : ℝ) ^ gapDeg a * (C * W a ^ 2) := by
    intro a
    simp only [F]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := integral_gapCK_trace_le σ θ hθ C hC n a
    simp_rw [gapCK_trace] at this
    exact this
  have hsum2 : Summable fun a => (ρ : ℝ) ^ gapDeg a * (C * W a ^ 2) :=
    (hsW.mul_left C).congr fun a => by simp only [W]; ring
  have hFn : Summable fun a => ∫ x, ‖F a x‖ ∂letterTorusHaar d := by
    refine Summable.of_nonneg_of_le (fun a => integral_nonneg fun _ => norm_nonneg _)
      (fun a => ?_) hsum2
    rw [show (fun x => ‖F a x‖) = F a from funext fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFnn a x)]]
    exact hFb a
  have hFs : Summable fun a => ∫ x, F a x ∂letterTorusHaar d := hFn.congr fun a => by
    congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (hFnn a x)]
  rw [← integral_tsum_of_summable_integral_norm hFi hFn]
  calc ∑' a, ∫ x, F a x ∂letterTorusHaar d ≤ ∑' a, (ρ : ℝ) ^ gapDeg a * (C * W a ^ 2) :=
        Summable.tsum_le_tsum hFb hFs hsum2
    _ = C * ∑' a, (ρ : ℝ) ^ gapDeg a * W a ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun a => by ring

theorem gapEK_bnd (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n) :
    ∀ k n, gapEK σ θ n ∈ gapBnd (letterTorusHaar d) (gapCoord k) (gapBndK σ C k) := by
  intro k n
  rcases k with ⟨a, a', i, j, t⟩ | ρ
  · cases t
    · exact gapEK_bnd_entry σ θ hθ C hC n a a' i j Complex.im Complex.continuous_im
        Complex.abs_im_le_norm
    · exact gapEK_bnd_entry σ θ hθ C hC n a a' i j Complex.re Complex.continuous_re
        Complex.abs_re_le_norm
  · exact gapEK_bnd_delta σ θ hθ C hC n ρ

end GelfondSarnak.Spectral
