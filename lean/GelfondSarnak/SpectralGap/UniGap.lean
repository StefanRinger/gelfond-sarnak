import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.Spectral.FourierParseval

/-!
# The finite gap on one letter

Paper: e:finite-gap for `d = 1`. Here `B_1(z) = Σ_{j<m} e(jz)` with `m = θ ≥ 2`, and the
strict Cauchy–Schwarz inequality `∫ |B_1| < (∫ |B_1|²)^{1/2} = √m` holds because `|B_1|` is
continuous and not constant (`|B_1(0)| = m ≠ √m`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory

theorem uni_continuous_frobenius {d : ℕ} (σ : Substitution (Fin d)) (n : ℕ) :
    Continuous fun z : Fin d → FrequencyCircle => frobeniusNorm (additiveFourierProduct σ n z) := by
  unfold frobeniusNorm additiveFourierProduct fourierMatrix
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact ((continuous_wordFourier (fun (z : Fin d → FrequencyCircle) a => fourier 1 (z a))
    (fun a => (fourier 1).continuous.comp (continuous_apply a))
    (iterateSubstitution σ n i) j).norm.pow 2)

theorem uni_wordFourier_one {d : ℕ} (w : List (Fin d)) (j : Fin d) :
    wordFourier (fun _ : Fin d => (1 : ℂ)) w j = (w.count j : ℂ) := by
  induction w with
  | nil => simp [wordFourier]
  | cons a w ih =>
      simp only [wordFourier, ih, one_mul, List.count_cons]
      split_ifs <;> simp_all [beq_iff_eq] <;> ring

/-- Paper: e:finite-gap, one letter. -/
theorem finiteGap_one_letter (σ : Substitution (Fin 1)) (θ : ℝ)
    (hθ : IsPositivePerronValue σ θ) : FiniteGap σ θ := by
  obtain ⟨hθ1, v, hv, hMv⟩ := hθ
  set m : ℕ := (σ 0).length with hm
  have hcount : (σ 0).count 0 = m := by
    rw [hm, List.count_eq_length]
    intro a _
    simp [Fin.fin_one_eq_zero a]
  have hθm : θ = m := by
    have h := congrFun hMv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, incidenceMatrix, hcount,
      Pi.smul_apply, smul_eq_mul] at h
    exact (mul_right_cancel₀ (hv 0).ne' h).symm
  refine ⟨1, le_rfl, ?_⟩
  set f : (Fin 1 → FrequencyCircle) → ℝ := fun z => frobeniusNorm (additiveFourierProduct σ 1 z)
  have hfc : Continuous f := uni_continuous_frobenius σ 1
  have hf0 : ∀ z, 0 ≤ f z := fun z => Real.sqrt_nonneg _
  haveI : IsProbabilityMeasure (letterTorusHaar 1) := by
    unfold letterTorusHaar circleHaar; infer_instance
  haveI : Measure.IsAddHaarMeasure (letterTorusHaar 1) := by
    unfold letterTorusHaar circleHaar; infer_instance
  have hint : Integrable f (letterTorusHaar 1) :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun z => f z ^ 2) (letterTorusHaar 1) :=
    (hfc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : (∫ z, f z ^ 2 ∂letterTorusHaar 1) = m := by
    simp only [f]
    rw [integral_additiveFourierProduct_frobenius_sq, iterateSubstitution_one]
    simp [hm]
  have hval0 : f 0 = m := by
    simp only [f, frobeniusNorm, additiveFourierProduct, fourierMatrix, Fin.sum_univ_one]
    have : (fun i : Fin 1 => fourier 1 ((0 : Fin 1 → FrequencyCircle) i)) = fun _ => (1 : ℂ) := by
      funext i; simp
    rw [this, iterateSubstitution_one, uni_wordFourier_one, hcount]
    simp
  have hθm' : (θ ^ (((1 : ℕ) : ℝ) / 2)) = Real.sqrt m := by
    rw [hθm, Nat.cast_one, Real.sqrt_eq_rpow]
  rw [hθm']
  by_contra hge
  push Not at hge
  set c : ℝ := ∫ z, f z ∂letterTorusHaar 1 with hc
  have hvar : (∫ z, (f z - c) ^ 2 ∂letterTorusHaar 1) = m - c ^ 2 := by
    have : (fun z => (f z - c) ^ 2) = fun z => f z ^ 2 - 2 * c * f z + c ^ 2 := by
      funext z; ring
    rw [this, integral_add (f := fun z => f z ^ 2 - 2 * c * f z) (g := fun _ => c ^ 2)
      (hint2.sub (hint.const_mul _)) (integrable_const _),
      integral_sub (f := fun z => f z ^ 2) (g := fun z => 2 * c * f z) hint2 (hint.const_mul _),
      integral_const_mul, hsq, integral_const]
    simp [← hc]; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc2 : c ^ 2 = m := by
    have h1 : 0 ≤ m - c ^ 2 := hvar ▸ integral_nonneg fun z => sq_nonneg _
    have h2 : (m : ℝ) ≤ c ^ 2 := by
      have := Real.sq_sqrt hm0
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith
  have hfc0 : f 0 = c := by
    by_contra hne
    have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := letterTorusHaar 1) (x := 0) ((hfc.sub continuous_const).pow 2)
      (HasCompactSupport.of_compactSpace _) (fun z => sq_nonneg _)
      (pow_ne_zero 2 (sub_ne_zero.2 hne))
    simp only [Pi.pow_apply, Pi.sub_apply] at hpos
    rw [hvar] at hpos
    linarith
  rw [hval0] at hfc0
  have hmm : (m : ℝ) ^ 2 = m := by
    calc (m : ℝ) ^ 2 = c ^ 2 := by rw [hfc0]
      _ = (m : ℝ) := hc2
  have : (m : ℝ) ≤ 1 := by
    rcases eq_or_ne (m : ℝ) 0 with h | h
    · rw [h]; norm_num
    · have := mul_right_cancel₀ h (show (m : ℝ) * m = 1 * m by rw [← sq, hmm, one_mul])
      linarith
  linarith

end GelfondSarnak.Spectral
