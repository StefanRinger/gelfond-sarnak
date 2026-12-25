import GelfondSarnak.SpectralGap.GapWord
import GelfondSarnak.SpectralGap.GapMulti
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Taylor families of the Fourier products

Paper: e:gram. For a velocity `vel i r α` attached to every position `r` of `σ^n(i)`, the
Taylor coefficients of `z ↦ Σ_r χ_{k_r}(z) exp(2πi Σ_α vel_{irα} ζ_α)` are explicit finite
character sums. They satisfy the multivariable exponential expansion, coincide with `B_n` at
real translates whenever the velocities are the eigenvector pairings of the translation, and
obey the exact Parseval identity because distinct positions have distinct frequencies.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {d : ℕ}

/-- The squared Frobenius norm. -/
def gapF2 (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem gapF2_nonneg (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ gapF2 M := by
  unfold gapF2; positivity

theorem frobeniusNorm_eq_sqrt_gapF2 (M : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm M = Real.sqrt (gapF2 M) := rfl

/-- Orthogonality of the torus characters. -/
theorem gap_integral_char_mul_conj (k l : Fin d → ℕ) :
    (∫ z, gapChar k z * conj (gapChar l z) ∂letterTorusHaar d) = if k = l then 1 else 0 := by
  have h : ∀ z : Fin d → FrequencyCircle, gapChar k z * conj (gapChar l z) =
      ∏ a, fourier ((k a : ℤ) - l a) (z a) := by
    intro z
    simp only [gapChar, map_prod, ← Finset.prod_mul_distrib]
    congr 1; ext a
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
  simp_rw [h]
  change (∫ z, ∏ a : Fin d, fourier ((k a : ℤ) - l a) (z a)
    ∂Measure.pi (fun _ : Fin d => circleHaar)) = _
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_circleHaar, sub_eq_zero, Nat.cast_inj]
  by_cases hkl : k = l
  · simp [hkl]
  · rw [if_neg hkl]
    obtain ⟨a, ha⟩ : ∃ a, k a ≠ l a := by
      by_contra h'; push Not at h'; exact hkl (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- Parseval for character sums with distinct frequencies. -/
theorem gap_integral_norm_sq_charSum {T : Type*} (s : Finset T) (k : T → Fin d → ℕ)
    (hk : Set.InjOn k s) (c : T → ℂ) :
    (∫ z, ‖∑ t ∈ s, c t * gapChar (k t) z‖ ^ 2 ∂letterTorusHaar d) = ∑ t ∈ s, ‖c t‖ ^ 2 := by
  have hcont : ∀ t, Continuous (gapChar (k t)) := fun t => continuous_gapChar _
  have hsq : ∀ z, (‖∑ t ∈ s, c t * gapChar (k t) z‖ ^ 2 : ℝ) =
      (∑ t ∈ s, ∑ t' ∈ s, c t * conj (c t') * (gapChar (k t) z * conj (gapChar (k t') z))).re := by
    intro z
    rw [show (‖∑ t ∈ s, c t * gapChar (k t) z‖ ^ 2 : ℝ) =
        ((∑ t ∈ s, c t * gapChar (k t) z) * conj (∑ t ∈ s, c t * gapChar (k t) z)).re by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
    rw [map_sum, Finset.sum_mul_sum]
    simp only [map_mul]
    congr 1; apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro t' _
    ring
  simp_rw [hsq]
  have hint : ∀ t t', Integrable (fun z => c t * conj (c t') *
      (gapChar (k t) z * conj (gapChar (k t') z))) (letterTorusHaar d) := fun t t' =>
    (continuous_const.mul ((hcont t).mul (Complex.continuous_conj.comp (hcont t'))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := integral_re (𝕜 := ℂ) (integrable_finset_sum s fun t _ =>
    integrable_finset_sum s fun t' _ => hint t t')
  simp only [RCLike.re_to_complex] at hre
  rw [hre]
  rw [integral_finset_sum _ fun t _ => integrable_finset_sum _ fun t' _ => hint t t']
  simp_rw [integral_finset_sum _ fun t' _ => hint _ t', integral_const_mul,
    gap_integral_char_mul_conj]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro t ht
  rw [Finset.sum_eq_single t]
  · simp [Complex.mul_conj', ← Complex.ofReal_pow]
  · intro t' ht' hne
    have : k t ≠ k t' := fun h => hne (hk ht' ht h.symm)
    simp [this]
  · intro h; exact absurd ht h

section Family

variable (σ : Substitution (Fin d)) (n : ℕ) {ι : Type} [Fintype ι]

/-- The word `σ^n(i)`. -/
abbrev gapW (i : Fin d) : List (Fin d) := iterateSubstitution σ n i

/-- The Taylor coefficient matrices of a velocity family. -/
def gapTay (vel : Fin d → ℕ → ι → ℂ) (b : ι → ℕ) (z : Fin d → FrequencyCircle) :
    Matrix (Fin d) (Fin d) ℂ := fun i j =>
  ∑ r ∈ Finset.range (gapW σ n i).length,
    if (gapW σ n i)[r]? = some j then
      gapChar (gapPre (gapW σ n i) r) z *
        gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α) b
    else 0

/-- The exponential-sum matrix of a velocity family. -/
def gapTaySum (vel : Fin d → ℕ → ι → ℂ) (z : Fin d → FrequencyCircle) (ζ : ι → ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j =>
  ∑ r ∈ Finset.range (gapW σ n i).length,
    if (gapW σ n i)[r]? = some j then
      gapChar (gapPre (gapW σ n i) r) z *
        Complex.exp (2 * Real.pi * Complex.I * ∑ α, vel i r α * ζ α)
    else 0

variable {σ n}

/-- The multivariable exponential expansion of the family. -/
theorem gapTay_hasSum (vel : Fin d → ℕ → ι → ℂ) (z : Fin d → FrequencyCircle) (ζ : ι → ℂ)
    (i j : Fin d) :
    HasSum (fun b => gapMono ζ b * gapTay σ n vel b z i j) (gapTaySum σ n vel z ζ i j) := by
  simp only [gapTay, gapTaySum, Finset.mul_sum]
  apply hasSum_sum
  intro r _
  split_ifs
  · have h := gap_hasSum_expCoef (fun α => 2 * Real.pi * Complex.I * vel i r α * ζ α)
    have h2 := h.mul_left (gapChar (gapPre (gapW σ n i) r) z)
    convert h2 using 1
    · funext b
      have e := gapExpCoef_mul_mono (fun α => 2 * Real.pi * Complex.I * vel i r α) ζ b
      rw [← e]; ring
    · congr 2; apply Finset.sum_congr rfl; intro α _; ring
  · simp

theorem gapTay_summable_norm (vel : Fin d → ℕ → ι → ℂ) (z : Fin d → FrequencyCircle)
    (ζ : ι → ℂ) (i j : Fin d) :
    Summable (fun b => ‖gapMono ζ b * gapTay σ n vel b z i j‖) := by
  have : ∀ b, ‖gapMono ζ b * gapTay σ n vel b z i j‖ ≤
      ∑ r ∈ Finset.range (gapW σ n i).length,
        ‖gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α * ζ α) b‖ := by
    intro b
    rw [gapTay, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    split_ifs
    · have e := gapExpCoef_mul_mono (fun α => 2 * Real.pi * Complex.I * vel i r α) ζ b
      rw [← e, norm_mul, norm_mul, norm_mul, norm_gapChar]
      apply le_of_eq; ring
    · simp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) this
    (summable_sum fun r _ => gap_summable_norm_expCoef _)

/-- At a real translate whose pairings are given by the velocities, the exponential sum is the
Fourier product. -/
theorem gapTaySum_eq_product (vel : Fin d → ℕ → ι → ℂ) (z : Fin d → FrequencyCircle)
    (ζ : ι → ℂ) (v : Fin d → ℝ)
    (hv : ∀ i r, r < (gapW σ n i).length →
      ∑ a, (gapPre (gapW σ n i) r a : ℂ) * (v a : ℂ) = ∑ α, vel i r α * ζ α) :
    additiveFourierProduct σ n (z + gapPi v) = gapTaySum σ n vel z ζ := by
  ext i j
  simp only [additiveFourierProduct, fourierMatrix, gap_wordFourier_eq, gapTaySum]
  apply Finset.sum_congr rfl
  intro r hr
  split_ifs
  · rw [gapChar_add_pi, hv i r (Finset.mem_range.1 hr)]
  · rfl

/-- The squared Frobenius norm of a coefficient matrix splits over positions. -/
theorem gap_integral_gapF2_gapTay (vel : Fin d → ℕ → ι → ℂ) (b : ι → ℕ) :
    (∫ z, gapF2 (gapTay σ n vel b z) ∂letterTorusHaar d) =
      ∑ i, ∑ r ∈ Finset.range (gapW σ n i).length,
        ‖gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α) b‖ ^ 2 := by
  classical
  have hentry : ∀ i j, (∫ z, ‖gapTay σ n vel b z i j‖ ^ 2 ∂letterTorusHaar d) =
      ∑ r ∈ (Finset.range (gapW σ n i).length).filter (fun r => (gapW σ n i)[r]? = some j),
        ‖gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α) b‖ ^ 2 := by
    intro i j
    have : ∀ z, gapTay σ n vel b z i j =
        ∑ r ∈ (Finset.range (gapW σ n i).length).filter (fun r => (gapW σ n i)[r]? = some j),
          gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α) b *
            gapChar (gapPre (gapW σ n i) r) z := by
      intro z
      rw [gapTay, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
    simp_rw [this]
    apply gap_integral_norm_sq_charSum
    exact (gapPre_injOn (gapW σ n i)).mono (by
      intro r hr
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr
      simp only [Finset.coe_range, Set.mem_Iio]; omega)
  have hint : ∀ i j, Integrable (fun z => ‖gapTay σ n vel b z i j‖ ^ 2) (letterTorusHaar d) := by
    intro i j
    have hc : Continuous fun z => gapTay σ n vel b z i j := by
      simp only [gapTay]
      exact continuous_finset_sum _ fun r _ => by
        split_ifs
        · exact (continuous_gapChar _).mul continuous_const
        · exact continuous_const
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [gapF2]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint i j]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum _ fun j _ => hint i j]
  simp_rw [hentry, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r hr
  have hlt := Finset.mem_range.1 hr
  simp_rw [List.getElem?_eq_getElem hlt, Option.some.injEq]
  rw [Finset.sum_ite_eq]
  simp

end Family

end GelfondSarnak.Spectral
