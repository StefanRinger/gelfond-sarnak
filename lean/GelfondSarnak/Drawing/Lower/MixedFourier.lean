module

public import GelfondSarnak.Drawing.Lower.WeightedFourier
public import GelfondSarnak.Drawing.Lower.Unweighted
public import GelfondSarnak.Drawing.Upper.Centres
public import GelfondSarnak.Fourier.TentTail

@[expose] public section

/-! Fourier estimates for the actual lower-window law in the mixed alternative. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Drawing
noncomputable section
open Classical

/-- The retained tests cover all frequencies used by the low Fejer cutoff. -/
theorem lowerDraw_frequency_bound {Q : ℕ} (hQ : 1 ≤ Q) {l : ℤ}
    (hl : |l| < ((Q ^ 4 : ℕ) : ℤ)) (power : ℕ) (hpower : 4 ≤ power) :
    |l| ≤ (Q : ℤ) ^ power := by
  have hQone : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  exact (by simpa only [Nat.cast_pow] using hl : |l| < (Q : ℤ) ^ 4).le.trans
    (pow_le_pow_right₀ hQone hpower)

/-- Paper: b:sp-lowerdraw.
Only the paper's mixed frequencies and retained one-slope tests are used.
The weight is the actual tent, and its coefficient tail is fully proved. -/
theorem lowerDraw_mixed_fourier {Q W : ℕ} [NeZero W]
    (hQ : 1 ≤ Q) {A v v₀ ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (u : UnitAddCircle)
    (retained : SlopeNonresonance Q A v₀ 30)
    (mixed : MixedSlopeNonresonance Q A v v₀)
    (hw : ∀ p : Fin W, 0 ≤ singleTentWeight ρ v u p)
    (hpos : 0 < ∑ p : Fin W, singleTentWeight ρ v u p)
    (hmean : ρ ≤ weightMean (B := W) (singleTentWeight ρ v u))
    (l : ℤ) (hl : l ≠ 0) (hlQ : |l| < ((Q ^ 4 : ℕ) : ℤ)) :
    ‖(normalizedLaw (singleTentWeight ρ v u) hw hpos).complex
        (fun p => fourier l (slopeSample v₀ p))‖ ≤
      ρ⁻¹ * (1 / (2 * (W : ℝ) * (Q : ℝ) ^ (-A)) + 2 / (ρ * (Q : ℝ) ^ 8)) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hδ : 0 < (Q : ℝ) ^ (-A) := Real.rpow_pos_of_pos hQpos _
  have hlpos : 1 ≤ |l| := by have := abs_pos.mpr hl; omega
  apply normalized_fourier_from_approximation v v₀ u l
    (singleTentWeight ρ v u) hw hpos
    (Finset.Icc (-((Q ^ 8 : ℕ) : ℤ)) ((Q ^ 8 : ℕ) : ℤ))
    (fun k => (Fourier.tentCoefficient ρ k : ℂ))
    (1 / (2 * (W : ℝ) * (Q : ℝ) ^ (-A))) (2 / (ρ * (Q : ℝ) ^ 8)) ρ
    (by positivity) (by positivity) hρ hmean
  · simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Fourier.tentCoefficient_nonneg hρ _)] using
      Fourier.sum_tentCoefficient_le_one hρ hρhalf
        (Finset.Icc (-((Q ^ 8 : ℕ) : ℤ)) ((Q ^ 8 : ℕ) : ℤ))
  · intro p
    simpa only [singleTentWeight, slopeSample, Fourier.tentPolynomial, Nat.cast_pow] using
      Fourier.norm_circleTent_sub_polynomial hρ hρhalf (Q ^ 8)
        (one_le_pow₀ hQ) (slopeSample v p - u)
  · intro k hk
    apply uniform_character_bound hδ
    by_cases hkzero : k = 0
    · subst k
      simpa only [Int.cast_zero, zero_mul, zero_add] using
        retained l hlpos (lowerDraw_frequency_bound hQ hlQ 30 (by decide))
    · apply mixed k l
      · have := abs_pos.mpr hkzero; omega
      · have hk' := Finset.mem_Icc.mp hk
        rw [abs_le]
        simpa only [Nat.cast_pow] using hk'
      · exact hlpos
      · exact lowerDraw_frequency_bound hQ hlQ 8 (by decide)

end
end GelfondSarnak.Drawing
