import GelfondSarnak.LocalLaws.BergmanMainC

/-!
# Assembly of Theorem `cllt:bg`

Paper, `pisot-laws.tex`, Theorem `cllt:bg`. Two short reductions:

* the sharp form of the second display (the completion proves it "with the optional
  multiplicative error taken zero") implies the literal second display
  (`bergmanSmallFreq_of_sharp`);
* the whole theorem from the sharp second display, part (iii) and part (iv)
  (`bergmanTheorem_of_parts`); these three are proved in `BergmanFinal.lean`. The constants, the
  first display, part (ii) and the last paragraph are `bergmanConstants_holds`,
  `bergmanLargeFreq_holds`, `bergmanResidue_holds`, `bergmanOrbit_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Real

/-- Paper: `cllt:bg` (i), second display: the sharp form implies the literal form
(`E₁ = 0`, `E₂ = e(−θμ_*L₀)(B_X⁻¹∑ − e(θμ_*L₀)exp(−2π²v_*L₀θ²))`). -/
theorem bergmanSmallFreq_of_sharp (h : BergmanSmallFreqSharpStatement) :
    BergmanSmallFreqStatement := by
  intro P hP hdeg hlead η ν hη hην hν
  obtain ⟨C, X₀, hC⟩ := h P hP hdeg hlead η ν hη hην hν
  refine ⟨max C 0, max X₀ 1, fun X hX primes θ hθ => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hL : 0 ≤ bgL P X := by
    unfold bgL
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_goldenRatio hX1)
  have hbound := hC X (le_trans (le_max_left _ _) hX) primes θ hθ
  set N := bgExpSum P primes X θ / (bgSampleSize primes X : ℂ)
  set G := eR (θ * bgMu * bgL P X)
  set Q : ℂ := (Real.exp (-(2 * Real.pi ^ 2 * bgVar * bgL P X * θ ^ 2)) : ℂ)
  have hG : ‖G‖ = 1 := bg_norm_eR _
  have hG0 : G ≠ 0 := by intro h0; rw [h0, norm_zero] at hG; exact zero_ne_one hG
  refine ⟨0, G⁻¹ * (N - G * Q), by
    rw [norm_zero]
    exact mul_nonneg (le_max_right _ _) (by positivity), ?_, ?_⟩
  · rw [norm_mul, norm_inv, hG, inv_one, one_mul]
    refine hbound.trans ?_
    have h1 : 0 ≤ |θ| * bgL P X ^ ν := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hL _)
    calc C * |θ| * bgL P X ^ ν = C * (|θ| * bgL P X ^ ν) := by ring
      _ ≤ max C 0 * (|θ| * bgL P X ^ ν) := mul_le_mul_of_nonneg_right (le_max_left _ _) h1
      _ = max C 0 * |θ| * bgL P X ^ ν := by ring
  · field_simp
    ring

/-- Paper: Theorem `cllt:bg` from the sharp second display, part (iii) and part (iv). -/
theorem bergmanTheorem_of_parts (hS : BergmanSmallFreqSharpStatement)
    (hL : BergmanLocalLawStatement) (hP : BergmanPrimeValuesStatement) :
    BergmanTheoremStatement :=
  ⟨bergmanConstants_holds, bergmanLargeFreq_holds, bergmanSmallFreq_of_sharp hS, hS,
    bergmanResidue_holds, hL, hP, bergmanOrbit_holds⟩

end GelfondSarnak.LocalLaws
