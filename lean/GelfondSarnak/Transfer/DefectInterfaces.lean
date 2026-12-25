import GelfondSarnak.Transfer.BilinearExceptions
import GelfondSarnak.Transfer.OuterPowerSaving

/-! # The original defect saving supplies the exact arithmetic interfaces -/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
noncomputable section
open Classical Arithmetic

/-- Paper: b:sp-II. The Cauchy--Schwarz root halves the exponent of the original defect, with no
change of the underlying defect. -/
theorem defectSaving_sq {X gain defect : ℝ} (hX : 0 ≤ X) :
    (X ^ (-(gain / 2) * defect)) ^ (2 : ℕ) = X ^ (-gain * defect) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  congr 1
  push_cast
  ring

/-- Paper: b:sp-I, a:weight-transfer. The original complete product sums, including their original
error, give exactly the Type-I interface after one uniform defect-error absorption. -/
theorem typeIEstimate_of_original_defect_sums {X U c eta defect Cmain Cerror : ℝ}
    (f : ℕ → ℂ) (hX : 1 ≤ X) (hc : 0 < c) (heta : 0 < eta)
    (hdefect : 0 ≤ defect) (hdefectUpper : defect ≤ 2)
    (hCmain : 0 ≤ Cmain) (hCerror : 0 ≤ Cerror)
    (hsums : ∀ (interval : SummationInterval X) (m : ℕ),
      1 ≤ m → (m : ℝ) ≤ U ^ 2 →
        ‖typeISum f interval m‖ ≤ Cmain * (X / (m : ℝ)) * X ^ (-c * defect) +
          Cerror * (X / (m : ℝ)) * X ^ (-eta)) :
    TypeIEstimate X U (X ^ (-min c (eta / 2) * defect)) (Cmain + Cerror) f := by
  intro interval m hm hmUpper
  have hscale : 0 ≤ X / (m : ℝ) := div_nonneg (zero_le_one.trans hX) (Nat.cast_nonneg _)
  have hh := absorb_transfer_error hX hc heta hdefect hdefectUpper
    (mul_nonneg hCmain hscale) (mul_nonneg hCerror hscale) (hsums interval m hm hmUpper)
  convert hh using 1 <;> ring

/-- Paper: b:sp-II, a:l2-bilinear. Actual good-pair sums and the actual exceptional-pair density
give the exact Type-II norm, with a fixed positive saving and the same original carry defect. -/
theorem typeIIEstimate_of_original_defect_pairs {X U c eta defect Cmain Cerror Cbad : ℝ}
    (f : ℕ → ℂ) (hX : 1 ≤ X) (hc : 0 < c) (heta : 0 < eta)
    (hdefect : 0 ≤ defect) (hdefectUpper : defect ≤ 2)
    (hCmain : 0 ≤ Cmain) (hCerror : 0 ≤ Cerror) (hCbad : 0 ≤ Cbad)
    (hf : ∀ n, ‖f n‖ ≤ 1)
    (hpairs : ∀ (interval : SummationInterval X) (M Y : ℕ),
      1 ≤ M → 1 ≤ Y → U / 2 < (M : ℝ) → U / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ (M : ℝ) ^ 2 * (Cbad * X ^ (-eta)) ∧
        ∀ first ∈ Finset.Ico M (2 * M), ∀ second ∈ Finset.Ico M (2 * M),
          (first, second) ∉ bad → ∀ inner : SummationInterval (Y : ℝ),
          ‖∑ n ∈ inner.indices, f (first * n) * conj (f (second * n))‖ ≤
            Cmain * Y * X ^ (-c * defect) + Cerror * Y * X ^ (-eta)) :
    TypeIIEstimate X U (X ^ (-(min c (eta / 2) / 2) * defect))
      ((Cmain + Cerror) + Cbad) f := by
  have hXnonneg : 0 ≤ X := zero_le_one.trans hX
  have hdelta : 0 < min c (eta / 2) := lt_min hc (by positivity)
  apply typeIIEstimate_of_original_pair_bounds f (Real.rpow_nonneg hXnonneg _)
    (add_nonneg hCmain hCerror) hCbad hf
  intro interval M Y hM hY hMU hYU hXY hYX
  obtain ⟨bad, hbad, hgood⟩ := hpairs interval M Y hM hY hMU hYU hXY hYX
  refine ⟨bad, ?_, ?_⟩
  · rw [defectSaving_sq hXnonneg]
    apply hbad.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hCbad
    exact errorPower_le_defectPower hX hdelta.le hdefectUpper
      (by have := min_le_right c (eta / 2); linarith)
  · intro first hfirst second hsecond hnot inner
    rw [defectSaving_sq hXnonneg]
    have hh := absorb_transfer_error hX hc heta hdefect hdefectUpper
      (mul_nonneg hCmain (Nat.cast_nonneg Y)) (mul_nonneg hCerror (Nat.cast_nonneg Y))
      (hgood first hfirst second hsecond hnot inner)
    convert hh using 1 <;> ring

end
end GelfondSarnak.Transfer
