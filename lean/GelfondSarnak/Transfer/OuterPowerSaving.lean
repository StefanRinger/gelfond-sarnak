module

public import GelfondSarnak.Transfer.LocalPowerSaving
public import GelfondSarnak.Transfer.PolynomialOriginalRanges

@[expose] public section

/-! # The final outer-scale exponent retains the original carry defect -/

set_option autoImplicit false

namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters Targets Local

/-- Paper: b:sp-trans, b:sp-I, b:sp-II. A true lower inner-scale bound transfers a defect-dependent
saving to the original product scale. -/
theorem powerSaving_of_inner_lower {X Y theta c defect : ℝ}
    (hX : 0 < X) (hY : X ^ theta ≤ Y) (hc : 0 ≤ c) (hdefect : 0 ≤ defect) :
    Y ^ (-c * defect) ≤ X ^ (-(theta * c) * defect) := by
  have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX _) hY
    (show -c * defect ≤ 0 by nlinarith)
  rw [← Real.rpow_mul hX.le] at hh
  convert hh using 1 <;> congr 1 <;> ring

/-- Paper: b:sp-trans. Every fixed positive error power is absorbed uniformly for the full defect
range 0≤Gamma≤2. -/
theorem errorPower_le_defectPower {X eta delta defect : ℝ}
    (hX : 1 ≤ X) (hdelta : 0 ≤ delta) (hdefect : defect ≤ 2)
    (hbudget : 2 * delta ≤ eta) :
    X ^ (-eta) ≤ X ^ (-delta * defect) := by
  apply Real.rpow_le_rpow_of_exponent_le hX
  nlinarith

/-- Paper: b:sp-trans. The analytic saving and the unchanged original exceptional error are absorbed
with one fixed positive defect exponent. -/
theorem absorb_transfer_error {X c eta defect C E value : ℝ}
    (hX : 1 ≤ X) (hc : 0 < c) (heta : 0 < eta)
    (hdefect : 0 ≤ defect) (hdefectUpper : defect ≤ 2) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hvalue : value ≤ C * X ^ (-c * defect) + E * X ^ (-eta)) :
    value ≤ (C + E) * X ^ (-min c (eta / 2) * defect) := by
  have hdelta : 0 < min c (eta / 2) := lt_min hc (by positivity)
  have hmain : X ^ (-c * defect) ≤ X ^ (-min c (eta / 2) * defect) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    nlinarith [min_le_left c (eta / 2)]
  have herr := errorPower_le_defectPower hX hdelta.le hdefectUpper
    (show 2 * min c (eta / 2) ≤ eta by have := min_le_right c (eta / 2); linarith)
  apply hvalue.trans
  calc
    _ ≤ C * X ^ (-min c (eta / 2) * defect) + E * X ^ (-min c (eta / 2) * defect) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain hC) (mul_le_mul_of_nonneg_left herr hE)
    _ = _ := by ring

/-- A fixed finite family has a strictly positive common saving exponent, including an empty
auxiliary family. -/
def finiteStageGain {ι : Type*} [Fintype ι] (gain : ι → ℝ) : ℝ :=
  positiveMinimum (Finset.univ.toList.map gain)

/-- Paper: b:sp-rows, b:sp-trans. The stage minimum is positive before any row selection, digit
weight, or input scale. -/
theorem finiteStageGain_pos {ι : Type*} [Fintype ι] (gain : ι → ℝ)
    (hgain : ∀ i, 0 < gain i) : 0 < finiteStageGain gain := by
  apply positiveMinimum_pos
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hgain i

/-- Paper: b:sp-rows, b:sp-trans. Whichever original row stage is selected, its saving dominates the
same finite minimum. -/
theorem finiteStageGain_le {ι : Type*} [Fintype ι] (gain : ι → ℝ) (i : ι) :
    finiteStageGain gain ≤ gain i := by
  apply positiveMinimum_le
  apply List.mem_map.mpr
  exact ⟨i, by simp, rfl⟩

end
end GelfondSarnak.Transfer
