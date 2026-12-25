import GelfondSarnak.Power.FinitePowerCombination

/-! # The actual maximum of the original finite power coefficients

The analytic amplitude is selected from the actual supplied coefficient
family. Its lower and upper properties are derived from that maximum;
there is no additional witness or size estimate in the definition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical

namespace GelfondSarnak.PowerTransfer

/-- The nonempty finite set of actual absolute coefficient values. -/
theorem finitePowerCoefficientValues_nonempty {s : ℕ} (hs : 0 < s)
    (amplitude : Fin s → ℝ) :
    ((Finset.univ : Finset (Fin s)).image (fun index => |amplitude index|)).Nonempty := by
  exact ⟨|amplitude ⟨0, hs⟩|,
    Finset.mem_image.mpr ⟨⟨0, hs⟩, Finset.mem_univ _, rfl⟩⟩

/-- Paper: b:sp-analytic. The actual maximum W=max_i |a_i|. -/
def finitePowerAmplitude {s : ℕ} (hs : 0 < s) (amplitude : Fin s → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin s)).image (fun index => |amplitude index|)).max'
    (finitePowerCoefficientValues_nonempty hs amplitude)

/-- Paper: b:sp-analytic. Every true coefficient is bounded by the
actual chosen amplitude. -/
theorem abs_le_finitePowerAmplitude {s : ℕ} (hs : 0 < s)
    (amplitude : Fin s → ℝ) (index : Fin s) :
    |amplitude index| ≤ finitePowerAmplitude hs amplitude := by
  dsimp only [finitePowerAmplitude]
  exact Finset.le_max' ((Finset.univ : Finset (Fin s)).image (fun index => |amplitude index|)) _
    (Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩)

/-- Paper: b:sp-analytic. The maximum is attained by an actual
original coefficient, including the all-zero family. -/
theorem finitePowerAmplitude_attained {s : ℕ} (hs : 0 < s)
    (amplitude : Fin s → ℝ) :
    ∃ index, |amplitude index| = finitePowerAmplitude hs amplitude := by
  obtain ⟨index, _hindex, heq⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((Finset.univ : Finset (Fin s)).image (fun index => |amplitude index|))
      (finitePowerCoefficientValues_nonempty hs amplitude))
  exact ⟨index, heq⟩

/-- Paper: b:sp-analytic. The actual amplitude is nonnegative. -/
theorem finitePowerAmplitude_nonneg {s : ℕ} (hs : 0 < s)
    (amplitude : Fin s → ℝ) : 0 ≤ finitePowerAmplitude hs amplitude := by
  obtain ⟨index, hindex⟩ := finitePowerAmplitude_attained hs amplitude
  rw [← hindex]
  exact abs_nonneg _

/-- Paper: b:sp-analytic. A genuine nonzero coefficient family has
a strictly positive actual amplitude. -/
theorem finitePowerAmplitude_pos {s : ℕ} (hs : 0 < s)
    (amplitude : Fin s → ℝ) (hne : amplitude ≠ 0) :
    0 < finitePowerAmplitude hs amplitude := by
  by_contra h
  apply hne
  funext index
  have hzero : |amplitude index| = 0 := le_antisymm
    ((abs_le_finitePowerAmplitude hs amplitude index).trans (le_of_not_gt h)) (abs_nonneg _)
  exact abs_eq_zero.mp hzero

/-- Paper: b:sp-analytic. A coefficientwise original upper bound
also bounds the actual maximum, without selecting another amplitude. -/
theorem finitePowerAmplitude_le {s : ℕ} (hs : 0 < s)
    (amplitude : Fin s → ℝ) {bound : ℝ} (hbound : ∀ index, |amplitude index| ≤ bound) :
    finitePowerAmplitude hs amplitude ≤ bound := by
  obtain ⟨index, hindex⟩ := finitePowerAmplitude_attained hs amplitude
  rw [← hindex]
  exact hbound index

end GelfondSarnak.PowerTransfer
