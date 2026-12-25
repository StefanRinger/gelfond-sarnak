import GelfondSarnak.Power.OriginalRowScales
import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Power.AmplitudeMaximum

/-! # The actual one-group Type-I power row amplitudes

There is one original h=0 row in every positive Taylor column. Its
frequency cannot cancel with another h in that column. The actual finite
coefficient family and its actual maximum are constructed explicitly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. The actual one-group coefficient in the
positive Taylor column j=index+1, before any upper or lower estimate. -/
def typeIPowerRowAmplitude {s : ℕ} (c scale modulus Y multiplier : ℝ)
    (frequency : Fin s → ℤ) (index : Fin s) : ℝ :=
  originalPowerRowAmplitude c scale modulus Y multiplier 0 (index.val + 1) (frequency index)

/-- Paper: b:sp-powerscales. With h=0 each original positive column
contains exactly its own frequency, with the original multiplier. -/
theorem typeIPowerRowAmplitude_eq_column {s : ℕ}
    (c scale modulus Y multiplier : ℝ) (frequency : Fin s → ℤ) (index : Fin s) :
    originalPowerColumnAmplitude s c scale modulus Y (fun _ : Fin s => multiplier)
      (fun _ => 0) (fun row => row.val + 1) frequency index =
        typeIPowerRowAmplitude c scale modulus Y multiplier frequency index := by
  unfold originalPowerColumnAmplitude
  rw [Finset.sum_eq_single index]
  · simp only [Nat.zero_add, if_pos rfl]
    rfl
  · intro row _ hne
    have hindex : 0 + (row.val + 1) ≠ index.val + 1 := by
      intro heq
      apply hne
      exact Fin.ext (by omega)
    rw [if_neg hindex]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Paper: b:sp-powerscales. The literal Type-I column coefficient
contains exactly the expected generalized binomial coefficient. -/
theorem typeIPowerRowAmplitude_formula {s : ℕ} (c scale modulus Y multiplier : ℝ)
    (frequency : Fin s → ℤ) (index : Fin s) :
    typeIPowerRowAmplitude c scale modulus Y multiplier frequency index =
      (frequency index : ℝ) * scale * powerBinomial c (index.val + 1) *
        multiplier ^ c * Y ^ (c - (index.val + 1 : ℕ)) / modulus := by
  have hzero : powerBinomial c 0 = 1 := by simp [powerBinomial, fallingCoefficient]
  simp only [typeIPowerRowAmplitude, originalPowerRowAmplitude, Nat.cast_zero,
    sub_zero, Nat.zero_add, hzero, mul_one]

/-- Paper: b:sp-adm. The actual Type-I original row test equals its
true finite-power phase, with the complete original positive row family. -/
theorem typeIPowerRows_eq_scaledFinitePowerJet {s : ℕ}
    (c scale modulus multiplier : ℝ) (frequency : Fin s → ℤ)
    {Y x : ℝ} (hY : 0 < Y) (hx : 0 ≤ x) :
    (∑ index : Fin s, (frequency index : ℝ) *
      originalPowerTaylorRow c scale modulus multiplier 0 (index.val + 1) x) =
      scaledFinitePowerJet c
        (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) Y 0 x := by
  have hidentity := originalPowerRows_eq_scaledFinitePowerJet s c scale modulus
    (fun _ : Fin s => multiplier) (fun _ => 0) (fun row => row.val + 1) frequency
    (fun row => by omega) (fun row => by have := row.isLt; omega) hY hx
  have hcolumns : originalPowerColumnAmplitude s c scale modulus Y
      (fun _ : Fin s => multiplier) (fun _ => 0) (fun row => row.val + 1) frequency =
        typeIPowerRowAmplitude c scale modulus Y multiplier frequency := by
    funext index
    exact typeIPowerRowAmplitude_eq_column c scale modulus Y multiplier frequency index
  simpa only [hcolumns] using hidentity

/-- Paper: b:sp-powerscales. A nonzero original Type-I frequency
has a nonzero actual coefficient: all fixed binomials and positive powers
are nonzero, and no other column can cancel it. -/
theorem typeIPowerRowAmplitude_ne_zero {s : ℕ} {c scale modulus Y multiplier : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0)
    (hmodulus : modulus ≠ 0) (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (frequency : Fin s → ℤ) (index : Fin s) (hfrequency : frequency index ≠ 0) :
    typeIPowerRowAmplitude c scale modulus Y multiplier frequency index ≠ 0 := by
  rw [typeIPowerRowAmplitude_formula]
  exact div_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by exact_mod_cast hfrequency) hscale)
          (powerBinomial_ne_zero hc (index.val + 1)))
        (Real.rpow_pos_of_pos hmultiplier c).ne')
      (Real.rpow_pos_of_pos hY _).ne') hmodulus

/-- Paper: b:sp-adm. A genuinely nonzero original Type-I row test
produces a genuinely nonzero coefficient family. -/
theorem typeIPowerRowAmplitudes_ne_zero {s : ℕ} {c scale modulus Y multiplier : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0)
    (hmodulus : modulus ≠ 0) (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (frequency : Fin s → ℤ) (hfrequency : frequency ≠ 0) :
    typeIPowerRowAmplitude c scale modulus Y multiplier frequency ≠ 0 := by
  intro hzero
  apply hfrequency
  funext index
  by_contra hindex
  exact typeIPowerRowAmplitude_ne_zero hc hscale hmodulus hY hmultiplier frequency index hindex
    (congrFun hzero index)

/-- Paper: b:sp-analytic, b:sp-adm. The actual maximum of a nonzero Type-I original row
combination is positive. -/
theorem typeIPowerAmplitude_pos {s : ℕ} (hs : 0 < s)
    {c scale modulus Y multiplier : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0)
    (hmodulus : modulus ≠ 0) (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (frequency : Fin s → ℤ) (hfrequency : frequency ≠ 0) :
    0 < finitePowerAmplitude hs
      (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) :=
  finitePowerAmplitude_pos hs _
    (typeIPowerRowAmplitudes_ne_zero hc hscale hmodulus hY hmultiplier frequency hfrequency)

end GelfondSarnak.PowerTransfer
