import GelfondSarnak.Power.ScaledFinitePowerCombination
import GelfondSarnak.Power.Taylor

/-! # The exact original power rows and their actual column combinations

The rows are the genuine Taylor coefficients divided by the original
common modulus. Grouping uses the actual column `h+j`; no padding row or
new position is inserted. The normalized coefficient of every column is
computed explicitly before any analytic bound is invoked.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. The original Taylor row C_(i,h,j)(x)/M'. -/
def originalPowerTaylorRow (c scale modulus multiplier : ℝ) (h j : ℕ) (x : ℝ) : ℝ :=
  scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) j *
    multiplier ^ (c - (h : ℝ)) * x ^ (c - (h : ℝ) - (j : ℝ)) / modulus

/-- Paper: b:sp-powerscales. The actual normalized coefficient of one
original row at the original scale Y, including its actual frequency. -/
def originalPowerRowAmplitude (c scale modulus Y multiplier : ℝ)
    (h j : ℕ) (frequency : ℤ) : ℝ :=
  (frequency : ℝ) * scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) j *
    multiplier ^ (c - (h : ℝ)) * Y ^ (c - ((h + j : ℕ) : ℝ)) / modulus

/-- Paper: b:sp-powerscales. The exact h+j column coefficient sums
only rows which actually occupy this column, with their original labels. -/
def originalPowerColumnAmplitude {κ : Type*} [Fintype κ] (r : ℕ)
    (c scale modulus Y : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (frequency : κ → ℤ) (column : Fin r) : ℝ :=
  ∑ row : κ, if h row + j row = column.val + 1 then
    originalPowerRowAmplitude c scale modulus Y (multiplier row)
      (h row) (j row) (frequency row) else 0

/-- Paper: b:sp-powerscales. Positive original scaling identifies
the normalized real power exactly, for every real exponent. -/
theorem original_power_scaling {Y x : ℝ} (hY : 0 < Y) (hx : 0 ≤ x) (exponent : ℝ) :
    Y ^ exponent * (x / Y) ^ exponent = x ^ exponent := by
  rw [← Real.mul_rpow hY.le (div_nonneg hx hY.le)]
  congr 1
  field_simp [hY.ne']
  <;> ring

/-- Paper: b:sp-powerscales. Each real original row is exactly its
normalized coefficient times its true power of x/Y, with no error term
and no change to the common modulus or frequency. -/
theorem originalPowerTaylorRow_normalized (c scale modulus multiplier : ℝ)
    (h j : ℕ) (frequency : ℤ) {Y x : ℝ} (hY : 0 < Y) (hx : 0 ≤ x) :
    (frequency : ℝ) * originalPowerTaylorRow c scale modulus multiplier h j x =
      originalPowerRowAmplitude c scale modulus Y multiplier h j frequency *
        (x / Y) ^ (c - ((h + j : ℕ) : ℝ)) := by
  have hexponent : c - (h : ℝ) - (j : ℝ) = c - ((h + j : ℕ) : ℝ) := by
    push_cast
    ring
  have hpower := original_power_scaling hY hx (c - ((h + j : ℕ) : ℝ))
  unfold originalPowerTaylorRow originalPowerRowAmplitude
  rw [hexponent]
  calc
    _ = ((frequency : ℝ) * scale * powerBinomial c h *
        powerBinomial (c - (h : ℝ)) j * multiplier ^ (c - (h : ℝ))) *
          x ^ (c - ((h + j : ℕ) : ℝ)) / modulus := by ring
    _ = ((frequency : ℝ) * scale * powerBinomial c h *
        powerBinomial (c - (h : ℝ)) j * multiplier ^ (c - (h : ℝ))) *
          (Y ^ (c - ((h + j : ℕ) : ℝ)) *
            (x / Y) ^ (c - ((h + j : ℕ) : ℝ))) / modulus := by rw [hpower]
    _ = _ := by ring

/-- Paper: b:sp-powerscales, b:sp-adm. The actual original row
combination is exactly the finite-power phase with its actual h+j column
coefficients. Every row lies in its genuine positive bounded column;
there are no artificial digital positions or assumed analytic estimates. -/
theorem originalPowerRows_eq_scaledFinitePowerJet {κ : Type*} [Fintype κ]
    (r : ℕ) (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (frequency : κ → ℤ) (hlower : ∀ row, 1 ≤ h row + j row)
    (hupper : ∀ row, h row + j row ≤ r) {Y x : ℝ}
    (hY : 0 < Y) (hx : 0 ≤ x) :
    (∑ row : κ, (frequency row : ℝ) *
      originalPowerTaylorRow c scale modulus (multiplier row) (h row) (j row) x) =
      scaledFinitePowerJet c
        (originalPowerColumnAmplitude r c scale modulus Y multiplier h j frequency) Y 0 x := by
  have hgroup :
      (∑ column : Fin r, originalPowerColumnAmplitude r c scale modulus Y
        multiplier h j frequency column * (x / Y) ^ (c - (column.val + 1 : ℕ))) =
        ∑ row : κ, originalPowerRowAmplitude c scale modulus Y (multiplier row)
          (h row) (j row) (frequency row) *
            (x / Y) ^ (c - ((h row + j row : ℕ) : ℝ)) := by
    unfold originalPowerColumnAmplitude
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    let actual : Fin r := ⟨h row + j row - 1, by have := hupper row; have := hlower row; omega⟩
    have hactual : h row + j row = actual.val + 1 := by
      dsimp [actual]
      have := hlower row
      omega
    rw [Finset.sum_eq_single actual]
    · rw [if_pos hactual, ← hactual]
    · intro column _ hne
      have hcolumn : h row + j row ≠ column.val + 1 := by
        intro heq
        apply hne
        apply Fin.ext
        omega
      rw [if_neg hcolumn, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  calc
    _ = ∑ row : κ, originalPowerRowAmplitude c scale modulus Y (multiplier row)
        (h row) (j row) (frequency row) *
          (x / Y) ^ (c - ((h row + j row : ℕ) : ℝ)) :=
      Finset.sum_congr rfl (fun row _ =>
        originalPowerTaylorRow_normalized c scale modulus (multiplier row)
          (h row) (j row) (frequency row) hY hx)
    _ = ∑ column : Fin r, originalPowerColumnAmplitude r c scale modulus Y
        multiplier h j frequency column * (x / Y) ^ (c - (column.val + 1 : ℕ)) := hgroup.symm
    _ = _ := by
      simp only [scaledFinitePowerJet, pow_zero, div_one, finitePowerJet_zero, add_zero]

/-- Paper: b:sp-powerscales. The same exact row combination accepts
all original signed integer centers in the actual positive dyadic box. -/
theorem originalPowerRows_integer_eq_scaledFinitePowerJet {κ : Type*} [Fintype κ]
    (r : ℕ) (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (frequency : κ → ℤ) (hlower : ∀ row, 1 ≤ h row + j row)
    (hupper : ∀ row, h row + j row ≤ r) {Y : ℝ} (hY : 0 < Y)
    (n : ℤ) (hn : Y ≤ (n : ℝ)) :
    (∑ row : κ, (frequency row : ℝ) *
      originalPowerTaylorRow c scale modulus (multiplier row) (h row) (j row) n) =
      scaledFinitePowerJet c
        (originalPowerColumnAmplitude r c scale modulus Y multiplier h j frequency) Y 0 n :=
  originalPowerRows_eq_scaledFinitePowerJet r c scale modulus multiplier h j frequency
    hlower hupper hY (hY.le.trans hn)

end GelfondSarnak.PowerTransfer
