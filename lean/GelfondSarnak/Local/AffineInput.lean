module

public import GelfondSarnak.Targets.Local
public import GelfondSarnak.Local.LowerData

@[expose] public section

/-! # Exact lower-window normalization from the original affine test -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Divide every coefficient of a real polynomial by the window modulus. -/
def scaledRemainder (g : Polynomial ℝ) (D : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / (D : ℝ)) * g

theorem scaledRemainder_eval (g : Polynomial ℝ) (D : ℕ) (x : ℝ) :
    (scaledRemainder g D).eval x = g.eval x / D := by
  simp only [scaledRemainder, Polynomial.eval_mul, Polynomial.eval_C]
  ring

theorem scaledRemainder_degree (g : Polynomial ℝ) (D : ℕ) :
    (scaledRemainder g D).natDegree ≤ g.natDegree := Polynomial.natDegree_C_mul_le _ _

/-- Paper: b:sp-lowform. Scaling by a positive integer modulus does
not increase the real-interval error bound. -/
theorem scaledRemainder_bound {g : Polynomial ℝ} {D : ℕ} (hD : 1 ≤ D)
    {x δ : ℝ} (hδ : 0 ≤ δ) (hg : |g.eval x| ≤ δ) :
    |(scaledRemainder g D).eval x| ≤ δ := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [scaledRemainder_eval, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D)]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hDr)).2
  exact hg.trans (le_mul_of_one_le_right hδ hDr)

/-- Paper: b:sp-lowform. A congruence modulo the original common
modulus gives exact equality of every lower window whose modulus divides it. -/
theorem digitWindow_of_modulus_congruence {D M : ℕ} (hD : 0 < D) (hDM : D ∣ M)
    (q Q : ℕ) (w : ℕ → ℝ) {u v : ℝ} (z : ℤ)
    (huv : u = v + (z : ℝ) * M) :
    digitWindow q Q w (u / D) = digitWindow q Q w (v / D) := by
  obtain ⟨k, rfl⟩ := hDM
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have heq : u / D = v / D + ((z * (k : ℤ) : ℤ) : ℝ) := by
    rw [huv]
    push_cast
    field_simp
  rw [heq, digitWindow_add_int]

open Targets

/-- Paper: b:sp-lowform. Every lower height divides the fixed original
common modulus, including heights below the selected lower cutoff. -/
theorem lower_window_modulus_dvd {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (label : LocalLabel shape) {height : ℕ} (hheight : height ≤ grid.lowerHeight label.2.1) :
    localBaseRadix fixed epsilon N label.2.1 ^ height ∣ grid.commonModulus :=
  (pow_dvd_pow _ hheight).trans (grid.lowerModulus_dvd _)

/-- Paper: b:sp-lowform, lower elimination in b:local-window.
The original real congruence produces an exact affine representation of
the actual digit window, with a polynomial residual small on the entire
real interval. The result holds simultaneously for every digit weight.
-/
theorem localAffineForm_lower_window {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index)
    (x : Fin (localOuterLength N)) (z : ℤ) (hz : |(z : ℝ)| ≤ 2 * N ^ 2)
    (hzmod : Int.ModEq ((data.datum index).returnModulus : ℤ) z (x.val : ℤ))
    (label : LocalLabel shape) (height : ℕ) (hheight : height ≤ grid.lowerHeight label.2.1)
    (hradix : 1 ≤ localBaseRadix fixed epsilon N label.2.1) :
    ∃ g : Polynomial ℝ,
      g.natDegree ≤ shape.degree ∧
      (∀ u : ℝ, |u| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        |g.eval u| ≤ 1 / (localRadix fixed epsilon N : ℝ) ^ 10) ∧
      ∀ (w : ℕ → ℝ) (t : ℤ), |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        digitWindow (shape.base label.2.1) (localBaseRadix fixed epsilon N label.2.1) w
          (((data.datum index).polynomial label).eval
            ((z : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) /
              (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) =
        digitWindow (shape.base label.2.1) (localBaseRadix fixed epsilon N label.2.1) w
          (((data.datum index).polynomial label).eval (z : ℝ) /
              (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height +
            (slopes index x label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) *
              (t : ℝ) + g.eval (t : ℝ)) := by
  obtain ⟨g, hgdeg, hgeq, hgsmall⟩ := (hform index hindex x).2 z hz hzmod label
  let D := localBaseRadix fixed epsilon N label.2.1 ^ height
  have hD : 1 ≤ D := Nat.one_le_pow height _ hradix
  refine ⟨scaledRemainder g D, (scaledRemainder_degree g D).trans hgdeg, ?_, ?_⟩
  · intro u hu
    apply scaledRemainder_bound hD (by positivity)
    simpa only [one_div] using hgsmall u hu
  · intro w t ht
    obtain ⟨multiple, hmultiple⟩ := hgeq t ht
    have h := digitWindow_of_modulus_congruence (by omega : 0 < D)
      (lower_window_modulus_dvd grid label hheight)
      (shape.base label.2.1) (localBaseRadix fixed epsilon N label.2.1) w multiple hmultiple
    convert h using 1 <;> simp only [D, Nat.cast_pow, scaledRemainder_eval] <;> congr 1 <;> ring

end GelfondSarnak.Local
