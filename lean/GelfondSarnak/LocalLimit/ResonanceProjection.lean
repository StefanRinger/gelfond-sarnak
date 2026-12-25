module

public import GelfondSarnak.Foundation.Characters

@[expose] public section

/-! # Exact finite resonance projection with the original weights

The original finite weights are carried through the resonance sum.
There is no normalization by the mass of an individual residue class,
and a class of zero mass requires no separate nonvanishing hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.LocalLimit

/-- Paper: b:thm-llt-statement. Summing every actual inactive
resonance returns the exact original weighted residue count, multiplied
by the original digit congruence modulus. All weights remain unchanged;
in particular this identity applies to positive submeasures and to
empty prime residue classes without dividing by their mass. -/
theorem finite_resonance_projection {α : Type*} (G : ℕ) [NeZero G]
    (indices : Finset α) (sample : α → ZMod G) (weight : α → ℂ) (word : ZMod G) :
    (∑ b : ZMod G, ∑ n ∈ indices,
      weight n * ZMod.stdAddChar (b * (sample n - word))) =
      (G : ℂ) * ∑ n ∈ indices,
        weight n * (if sample n = word then (1 : ℂ) else 0) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, residue_fourier_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> ring

end GelfondSarnak.LocalLimit
