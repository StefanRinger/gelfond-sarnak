import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import GelfondSarnak.Automata.LowResetWords
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Exact place values of the high digit word -/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open scoped Classical BigOperators

/-- The actual top `T` digits in a word padded to ambient length `W`. -/
def highDigitWord {q : ℕ} (hq : 0 < q) (W T value : ℕ) : DigitBlock q T :=
  residueWordEquiv hq T ((value / q ^ (W - T) : ℕ) : ZMod (q ^ T))

/-- Paper: thm:automatic-orbit. The normalized cylinder index
is exactly the integer quotient which selects the high digits. -/
theorem high_floor_index {q : ℕ} (hq : 0 < q) (W T value : ℕ) (hTW : T ≤ W) :
    ⌊(q : ℝ) ^ T * ((value : ℝ) / (q : ℝ) ^ W)⌋₊ = value / q ^ (W - T) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (q : ℝ) ^ W = (q : ℝ) ^ T * (q : ℝ) ^ (W - T) := by
    rw [← pow_add, Nat.add_sub_of_le hTW]
  have he : (q : ℝ) ^ T * ((value : ℝ) / (q : ℝ) ^ W) =
      (value : ℝ) / ((q ^ (W - T) : ℕ) : ℝ) := by
    rw [hp, Nat.cast_pow]
    field_simp [pow_ne_zero T hqR.ne', pow_ne_zero (W - T) hqR.ne']
    <;> ring
  rw [he, Nat.floor_div_eq_div]

/-- Paper: thm:automatic-orbit. If the ambient word fits its
window, its high quotient fits exactly in the prescribed number of digits. -/
theorem high_quotient_lt {q : ℕ} (hq : 0 < q) (W T value : ℕ)
    (hTW : T ≤ W) (hvalue : value < q ^ W) :
    value / q ^ (W - T) < q ^ T := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hq _)).mpr
  simpa only [← pow_add, Nat.add_sub_of_le hTW] using hvalue

/-- Paper: thm:automatic-orbit. The exact high word has the
ordinary positional value of the high quotient, including zero padding. -/
theorem highDigitWord_value {q : ℕ} (hq : 0 < q) (W T value : ℕ)
    (hTW : T ≤ W) (hvalue : value < q ^ W) :
    (∑ i : Fin T, (highDigitWord hq W T value i).val * q ^ i.val) =
      value / q ^ (W - T) := by
  letI : NeZero (q ^ T) := ⟨pow_ne_zero _ hq.ne'⟩
  unfold highDigitWord
  rw [residueWordEquiv_value]
  exact ZMod.val_natCast_of_lt (high_quotient_lt hq W T value hTW hvalue)

end
end GelfondSarnak.Automata
