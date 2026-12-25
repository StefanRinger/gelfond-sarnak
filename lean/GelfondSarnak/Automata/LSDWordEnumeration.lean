import GelfondSarnak.Automata.ResetOccurrence
import GelfondSarnak.Automata.LowResetWords
import GelfondSarnak.Automata.TranslatedBlocks

/-!
# The finite residue enumeration is the actual LSD input word

The numerical equivalence uses the least-significant-first
positional sum. This file identifies that sum with List.ofFn and the
actual automaton word value, then connects original segment reset tests
to the protected middle word of an actual input.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open scoped BigOperators

@[simp] theorem lsdWordValue_cons {q : ℕ} (d : Fin q) (w : List (Fin q)) :
    lsdWordValue (d :: w) = d.val + q * lsdWordValue w := by
  simp only [lsdWordValue, List.map_cons, Nat.ofDigits_cons]

/-- The actual List.ofFn input has exactly the LSD positional value. -/
theorem lsdWordValue_ofFn {q L : ℕ} (w : DigitBlock q L) :
    lsdWordValue (List.ofFn w) = ∑ i : Fin L, (w i).val * q ^ i.val := by
  induction L with
  | zero => simp [lsdWordValue]
  | succ L ih =>
    rw [List.ofFn_succ, lsdWordValue_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change q * ((w i.succ).val * q ^ i.val) = (w i.succ).val * q ^ (i.val + 1)
    rw [pow_succ]
    ring

/-- Paper: b:finite-window, thm:automatic-prime. The finite residue-word
bijection is exactly the actual LSD word-value map, not an arbitrary
finite enumeration or a reversed input convention. -/
theorem finFunctionFinEquiv_word_value {q L : ℕ} (w : DigitBlock q L) :
    (finFunctionFinEquiv w).val = lsdWordValue (List.ofFn w) := by
  rw [finFunctionFinEquiv_apply, lsdWordValue_ofFn]

/-- Paper: b:finite-window. Decoding the residue gives an actual word
with precisely that natural value, including all prescribed high zeros. -/
theorem decoded_residue_word_value {q L : ℕ} (n : Fin (q ^ L)) :
    lsdWordValue (List.ofFn (finFunctionFinEquiv.symm n)) = n.val := by
  rw [← finFunctionFinEquiv_word_value, Equiv.apply_symm_apply]

/-- Paper: thm:automatic-prime. The finite-ring construction also gives
an actual List.ofFn word of its exact least nonnegative integer value. -/
theorem residueWordEquiv_list_value {q : ℕ} (hq : 0 < q) (L : ℕ) (y : ZMod (q ^ L)) :
    lsdWordValue (List.ofFn (residueWordEquiv hq L y)) = y.val := by
  rw [lsdWordValue_ofFn, residueWordEquiv_value]

/-- Paper: b:finite-window. The actual middle word equals the decoded
numerical middle segment, including all its fixed-length zero digits. -/
theorem middle_word_eq_decoded_segment {q : ℕ} (hq : 2 ≤ q)
    (w : List (Fin q)) (L r : ℕ) (hlen : L + r ≤ w.length) :
    (w.drop L).take r = List.ofFn (finFunctionFinEquiv.symm
      (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) (lsdWordValue w))) := by
  apply lsdWord_eq_of_length_value hq
  · rw [lsdWord_middle_length w L r hlen, List.length_ofFn]
  · rw [lsdWordValue_middle hq, decoded_residue_word_value]
    rfl

/-- Paper: b:finite-window. Under the original low-margin test the
actual middle word is the decoder of the original unperturbed segment,
independently of the lower perturbation and the upper control. -/
theorem protected_middle_eq_decoded_segment {q : ℕ} (hq : 2 ≤ q)
    (w : List (Fin q)) (L r value extra control : ℕ) (hlen : L + r ≤ w.length)
    (hvalue : lsdWordValue w = value + extra + q ^ L * q ^ r * control)
    (hmargin : value % q ^ L + extra < q ^ L) :
    (w.drop L).take r = List.ofFn (finFunctionFinEquiv.symm
      (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value)) := by
  apply lsdWord_eq_of_length_value hq
  · rw [lsdWord_middle_length w L r hlen, List.length_ofFn]
  · rw [lsdWordValue_middle hq, decoded_residue_word_value]
    change (lsdWordValue w / q ^ L) % q ^ r = (value / q ^ L) % q ^ r
    rw [hvalue, protected_buffer_add_control (q ^ L) (q ^ r) value extra control
      (Nat.pow_pos (by omega)) hmargin]

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. A successful original numerical segment
reset test forces minimum rank in the actual protected middle word.
This closes the connection from the counted original-offset event to
its literal finite-state buffer, without conditioning on any other test. -/
theorem minimal_middle_image_of_good_segment (hq : 2 ≤ q)
    (w : List (Fin q)) (L r value extra control : ℕ) (hlen : L + r ≤ w.length)
    (hvalue : lsdWordValue w = value + extra + q ^ L * q ^ r * control)
    (hmargin : value % q ^ L + extra < q ^ L)
    (hgood : ¬ AvoidsReset F.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value))) :
    M.MinimalImage (M.image Finset.univ ((w.drop L).take r)) := by
  have heq := protected_middle_eq_decoded_segment hq w L r value extra control hlen hvalue hmargin
  have h := F.minimal_image_of_not_avoidsReset
    (finFunctionFinEquiv.symm (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value)) [] hgood
  simpa only [M.image_nil, ← heq] using h

end ResetFrame
end
end GelfondSarnak.Automata
