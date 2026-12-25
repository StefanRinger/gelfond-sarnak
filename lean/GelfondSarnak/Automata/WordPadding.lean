import GelfondSarnak.Automata.WordCylinders

/-!
# Exact numerical values of high-zero-padded control words

This connects the literal low/control/zero decomposition with the
integer input A + Z*u and its strict bound below the high zero margin.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- High zero padding preserves the actual least-significant-first value. -/
theorem lsdWordValue_zero_padding {q : ℕ} (zero : Fin q) (hzero : zero.val = 0)
    (w : List (Fin q)) (m : ℕ) :
    lsdWordValue (w ++ List.replicate m zero) = lsdWordValue w := by
  simp [lsdWordValue, List.map_replicate, hzero, Nat.ofDigits_append_replicate_zero]

/-- Paper: b:finite-window. A complete low/control/high-zero input has
exactly the intended integer value, with no change from the high zeros. -/
theorem padded_control_value {q : ℕ} (zero : Fin q) (hzero : zero.val = 0)
    (low upper : List (Fin q)) (m : ℕ) :
    lsdWordValue (low ++ (upper ++ List.replicate m zero)) =
      lsdWordValue low + q ^ low.length * lsdWordValue upper := by
  rw [← List.append_assoc, lsdWordValue_zero_padding zero hzero,
    lsdWordValue_append]

/-- The actual full block length is the sum of its three written parts. -/
theorem padded_control_length {q : ℕ} (zero : Fin q)
    (low upper : List (Fin q)) (m : ℕ) :
    (low ++ (upper ++ List.replicate m zero)).length = low.length + upper.length + m := by
  simp only [List.length_append, List.length_replicate, Nat.add_assoc]

/-- Paper: b:finite-window. The actual entire input is strictly below
the base power at the bottom of its prescribed high-zero margin. -/
theorem padded_control_value_lt {q : ℕ} (hq : 2 ≤ q) (zero : Fin q) (hzero : zero.val = 0)
    (low upper : List (Fin q)) (m : ℕ) :
    lsdWordValue (low ++ (upper ++ List.replicate m zero)) < q ^ (low.length + upper.length) := by
  rw [← List.append_assoc, lsdWordValue_zero_padding zero hzero]
  simpa only [List.length_append] using lsdWordValue_lt hq (low ++ upper)

/-- Paper: b:finite-window. Prefixes and padded controls provide an
exact numerical decomposition at the actual base-power cut. -/
theorem padded_control_value_of_lengths {q : ℕ} (zero : Fin q) (hzero : zero.val = 0)
    (low upper : List (Fin q)) (L m : ℕ) (hL : low.length = L) :
    lsdWordValue (low ++ (upper ++ List.replicate m zero)) =
      lsdWordValue low + q ^ L * lsdWordValue upper := by
  rw [padded_control_value zero hzero, hL]

end GelfondSarnak.Automata
