import GelfondSarnak.Automata.CylinderSuffix
import GelfondSarnak.Automata.BufferArithmetic

/-!
# Actual word segments behind protected numerical buffers

Take and drop are connected exactly to natural quotients and remainders.
Protected numerical buffer values therefore give literally equal digit
words. The three-part decomposition is available to the actual reset-
buffer cancellation theorem, with no symbolic-word compatibility input.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Dropping actual low digits is exactly division by their base power. -/
theorem lsdWordValue_drop {q : ℕ} (hq : 2 ≤ q) (w : List (Fin q)) (L : ℕ) :
    lsdWordValue (w.drop L) = lsdWordValue w / q ^ L := by
  have h := Nat.ofDigits_div_pow_eq_ofDigits_drop L (show 0 < q by omega)
    (w.map Fin.val) (by
      intro d hd
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
      exact e.isLt)
  simpa only [lsdWordValue, List.map_drop] using h.symm

/-- Taking actual low digits is exactly reduction modulo their base power. -/
theorem lsdWordValue_take {q : ℕ} (hq : 2 ≤ q) (w : List (Fin q)) (L : ℕ) :
    lsdWordValue (w.take L) = lsdWordValue w % q ^ L := by
  have h := Nat.ofDigits_mod_pow_eq_ofDigits_take L (show 0 < q by omega)
    (w.map Fin.val) (by
      intro d hd
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
      exact e.isLt)
  simpa only [lsdWordValue, List.map_take] using h.symm

/-- The actual middle word has the precise quotient-remainder value
used by the protected-buffer tests. -/
theorem lsdWordValue_middle {q : ℕ} (hq : 2 ≤ q) (w : List (Fin q)) (L r : ℕ) :
    lsdWordValue ((w.drop L).take r) = (lsdWordValue w / q ^ L) % q ^ r := by
  rw [lsdWordValue_take hq, lsdWordValue_drop hq]

/-- Every actual word has its literal low/middle/high decomposition. -/
theorem lsdWord_split_three {q : ℕ} (w : List (Fin q)) (L r : ℕ) :
    w = w.take L ++ ((w.drop L).take r ++ w.drop (L + r)) := by
  symm
  calc
    w.take L ++ ((w.drop L).take r ++ w.drop (L + r)) =
        w.take L ++ ((w.drop L).take r ++ (w.drop L).drop r) := by rw [List.drop_drop]
    _ = w.take L ++ w.drop L := by rw [List.take_append_drop]
    _ = w := List.take_append_drop L w

/-- The protected middle segment has its prescribed length once the
whole word contains both lower segments. -/
theorem lsdWord_middle_length {q : ℕ} (w : List (Fin q)) (L r : ℕ)
    (hlen : L + r ≤ w.length) : ((w.drop L).take r).length = r := by
  simp only [List.length_take, List.length_drop]
  omega

/-- Paper: b:finite-window. Equal actual middle-buffer residues give
literally equal middle words, including their leading zero digits. -/
theorem lsdWord_middle_eq_of_residue {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L r : ℕ) (hu : L + r ≤ u.length) (hv : L + r ≤ v.length)
    (hvalue : (lsdWordValue u / q ^ L) % q ^ r = (lsdWordValue v / q ^ L) % q ^ r) :
    (u.drop L).take r = (v.drop L).take r := by
  apply lsdWord_eq_of_length_value hq
  · rw [lsdWord_middle_length u L r hu, lsdWord_middle_length v L r hv]
  · rwa [lsdWordValue_middle hq, lsdWordValue_middle hq]

/-- Equal quotients of equal-length actual words force equal high suffixes. -/
theorem lsdWord_drop_eq_of_quotient {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L : ℕ) (hlen : u.length = v.length)
    (hvalue : lsdWordValue u / q ^ L = lsdWordValue v / q ^ L) :
    u.drop L = v.drop L := by
  apply lsdWord_eq_of_length_value hq
  · simp only [List.length_drop, hlen]
  · rwa [lsdWordValue_drop hq, lsdWordValue_drop hq]

/-- Equal low remainders force equal low words of the same prescribed length. -/
theorem lsdWord_take_eq_of_remainder {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L : ℕ) (hu : L ≤ u.length) (hv : L ≤ v.length)
    (hvalue : lsdWordValue u % q ^ L = lsdWordValue v % q ^ L) :
    u.take L = v.take L := by
  apply lsdWord_eq_of_length_value hq
  · simp only [List.length_take, Nat.min_eq_left hu, Nat.min_eq_left hv]
  · rwa [lsdWordValue_take hq, lsdWordValue_take hq]

/-- Paper: b:finite-window. The protected low margin also fixes the
upper quotient, except for the exact written upper-control increment. -/
theorem protected_upper_quotient_add_control (cut radix value extra control : ℕ)
    (hcut : 0 < cut) (hradix : 0 < radix) (hmargin : value % cut + extra < cut) :
    (value + extra + cut * radix * control) / (cut * radix) =
      value / (cut * radix) + control := by
  have heq : value + extra + cut * radix * control =
      (cut * radix) * control + (value + extra) := by ring
  calc
    _ = control + (value + extra) / (cut * radix) := by
      rw [heq, Nat.mul_add_div (Nat.mul_pos hcut hradix)]
    _ = control + (value / cut) / radix := by
      rw [← Nat.div_div_eq_div_mul, protected_quotient_add cut value extra hmargin]
    _ = _ := by rw [Nat.div_div_eq_div_mul, Nat.add_comm]

/-- Paper: b:finite-window. The actual protected middle word is
common to every low perturbation and every upper control in the family. -/
theorem protected_middle_words_equal {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L r value extra₁ extra₂ control₁ control₂ : ℕ)
    (hu : L + r ≤ u.length) (hv : L + r ≤ v.length)
    (hvalueU : lsdWordValue u = value + extra₁ + q ^ L * q ^ r * control₁)
    (hvalueV : lsdWordValue v = value + extra₂ + q ^ L * q ^ r * control₂)
    (hmargin₁ : value % q ^ L + extra₁ < q ^ L)
    (hmargin₂ : value % q ^ L + extra₂ < q ^ L) :
    (u.drop L).take r = (v.drop L).take r := by
  apply lsdWord_middle_eq_of_residue hq u v L r hu hv
  rw [hvalueU, hvalueV,
    protected_buffer_add_control (q ^ L) (q ^ r) value extra₁ control₁ (Nat.pow_pos (by omega)) hmargin₁,
    protected_buffer_add_control (q ^ L) (q ^ r) value extra₂ control₂ (Nat.pow_pos (by omega)) hmargin₂]

/-- Paper: b:finite-window. For a fixed upper control, changing the
protected low perturbation leaves the actual entire upper word unchanged. -/
theorem protected_upper_words_equal {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L r value extra₁ extra₂ control : ℕ)
    (hlen : u.length = v.length)
    (hvalueU : lsdWordValue u = value + extra₁ + q ^ L * q ^ r * control)
    (hvalueV : lsdWordValue v = value + extra₂ + q ^ L * q ^ r * control)
    (hmargin₁ : value % q ^ L + extra₁ < q ^ L)
    (hmargin₂ : value % q ^ L + extra₂ < q ^ L) :
    u.drop (L + r) = v.drop (L + r) := by
  apply lsdWord_drop_eq_of_quotient hq u v (L + r) hlen
  rw [hvalueU, hvalueV, pow_add,
    protected_upper_quotient_add_control (q ^ L) (q ^ r) value extra₁ control
      (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) hmargin₁,
    protected_upper_quotient_add_control (q ^ L) (q ^ r) value extra₂ control
      (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) hmargin₂]

/-- Paper: b:finite-window. Changing only the upper control leaves
the entire actual low-plus-buffer prefix unchanged. -/
theorem control_change_low_words_equal {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L r value extra control₁ control₂ : ℕ)
    (hu : L + r ≤ u.length) (hv : L + r ≤ v.length)
    (hvalueU : lsdWordValue u = value + extra + q ^ L * q ^ r * control₁)
    (hvalueV : lsdWordValue v = value + extra + q ^ L * q ^ r * control₂) :
    u.take (L + r) = v.take (L + r) := by
  apply lsdWord_take_eq_of_remainder hq u v (L + r) hu hv
  simp [hvalueU, hvalueV, pow_add, Nat.add_mod, Nat.mul_mod]

/-- Paper: b:finite-window. A protected high-margin test forces the
same literal high suffix for every allowed additive input. -/
theorem protected_high_words_equal {q : ℕ} (hq : 2 ≤ q)
    (u v : List (Fin q)) (L value extra₁ extra₂ : ℕ) (hlen : u.length = v.length)
    (hvalueU : lsdWordValue u = value + extra₁)
    (hvalueV : lsdWordValue v = value + extra₂)
    (hmargin₁ : value % q ^ L + extra₁ < q ^ L)
    (hmargin₂ : value % q ^ L + extra₂ < q ^ L) : u.drop L = v.drop L := by
  apply lsdWord_drop_eq_of_quotient hq u v L hlen
  rw [hvalueU, hvalueV, protected_quotient_add (q ^ L) value extra₁ hmargin₁,
    protected_quotient_add (q ^ L) value extra₂ hmargin₂]

end GelfondSarnak.Automata
