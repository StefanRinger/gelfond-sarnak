import GelfondSarnak.Automata.LSDWordEnumeration

/-!
# The actual fixed-length LSD word of a natural input

The word is decoded directly from the residue modulo the base power.
It is used both by actual window-entry tables and by the comparison
families, so that their digit conventions agree by construction.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

/-- The actual fixed-length LSD input of an integer residue. -/
def fixedLSDWord {q : ℕ} (hq : 0 < q) (L n : ℕ) : List (Fin q) :=
  List.ofFn (finFunctionFinEquiv.symm (⟨n % q ^ L, Nat.mod_lt _ (pow_pos hq L)⟩ : Fin (q ^ L)))

@[simp] theorem fixedLSDWord_length {q : ℕ} (hq : 0 < q) (L n : ℕ) :
    (fixedLSDWord hq L n).length = L := List.length_ofFn

/-- Paper: b:finite-window. The canonical fixed-length word has the
actual numerical residue as its LSD value, including all high zeros. -/
theorem fixedLSDWord_value {q : ℕ} (hq : 0 < q) (L n : ℕ) :
    lsdWordValue (fixedLSDWord hq L n) = n % q ^ L :=
  decoded_residue_word_value _

/-- Paper: b:finite-window. Under the proved zero-carry bound no
reduction remains in the exact value of the actual block word. -/
theorem fixedLSDWord_value_of_lt {q : ℕ} (hq : 0 < q) (L n : ℕ) (hn : n < q ^ L) :
    lsdWordValue (fixedLSDWord hq L n) = n := by
  rw [fixedLSDWord_value, Nat.mod_eq_of_lt hn]

/-- Equality of integer residues is equality of the literal fixed words. -/
theorem fixedLSDWord_congr {q : ℕ} (hq : 0 < q) (L n m : ℕ)
    (h : n % q ^ L = m % q ^ L) : fixedLSDWord hq L n = fixedLSDWord hq L m := by
  have heq : (⟨n % q ^ L, Nat.mod_lt _ (pow_pos hq L)⟩ : Fin (q ^ L)) =
      ⟨m % q ^ L, Nat.mod_lt _ (pow_pos hq L)⟩ := Fin.ext h
  exact congrArg (fun v : Fin (q ^ L) => List.ofFn (finFunctionFinEquiv.symm v)) heq

/-- Paper: b:finite-window. The canonical word is the unique actual
word with the prescribed length and residue value. This identifies the
geometric control words with the words used by the window tables. -/
theorem fixedLSDWord_eq_of_length_value {q : ℕ} (hq : 2 ≤ q)
    (L n : ℕ) (w : List (Fin q)) (hlen : w.length = L)
    (hvalue : lsdWordValue w = n % q ^ L) : fixedLSDWord (by omega) L n = w := by
  apply lsdWord_eq_of_length_value hq
  · rw [fixedLSDWord_length, hlen]
  · rw [fixedLSDWord_value, hvalue]

/-- Paper: b:finite-window. A literal control word satisfying the
exact natural-value equality is also the canonical input word. -/
theorem fixedLSDWord_eq_of_exact_value {q : ℕ} (hq : 2 ≤ q)
    (L n : ℕ) (w : List (Fin q)) (hlen : w.length = L)
    (hvalue : lsdWordValue w = n) : fixedLSDWord (by omega) L n = w := by
  apply fixedLSDWord_eq_of_length_value hq L n w hlen
  have hn : n < q ^ L := by
    rw [← hvalue, ← hlen]
    exact lsdWordValue_lt hq w
  rw [Nat.mod_eq_of_lt hn]
  exact hvalue

/-- The actual finite word depends periodically on its natural input. -/
theorem fixedLSDWord_periodic {q : ℕ} (hq : 0 < q) (L : ℕ) :
    Function.Periodic (fixedLSDWord hq L) (q ^ L) := by
  intro n
  apply fixedLSDWord_congr
  exact Nat.add_mod_right n (q ^ L)

/-- Paper: b:finite-window. The protected original high margin gives
an actual canonical word with the unreduced value and zero block carry. -/
theorem fixedLSDWord_protected_value {q : ℕ} (hq : 0 < q)
    (L r value extra : ℕ) (hvalue : value < q ^ (L + r))
    (hmargin : value % q ^ L + extra < q ^ L) :
    lsdWordValue (fixedLSDWord hq (L + r) (value + extra)) = value + extra ∧
      (value + extra) / q ^ (L + r) = 0 := by
  have hlt : value + extra < q ^ (L + r) :=
    protected_add_lt_block (q ^ L) (q ^ (L + r)) value extra (pow_pos hq L)
      ⟨q ^ r, by rw [pow_add]⟩ hvalue hmargin
  exact ⟨fixedLSDWord_value_of_lt hq _ _ hlt, Nat.div_eq_of_lt hlt⟩

end
end GelfondSarnak.Automata
