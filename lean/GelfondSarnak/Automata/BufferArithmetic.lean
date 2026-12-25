import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact digit-buffer stability under the prescribed additions

The inequalities are on the actual original residue before addition.
They prove that a low perturbation does not reach the protected buffer,
and that changing the upper control leaves that buffer unchanged.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Paper: b:finite-window. An actual addition below the boundary
margin does not change any higher digit. -/
theorem protected_quotient_add (cut value extra : ℕ)
    (hmargin : value % cut + extra < cut) :
    (value + extra) / cut = value / cut := by
  have hextra : extra < cut := by omega
  have h := Nat.add_div_eq_of_add_mod_lt
    (a := value) (b := extra) (c := cut) (by rwa [Nat.mod_eq_of_lt hextra])
  simpa only [Nat.div_eq_of_lt hextra, Nat.add_zero] using h

/-- Paper: b:finite-window. The new lower residue is exactly the
old residue plus the perturbation when the original boundary test holds. -/
theorem protected_remainder_add (cut value extra : ℕ)
    (hmargin : value % cut + extra < cut) :
    (value + extra) % cut = value % cut + extra := by
  have hextra : extra < cut := by omega
  simp only [Nat.add_mod, Nat.mod_eq_of_lt hextra, Nat.mod_eq_of_lt hmargin]

/-- Paper: b:finite-window. An upper control changes no digit in
the protected middle buffer, even after the actual lower perturbation. -/
theorem protected_buffer_add_control (cut radix value extra control : ℕ)
    (hcut : 0 < cut) (hmargin : value % cut + extra < cut) :
    ((value + extra + cut * radix * control) / cut) % radix =
      (value / cut) % radix := by
  have heq : value + extra + cut * radix * control =
      cut * (radix * control) + (value + extra) := by ring
  rw [heq, Nat.mul_add_div hcut, protected_quotient_add cut value extra hmargin]
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

/-- Paper: b:finite-window. The protected high word also ensures
zero outgoing carry from the complete block. -/
theorem protected_add_lt_block (cut block value extra : ℕ)
    (hcut : 0 < cut) (hdiv : cut ∣ block) (hvalue : value < block)
    (hmargin : value % cut + extra < cut) : value + extra < block := by
  obtain ⟨k, rfl⟩ := hdiv
  have hquot : value / cut < k := (Nat.div_lt_iff_lt_mul hcut).mpr (by simpa [Nat.mul_comm] using hvalue)
  have hsame := protected_quotient_add cut value extra hmargin
  have hquot' : (value + extra) / cut < k := hsame ▸ hquot
  simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hcut).mp hquot'

/-- Paper: b:finite-window. The same original margin protects a
whole finite collection of inputs simultaneously; no conditional
distributional hypothesis enters this arithmetic statement. -/
theorem protected_buffer_family {I : Type*}
    (cut radix value bound : ℕ) (hcut : 0 < cut)
    (extra control : I → ℕ) (hbound : ∀ i, extra i ≤ bound)
    (hmargin : value % cut + bound < cut) :
    ∀ i, ((value + extra i + cut * radix * control i) / cut) % radix =
      (value / cut) % radix := by
  intro i
  exact protected_buffer_add_control cut radix value (extra i) (control i) hcut
    (by have hi := hbound i; omega)

end GelfondSarnak.Automata
