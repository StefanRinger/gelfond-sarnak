import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# The actual carry at the full cube vertex

The lower inputs use P = a + 2 and A = Z - a P. Every allowed
incoming carry is handled explicitly. Only the full vertex carries
one into the upper word; the flat comparison never carries.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- The actual lower integer in the carry comparison family. -/
def carryCubeValue (Z a k carry : ℕ) : ℕ :=
  Z - a * (a + 2) + k * (a + 2) + carry

/-- Paper: b:finite-window. Every proper vertex stays strictly
below the upper-word cut, for every allowed incoming carry. -/
theorem carryCubeValue_lt_cut (Z a k carry : ℕ)
    (hZ : a * (a + 2) ≤ Z) (hk : k < a) (hc : carry ≤ a + 1) :
    carryCubeValue Z a k carry < Z := by
  have hmul := Nat.mul_le_mul_right (a + 2) (Nat.succ_le_iff.mpr hk)
  rw [Nat.succ_mul] at hmul
  have hsub := Nat.sub_add_cancel hZ
  unfold carryCubeValue
  omega

/-- Paper: b:finite-window. The full vertex crosses the cut once
and leaves exactly its incoming carry as lower residue. -/
theorem carryCubeValue_full (Z a carry : ℕ) (hZ : a * (a + 2) ≤ Z) :
    carryCubeValue Z a a carry = Z + carry := by
  simp only [carryCubeValue, Nat.sub_add_cancel hZ]

/-- Paper: b:finite-window. The quotient into the upper control
word is exactly the indicator of the full cube vertex. -/
theorem carryCubeValue_quotient (Z a k carry : ℕ)
    (hZ : a * (a + 2) ≤ Z) (hlarge : a + 1 < Z)
    (hk : k ≤ a) (hc : carry ≤ a + 1) :
    carryCubeValue Z a k carry / Z = if k = a then 1 else 0 := by
  by_cases hfull : k = a
  · subst k
    rw [if_pos rfl, carryCubeValue_full Z a carry hZ]
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  · rw [if_neg hfull]
    exact Nat.div_eq_of_lt (carryCubeValue_lt_cut Z a k carry hZ (by omega) hc)

/-- Paper: b:finite-window. The zero-increment comparison has
no carry into the upper word. -/
theorem carryCubeValue_flat_quotient (Z a carry : ℕ) (ha : 1 ≤ a)
    (hZ : a * (a + 2) ≤ Z) (hc : carry ≤ a + 1) :
    carryCubeValue Z a 0 carry / Z = 0 :=
  Nat.div_eq_of_lt (carryCubeValue_lt_cut Z a 0 carry hZ (by omega) hc)

/-- Paper: b:finite-window. At the full vertex the exact lower
residue is unchanged, so the control-word carry is the only alteration. -/
theorem carryCubeValue_full_mod (Z a carry : ℕ)
    (hZ : a * (a + 2) ≤ Z) (hlarge : a + 1 < Z) (hc : carry ≤ a + 1) :
    carryCubeValue Z a a carry % Z = carry := by
  simp only [carryCubeValue_full Z a carry hZ, Nat.add_mod, Nat.mod_self,
    Nat.zero_add, Nat.mod_eq_of_lt (by omega : carry < Z)]

/-- Paper: b:finite-window. The complete finite cube has precisely
one carrying vertex, with arbitrary allowed incoming carry at each vertex. -/
theorem carryCube_quotient_eq_full {I : Type*} [Fintype I] [DecidableEq I]
    (Z : ℕ) (hZ : Fintype.card I * (Fintype.card I + 2) ≤ Z)
    (hlarge : Fintype.card I + 1 < Z)
    (carry : Finset I → ℕ) (hc : ∀ A, carry A ≤ Fintype.card I + 1)
    (A : Finset I) :
    carryCubeValue Z (Fintype.card I) A.card (carry A) / Z =
      if A = Finset.univ then 1 else 0 := by
  rw [carryCubeValue_quotient Z (Fintype.card I) A.card (carry A)
    hZ hlarge (Finset.card_le_univ A) (hc A)]
  congr 1
  exact propext (Finset.card_eq_iff_eq_univ A)

end GelfondSarnak.Automata
