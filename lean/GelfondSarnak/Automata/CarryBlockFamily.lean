import GelfondSarnak.Automata.CanonicalBlockFamily
import GelfondSarnak.Automata.CarryCubeGeometry

/-!
# The actual carry controls as a canonical common-block family

The lower base is q^length-a(a+2), every active increment is a+2, and
the flat choice has zero increments. Every allowed incoming carry is
retained. Only the full active vertex adds one to the two-digit control.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The literal lower integer for the active or flat carry choice. -/
def carryFamilyLower {a : ℕ} (Z : ℕ) (flat : Bool)
    (vertex : CubeVertex a) (carry : ℕ) : ℕ :=
  carryCubeValue Z a (if flat then 0 else vertex.card) carry

/-- The actual extra unit at the full active vertex. -/
def carryFamilyFlag {a : ℕ} (flat : Bool) (vertex : CubeVertex a) : ℕ :=
  if flat then 0 else if vertex = Finset.univ then 1 else 0

theorem carryFamilyFlag_le_one {a : ℕ} (flat : Bool) (vertex : CubeVertex a) :
    carryFamilyFlag flat vertex ≤ 1 := by
  unfold carryFamilyFlag
  split_ifs <;> omega

/-- Paper: b:finite-window. Every active and flat lower input has
the exact stated upper carry, uniformly in its original incoming carry. -/
theorem carryFamilyLower_quotient {a : ℕ} (ha : 1 ≤ a) (Z : ℕ)
    (hZ : a * (a + 2) ≤ Z) (hlarge : a + 1 < Z)
    (flat : Bool) (vertex : CubeVertex a) (carry : ℕ) (hcarry : carry ≤ a + 1) :
    carryFamilyLower Z flat vertex carry / Z = carryFamilyFlag flat vertex := by
  cases flat with
  | false =>
      have h := carryCube_quotient_eq_full (I := Fin a) Z
        (by simpa only [Fintype.card_fin] using hZ)
        (by simpa only [Fintype.card_fin] using hlarge)
        (fun _ => carry) (fun _ => by simpa only [Fintype.card_fin] using hcarry) vertex
      simpa only [carryFamilyLower, carryFamilyFlag, Bool.false_eq_true, ↓reduceIte,
        Fintype.card_fin] using h
  | true =>
      simpa only [carryFamilyLower, carryFamilyFlag, ↓reduceIte] using
        carryCubeValue_flat_quotient Z a carry ha hZ hcarry

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. Actual carry inputs, for arbitrary
different loop lengths and one common high padding, construct the exact
canonical family. Neither outgoing arrays nor numerical word identities
are inputs: all such identities are proved from the original carry box. -/
def carryBlockFamily {C : Type*} (hq : 2 ≤ q) (a b m : ℕ) (ha : 1 ≤ a)
    (length : C → ℕ) (digit : C → Fin q) (flat : C → Bool)
    (loop : C → List (Fin q)) (hloop : ∀ c, F.act F.baseImage (loop c) = F.baseImage)
    (hZ : ∀ c, a * (a + 2) ≤ q ^ length c)
    (hlarge : ∀ c, a + 1 < q ^ length c)
    (hlength : ∀ c, length c + (2 + F.word.length + (loop c).length) + m = b) :
    CanonicalBlockFamily F hq C a b m where
  base c := q ^ length c - a * (a + 2) +
    q ^ length c * lsdWordValue (F.carryControlWord hq (digit c).val (loop c))
  increment c _ := if flat c then 0 else a + 2
  loop := loop
  loop_returns := hloop
  low c vertex carry := fixedLSDWord (by omega) (length c)
    (carryFamilyLower (q ^ length c) (flat c) vertex carry.val)
  tag c vertex _ := .carry ((digit c).val + carryFamilyFlag (flat c) vertex)
  length := by
    intro c vertex carry
    simpa only [fixedLSDWord_length, upperControlWord, carryControlWord_length]
      using hlength c
  value := by
    intro c vertex carry
    let Z := q ^ length c
    let lower := carryFamilyLower Z (flat c) vertex carry.val
    let upper := F.carryControlWord hq (digit c).val (loop c)
    have hcarry : lower / Z = carryFamilyFlag (flat c) vertex :=
      carryFamilyLower_quotient ha Z (hZ c) (hlarge c) (flat c) vertex carry.val
        (by have h := carry.isLt; omega)
    have hdigit : (digit c).val + carryFamilyFlag (flat c) vertex ≤ q := by
      have hd := (digit c).isLt
      have hf := carryFamilyFlag_le_one (flat c) vertex
      omega
    have htotal : carryTotal (Z - a * (a + 2) + Z * lsdWordValue upper)
        (fun _ : Fin a => if flat c then 0 else a + 2) 0 carry.val vertex =
        lower + Z * lsdWordValue upper := by
      cases hf : flat c <;>
        simp [carryTotal, lower, carryFamilyLower, carryCubeValue, hf] <;> ring
    simp only [fixedLSDWord_length, fixedLSDWord_value, upperControlWord]
    rw [F.carryControlWord_add_carry hq (digit c).val (carryFamilyFlag (flat c) vertex) hdigit]
    change carryTotal (Z - a * (a + 2) + Z * lsdWordValue upper)
      (fun _ : Fin a => if flat c then 0 else a + 2) 0 carry.val vertex =
      lower % Z + Z * (lsdWordValue upper + carryFamilyFlag (flat c) vertex)
    rw [htotal]
    calc
      lower + Z * lsdWordValue upper =
          (lower % Z + Z * (lower / Z)) + Z * lsdWordValue upper := by
            rw [Nat.mod_add_div]
      _ = _ := by rw [hcarry]; ring

end ResetFrame
end
end GelfondSarnak.Automata
