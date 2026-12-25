import GelfondSarnak.Automata.TransitionGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Data.Nat.Digits.Defs

/-!
# Normal carry kernels and the arithmetic quotient

The normal closures are taken inside the generated transition group,
exactly as in the paper. In the quotient, the only surviving word data are
its length and its ordinary base value. The order of the increment is
proved coprime to the base.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The framed digit at the distinguished image. -/
def baseDigit (d : Fin q) : F.transitionGroup := F.groupTransition F.baseImage [d]

/-- Paper: b:aut-K1. The image-dependence kernel, with normal closure
taken in the actual transition group. -/
def imageKernel : Subgroup F.transitionGroup :=
  Subgroup.normalClosure (Set.range fun p : Image (M := M) × Fin q =>
    F.groupTransition p.1 [p.2] * (F.baseDigit p.2)⁻¹)

instance imageKernel_normal : F.imageKernel.Normal :=
  Subgroup.normalClosure_normal

theorem image_relation_mem (U : Image (M := M)) (d : Fin q) :
    F.groupTransition U [d] * (F.baseDigit d)⁻¹ ∈ F.imageKernel :=
  Subgroup.subset_normalClosure ⟨(U, d), rfl⟩

/-- The zero digit in the generated group. -/
def zeroElement (hq : 2 ≤ q) : F.transitionGroup := F.baseDigit ⟨0, by omega⟩

/-- The group increment between digits zero and one. -/
def increment (hq : 2 ≤ q) : F.transitionGroup :=
  (F.zeroElement hq)⁻¹ * F.baseDigit ⟨1, by omega⟩

/-- The digit-affinity defect. -/
def digitRelation (hq : 2 ≤ q) (d : Fin q) : F.transitionGroup :=
  F.baseDigit d * (F.zeroElement hq * F.increment hq ^ d.val)⁻¹

/-- The single carry-conjugacy defect. -/
def carryRelation (hq : 2 ≤ q) : F.transitionGroup :=
  (F.zeroElement hq)⁻¹ * F.increment hq * F.zeroElement hq *
    (F.increment hq ^ q)⁻¹

/-- Paper: b:aut-K. The normal carry kernel contains precisely the
normal closure of the three families specified in the paper. -/
def carryKernel (hq : 2 ≤ q) : Subgroup F.transitionGroup :=
  Subgroup.normalClosure
    ((F.imageKernel : Set F.transitionGroup) ∪
      (Set.range (F.digitRelation hq) ∪ {F.carryRelation hq}))

instance carryKernel_normal (hq : 2 ≤ q) : (F.carryKernel hq).Normal :=
  Subgroup.normalClosure_normal

theorem imageKernel_le_carryKernel (hq : 2 ≤ q) : F.imageKernel ≤ F.carryKernel hq :=
  fun _ hk => Subgroup.subset_normalClosure (Or.inl hk)

theorem digitRelation_mem (hq : 2 ≤ q) (d : Fin q) :
    F.digitRelation hq d ∈ F.carryKernel hq :=
  Subgroup.subset_normalClosure (Or.inr (Or.inl ⟨d, rfl⟩))

theorem carryRelation_mem (hq : 2 ≤ q) : F.carryRelation hq ∈ F.carryKernel hq :=
  Subgroup.subset_normalClosure (Or.inr (Or.inr rfl))

/-- The arithmetic quotient of the finite transition group. -/
abbrev CarryQuotient (hq : 2 ≤ q) := F.transitionGroup ⧸ F.carryKernel hq

/-- The canonical quotient homomorphism. -/
def quotientHom (hq : 2 ≤ q) : F.transitionGroup →* F.CarryQuotient hq :=
  QuotientGroup.mk' (F.carryKernel hq)

/-- Paper: b:aut-K1. One-digit transitions lose image dependence in
the carry quotient. -/
theorem quotient_digit_independent (hq : 2 ≤ q) (U : Image (M := M)) (d : Fin q) :
    F.quotientHom hq (F.groupTransition U [d]) =
      F.quotientHom hq (F.baseDigit d) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact F.imageKernel_le_carryKernel hq (F.image_relation_mem U d)

/-- Paper: b:aut-K. Digits have the prescribed affine group form. -/
theorem quotient_digit_affine (hq : 2 ≤ q) (d : Fin q) :
    F.quotientHom hq (F.baseDigit d) =
      F.quotientHom hq (F.zeroElement hq) *
        F.quotientHom hq (F.increment hq) ^ d.val := by
  have h : F.quotientHom hq (F.baseDigit d) =
      F.quotientHom hq (F.zeroElement hq * F.increment hq ^ d.val) :=
    QuotientGroup.eq_iff_div_mem.mpr (F.digitRelation_mem hq d)
  simpa only [map_mul, map_pow] using h

/-- Paper: b:aut-K. A carry conjugates the increment to its q-th power. -/
theorem quotient_carry (hq : 2 ≤ q) :
    F.quotientHom hq (F.increment hq) * F.quotientHom hq (F.zeroElement hq) =
      F.quotientHom hq (F.zeroElement hq) *
        F.quotientHom hq (F.increment hq) ^ q := by
  let a := F.quotientHom hq (F.zeroElement hq)
  let h := F.quotientHom hq (F.increment hq)
  have heq : F.quotientHom hq (F.carryRelation hq) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (F.carryRelation_mem hq)
  have hrel : a⁻¹ * h * a * (h ^ q)⁻¹ = 1 := by
    simpa only [carryRelation, map_mul, map_inv, map_pow, a, h] using heq
  have hc : a⁻¹ * h * a = h ^ q := mul_inv_eq_one.mp hrel
  change h * a = a * h ^ q
  calc
    h * a = a * (a⁻¹ * h * a) := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
    _ = a * h ^ q := congrArg (a * ·) hc

theorem quotient_move_power (hq : 2 ≤ q) (n : ℕ) :
    F.quotientHom hq (F.increment hq) ^ n * F.quotientHom hq (F.zeroElement hq) =
      F.quotientHom hq (F.zeroElement hq) *
        F.quotientHom hq (F.increment hq) ^ (q * n) := by
  let a := F.quotientHom hq (F.zeroElement hq)
  let h := F.quotientHom hq (F.increment hq)
  have hc : SemiconjBy a (h ^ q) h := (F.quotient_carry hq).symm
  exact (by simpa only [pow_mul, a, h] using (hc.pow_right n).symm)

/-- Paper: b:aut-quotient. The actual framed transition of any digit
word is determined modulo the carry kernel by its length and base value. -/
theorem quotient_word (hq : 2 ≤ q) (U : Image (M := M)) (w : List (Fin q)) :
    F.quotientHom hq (F.groupTransition U w) =
      F.quotientHom hq (F.zeroElement hq) ^ w.length *
        F.quotientHom hq (F.increment hq) ^ Nat.ofDigits q (w.map Fin.val) := by
  induction w generalizing U with
  | nil => simp
  | cons d w ih =>
    let a := F.quotientHom hq (F.zeroElement hq)
    let h := F.quotientHom hq (F.increment hq)
    rw [show d :: w = [d] ++ w from rfl, F.groupTransition_append, map_mul,
      ih, F.quotient_digit_independent, F.quotient_digit_affine]
    change (a ^ w.length * h ^ Nat.ofDigits q (w.map Fin.val)) * (a * h ^ d.val) =
      a ^ (w.length + 1) * h ^ (d.val + q * Nat.ofDigits q (w.map Fin.val))
    calc
      (a ^ w.length * h ^ Nat.ofDigits q (w.map Fin.val)) * (a * h ^ d.val) =
          a ^ w.length *
            (h ^ Nat.ofDigits q (w.map Fin.val) * a) * h ^ d.val := by
              simp only [mul_assoc]
      _ = a ^ w.length * (a * h ^ (q * Nat.ofDigits q (w.map Fin.val))) * h ^ d.val := by
            rw [F.quotient_move_power hq]
      _ = a ^ (w.length + 1) * h ^ (d.val + q * Nat.ofDigits q (w.map Fin.val)) := by
            rw [← mul_assoc (a ^ w.length) a, ← pow_succ]
            rw [mul_assoc, ← pow_add,
              Nat.add_comm (q * Nat.ofDigits q (w.map Fin.val)) d.val]

/-- The finite order of the surviving increment. -/
def incrementOrder (hq : 2 ≤ q) : ℕ := orderOf (F.quotientHom hq (F.increment hq))

/-- The finite order of the surviving zero digit. -/
def zeroOrder (hq : 2 ≤ q) : ℕ := orderOf (F.quotientHom hq (F.zeroElement hq))

theorem incrementOrder_pos (hq : 2 ≤ q) : 0 < F.incrementOrder hq := orderOf_pos _

theorem zeroOrder_pos (hq : 2 ≤ q) : 0 < F.zeroOrder hq := orderOf_pos _

/-- Paper: b:aut-quotient. The arithmetic modulus is coprime to the
input base, because carrying conjugates the increment to its q-th power. -/
theorem incrementOrder_coprime (hq : 2 ≤ q) : (F.incrementOrder hq).Coprime q := by
  let a := F.quotientHom hq (F.zeroElement hq)
  let h := F.quotientHom hq (F.increment hq)
  have hc : SemiconjBy a (h ^ q) h := (F.quotient_carry hq).symm
  have heq : orderOf h / Nat.gcd (orderOf h) q = orderOf h := by
    simpa only [orderOf_pow] using SemiconjBy.orderOf_eq a hc
  have hp : 0 < orderOf h := orderOf_pos h
  have hg : 0 < Nat.gcd (orderOf h) q := Nat.gcd_pos_of_pos_left q hp
  change Nat.gcd (orderOf h) q = 1
  by_contra hn
  have hg1 : 1 < Nat.gcd (orderOf h) q := by omega
  have : orderOf h / Nat.gcd (orderOf h) q < orderOf h := Nat.div_lt_self hp hg1
  exact (ne_of_lt this) heq

end
end ResetFrame
end GelfondSarnak.Automata
