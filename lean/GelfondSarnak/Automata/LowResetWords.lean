import GelfondSarnak.Automata.ResetProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Actual low digit words of integer polynomial values

The residue ring is identified with its least nonnegative representative,
and the resulting word uses least-significant-first place values. Integer
inputs and negative polynomial values are reduced in the residue ring.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open scoped Classical BigOperators Topology

/-- Residues modulo a base power are exactly the padded digit words. -/
def residueWordEquiv {q : ℕ} (hq : 0 < q) (L : ℕ) :
    ZMod (q ^ L) ≃ DigitBlock q L := by
  letI : NeZero (q ^ L) := ⟨pow_ne_zero _ hq.ne'⟩
  exact (ZMod.finEquiv (q ^ L)).toEquiv.symm.trans finFunctionFinEquiv.symm

/-- Paper: thm:automatic-prime. The finite-ring representative is
the least nonnegative representative, not an arbitrary enumeration. -/
theorem zmod_finEquiv_symm_val (M : ℕ) [NeZero M] (y : ZMod M) :
    ((ZMod.finEquiv M).symm y).val = y.val := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ M => rfl

/-- Paper: thm:automatic-prime. The low word has the actual positional
value of the least nonnegative residue, with all high zero padding included. -/
theorem residueWordEquiv_value {q : ℕ} (hq : 0 < q) (L : ℕ) (y : ZMod (q ^ L)) :
    (∑ i : Fin L, ((residueWordEquiv hq L y i).val) * q ^ i.val) = y.val := by
  letI : NeZero (q ^ L) := ⟨pow_ne_zero _ hq.ne'⟩
  rw [← finFunctionFinEquiv_apply]
  have h : finFunctionFinEquiv (residueWordEquiv hq L y) =
      (ZMod.finEquiv (q ^ L)).symm y := by
    simp only [residueWordEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [h]
  exact zmod_finEquiv_symm_val _ y

/-- A target residue is bad exactly when its actual low digit word misses
the given reset at every possible starting position. -/
def lowResetResidue {q r : ℕ} (hq : 0 < q) (z : DigitBlock q r) (L : ℕ)
    (y : ZMod (q ^ L)) : Prop :=
  AvoidsReset z (residueWordEquiv hq L y)

/-- Paper: thm:automatic-prime. The bad-residue cardinality is exactly
the bad-word cardinality used by the disjoint-trial estimate. -/
theorem card_lowResetResidue {q r : ℕ} (hq : 0 < q) (z : DigitBlock q r) (L : ℕ) :
    Nat.card {y : ZMod (q ^ L) // lowResetResidue hq z L y} =
      Fintype.card {w : DigitBlock q L // AvoidsReset z w} := by
  have h := Nat.card_congr (Equiv.subtypeEquivOfSubtype
    (p := fun w : DigitBlock q L => AvoidsReset z w) (residueWordEquiv hq L))
  exact h.trans Nat.card_eq_fintype_card

/-- Paper: thm:automatic-prime. The true residue set satisfies the same
reset failure bound as the digit-word space. -/
theorem lowResetResidue_fraction_le {q r : ℕ} (hq : 0 < q)
    (z : DigitBlock q r) (L : ℕ) :
    (Nat.card {y : ZMod (q ^ L) // lowResetResidue hq z L y} : ℝ) / (q : ℝ) ^ L ≤
      resetProbability q r L := by
  rw [card_lowResetResidue]
  exact avoidsReset_fraction_le hq z L

/-- The actual low-reset exception predicate on all integer inputs. -/
def polynomialLowResetException {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) (n : ℤ) : Prop :=
  lowResetResidue hq z L
    ((P.map (Int.castRingHom (ZMod (q ^ L)))).eval (n : ZMod (q ^ L)))

/-- The exception density over one complete period of natural inputs. -/
def polynomialLowResetDensity {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) : ℝ :=
  (Fintype.card {n : Fin (q ^ L) // lowResetResidue hq z L
    ((P.map (Int.castRingHom (ZMod (q ^ L)))).eval (n.val : ZMod (q ^ L)))} : ℝ) /
      (q : ℝ) ^ L

/-- Paper: thm:automatic-prime. Reduction of the polynomial agrees
with reduction of its integer value, including negative values. -/
theorem polynomialLowResetException_intValue {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) (n : ℤ) :
    polynomialLowResetException hq P z L n ↔
      lowResetResidue hq z L ((P.eval n : ℤ) : ZMod (q ^ L)) := by
  unfold polynomialLowResetException
  have he : (P.map (Int.castRingHom (ZMod (q ^ L)))).eval (n : ZMod (q ^ L)) =
      ((P.eval n : ℤ) : ZMod (q ^ L)) :=
    Polynomial.eval_map_apply (p := P) (f := Int.castRingHom (ZMod (q ^ L))) n
  rw [he]

/-- Paper: thm:automatic-prime. The actual exception set is periodic
modulo the full base power on the entire integer line. -/
theorem polynomialLowResetException_periodic {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) :
    Function.Periodic (polynomialLowResetException hq P z L) (q ^ L : ℕ) := by
  intro n
  have he : ((n + (q ^ L : ℕ) : ℤ) : ZMod (q ^ L)) = (n : ZMod (q ^ L)) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  simp only [polynomialLowResetException, he]

/-- Paper: thm:automatic-prime. The finite exception density is nonnegative. -/
theorem polynomialLowResetDensity_nonneg {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) :
    0 ≤ polynomialLowResetDensity hq P z L := by
  exact div_nonneg (Nat.cast_nonneg _) (block_card_pos hq L).le

/-- Paper: thm:automatic-prime. The finite exception density is at most one. -/
theorem polynomialLowResetDensity_le_one {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) :
    polynomialLowResetDensity hq P z L ≤ 1 := by
  unfold polynomialLowResetDensity
  apply (div_le_one (block_card_pos hq L)).mpr
  have hc : Fintype.card {n : Fin (q ^ L) // lowResetResidue hq z L
      ((P.map (Int.castRingHom (ZMod (q ^ L)))).eval (n.val : ZMod (q ^ L)))} ≤ q ^ L := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun n : Fin (q ^ L) =>
      lowResetResidue hq z L
        ((P.map (Int.castRingHom (ZMod (q ^ L)))).eval (n.val : ZMod (q ^ L))))
  exact_mod_cast hc

end
end GelfondSarnak.Automata
