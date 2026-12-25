import GelfondSarnak.Automata.ResetCounting
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-! # Exact reset counting for complete digit words -/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped Classical

/-- Separate complete disjoint trials and the final incomplete suffix. -/
def splitDigitBlocks (q m r t : ℕ) :
    DigitBlock q (m * r + t) ≃
      (Fin m → DigitBlock q r) × DigitBlock q t :=
  ((finSumFinEquiv.symm.arrowCongr (Equiv.refl (Fin q))).trans
    (Equiv.sumArrowEquivProdArrow (Fin (m * r)) (Fin t) (Fin q))).trans
      (Equiv.prodCongr
        ((finProdFinEquiv.symm.arrowCongr (Equiv.refl (Fin q))).trans
          (Equiv.curry (Fin m) (Fin r) (Fin q)))
        (Equiv.refl _))

/-- Missing the reset at each disjoint cut in an actual digit word. -/
def MissesCompleteBlocks {q r : ℕ} (z : DigitBlock q r) (m t : ℕ)
    (w : DigitBlock q (m * r + t)) : Prop :=
  MissesAtCuts z m (splitDigitBlocks q m r t w).1

/-- Missing the fixed word at every possible starting position. -/
def AvoidsReset {q r L : ℕ} (z : DigitBlock q r) (w : DigitBlock q L) : Prop :=
  ∀ (start : ℕ) (hstart : start + r ≤ L),
    (fun i : Fin r => w ⟨i.val + start, by omega⟩) ≠ z

/-- Paper: thm:automatic-prime. Splitting digits preserves their
actual positions, with the low complete blocks first. -/
theorem splitDigitBlocks_apply (q m r t : ℕ)
    (w : DigitBlock q (m * r + t)) (j : Fin m) (i : Fin r) :
    (splitDigitBlocks q m r t w).1 j i =
      w ⟨i.val + r * j.val, by
        have h := Nat.mul_le_mul_right r j.isLt
        nlinarith [i.isLt]⟩ := rfl

/-- Paper: thm:automatic-prime. A word which avoids every occurrence
also fails each disjoint trial. -/
theorem avoidsReset_missesCompleteBlocks {q r m t : ℕ} (z : DigitBlock q r)
    (w : DigitBlock q (m * r + t)) (hw : AvoidsReset z w) :
    MissesCompleteBlocks z m t w := by
  intro j
  have hj : r * j.val + r ≤ m * r + t := by
    have h := Nat.mul_le_mul_right r j.isLt
    nlinarith
  convert hw (r * j.val) hj using 1
  funext i
  exact splitDigitBlocks_apply q m r t w j i

/-- Exact separation of an arbitrary prefix condition from a free suffix. -/
def prefixConditionEquiv {α β : Type*} (p : α → Prop) :
    {x : α × β // p x.1} ≃ {x : α // p x} × β where
  toFun x := (⟨x.1.1, x.2⟩, x.1.2)
  invFun x := ⟨(x.1.1, x.2), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Paper: thm:automatic-prime. The exact number of words failing
all disjoint reset trials includes the unrestricted final suffix. -/
theorem card_missesCompleteBlocks {q r : ℕ} (z : DigitBlock q r) (m t : ℕ) :
    Fintype.card {w : DigitBlock q (m * r + t) // MissesCompleteBlocks z m t w} =
      (q ^ r - 1) ^ m * q ^ t := by
  classical
  let e : {w : DigitBlock q (m * r + t) // MissesCompleteBlocks z m t w} ≃
      {x : (Fin m → DigitBlock q r) × DigitBlock q t // MissesAtCuts z m x.1} :=
    Equiv.subtypeEquivOfSubtype
      (p := fun x : (Fin m → DigitBlock q r) × DigitBlock q t => MissesAtCuts z m x.1)
      (splitDigitBlocks q m r t)
  calc
    _ = Fintype.card
        {x : (Fin m → DigitBlock q r) × DigitBlock q t // MissesAtCuts z m x.1} :=
      Fintype.card_congr e
    _ = Fintype.card
        ({blocks : Fin m → DigitBlock q r // MissesAtCuts z m blocks} × DigitBlock q t) :=
      Fintype.card_congr (prefixConditionEquiv _)
    _ = _ := by rw [Fintype.card_prod, card_avoiding_blocks, card_digitBlock]

/-- Paper: thm:automatic-prime, b:finite-window. Uniform cardinal
bound for all words which fail to contain the actual reset word. -/
theorem card_avoidsReset_le {q r : ℕ} (z : DigitBlock q r) (m t : ℕ) :
    Fintype.card {w : DigitBlock q (m * r + t) // AvoidsReset z w} ≤
      (q ^ r - 1) ^ m * q ^ t := by
  classical
  calc
    _ ≤ Fintype.card {w : DigitBlock q (m * r + t) // MissesCompleteBlocks z m t w} :=
      Fintype.card_subtype_mono _ _ fun w hw =>
        avoidsReset_missesCompleteBlocks z w hw
    _ = _ := card_missesCompleteBlocks z m t

end GelfondSarnak.Automata
