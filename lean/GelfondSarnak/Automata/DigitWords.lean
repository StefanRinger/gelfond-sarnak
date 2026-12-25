import GelfondSarnak.Automata.MSDState
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-!
# Exact fixed-length digit enumeration

Every fixed-length most-significant-digit word corresponds bijectively to
one residue below the appropriate base power. The equivalence remembers
the actual digit positions, and is used to identify complete numerical
blocks with finite Markov word averages.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Separate the leading digit from the rest of a fixed-length word. -/
def wordHeadTailEquiv (q n : ℕ) :
    (Fin (n + 1) → Fin q) ≃ Fin q × (Fin n → Fin q) where
  toFun w := (w 0, Fin.tail w)
  invFun x := Fin.cons x.1 x.2
  left_inv w := Fin.cons_self_tail w
  right_inv x := by simp

/-- The exact numerical encoding of a fixed-length most-significant word. -/
def wordValueEquiv (q : ℕ) : (n : ℕ) → (Fin n → Fin q) ≃ Fin (q ^ n)
  | 0 =>
    ({ toFun := fun _ => (0 : Fin 1)
       invFun := fun _ => Fin.elim0
       left_inv := fun _ => by funext i; exact Fin.elim0 i
       right_inv := fun _ => Subsingleton.elim _ _ } :
        (Fin 0 → Fin q) ≃ Fin 1).trans (finCongr (pow_zero q).symm)
  | n + 1 =>
    (wordHeadTailEquiv q n).trans
      ((Equiv.prodCongr (Equiv.refl (Fin q)) (wordValueEquiv q n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' q n).symm)))

/-- Paper: b:aut-primitive-means. The finite word equivalence is the
ordinary base value of the actual most-significant-first digit list. -/
theorem wordValueEquiv_value (q n : ℕ) (w : Fin n → Fin q) :
    (wordValueEquiv q n w).val = msdAppendValue 0 (List.ofFn w) := by
  induction n with
  | zero => simp [wordValueEquiv]
  | succ n ih =>
    rw [wordValueEquiv]
    change (wordValueEquiv q n (Fin.tail w)).val + q ^ n * (w 0).val = _
    rw [List.ofFn_succ, msdAppendValue_cons]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [msdAppendValue_affine, List.length_ofFn, ih]
    exact Nat.add_comm _ _

theorem wordValueEquiv_symm_value (q n : ℕ) (d : Fin (q ^ n)) :
    msdAppendValue 0 (List.ofFn ((wordValueEquiv q n).symm d)) = d.val := by
  rw [← wordValueEquiv_value, Equiv.apply_symm_apply]

namespace Automaton

variable {q : ℕ} {S : Type*} (M : Automaton q S)

/-- Paper: b:aut-primitive-means. Every complete numerical block is
exactly a uniform fixed-length suffix experiment from the actual prefix
state, including prefixes and suffixes containing leading zeros. -/
theorem msdState_base_block (hq : 2 ≤ q)
    (hzero : ∀ d : Fin q, d.val = 0 → M.step d M.initial = M.initial)
    (m n : ℕ) (d : Fin (q ^ n)) :
    M.msdState hq (q ^ n * m + d.val) =
      M.run (List.ofFn ((wordValueEquiv q n).symm d)) (M.msdState hq m) := by
  rw [← M.msdState_append_word hq hzero]
  congr 1
  rw [msdAppendValue_affine, List.length_ofFn, wordValueEquiv_symm_value]

end Automaton
end GelfondSarnak.Automata
