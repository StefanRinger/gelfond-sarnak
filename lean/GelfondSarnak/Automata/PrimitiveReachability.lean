import GelfondSarnak.Automata.ResetWord
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# The reachable residue product of a primitive presentation

The product with a residue automaton need not contain every state-residue
pair. The proofs below use exactly the class reachable from the initial
pair and prove that this class is strongly connected for coprime moduli.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

theorem repeatWord_succ_left {α : Type*} (w : List α) (n : ℕ) :
    repeatWord w (n + 1) = w ++ repeatWord w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change repeatWord w (n + 1) ++ w = w ++ (repeatWord w n ++ w)
    rw [ih, List.append_assoc]

namespace Automaton

variable {q : ℕ} {S : Type*} (M : Automaton q S)

/-- Reachability from the distinguished initial state. -/
def Reachable (s : S) : Prop := ∃ w : List (Fin q), M.run w M.initial = s

/-- Strong connectivity of the directed digit-transition graph. -/
def StronglyConnected : Prop := ∀ s t : S, ∃ w : List (Fin q), M.run w s = t

/-- Paper: b:aut-primitive-means. The primitive presentation used in
the paper: a genuine base, a zero-fixed initial state and strong connectivity. -/
structure PrimitivePresentation : Prop where
  base_ge_two : 2 ≤ q
  zero_loop : ∀ d : Fin q, d.val = 0 → M.step d M.initial = M.initial
  connected : M.StronglyConnected

theorem reachable_initial : M.Reachable M.initial := ⟨[], rfl⟩

theorem Reachable.run {s : S} (hs : M.Reachable s) (w : List (Fin q)) :
    M.Reachable (M.run w s) := by
  obtain ⟨v, rfl⟩ := hs
  exact ⟨v ++ w, M.run_append v w M.initial⟩

/-- The automaton restricted to its reachable states. -/
def reachablePart : Automaton q {s : S // M.Reachable s} where
  initial := ⟨M.initial, M.reachable_initial⟩
  step d s := ⟨M.step d s, by simpa using s.property.run M [d]⟩

@[simp] theorem reachablePart_initial_val : (M.reachablePart.initial : S) = M.initial := rfl

@[simp] theorem reachablePart_run_val (w : List (Fin q)) (s : {s : S // M.Reachable s}) :
    ((M.reachablePart.run w s) : S) = M.run w s := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => simpa only [run_cons, reachablePart] using ih (M.reachablePart.step d s)

/-- Append the most-significant-digit residue update to the state. -/
def residueProduct (R : ℕ) : Automaton q (S × ZMod R) where
  initial := (M.initial, 0)
  step d s := (M.step d s.1, (q : ZMod R) * s.2 + (d.val : ZMod R))

@[simp] theorem residueProduct_initial (R : ℕ) :
    (M.residueProduct R).initial = (M.initial, 0) := rfl

@[simp] theorem residueProduct_run_fst (R : ℕ) (w : List (Fin q)) (s : S × ZMod R) :
    ((M.residueProduct R).run w s).1 = M.run w s.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih => simpa only [run_cons, residueProduct] using ih ((M.residueProduct R).step d s)

theorem run_repeatWord_fixed {w : List (Fin q)} {s : S}
    (h : M.run w s = s) (n : ℕ) : M.run (repeatWord w n) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatWord_succ, M.run_append, ih, h]

end Automaton

section ResiduePermutations

variable {q R : ℕ}

/-- A coprime digit update is a permutation of the residue ring. -/
def residueDigitPerm (hc : Nat.Coprime q R) (d : Fin q) : Equiv.Perm (ZMod R) :=
  (Units.mulLeft (ZMod.unitOfCoprime q hc)).trans (Equiv.addRight (d.val : ZMod R))

@[simp] theorem residueDigitPerm_apply (hc : Nat.Coprime q R) (d : Fin q) (t : ZMod R) :
    residueDigitPerm hc d t = (q : ZMod R) * t + (d.val : ZMod R) := rfl

/-- The residue permutation of a word in reading order. -/
def residueWordPerm (hc : Nat.Coprime q R) : List (Fin q) → Equiv.Perm (ZMod R)
  | [] => 1
  | d :: w => residueWordPerm hc w * residueDigitPerm hc d

@[simp] theorem residueWordPerm_nil (hc : Nat.Coprime q R) :
    residueWordPerm hc [] = 1 := rfl

@[simp] theorem residueWordPerm_cons (hc : Nat.Coprime q R) (d : Fin q) (w : List (Fin q)) :
    residueWordPerm hc (d :: w) = residueWordPerm hc w * residueDigitPerm hc d := rfl

theorem residueWordPerm_append (hc : Nat.Coprime q R) (u v : List (Fin q)) :
    residueWordPerm hc (u ++ v) = residueWordPerm hc v * residueWordPerm hc u := by
  induction u with
  | nil => simp
  | cons d u ih => simp only [List.cons_append, residueWordPerm_cons, ih, mul_assoc]

theorem residueWordPerm_repeatWord (hc : Nat.Coprime q R) (w : List (Fin q)) (n : ℕ) :
    residueWordPerm hc (repeatWord w n) = residueWordPerm hc w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [repeatWord_succ, residueWordPerm_append, ih, pow_succ']

end ResiduePermutations

namespace Automaton

variable {q R : ℕ} {S : Type*} (M : Automaton q S)

theorem residueProduct_run_snd (hc : Nat.Coprime q R) (w : List (Fin q))
    (s : S × ZMod R) :
    ((M.residueProduct R).run w s).2 = residueWordPerm hc w s.2 := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih =>
    rw [run_cons, ih]
    rfl

/-- Paper: b:aut-primitive-means. Every reachable pair in a coprime
residue product has an actual return word to the initial pair. -/
theorem residueProduct_exists_return [NeZero R] (hc : Nat.Coprime q R)
    (hM : M.StronglyConnected) (s : S × ZMod R)
    (hs : (M.residueProduct R).Reachable s) :
    ∃ w : List (Fin q), (M.residueProduct R).run w s = (M.residueProduct R).initial := by
  classical
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := hM s.1 M.initial
  let z := u ++ v
  let p := residueWordPerm hc z
  have hp : 0 < orderOf p := orderOf_pos p
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hn' : orderOf p = n + 1 := hn
  have hz : M.run z M.initial = M.initial := by
    rw [M.run_append]
    have hu' := congrArg Prod.fst hu
    rw [M.residueProduct_run_fst] at hu'
    change M.run u M.initial = s.1 at hu'
    rw [hu']
    exact hv
  have hfull : (M.residueProduct R).run (repeatWord z (n + 1))
      (M.residueProduct R).initial = (M.residueProduct R).initial := by
    apply Prod.ext
    · simpa only [M.residueProduct_run_fst, residueProduct_initial] using
        M.run_repeatWord_fixed hz (n + 1)
    · rw [M.residueProduct_run_snd hc, residueWordPerm_repeatWord]
      rw [← hn', pow_orderOf_eq_one]
      rfl
  refine ⟨v ++ repeatWord z n, ?_⟩
  rw [← hu, ← (M.residueProduct R).run_append, ← List.append_assoc,
    ← repeatWord_succ_left]
  exact hfull

/-- Paper: b:aut-primitive-means. The reachable residue product is
strongly connected; this is proved and is not inferred merely from the
primitivity of the original transition matrix. -/
theorem residueProduct_reachablePart_connected [NeZero R] (hc : Nat.Coprime q R)
    (hM : M.StronglyConnected) : (M.residueProduct R).reachablePart.StronglyConnected := by
  intro s t
  obtain ⟨u, hu⟩ := M.residueProduct_exists_return hc hM s s.property
  obtain ⟨v, hv⟩ := t.property
  refine ⟨u ++ v, Subtype.ext ?_⟩
  rw [(M.residueProduct R).reachablePart_run_val, (M.residueProduct R).run_append, hu, hv]

/-- Paper: b:aut-primitive-means. The initial zero loop survives in
the reachable residue product. -/
theorem residueProduct_reachablePart_zero_loop (hM : M.PrimitivePresentation)
    (d : Fin q) (hd : d.val = 0) :
    (M.residueProduct R).reachablePart.step d (M.residueProduct R).reachablePart.initial =
      (M.residueProduct R).reachablePart.initial := by
  apply Subtype.ext
  apply Prod.ext
  · exact hM.zero_loop d hd
  · change (q : ZMod R) * 0 + (d.val : ZMod R) = 0
    simp [hd]

/-- Paper: b:aut-primitive-means. The actual reachable residue product
is a primitive presentation at every modulus coprime to the base. -/
theorem residueProduct_reachablePart_primitive [NeZero R] (hc : Nat.Coprime q R)
    (hM : M.PrimitivePresentation) :
    (M.residueProduct R).reachablePart.PrimitivePresentation :=
  ⟨hM.base_ge_two, M.residueProduct_reachablePart_zero_loop hM,
    M.residueProduct_reachablePart_connected hc hM.connected⟩

end Automaton
end GelfondSarnak.Automata
