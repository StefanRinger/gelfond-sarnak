import GelfondSarnak.Automata.PrimitiveReachability
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A common positive path length

Routing through the initial state and padding there by its zero loop gives
one length that works simultaneously for every ordered pair of states.
The bound is explicit in the finitely chosen return and outgoing words.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace Automaton

open scoped BigOperators

variable {q : ℕ} {S : Type*} (M : Automaton q S)

theorem run_replicate_fixed (d : Fin q) {s : S} (hs : M.step d s = s) (n : ℕ) :
    M.run (List.replicate n d) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, run_cons, hs, ih]

/-- Paper: b:aut-primitive-means. A strongly connected finite
automaton with a loop at its initial state has one positive path length
working for every ordered pair of states. -/
theorem exists_common_path_length [Fintype S] (hM : M.StronglyConnected)
    (d : Fin q) (hd : M.step d M.initial = M.initial) :
    ∃ b : ℕ, 0 < b ∧ ∀ s t : S, ∃ w : List (Fin q),
      w.length = b ∧ M.run w s = t := by
  classical
  let u : S → List (Fin q) := fun s => Classical.choose (hM s M.initial)
  have hu : ∀ s : S, M.run (u s) s = M.initial := fun s =>
    Classical.choose_spec (hM s M.initial)
  let v : S → List (Fin q) := fun t => Classical.choose (hM M.initial t)
  have hv : ∀ t : S, M.run (v t) M.initial = t := fun t =>
    Classical.choose_spec (hM M.initial t)
  let b := 1 + (∑ s : S, (u s).length) + ∑ t : S, (v t).length
  refine ⟨b, by dsimp [b]; omega, ?_⟩
  intro s t
  have hs : (u s).length ≤ ∑ x : S, (u x).length :=
    Finset.single_le_sum (f := fun x : S => (u x).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have ht : (v t).length ≤ ∑ x : S, (v x).length :=
    Finset.single_le_sum (f := fun x : S => (v x).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  let k := b - ((u s).length + (v t).length)
  refine ⟨u s ++ List.replicate k d ++ v t, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    dsimp [k, b]
    omega
  · rw [M.run_append, M.run_append, hu, M.run_replicate_fixed d hd, hv]

/-- Paper: b:aut-primitive-means. Every primitive presentation has a
common positive transition length. -/
theorem PrimitivePresentation.exists_common_path_length [Fintype S]
    (hM : M.PrimitivePresentation) :
    ∃ b : ℕ, 0 < b ∧ ∀ s t : S, ∃ w : List (Fin q),
      w.length = b ∧ M.run w s = t := by
  let d : Fin q := ⟨0, by have := hM.base_ge_two; omega⟩
  exact M.exists_common_path_length hM.connected d (hM.zero_loop d rfl)

/-- Paper: b:aut-primitive-means. The actual reachable coprime
residue product has a common positive transition length. -/
theorem residueProduct_common_path_length [Fintype S] {R : ℕ} [NeZero R]
    (hc : Nat.Coprime q R) (hM : M.PrimitivePresentation) :
    ∃ b : ℕ, 0 < b ∧
      ∀ s t : {x : S × ZMod R // (M.residueProduct R).Reachable x},
        ∃ w : List (Fin q), w.length = b ∧
          (M.residueProduct R).reachablePart.run w s = t := by
  classical
  exact (M.residueProduct_reachablePart_primitive hc hM).exists_common_path_length _

end Automaton
end GelfondSarnak.Automata
