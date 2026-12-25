import GelfondSarnak.Automata.HeterogeneousIteration
import GelfondSarnak.Carry.Tree

/-!
# Exact radix composition of actual framed words

The input equivalence is the literal quotient/remainder radix
equivalence. The full decoded word is its low word followed by the
carry-adjusted high word. Images, all bounded carries and the actual
framed transition arrays therefore compose in the prescribed order.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:finite-window. The literal fixed-length input word
splits at any radix cut, including truncated upper input and high zeros. -/
theorem fixedLSDWord_split {q : ℕ} (hq : 2 ≤ q) (l k n : ℕ) :
    fixedLSDWord (q := q) (by omega) (l + k) n =
      fixedLSDWord (q := q) (by omega) l n ++ fixedLSDWord (q := q) (by omega) k (n / q ^ l) := by
  apply fixedLSDWord_eq_of_length_value hq
  · simp only [List.length_append, fixedLSDWord_length]
  · rw [lsdWordValue_append, fixedLSDWord_length, fixedLSDWord_value, fixedLSDWord_value]
    rw [pow_add, Nat.mod_mul]

/-- Paper: b:finite-window. A low residue and an arbitrary high
integer decode into their actual two successive window words. -/
theorem fixedLSDWord_add_mul {q : ℕ} (hq : 2 ≤ q) (l k low high : ℕ)
    (hlow : low < q ^ l) :
    fixedLSDWord (q := q) (by omega) (l + k) (low + q ^ l * high) =
      fixedLSDWord (q := q) (by omega) l low ++ fixedLSDWord (q := q) (by omega) k high := by
  rw [fixedLSDWord_split hq, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < q) l),
    Nat.div_eq_of_lt hlow, Nat.zero_add]
  congr 1
  apply fixedLSDWord_congr
  exact Nat.add_mul_mod_self_left low (q ^ l) high

/-- The literal joined offset for arbitrary foreign index types. -/
def joinFramedOffsets {O : Type*} {R T : ℕ} (hR : 0 < R)
    (low : O → Fin R) (high : O → Fin T) : O → Fin (R * T) :=
  fun o => (finLowHighEquiv R T hR).symm (low o, high o)

/-- Paper: b:finite-window. The original joined input has the
exact low emitted word and carry-adjusted upper input at each vertex. -/
theorem carryTotal_join_scalar {a R T : ℕ} (hR : 0 < R)
    (u : CarryInput a R) (v : CarryInput a T) (d : Fin R) (D : Fin T)
    (r : ℕ) (vertex : CubeVertex a) :
    carryTotal (joinCarryInput hR u v).1.val
      (fun i => ((joinCarryInput hR u v).2 i).val)
      ((finLowHighEquiv R T hR).symm (d, D)).val r vertex =
      carryRemainder R u.1.val (fun i => (u.2 i).val) d.val r vertex +
        R * carryTotal v.1.val (fun i => (v.2 i).val) D.val
          (carryQuotient R u.1.val (fun i => (u.2 i).val) d.val r vertex) vertex := by
  have hlow := carryRemainder_add_mul_carryQuotient R u.1.val
    (fun i => (u.2 i).val) d.val r vertex
  change carryTotal (u.1.val + R * v.1.val)
    (fun i => (u.2 i).val + R * (v.2 i).val) (d.val + R * D.val) r vertex = _
  simp only [carryTotal, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  nlinarith

/-- Paper: b:finite-window. The actual joined cube-input word is
exactly the low word followed by its actual upper carry-adjusted word. -/
theorem fixedLSDWord_join {q a : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k))
    (d : Fin (q ^ l)) (D : Fin (q ^ k)) (r : ℕ) (vertex : CubeVertex a) :
    fixedLSDWord (q := q) (by omega) (l + k)
      (carryTotal (joinCarryInput (pow_pos (by omega : 0 < q) l) u v).1.val
        (fun i => ((joinCarryInput (pow_pos (by omega : 0 < q) l) u v).2 i).val)
        ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (d, D)).val
        r vertex) =
      fixedLSDWord (q := q) (by omega) l (carryTotal u.1.val (fun i => (u.2 i).val) d.val r vertex) ++
        fixedLSDWord (q := q) (by omega) k (carryTotal v.1.val (fun i => (v.2 i).val) D.val
          (carryQuotient (q ^ l) u.1.val (fun i => (u.2 i).val) d.val r vertex) vertex) := by
  rw [carryTotal_join_scalar, fixedLSDWord_add_mul hq l k _ _
    (carryRemainder_lt (pow_pos (by omega : 0 < q) l) _ _ _ _ _)]
  congr 1
  apply fixedLSDWord_congr
  exact Nat.mod_mod _ _

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- The actual word transition with its independent explicit numerical modulus. -/
def framedWordConfiguration {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R)
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin R)
    (choice : CarryInput a R) : F.FramedControlConfiguration Ff a :=
  ((fun vertex => F.act (state.1 vertex) (fixedLSDWord (q := q) (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex))),
    (fun o vertex => (Ff o).act (state.2.1 o vertex) (fixedLSDWord (q := q) (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val)
        (offset o).val (state.2.2.2 o vertex).val vertex))),
    (fun vertex => ⟨carryQuotient R choice.1.val (fun i => (choice.2 i).val)
      0 (state.2.2.1 vertex).val vertex,
      Nat.lt_succ_of_le (carryQuotient_le hR choice.1.isLt
        (fun i => (choice.2 i).isLt) hR (Nat.le_of_lt_succ (state.2.2.1 vertex).isLt) vertex)⟩),
    (fun o vertex => ⟨carryQuotient R choice.1.val (fun i => (choice.2 i).val)
      (offset o).val (state.2.2.2 o vertex).val vertex,
      Nat.lt_succ_of_le (carryQuotient_le hR choice.1.isLt
        (fun i => (choice.2 i).isLt) (offset o).isLt
        (Nat.le_of_lt_succ (state.2.2.2 o vertex).isLt) vertex)⟩))

/-- The actual word-transition array on the heterogeneous frame bases. -/
def framedWordAction {a R : ℕ} (hq : 2 ≤ q) (length : ℕ)
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin R)
    (choice : CarryInput a R) : F.FramedControlGroup Ff a :=
  F.fullWordChoice Ff state.1 state.2.1
    (fun _ vertex => fixedLSDWord (q := q) (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex))
    (fun _ o vertex => fixedLSDWord (q := q) (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val)
        (offset o).val (state.2.2.2 o vertex).val vertex)) ()

/-- Paper: b:finite-window. The numerical configuration used by
the radix identity is exactly the configuration of the contracted block. -/
theorem framedWordConfiguration_block {a : ℕ} (hq : 2 ≤ q) (b : ℕ)
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin (q ^ b))
    (choice : CarryInput a (q ^ b)) :
    F.framedWordConfiguration Ff hq b (pow_pos (by omega : 0 < q) b) state offset choice =
      F.framedConfigurationStep Ff hq b state offset choice := rfl

/-- Paper: b:finite-window. The literal word action used in
radix composition is the actual action whose left quotients contract. -/
theorem framedWordAction_block {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)
    (hq : 2 ≤ q) (b : ℕ) (state : F.FramedControlConfiguration Ff a)
    (offset : O → Fin (q ^ b)) (choice : CarryInput a (q ^ b)) :
    F.framedWordAction Ff hq b state offset choice =
      geometry.numericalControlActions Ff hq b state.1 state.2.1 offset
        state.2.2.1 state.2.2.2 choice := rfl

end ResetFrame
end
end GelfondSarnak.Automata
