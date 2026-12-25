import GelfondSarnak.Pisot.Greedy
import GelfondSarnak.Automata.Algebra

/-!
# Theorem `c:trace-address`: statement (Appendix C)

Paper, Section `sec:pisot`, Theorem `c:trace-address` ("Finite-state conversion of trace
addresses"), main clause, for a nonintegral Pisot base and reading high first.

An *address system* is a finite directed graph of address edges `e` with a start vertex
(its finite paths from the start form the regular language of addresses), integer costs
`U_e(i)` at the index `i`, and a finite terminal choice `b` at the last vertex with a label.
An address is a path `e_{k−1}, …, e_0` (high first) from the start together with a terminal
choice `b`; its value is `v = b + ∑_i U_{e_i}(i)`.

`TraceAddressTheorem`: if `U_e(i) = Tr(c_e β^i)` for `i ≥ i₀` with `c_e ∈ ℚ(β)`
(display (c:address-trace)), every `v ≥ 0` has an address and all addresses of `v` give the
same label `lab v`, then there are an integer `m ≥ 1` and a finite automaton reading the
genuine nonnegative greedy digits of `mv`, high first, which returns `lab v`; it ignores
additional high zeros (the output is the same for every admissible number `K + 1` of places).
The reversed reading of the paper ("It may read in either direction") is not part of this
formal statement.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

/-- An address system (Theorem `c:trace-address`): a finite directed graph of address edges
with a start vertex, integer costs `U_e(i)` and finite terminal choices with labels in `L`. -/
structure AddressSystem (L : Type) where
  /-- Vertices. -/
  V : Type
  /-- Address edges. -/
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  /-- Source of an edge. -/
  src : E → V
  /-- Target of an edge. -/
  tgt : E → V
  /-- The start vertex; addresses are paths from it. -/
  start : V
  /-- The integer cost `U_e(i)` of the edge `e` at the index `i`. -/
  cost : E → ℕ → ℤ
  /-- The terminal choices `b` at a vertex. -/
  term : V → Finset ℤ
  /-- The label of the terminal choice `b` at a vertex. -/
  label : V → ℤ → L

namespace AddressSystem

variable {L : Type} (A : AddressSystem L)

attribute [instance] AddressSystem.instFintypeV AddressSystem.instFintypeE

/-- `l` (high first) is a path from `x` ending at `y`. -/
def IsPathFrom : A.V → List A.E → A.V → Prop
  | x, [], y => x = y
  | x, e :: l, y => A.src e = x ∧ IsPathFrom (A.tgt e) l y

/-- The value `∑_i U_{e_i}(i)` of a path `e_{k−1}, …, e_0` (high first). -/
def pathValue : List A.E → ℤ
  | [] => 0
  | e :: l => A.cost e l.length + pathValue l

/-- `(l, y, b)` is an address of `v`: a path `l` from the start ending at `y`, a terminal choice
`b` at `y`, and `v = b + ∑_i U_{e_i}(i)`. -/
def IsAddress (v : ℤ) (l : List A.E) (y : A.V) (b : ℤ) : Prop :=
  A.IsPathFrom A.start l y ∧ b ∈ A.term y ∧ v = b + A.pathValue l

end AddressSystem

/-- Statement, proved as `traceAddressTheorem_holds` in `Pisot/TraceAddressProof.lean`
(Paper, Appendix C, Theorem `c:trace-address`, main clause, nonintegral Pisot base,
high-first reading). Let `β` be a nonintegral Pisot number and `A` an address system
whose costs satisfy (c:address-trace): `U_e(i) = Tr(c_e β^i)` for `i ≥ i₀`, `c_e ∈ ℚ(β)`.
Suppose every `v ≥ 0` has an address and all its addresses give the label `lab v`. Then
there are an integer `m ≥ 1` and a finite automaton reading the genuine nonnegative
greedy digits of `mv` (high first, at the places `K, …, 0` for any `K` with
`mv < β^{K+1}`, hence ignoring additional high zeros) which returns `lab v`. -/
def TraceAddressTheorem : Prop :=
  ∀ (β : ℝ), IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ (L : Type) (A : AddressSystem L) (i0 : ℕ) (c : A.E → Fld β),
    (∀ e i, i0 ≤ i → ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c e * gen β ^ i)) →
  ∀ lab : ℕ → L,
    (∀ v : ℕ, ∃ l y b, A.IsAddress v l y b) →
    (∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → A.label y b = lab v) →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ (S : Type) (_ : Fintype S) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → L),
      ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        lab v = o (M.run ((greedyDigitsAt β (m * v : ℕ) K).map (digitLetter ⌊β⌋₊)) M.initial)

end GelfondSarnak.Pisot
