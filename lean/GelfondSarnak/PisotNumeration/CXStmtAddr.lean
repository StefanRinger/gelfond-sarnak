import GelfondSarnak.PisotNumeration.CXStmtConcl
import GelfondSarnak.Pisot.TraceAddress

/-!
# Case 3, regular trace-address systems

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-orbit`, case 3: "a finite-valued output
of any fixed deterministic automaton, read in either direction, on [...] any regular
trace-address system satisfying Theorem `c:trace-address`, with a nonintegral Pisot base. A
prescribed value at zero and deletion of leading zeros are allowed." The prime limits of
Theorem `c:finite-state-primes` are asserted for the same sequences.

## Objects

* An address system `A : Pisot.AddressSystem L` (Theorem `c:trace-address`): a finite graph of
  address edges with a start vertex, integer costs `U_e(i)` and terminal choices `b` at the end
  vertex. An address of `v` is a path `e_{k−1}, …, e_0` (high first) from the start, ending at
  `y`, with a terminal choice `b ∈ term y` and `v = b + ∑_i U_{e_i}(i)`.
* The automaton on the addresses: a finite state set `S`, an initial state `s₀`, transitions
  `δ : E → S → S` on the address edges, a direction `dir`, and an output
  `out : S → V → ℤ → ℂ` that also sees the end vertex and the terminal choice.
  `cxstmtRead δ s₀ dir l` is the state after reading the path `l` high first
  (`dir = .highFirst`, `e_{k−1}` first) or low first (`dir = .lowFirst`, `e_0` first).
  Deletion of leading zero edges is a property of the automaton (any convention of this kind is
  again a high-first automaton on the addresses, Section `c:frames`), so it needs no separate
  clause.
* The hypotheses of `c:trace-address`: the costs satisfy (c:address-trace)
  `U_e(i) = Tr(c_e β^i)` for `i ≥ i₀`, every `v ≥ 0` has an address, and all addresses of `v`
  give the same output `a(v)`.
* The prescribed value at zero is `cxstmtPrescribe a z`.

## Statements

* `CXStmtOrbitCase3`: the power estimate (`CXStmtOrbPower`) for these sequences.
* `CXStmtOrbitQualCase3`: the qualitative clause (`CXStmtOrbQual`).
* `CXStmtPrimesCase3`: the prime limits (`CXStmtPartThreeConcl`, base norm `N_β`).

They are proved from the case-1 statements in `CXAdrMain.lean`. This file contains only
definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The hypotheses of case 3 of c:finite-state-orbit on the sequence `a`: the address system
`A` has exact eventual traces (c:address-trace) in the base `β`, every `v ≥ 0` has an address,
and every address of `v` gives the output `a(v)` of the automaton `(s₀, δ, dir, out)`. -/
def CXStmtAdrHyp (β : ℝ) {L : Type} (A : AddressSystem L) {S : Type} (s₀ : S)
    (δ : A.E → S → S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) (a : ℕ → ℂ) : Prop :=
  (∃ (i0 : ℕ) (cE : A.E → Fld β), ∀ e i, i0 ≤ i →
      ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (cE e * gen β ^ i)) ∧
  (∀ v : ℕ, ∃ l y b, A.IsAddress v l y b) ∧
  (∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → out (cxstmtRead δ s₀ dir l) y b = a v)

/-- Paper: c:finite-state-orbit, case 3 (power part). Let `β` be a nonintegral Pisot number,
`A` a regular trace-address system with exact eventual traces in `β` (c:address-trace), and
`a(v)` the output of a fixed automaton read in either direction on the addresses of `v`
(seeing the end vertex and the terminal choice), the same for all addresses of `v`. Then, with
any prescribed value at zero, the power estimate eq:main-pisot-orbit holds. -/
def CXStmtOrbitCase3 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ (L : Type) (A : AddressSystem L) (S : Type) [Fintype S] [DecidableEq S] (s₀ : S)
    (δ : A.E → S → S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) (a : ℕ → ℂ),
    CXStmtAdrHyp β A s₀ δ dir out a → ∀ z : Option ℂ, CXStmtOrbPower (cxstmtPrescribe a z)

/-- Paper: c:finite-state-orbit, case 3 (qualitative part), for the sequences of
`CXStmtOrbitCase3`. -/
def CXStmtOrbitQualCase3 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ (L : Type) (A : AddressSystem L) (S : Type) [Fintype S] [DecidableEq S] (s₀ : S)
    (δ : A.E → S → S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) (a : ℕ → ℂ),
    CXStmtAdrHyp β A s₀ δ dir out a → ∀ z : Option ℂ, CXStmtOrbQual (cxstmtPrescribe a z)

/-- Paper: c:finite-state-primes for case 3 of c:finite-state-orbit: the prime limits
(cylinder part with the moduli `M₀N_β^R`, continuous part, progression-mean clause) for the
sequences of `CXStmtOrbitCase3`. -/
def CXStmtPrimesCase3 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ (L : Type) (A : AddressSystem L) (S : Type) [Fintype S] [DecidableEq S] (s₀ : S)
    (δ : A.E → S → S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) (a : ℕ → ℂ),
    CXStmtAdrHyp β A s₀ δ dir out a →
    ∀ z : Option ℂ, CXStmtPartThreeConcl (cxstmtPrescribe a z) (cfprmNβ β)

end GelfondSarnak.PisotNumeration
