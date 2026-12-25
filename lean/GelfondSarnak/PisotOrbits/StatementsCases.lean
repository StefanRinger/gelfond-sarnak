import GelfondSarnak.PisotOrbits.StatementsExtra
import GelfondSarnak.PisotNumeration.CXStmtSystems
import GelfondSarnak.PisotNumeration.CXStmtAddr

/-!
# The literal modulus for cases 2 and 3

Paper, Theorem `c:finite-state-primes`: "Let `a` be any sequence in Theorem
c:finite-state-orbit [...] For the product machine reading `F`, take `D₀` as in Section
c:terminal, and put `M_R = C_{β,c}D₀N_β^R`". The theorem does not fix the machine reading `F`.
Literal reading used here: `a` has a representation `a = creadSeq β c A o dir z` by a reading
machine `A` (genuine greedy digits of `v/c`), and there is `C_{β,c} > 0` such that for every
frame of the product machine of `A` the cylinder clause holds with `M₀ = C_{β,c} · D₀`
(`CFinStateLitRep`).

* `CFinStatePrimesModulusAddrStatement`: case 3, regular trace-address systems (the reduction of
  the paper's proof, "reduced by Theorem c:trace-address to the first case with `c = 1/m`");
* `CFinStatePrimesModulusRankStatement`: case 2, trace-rank systems. Deviation in the proof
  route: the representation is the one of the reduction ranks → trace addresses → case 1
  (`PisotNumeration.cxrnk_hyp`), so `D₀` is the one of the reduced machine, not of the unranking machine
  of the paper's proof (`c:rank-reading`);
* `CFinStatePrimesModulusOstStatement`: eventually periodic Ostrowski systems (base a quadratic
  unit, `N = 1`);
* `CFinStatePrimesModulusQuadStatement`: complete finite quadratic-unit expansions (`N = 1`).

This file contains only definitions; the statements are proved in `PisotOrbits/FrameCases.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, for one sequence `a` in the base
`β` with norm modulus `N`: a representation `a = creadSeq β c A o dir z` by a reading machine
`A`, and `C_{β,c} > 0` such that for every cylinder width `h`, every `Φ` and every frame `Fr` of
the product machine `cprodMachine h (lowFirst (creadHigh A dir))` reading `F`, the cylinder
clause holds with `M₀ = C_{β,c} · ord Ξ_Fr(1)`. -/
def CFinStateLitRep (β : ℝ) (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ c : Fld β, 0 < (c : ℝ) ∧ ∃ Cβc : ℕ, 0 < Cβc ∧
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ), a = creadSeq β (c : ℝ) A o dir z ∧
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ)
      (Fr : PisotFrame (cprodMachine h (lowFirst (creadHigh A dir))) β),
      CXStmtPrmCylOneAt a N (Cβc * Fr.D0 (Nat.succ_pos _)) h Φ

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, case 3 of
`c:finite-state-orbit`: a finite-state output on the addresses of a regular trace-address system
(`PisotNumeration.CXStmtAdrHyp`) in a nonintegral Pisot base `β`, with a prescribed value at zero. -/
def CFinStatePrimesModulusAddrStatement : Prop :=
  ∀ (β : ℝ), IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ (L : Type) (A : AddressSystem L) (S : Type) [Fintype S] [DecidableEq S] (s₀ : S)
    (δ : A.E → S → S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) (a : ℕ → ℂ) (z : Option ℂ),
    CXStmtAdrHyp β A s₀ δ dir out a → CFinStateLitRep β (cxstmtPrescribe a z) (cfprmNβ β)

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, case 2 of
`c:finite-state-orbit`: the trace-rank systems of `PisotNumeration.CXStmtIsRank` (positive multiplicities,
`G_i = Tr(cβ^i)` for `i ≥ i₀`, c:rank-trace), a finite-state output on the rank objects with the
terminal cap and the copy, with a prescribed value at zero. -/
def CFinStatePrimesModulusRankStatement : Prop :=
  ∀ (β : ℝ) (hβ : IsPisot β), (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ m : ℝ → ℕ, (∀ y ∈ caps β, 0 < m y) → ∀ c : Fld β, 0 < (c : ℝ) →
    @CRankTrace β ⟨hβ.1⟩ m c →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (δ : Fin (⌊β⌋₊ + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℝ → ℕ → ℂ) (z : Option ℂ),
    CFinStateLitRep β (cxstmtPrescribe (cxstmtRankSeq β m δ s₀ dir o) z) (cfprmNβ β)

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, for the eventually periodic
Ostrowski systems of `PisotNumeration.CXStmtIsOst` (Corollary `c:ostrowski-automata`, "Its prime-cylinder
limits are given by Theorem c:finite-state-primes"): the base is a quadratic unit, `N = 1`. -/
def CFinStatePrimesModulusOstStatement : Prop :=
  ∀ u : ℕ → ℂ, CXStmtIsOst u → ∃ q : CQuadData, CFinStateLitRep q.β u 1

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, for the complete finite
quadratic-unit expansions of `PisotNumeration.CXStmtIsQuad` (unit base, `N = 1`). -/
def CFinStatePrimesModulusQuadStatement : Prop :=
  ∀ (q : CQuadData) (S : Type) [Fintype S] [DecidableEq S]
    (δ : Option (Fin (⌊q.β⌋₊ + 1)) → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℂ)
    (z : Option ℂ), CFinStateLitRep q.β (cxstmtPrescribe (cxstmtQuadSeq q δ s₀ dir o) z) 1

end GelfondSarnak.PisotOrbits
