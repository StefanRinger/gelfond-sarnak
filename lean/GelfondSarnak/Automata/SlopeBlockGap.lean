import GelfondSarnak.Automata.SlopeEntry
import GelfondSarnak.Automata.HeterogeneousBlock

/-!
# The block of two slopes and its strict gap statement

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": "For one
block of `b` digits with incoming images and carries fixed, an input tuple `ν` yields a tensor
unitary `M_ν` and outgoing images and carries `t_ν`. […] We will exhibit a subset with common
outgoing data whose left quotients `M_ν M_{ν'}^{-1}` have no common nonzero fixed vector."

* `SlopeBlockConfiguration`: minimal images of the reference label (slope `c`) and of the other
  label (slope `d`) at every vertex, with their carries;
* `slopeBlockStep`: the next configuration after one block input `ν`;
* `slopeBlockAction`: the transition arrays of the block (reference and other label);
* `TwoSlopesBlockGap`: the strict-gap property of the paper in group form (for `a = 2`, one
  automaton, the reference at slope `c` and offset `0`, the other label at slope `d` with an
  arbitrary block offset): for every incoming configuration and offset there is a nonempty set of
  block inputs with common outgoing configuration whose left quotients contain the carry kernel
  `K` at the full reference vertex (the paragraphs "Control words with assigned residue" to
  "Isolating the reference vertex").
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- The block configuration: minimal images of both labels at every vertex, and carries. -/
abbrev SlopeBlockConfiguration (_F : ResetFrame M) (_F' : ResetFrame M') (a c d : ℕ) :=
  (CubeVertex a → Image (M := M)) × (CubeVertex a → Image (M := M')) ×
    (CubeVertex a → SlopeCarry a c) × (CubeVertex a → SlopeCarry a d)

/-- The next configuration after the block input `ν` (radix `q^b`, other offset `β`). -/
def slopeBlockStep {a : ℕ} (hq : 2 ≤ q) (c d b : ℕ) (state : F.SlopeBlockConfiguration F' a c d)
    (β : Fin (q ^ b)) (ν : CarryInput a (q ^ b)) : F.SlopeBlockConfiguration F' a c d :=
  (fun ω => F.act (state.1 ω) (fixedLSDWord (q := q) (by omega) b
      (slopeTotal c ν.1.val (fun i => (ν.2 i).val) 0 (state.2.2.1 ω).val ω)),
    fun ω => F'.act (state.2.1 ω) (fixedLSDWord (q := q) (by omega) b
      (slopeTotal d ν.1.val (fun i => (ν.2 i).val) β.val (state.2.2.2 ω).val ω)),
    fun ω => slopeStep (pow_pos (by omega : 0 < q) b) c ν ⟨0, pow_pos (by omega : 0 < q) b⟩
      (state.2.2.1 ω) ω,
    fun ω => slopeStep (pow_pos (by omega : 0 < q) b) d ν β (state.2.2.2 ω) ω)

/-- The transition arrays of the block input `ν`: reference label at slope `c`, the other label
(a single foreign machine) at slope `d`. -/
def slopeBlockAction {a : ℕ} (hq : 2 ≤ q) (c d b : ℕ) (state : F.SlopeBlockConfiguration F' a c d)
    (β : Fin (q ^ b)) (ν : CarryInput a (q ^ b)) : F.FramedControlGroup (fun _ : Unit => F') a :=
  F.fullWordChoice (fun _ : Unit => F') state.1 (fun _ => state.2.1)
    (fun _ ω => fixedLSDWord (q := q) (by omega) b
      (slopeTotal c ν.1.val (fun i => (ν.2 i).val) 0 (state.2.2.1 ω).val ω))
    (fun _ _ ω => fixedLSDWord (q := q) (by omega) b
      (slopeTotal d ν.1.val (fun i => (ν.2 i).val) β.val (state.2.2.2 ω).val ω)) ()

end ResetFrame

/-- Paper, proof of Lemma `b:two-slopes`, strict loss of a block (two slopes, `a = 2`, one
automaton, all blocks good since the reference is the only slope-`c` label), proved as
`twoSlopesBlockGap_holds` in `Automata/SlopeBlockGapProof.lean`: for every automaton there is a
threshold `p₀` such that for coprime slopes `c > d ≥ 1` prime to the base with all prime factors
of `c` above `p₀` there is a block length `b` with the following property: for every incoming
configuration and every block offset `β` of the other label there is a nonempty set `P` of block
inputs with one common next configuration whose left quotients generate a group containing the
carry kernel `K` at the full reference vertex. -/
def TwoSlopesBlockGap : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton q S),
    ∃ p₀ : ℕ, ∀ c d : ℕ, d < c → 1 ≤ d → Nat.Coprime c q → Nat.Coprime d q →
      Nat.Coprime c d → (∀ l : ℕ, l.Prime → l ∣ c → p₀ < l) →
      ∃ b : ℕ, 0 < b ∧
        ∀ (state : (M.resetFrame (by omega)).SlopeBlockConfiguration (M.resetFrame (by omega))
            2 c d) (β : Fin (q ^ b)),
          ∃ P : Finset (CarryInput 2 (q ^ b)), P.Nonempty ∧
            ∃ target : (M.resetFrame (by omega)).SlopeBlockConfiguration
                (M.resetFrame (by omega)) 2 c d,
              (∀ ν ∈ P, (M.resetFrame (by omega)).slopeBlockStep (M.resetFrame (by omega)) hq
                c d b state β ν = target) ∧
              supportedMainKernel ((M.resetFrame (by omega)).carryKernel hq)
                  (Finset.univ : CubeVertex 2) ≤
                choiceComparisonGroup (fun ν : P =>
                  (M.resetFrame (by omega)).slopeBlockAction (M.resetFrame (by omega)) hq
                    c d b state β ν.val)

end

end GelfondSarnak.Automata
