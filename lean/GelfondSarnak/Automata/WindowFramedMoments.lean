import GelfondSarnak.Automata.WindowBackwardMoments
import GelfondSarnak.Automata.FramedTreeIteration

/-!
# Exact word and entry moments before specializing the finite index type

All propositions below are literal operator or entry bounds. They are defined at an abstract
foreign index type so that Lean does not unfold the finite Hilbert-space enumeration in the
finite reindexings.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame.WindowScaleParameters

noncomputable section
open Classical

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} {F : ResetFrame M}
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} {Ff : (o : O) → ResetFrame (Mf o)}
  {hq : 2 ≤ q} {a : ℕ} (scales : F.WindowScaleParameters Ff hq a)

/-- The exact whole-word square-root norm bound, including the actual
upper remainder and every original incoming configuration. -/
def ActualFramedWordMomentBound {s : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ scales.blockLength)))
    (index : O → Fin s) (g : ℝ) : Prop :=
  ∀ (k m : ℕ)
    (D : Fin s → Fin (carryTreeModulus (q ^ scales.blockLength) (q ^ k) m))
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a),
    (∀ state, ‖row state‖ ≤ 1) → ∀ state,
      Real.sqrt ‖F.framedWordOperator Ff hq (scales.blockLength * m + k)
        (carryTreeModulus_pos (pow_pos (by omega : 0 < q) scales.blockLength)
          (pow_pos (by omega : 0 < q) k) m)
        (fun o => D (index o)) row state‖ ≤
        automataOffsetMomentMajorant (m := m)
          (pow_pos (by omega : 0 < q) scales.blockLength) j₀ bad D g

/-- Paper: b:finite-window. The actual complete word operator is
controlled by the proved backward moment bound. Its actual upper
remainder has norm at most one; every numerical offset digit is retained. -/
theorem actualFramedWordMomentBound_of_backward {s : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ scales.blockLength)))
    (index : O → Fin s) (g : ℝ)
    (hbackward : scales.ActualBackwardMomentBound j₀ bad index g) :
    scales.ActualFramedWordMomentBound j₀ bad index g := by
  intro k m D row hrow state
  let hR : 0 < q ^ scales.blockLength := pow_pos (by omega) scales.blockLength
  let hk : 0 < q ^ k := pow_pos (by omega) k
  let remainder := F.framedWordOperator Ff hq k hk
    (framedUpperOffsets hR (q ^ k) m (fun o => D (index o))) row
  have hremaining : ∀ state, ‖remainder state‖ ≤ 1 := by
    intro state
    exact F.norm_framedWordOperator_le Ff hq k hk _ row 1 (by norm_num) hrow state
  have hblocks : framedOffsetBlocks hR (q ^ k) m (fun o => D (index o)) =
      List.ofFn (fun h o => radixPrefix hR m (D (index o)) h) := by
    rw [framedOffsetBlocks_eq_ofFn]
    apply congrArg List.ofFn
    funext h o
    apply Fin.ext
    exact (radixPrefix_apply_val hR m (D (index o)) h).symm
  rw [F.framedWordOperator_eq_backwardRowIterate Ff scales.geometry hq, hblocks]
  exact hbackward _ m D remainder hremaining state

/-- The exact actual framed entry-cube bound, uniform in every terminal
tracked pair and in all foreign ordinary or centered entry choices. -/
def ActualFramedEntryMomentBound {s : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ scales.blockLength)))
    (index : O → Fin s) (g : ℝ) : Prop :=
  ∀ (k m : ℕ)
    (D : Fin s → Fin (carryTreeModulus (q ^ scales.blockLength) (q ^ k) m))
    (centered : O → Bool) (state : F.FramedControlConfiguration Ff a)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)),
    Real.sqrt ‖F.framedEntryAverage Ff hq centered (scales.blockLength * m + k)
      state (fun o => D (index o)) x outgoing outgoingf‖ ≤
      automataOffsetMomentMajorant (m := m)
        (pow_pos (by omega : 0 < q) scales.blockLength) j₀ bad D g

/-- Paper: b:finite-window. The literal framed entry cube is
controlled by its actual word operator through the actual terminal row
and its coordinate, with no extra entry or comparison hypothesis. -/
theorem actualFramedEntryMomentBound_of_word {s : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ scales.blockLength)))
    (index : O → Fin s) (g : ℝ)
    (hword : scales.ActualFramedWordMomentBound j₀ bad index g) :
    scales.ActualFramedEntryMomentBound j₀ bad index g := by
  intro k m D centered state x outgoing outgoingf
  have hcoordinate := F.norm_framedEntryAverage_le_wordOperator Ff hq centered
    (scales.blockLength * m + k)
    (carryTreeModulus_pos (pow_pos (by omega : 0 < q) scales.blockLength)
      (pow_pos (by omega : 0 < q) k) m)
    state (fun o => D (index o)) x outgoing outgoingf
  exact (Real.sqrt_le_sqrt hcoordinate).trans
    (hword k m D (F.framedTerminalStateRow Ff hq centered outgoing outgoingf)
      (fun state => F.norm_framedTerminalStateRow_le_one Ff hq centered
        outgoing outgoingf state) state)

end
end GelfondSarnak.Automata.ResetFrame.WindowScaleParameters
