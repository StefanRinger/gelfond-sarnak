import GelfondSarnak.Automata.FramedRadixOperator
import GelfondSarnak.Automata.WindowTables

/-!
# Actual entry cubes as coordinates of the backward operator

Ordinary and centered entries are real. Their prescribed conjugations
therefore do not alter the literal cube. Each product of entries is an
actual coordinate of the inverse unitary applied to its actual terminal
row; the normalized full sum is the backward word operator.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual ordinary or centered tracked-pair entry of a literal word. -/
def wordEntry (hq : 2 ≤ q) (centered : Bool)
    (incoming outgoing : Automaton.ImageState (S := S)) (word : List (Fin q)) : ℂ :=
  if centered then F.centeredWindowEntry hq incoming outgoing word
  else M.ordinaryWindowEntry incoming outgoing word

/-- Paper: b:finite-window. Actual entry evaluation composes
through the literal intermediate tracked image/state pair. -/
theorem wordEntry_append (hq : 2 ≤ q) (centered : Bool)
    (incoming outgoing : Automaton.ImageState (S := S)) (low high : List (Fin q)) :
    F.wordEntry hq centered incoming outgoing (low ++ high) =
      F.wordEntry hq centered (M.tracked.run low incoming) outgoing high := by
  cases centered <;> simp only [wordEntry, Bool.false_eq_true, ↓reduceIte,
    centeredWindowEntry, Automaton.ordinaryWindowEntry, M.tracked.run_append]

/-- Paper: b:aut-centred-entry. Each actual word entry retains
the original uniform modulus bound. -/
theorem norm_wordEntry_le_one (hq : 2 ≤ q) (centered : Bool)
    (incoming outgoing : Automaton.ImageState (S := S)) (word : List (Fin q)) :
    ‖F.wordEntry hq centered incoming outgoing word‖ ≤ 1 := by
  cases centered
  · exact M.norm_ordinaryWindowEntry_le_one incoming outgoing word
  · exact F.norm_centeredWindowEntry_le_one hq incoming outgoing word

/-- Paper: b:finite-window. Every actual ordinary or centered
entry is real, so conjugation changes neither its image guard nor its
original carry-kernel probability coordinate. -/
theorem conj_wordEntry (hq : 2 ≤ q) (centered : Bool)
    (incoming outgoing : Automaton.ImageState (S := S)) (word : List (Fin q)) :
    conj (F.wordEntry hq centered incoming outgoing word) =
      F.wordEntry hq centered incoming outgoing word := by
  cases centered <;> unfold wordEntry <;>
    simp only [Bool.false_eq_true, ↓reduceIte, centeredWindowEntry,
      Automaton.ordinaryWindowEntry]
  all_goals split_ifs <;> simp

/-- Paper: b:finite-window. All prescribed entry conjugations
are harmless for the actual real permutation/probability entries. -/
theorem conjugatePow_wordEntry (hq : 2 ≤ q) (centered : Bool)
    (incoming outgoing : Automaton.ImageState (S := S)) (word : List (Fin q)) (parity : ℕ) :
    conjugatePow parity (F.wordEntry hq centered incoming outgoing word) =
      F.wordEntry hq centered incoming outgoing word := by
  induction parity with
  | zero => rfl
  | succ parity ih => rw [conjugatePow, ih, F.conj_wordEntry]

/-- Paper: b:finite-window. The actual cell-entry table is its
literal word entry for every allowed conjugation parity. -/
theorem windowEntryTable_eq_wordEntry (hq : 2 ≤ q) (centered : Bool) (parity : ℕ)
    (incoming outgoing : Automaton.ImageState (S := S)) (length n : ℕ) :
    F.windowEntryTable hq centered parity incoming outgoing length n =
      F.wordEntry hq centered incoming outgoing (fixedLSDWord (by omega) length n) :=
  F.conjugatePow_wordEntry hq centered incoming outgoing _ parity

variable {O : Type*} [Fintype O]
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- The actual terminal entry product at each finite image/carry configuration. -/
def framedTerminalStateRow {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o))
    (state : F.FramedControlConfiguration Ff a) : F.FramedCenteredSpace Ff hq a :=
  F.framedCenteredTerminalProduct Ff hq centered state.1 state.2.1 outgoing outgoingf

theorem norm_framedTerminalStateRow_le_one {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o))
    (state : F.FramedControlConfiguration Ff a) :
    ‖F.framedTerminalStateRow Ff hq centered outgoing outgoingf state‖ ≤ 1 :=
  F.norm_framedCenteredTerminalProduct_le_one Ff hq centered state.1 state.2.1 outgoing outgoingf

/-- The actual product of framed entries at all main and foreign vertices. -/
def framedEntryCube {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin R)
    (choice : CarryInput a R) (x : F.FramedControlStates Ff a)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (∏ vertex, F.wordEntry hq true (F.framedImageState (state.1 vertex) (x.1 vertex)) outgoing
    (fixedLSDWord (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex))) *
    ∏ o, ∏ vertex, (Ff o).wordEntry hq (centered o)
      ((Ff o).framedImageState (state.2.1 o vertex) (x.2 o vertex)) (outgoingf o)
      (fixedLSDWord (by omega) length (carryTotal choice.1.val (fun i => (choice.2 i).val)
        (offset o).val (state.2.2.2 o vertex).val vertex))

/-- The complete normalized average of the literal framed entry cube. -/
def framedEntryAverage {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (Fintype.card (CarryInput a R) : ℂ)⁻¹ *
    ∑ choice, F.framedEntryCube Ff hq centered length state offset choice x outgoing outgoingf

@[simp] theorem framedControlL2_symm_apply {a : ℕ} (g : F.FramedControlGroup Ff a)
    (f : EuclideanSpace ℂ (F.FramedControlStates Ff a)) (x : F.FramedControlStates Ff a) :
    (F.framedControlL2 Ff a g).symm f x =
      f ((fun vertex => (g.1 vertex).val (x.1 vertex)),
        fun o vertex => (g.2 o vertex).val (x.2 o vertex)) := by
  have hi : (F.framedControlL2 Ff a g).symm = F.framedControlL2 Ff a g⁻¹ :=
    (map_inv (F.framedControlL2 Ff a) g).symm
  rw [hi, F.framedControlL2_apply]
  rfl

/-- Paper: b:finite-window. Every actual entry-cube summand is
the exact coordinate of its actual inverse transition applied to its
actual terminal row, including each image guard and centering law. -/
theorem framedEntryCube_eq_row_coordinate {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (length : ℕ) (hR : 0 < R) (state : F.FramedControlConfiguration Ff a)
    (offset : O → Fin R) (choice : CarryInput a R) (x : F.FramedControlStates Ff a)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.framedEntryCube Ff hq centered length state offset choice x outgoing outgoingf =
      (((normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
        (F.framedWordAction Ff hq length state offset choice)).symm
        (F.framedTerminalStateRow Ff hq centered outgoing outgoingf
          (F.framedWordConfiguration Ff hq length hR state offset choice)) :
            F.FramedCenteredSpace Ff hq a) :
              EuclideanSpace ℂ (F.FramedControlStates Ff a)) x := by
  rw [normalCenteredReal_symm_apply_coe, F.framedControlL2_symm_apply]
  change _ = F.framedTerminalProduct Ff hq true centered _ _ outgoing outgoingf _
  simp only [framedTerminalProduct, F.framedProductRow_apply, framedEntryCube]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro vertex _
    exact F.actual_entry_eq_framed_row hq true (state.1 vertex) outgoing _ (x.1 vertex)
  · apply Finset.prod_congr rfl
    intro o _
    apply Finset.prod_congr rfl
    intro vertex _
    exact (Ff o).actual_entry_eq_framed_row hq (centered o)
      (state.2.1 o vertex) (outgoingf o) _ (x.2 o vertex)

/-- Paper: b:finite-window. The complete normalized actual entry
cube is exactly one coordinate of the actual backward word operator,
with every input and initial carry still present. -/
theorem framedEntryAverage_eq_wordOperator {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (length : ℕ) (hR : 0 < R) (state : F.FramedControlConfiguration Ff a)
    (offset : O → Fin R) (x : F.FramedControlStates Ff a)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.framedEntryAverage Ff hq centered length state offset x outgoing outgoingf =
      ((F.framedWordOperator Ff hq length hR offset
        (F.framedTerminalStateRow Ff hq centered outgoing outgoingf) state :
          F.FramedCenteredSpace Ff hq a) : EuclideanSpace ℂ (F.FramedControlStates Ff a)) x := by
  simp only [framedEntryAverage, F.framedEntryCube_eq_row_coordinate Ff hq centered length hR,
    framedWordOperator, blockRowAverage, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Paper: b:finite-window. A Hilbert norm bound for the actual
backward word operator bounds the actual finite entry cube. -/
theorem norm_framedEntryAverage_le_wordOperator {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (length : ℕ) (hR : 0 < R) (state : F.FramedControlConfiguration Ff a)
    (offset : O → Fin R) (x : F.FramedControlStates Ff a)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖F.framedEntryAverage Ff hq centered length state offset x outgoing outgoingf‖ ≤
      ‖F.framedWordOperator Ff hq length hR offset
        (F.framedTerminalStateRow Ff hq centered outgoing outgoingf) state‖ := by
  rw [F.framedEntryAverage_eq_wordOperator Ff hq centered length hR]
  exact PiLp.norm_apply_le _ x

end ResetFrame
end
end GelfondSarnak.Automata
