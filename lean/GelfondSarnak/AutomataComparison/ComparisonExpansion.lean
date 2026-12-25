import GelfondSarnak.Automata.ProofInputs
import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Automata.ComparisonCellFamily
import GelfondSarnak.Automata.UniformAutomaticSubstitution
import GelfondSarnak.Transfer.PolynomialData
import GelfondSarnak.Transfer.TypeIIDiagonal

/-!
# Telescoping automatic comparison pieces matching local window products

This module embeds the normalized automatic product difference and its
Type-II pair product cleanly into `WindowSubstitutedProduct`/`automaticLocalProduct`.
No analytic or transition assumption is added: arbitrary zero-invariant
terminal outputs `S j → ℂ` are wrapped into their finite image alphabet
`Set.range (output j)`, preserving the exact structured expectations and
reducing every telescoping piece to a single `automaticLocalProduct`. -/

set_option autoImplicit false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate
open Targets Local Parameters

/-- Finite output alphabet for wrapping `output : S → ℂ` into
`exists_eventual_automaticWindowSubstitution`. -/
abbrev ComparisonOutputAlphabet {S : Type*} (output : S → ℂ) := Set.range output

/-- Canonical state-to-alphabet projection. -/
def comparisonOutputMap {S : Type*} (output : S → ℂ) (state : S) :
    ComparisonOutputAlphabet output :=
  ⟨output state, state, rfl⟩

/-- Canonical scalar readout on `ComparisonOutputAlphabet`. -/
def comparisonOutputTest {S : Type*} (output : S → ℂ)
    (letter : ComparisonOutputAlphabet output) : ℂ :=
  letter.val

/-- Paper: b:aut-comparison. Wrapping `output : S → ℂ` preserves its unit bound. -/
theorem norm_comparisonOutputTest_le_one {S : Type*} (output : S → ℂ)
    (houtput : ∀ state, ‖output state‖ ≤ 1)
    (letter : ComparisonOutputAlphabet output) :
    ‖comparisonOutputTest output letter‖ ≤ 1 := by
  obtain ⟨state, hs⟩ := letter.property
  simpa only [comparisonOutputTest, ← hs] using houtput state

/-- Paper: b:aut-law, b:aut-comparison. Output invariance under the zero digit
lifts literally to the wrapped finite output alphabet. -/
theorem comparisonOutputMap_zero_invariant {q : ℕ} {S : Type*} (M : Automata.Automaton q S)
    (hq : 2 ≤ q) (output : S → ℂ)
    (hzero : ∀ state, output (M.step ⟨0, by omega⟩ state) = output state) (state : S) :
    comparisonOutputMap output (M.step ⟨0, by omega⟩ state) = comparisonOutputMap output state :=
  Subtype.ext (hzero state)

/-- Paper: b:aut-law. The structured expectation via the wrapped range alphabet
agrees literally with the original `paddedWordLaw` expectation. -/
theorem comparisonOutput_paddedWordLaw_expectation {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {M : Automata.Automaton q S} (F : Automata.ResetFrame M) (hq : 2 ≤ q) (zero : Fin q)
    (output : S → ℂ) (word : List (Fin q)) :
    (F.paddedWordLaw hq zero (comparisonOutputMap output) word).expectation
        (comparisonOutputTest output) =
      (F.paddedWordLaw hq zero (fun state : S => state) word).expectation output := by
  rw [Automata.ResetFrame.paddedWordLaw_expectation,
    Automata.ResetFrame.paddedWordLaw_expectation]
  rfl

/-- Sigma-wrapped finite alphabet across all automaton coordinates so
`exists_eventual_automaticWindowSubstitution` can take a single uniform `A j → ℂ` test family. -/
abbrev UniformOutputAlphabet {s : ℕ} {S : Fin s → Type*} (output : ∀ j, S j → ℂ) (j : Fin s) :=
  ComparisonOutputAlphabet (output j)

/-- Coordinatewise projection into the uniform finite output alphabet. -/
def uniformOutputMap {s : ℕ} {S : Fin s → Type*} (output : ∀ j, S j → ℂ)
    (j : Fin s) (state : S j) : UniformOutputAlphabet output j :=
  comparisonOutputMap (output j) state

/-- Coordinatewise scalar evaluation on the uniform finite output alphabet. -/
def uniformOutputTest {s : ℕ} {S : Fin s → Type*} (output : ∀ j, S j → ℂ)
    (j : Fin s) (letter : UniformOutputAlphabet output j) : ℂ :=
  comparisonOutputTest (output j) letter

/-- Paper: b:aut-comparison. Unit bound on `uniformOutputTest`. -/
theorem norm_uniformOutputTest_le_one {s : ℕ} {S : Fin s → Type*} (output : ∀ j, S j → ℂ)
    (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (j : Fin s) (letter : UniformOutputAlphabet output j) :
    ‖uniformOutputTest output j letter‖ ≤ 1 :=
  norm_comparisonOutputTest_le_one (output j) (houtput j) letter

/-- Paper: b:aut-law, b:aut-comparison. Zero-invariance for `uniformOutputMap`. -/
theorem uniformOutputMap_zero_invariant {q s : ℕ} {S : Fin s → Type*}
    {M : ∀ j, Automata.Automaton q (S j)} (hq : 2 ≤ q) (output : ∀ j, S j → ℂ)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (j : Fin s) (state : S j) :
    uniformOutputMap output j ((M j).step ⟨0, by omega⟩ state) = uniformOutputMap output j state :=
  comparisonOutputMap_zero_invariant (M j) hq (output j) (hzero j) state

/-- Selecting `original`, `structured`, or `balanced` row kind at coordinate `j` relative to
`selected`. -/
def comparisonRowKindAt {s : ℕ} (selected j : Fin s) : Automata.ComparisonRowKind :=
  if j < selected then .original
  else if selected < j then .structured
  else .balanced

@[simp] theorem comparisonRowKindAt_self {s : ℕ} (selected : Fin s) :
    comparisonRowKindAt selected selected = .balanced := by
  simp [comparisonRowKindAt]

/-- Paper: b:aut-comparison. Evaluating the tracked machine row selected by
`comparisonRowKindAt selected j` produces the exact factor in the telescoping sum. -/
theorem tracked_comparisonOutputRow_eq_factor {q s : ℕ} {S : Fin s → Type*}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (output : ∀ j, S j → ℂ) (selected j : Fin s) (n : ℕ) :
    (M j).tracked.lsdOutput hq
        ((frames j).comparisonOutputRow hq ⟨0, by omega⟩
          (uniformOutputMap output j) (uniformOutputTest output j)
          (comparisonRowKindAt selected j)) n =
      Automata.comparisonFactor
        (fun k => (M k).lsdOutput hq (output k) n)
        (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
          (Automata.lsdDigits hq n)).expectation (output k))
        selected j := by
  rw [Automata.ResetFrame.comparisonOutputRow_lsdOutput]
  unfold comparisonRowKindAt Automata.comparisonFactor
  split_ifs
  · rfl
  · exact comparisonOutput_paddedWordLaw_expectation (frames j) hq ⟨0, by omega⟩ (output j) _
  · dsimp only
    rw [show uniformOutputMap output j = comparisonOutputMap (output j) from rfl,
      show uniformOutputTest output j = comparisonOutputTest (output j) from rfl,
      comparisonOutput_paddedWordLaw_expectation (frames j) hq ⟨0, by omega⟩ (output j) _]
    rfl

section Pieces

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))

/-- One telescoping summand of the twisted Type-I automatic comparison sequence on `ℤ`,
extended by zero whenever any position has negative floor. -/
def typeIComparisonPiece (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (selected : Fin s) (m : ℕ) (twist : Polynomial ℝ) (n : ℤ) : ℂ :=
  if ∀ j : Fin s, 0 ≤ Int.floor (input.eval ((m : ℝ) * (n : ℝ) + (position j : ℝ))) then
    e (twist.eval ((m : ℝ) * (n : ℝ))) *
      Automata.comparisonTerm
        (fun j => (M j).lsdOutput hq (output j)
          (Int.floor (input.eval ((m : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)
        (fun j => ((frames j).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S j => state)
          (Automata.lsdDigits hq
            (Int.floor (input.eval ((m : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)).expectation
            (output j))
        selected
  else 0

/-- Paper: b:aut-comparison. Every Type-I telescoping piece is bounded by one on all of `ℤ`. -/
theorem norm_typeIComparisonPiece_le_one (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (selected : Fin s) (m : ℕ) (twist : Polynomial ℝ) (n : ℤ) :
    ‖typeIComparisonPiece frames hq input position output selected m twist n‖ ≤ 1 := by
  unfold typeIComparisonPiece
  split_ifs
  · rw [norm_mul, norm_e, one_mul]
    exact Automata.norm_comparisonTerm_le_one _ _
      (fun j => houtput j _)
      (fun j => Automata.OutputLaw.norm_expectation_le _ _ 1 (houtput j)) selected
  · simp

/-- Paper: b:aut-comparison. Summing `typeIComparisonPiece` over `selected : Fin s`
recovers the literal `windowTwistedSequence` on every `n : ℕ` with `X ≤ m * n < 2 * X`. -/
theorem sum_typeIComparisonPiece_eq (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (X : ℝ) (m : ℕ) (twist : Polynomial ℝ) (n : ℕ)
    (hXlo : X ≤ ((m * n : ℕ) : ℝ)) (hXhi : ((m * n : ℕ) : ℝ) < 2 * X) :
    (∑ selected : Fin s,
        typeIComparisonPiece frames hq input position output selected m twist (n : ℤ)) =
      windowTwistedSequence X
        (fun _ k => Automata.automaticComparisonSequence frames hq input position output k)
        twist (m * n) := by
  have hcastPos (j : Fin s) :
      (((m * n + position j : ℕ) : ℝ)) = (m : ℝ) * ((n : ℤ) : ℝ) + (position j : ℝ) := by
    push_cast
    ring
  have hcastArg : (((m * n : ℕ) : ℝ)) = (m : ℝ) * ((n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hcastArg] at hXlo hXhi
  simp only [windowTwistedSequence, Automata.automaticComparisonSequence, hcastArg, hcastPos,
    hXlo, hXhi, and_self, ↓reduceIte]
  by_cases hdef : ∀ j : Fin s, 0 ≤ Int.floor (input.eval ((m : ℝ) * ((n : ℤ) : ℝ) + (position j : ℝ)))
  · simp only [typeIComparisonPiece, eq_true hdef, ↓reduceIte, ← Finset.mul_sum,
      ← Automata.comparisonDifference_eq_sum]
    ring
  · simp only [typeIComparisonPiece, eq_false hdef, ↓reduceIte, Finset.sum_const_zero, zero_mul]

/-- One double-telescoping summand of the Type-II comparison correlation on `ℤ`,
keeping only ordinary/structured outputs in the first group and one balanced output in the second.
-/
def typeIIComparisonPiece (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (sel₁ sel₂ : Fin s) (first second : ℕ) (twist : Polynomial ℝ) (n : ℤ) : ℂ :=
  if (∀ j : Fin s, 0 ≤ Int.floor (input.eval ((first : ℝ) * (n : ℝ) + (position j : ℝ)))) ∧
     (∀ j : Fin s, 0 ≤ Int.floor (input.eval ((second : ℝ) * (n : ℝ) + (position j : ℝ)))) then
    e (twist.eval ((first : ℝ) * (n : ℝ)) - twist.eval ((second : ℝ) * (n : ℝ))) *
      Automata.comparisonPairTerm
        (fun j => (M j).lsdOutput hq (output j)
          (Int.floor (input.eval ((first : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)
        (fun j => ((frames j).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S j => state)
          (Automata.lsdDigits hq
            (Int.floor (input.eval ((first : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)).expectation
            (output j))
        (fun j => (M j).lsdOutput hq (output j)
          (Int.floor (input.eval ((second : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)
        (fun j => ((frames j).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S j => state)
          (Automata.lsdDigits hq
            (Int.floor (input.eval ((second : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)).expectation
            (output j))
        sel₁ sel₂
  else 0

/-- Paper: b:aut-comparison. Every Type-II telescoping piece is bounded by one on all of `ℤ`. -/
theorem norm_typeIIComparisonPiece_le_one (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (sel₁ sel₂ : Fin s) (first second : ℕ) (twist : Polynomial ℝ) (n : ℤ) :
    ‖typeIIComparisonPiece frames hq input position output sel₁ sel₂ first second twist n‖ ≤ 1 := by
  unfold typeIIComparisonPiece
  split_ifs
  · rw [norm_mul, norm_e, one_mul]
    exact Automata.norm_comparisonPairTerm_le_one _ _ _ _
      (fun j => houtput j _)
      (fun j => Automata.OutputLaw.norm_expectation_le _ _ 1 (houtput j))
      (fun j => houtput j _)
      (fun j => Automata.OutputLaw.norm_expectation_le _ _ 1 (houtput j))
      sel₁ sel₂
  · simp

/-- Paper: b:aut-comparison. Summing `typeIIComparisonPiece` over `(sel₁, sel₂) : Fin s × Fin s`
recovers the Type-II correlation summand whenever both dyadic indices lie in `[X, 2X)`. -/
theorem sum_typeIIComparisonPiece_eq (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    (X : ℝ) (first second : ℕ) (twist : Polynomial ℝ) (n : ℕ)
    (h₁lo : X ≤ ((first * n : ℕ) : ℝ)) (h₁hi : ((first * n : ℕ) : ℝ) < 2 * X)
    (h₂lo : X ≤ ((second * n : ℕ) : ℝ)) (h₂hi : ((second * n : ℕ) : ℝ) < 2 * X) :
    (∑ sel₁ : Fin s, ∑ sel₂ : Fin s,
        typeIIComparisonPiece frames hq input position output sel₁ sel₂ first second twist (n : ℤ)) =
      windowTwistedSequence X
          (fun _ k => Automata.automaticComparisonSequence frames hq input position output k)
          twist (first * n) *
        conj (windowTwistedSequence X
          (fun _ k => Automata.automaticComparisonSequence frames hq input position output k)
          twist (second * n)) := by
  have hcastPos₁ (j : Fin s) :
      (((first * n + position j : ℕ) : ℝ)) = (first : ℝ) * ((n : ℤ) : ℝ) + (position j : ℝ) := by
    push_cast
    ring
  have hcastPos₂ (j : Fin s) :
      (((second * n + position j : ℕ) : ℝ)) = (second : ℝ) * ((n : ℤ) : ℝ) + (position j : ℝ) := by
    push_cast
    ring
  have hcastArg₁ : (((first * n : ℕ) : ℝ)) = (first : ℝ) * ((n : ℤ) : ℝ) := by
    push_cast
    ring
  have hcastArg₂ : (((second * n : ℕ) : ℝ)) = (second : ℝ) * ((n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hcastArg₁] at h₁lo h₁hi
  rw [hcastArg₂] at h₂lo h₂hi
  simp only [windowTwistedSequence, Automata.automaticComparisonSequence, hcastArg₁, hcastArg₂,
    hcastPos₁, hcastPos₂, h₁lo, h₁hi, h₂lo, h₂hi, and_self, ↓reduceIte]
  by_cases hdef₁ : ∀ j : Fin s,
      0 ≤ Int.floor (input.eval ((first : ℝ) * ((n : ℤ) : ℝ) + (position j : ℝ)))
  · by_cases hdef₂ : ∀ j : Fin s,
        0 ≤ Int.floor (input.eval ((second : ℝ) * ((n : ℤ) : ℝ) + (position j : ℝ)))
    · simp only [typeIIComparisonPiece, eq_true hdef₁, eq_true hdef₂, and_self, ↓reduceIte,
        ← Finset.mul_sum, ← Automata.comparisonDifference_mul_conj_eq_sum]
      have hsub : e (twist.eval ((first : ℝ) * ((n : ℤ) : ℝ)) -
            twist.eval ((second : ℝ) * ((n : ℤ) : ℝ))) =
          e (twist.eval ((first : ℝ) * ((n : ℤ) : ℝ))) *
            conj (e (twist.eval ((second : ℝ) * ((n : ℤ) : ℝ)))) := by
        rw [sub_eq_add_neg, e_add, e_neg]
      rw [hsub, map_mul]
      ring
    · simp only [typeIIComparisonPiece, eq_true hdef₁, eq_false hdef₂, and_false, ↓reduceIte,
        Finset.sum_const_zero, zero_mul, map_zero, mul_zero]
  · simp only [typeIIComparisonPiece, eq_false hdef₁, false_and, ↓reduceIte,
      Finset.sum_const_zero, zero_mul]

/-- Paper: b:aut-comparison, window:substitution. A polynomial Type-I `WindowConfiguration`
datum reproduces `typeIComparisonPiece` as a literal `automaticLocalProduct` at every local sample
with nonnegative polynomial floors. -/
theorem typeIComparisonPiece_eq_automaticLocalProduct (hq : 2 ≤ q)
    (P : Polynomial ℝ) (hP : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.polynomial P hP hlead) positions twistDegree)
    {X scalePower : ℝ} {first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower 1 first second twist)
    (machineEquiv : LocalLabel template.shape ≃ Fin s)
    (hpos : ∀ label, template.position label.2.1 label.2.2 = position (machineEquiv label))
    (selected : Fin s) (index : Fin configuration.count)
    (x : Fin (localOuterLength configuration.scale))
    (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale))
    (hfloor : ∀ label : LocalLabel template.shape,
      0 ≤ Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))) :
    typeIComparisonPiece frames hq (.polynomial P hP hlead) position output selected first twist
        (configuration.center index + (x.val : ℤ) +
          ((configuration.data.datum index).step : ℤ) * (t.val : ℤ)) =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => machineEquiv label)
        (fun label => comparisonRowKindAt selected (machineEquiv label))
        (fun _ => 0)
        (configuration.data.datum index) x.val t.val := by
  have hgroups : template.shape.groups = 1 := configuration.groups_eq
  have hgroup0 (g : Fin template.shape.groups) : g.val = 0 := by omega
  let step : ℕ := (configuration.data.datum index).step
  let n : ℤ := configuration.center index + (x.val : ℤ) + (step : ℤ) * (t.val : ℤ)
  have harg (label : LocalLabel template.shape) :
      ((configuration.data.datum index).polynomial label).eval
          ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)) =
        P.eval ((first : ℝ) * (n : ℝ) + (position (machineEquiv label) : ℝ)) := by
    rw [configuration.model_eq index label, windowOriginalModel,
      configuration.multiplier_eq label.1, if_pos (hgroup0 label.1), hpos label]
    dsimp only [n]
    push_cast
    ring
  have hdef : ∀ j : Fin s,
      0 ≤ Int.floor (AdmissibleInput.eval (.polynomial P hP hlead)
        ((first : ℝ) * (n : ℝ) + (position j : ℝ))) := by
    intro j
    let label := machineEquiv.symm j
    have hj := hfloor label
    rw [harg label, machineEquiv.apply_symm_apply] at hj
    exact hj
  have htwist :
      ((configuration.data.datum index).twist.eval ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) =
        twist.eval ((first : ℝ) * (n : ℝ)) := by
    rw [configuration.twist_eq index]
    have huniq : Finset.univ = ({⟨0, by omega⟩} : Finset (Fin template.shape.groups)) := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (hgroup0 g)
    rw [huniq, Finset.sum_singleton]
    rw [configuration.multiplier_eq ⟨0, by omega⟩]
    dsimp only [n]
    simp only [↓reduceIte]
    push_cast
    ring_nf
  dsimp only [typeIComparisonPiece, Automata.automaticLocalProduct, step]
  dsimp only [n, step, AdmissibleInput.eval] at hdef htwist
  simp only [AdmissibleInput.eval, eq_true hdef, ↓reduceIte, htwist]
  congr 1
  rw [Fintype.prod_equiv machineEquiv
    (fun label => conjugatePow 0 ((M (machineEquiv label)).tracked.lsdOutput hq
      ((frames (machineEquiv label)).comparisonOutputRow hq ⟨0, by omega⟩
        (uniformOutputMap output (machineEquiv label))
        (uniformOutputTest output (machineEquiv label))
        (comparisonRowKindAt selected (machineEquiv label)))
      (Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))).toNat))
    (fun j => Automata.comparisonFactor
      (fun k => (M k).lsdOutput hq (output k)
        (Int.floor (P.eval ((first : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)
      (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
        (Automata.lsdDigits hq
          (Int.floor (P.eval ((first : ℝ) * (n : ℝ) + (position j : ℝ)))).toNat)).expectation
          (output k))
      selected j)
    ?_]
  · exact Automata.comparisonTerm_eq_prod_factors _ _ selected
  · intro label
    dsimp only [conjugatePow]
    rw [harg label]
    exact tracked_comparisonOutputRow_eq_factor frames hq output selected (machineEquiv label) _

/-- Paper: b:aut-comparison, window:substitution. A polynomial Type-II `WindowConfiguration`
datum reproduces `typeIIComparisonPiece` as a literal `automaticLocalProduct` at every local sample
with nonnegative polynomial floors. Group `0` carries `first` and parity `0`; group `1` carries
`second` and parity `1` (complex conjugation). -/
theorem typeIIComparisonPiece_eq_automaticLocalProduct (hq : 2 ≤ q)
    (P : Polynomial ℝ) (hP : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (position : Fin s → ℕ) (output : ∀ j, S j → ℂ)
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q (.polynomial P hP hlead) positions twistDegree)
    {X scalePower : ℝ} {first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower 2 first second twist)
    (machineEquiv : LocalLabel template.shape ≃ Fin 2 × Fin s)
    (hgroup : ∀ label, (machineEquiv label).1.val = label.1.val)
    (hpos : ∀ label, template.position label.2.1 label.2.2 = position (machineEquiv label).2)
    (sel₁ sel₂ : Fin s) (index : Fin configuration.count)
    (x : Fin (localOuterLength configuration.scale))
    (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale))
    (hfloor : ∀ label : LocalLabel template.shape,
      0 ≤ Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))) :
    typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output sel₁ sel₂ first second
        twist (configuration.center index + (x.val : ℤ) +
          ((configuration.data.datum index).step : ℤ) * (t.val : ℤ)) =
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => (machineEquiv label).2)
        (fun label => if (machineEquiv label).1.val = 0
          then comparisonRowKindAt sel₁ (machineEquiv label).2
          else comparisonRowKindAt sel₂ (machineEquiv label).2)
        (fun label => label.1.val)
        (configuration.data.datum index) x.val t.val := by
  have hgroups : template.shape.groups = 2 := configuration.groups_eq
  let step : ℕ := (configuration.data.datum index).step
  let n : ℤ := configuration.center index + (x.val : ℤ) + (step : ℤ) * (t.val : ℤ)
  have harg (label : LocalLabel template.shape) :
      ((configuration.data.datum index).polynomial label).eval
          ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)) =
        P.eval (((if (machineEquiv label).1.val = 0 then first else second : ℕ) : ℝ) * (n : ℝ) +
          (position (machineEquiv label).2 : ℝ)) := by
    rw [configuration.model_eq index label, windowOriginalModel,
      configuration.multiplier_eq label.1, hgroup label, hpos label]
    dsimp only [n, step]
    split_ifs <;> · push_cast; ring
  have hdef₁ : ∀ j : Fin s,
      0 ≤ Int.floor (AdmissibleInput.eval (.polynomial P hP hlead)
        ((first : ℝ) * (n : ℝ) + (position j : ℝ))) := by
    intro j
    let label := machineEquiv.symm (0, j)
    have hj := hfloor label
    rw [harg label, machineEquiv.apply_symm_apply] at hj
    simpa only [AdmissibleInput.eval, Fin.val_zero, ↓reduceIte] using hj
  have hdef₂ : ∀ j : Fin s,
      0 ≤ Int.floor (AdmissibleInput.eval (.polynomial P hP hlead)
        ((second : ℝ) * (n : ℝ) + (position j : ℝ))) := by
    intro j
    let label := machineEquiv.symm (1, j)
    have hj := hfloor label
    rw [harg label, machineEquiv.apply_symm_apply] at hj
    simpa only [AdmissibleInput.eval, Fin.val_one, one_ne_zero, ↓reduceIte] using hj
  have htwist :
      ((configuration.data.datum index).twist.eval ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) =
        twist.eval ((first : ℝ) * (n : ℝ)) - twist.eval ((second : ℝ) * (n : ℝ)) := by
    rw [configuration.twist_eq index]
    let e2 : Fin template.shape.groups ≃ Fin 2 := Fin.castOrderIso hgroups |>.toEquiv
    rw [Fintype.sum_equiv e2 _ (fun g : Fin 2 =>
      (-1 : ℝ) ^ g.val * twist.eval
        (((if g.val = 0 then first else second : ℕ) : ℝ) *
          ((configuration.center index : ℝ) + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)))))
      (fun g => by
        rw [configuration.multiplier_eq g]
        rfl)]
    rw [Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, ↓reduceIte, one_ne_zero, n]
    push_cast
    ring_nf
  dsimp only [typeIIComparisonPiece, Automata.automaticLocalProduct, step]
  dsimp only [n, step, AdmissibleInput.eval] at hdef₁ hdef₂ htwist
  simp only [AdmissibleInput.eval, eq_true hdef₁, eq_true hdef₂, and_self, ↓reduceIte, htwist]
  congr 1
  rw [Fintype.prod_equiv machineEquiv
    (fun label => conjugatePow label.1.val ((M (machineEquiv label).2).tracked.lsdOutput hq
      ((frames (machineEquiv label).2).comparisonOutputRow hq ⟨0, by omega⟩
        (uniformOutputMap output (machineEquiv label).2)
        (uniformOutputTest output (machineEquiv label).2)
        (if (machineEquiv label).1.val = 0
          then comparisonRowKindAt sel₁ (machineEquiv label).2
          else comparisonRowKindAt sel₂ (machineEquiv label).2))
      (Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)))).toNat))
    (fun p : Fin 2 × Fin s => if p.1.val = 0 then
      Automata.comparisonFactor
        (fun k => (M k).lsdOutput hq (output k)
          (Int.floor (P.eval ((first : ℝ) * (n : ℝ) + (position p.2 : ℝ)))).toNat)
        (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
          (Automata.lsdDigits hq
            (Int.floor (P.eval ((first : ℝ) * (n : ℝ) + (position p.2 : ℝ)))).toNat)).expectation
            (output k))
        sel₁ p.2
      else
      conj (Automata.comparisonFactor
        (fun k => (M k).lsdOutput hq (output k)
          (Int.floor (P.eval ((second : ℝ) * (n : ℝ) + (position p.2 : ℝ)))).toNat)
        (fun k => ((frames k).paddedWordLaw hq ⟨0, by omega⟩ (fun state : S k => state)
          (Automata.lsdDigits hq
            (Int.floor (P.eval ((second : ℝ) * (n : ℝ) + (position p.2 : ℝ)))).toNat)).expectation
            (output k))
        sel₂ p.2))
    ?_]
  · dsimp only [n, step]
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Automata.comparisonPairTerm,
      Automata.comparisonTerm_eq_prod_factors, map_prod, Automata.comparisonFactor]
  · intro label
    rw [← hgroup label, harg label]
    cases (machineEquiv label).1 using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, ↓reduceIte, conjugatePow]
      exact tracked_comparisonOutputRow_eq_factor frames hq output sel₁ (machineEquiv label).2 _
    | succ k =>
      obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [Fin.val_succ, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte, conjugatePow]
      exact congrArg star (tracked_comparisonOutputRow_eq_factor frames hq output sel₂ (machineEquiv label).2 _)

end Pieces

/-- Paper: b:aut-comparison. Degenerate case with `s = 0` positions: the empty
product difference vanishes identically, so `AutomaticComparisonPreparation` holds trivially
with zero templates and zero pieces for any admissible input. -/
theorem polynomial_automaticComparisonPreparation_zero
    {q : ℕ} {S : Fin 0 → Type*}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin 0 → ℕ) (output : ∀ j, S j → ℂ)
    (twistDegree : ℕ) :
    Automata.ProofInputs.AutomaticComparisonPreparation input q
      (Finset.univ.image position) twistDegree (Fintype.card (Automata.ComparisonCellIndex S))
      (Automata.comparisonCellFamily frames hq)
      (Automata.automaticComparisonSequence frames hq input position output) := by
  have hzeroSeq : ∀ n : ℕ, Automata.automaticComparisonSequence frames hq input position output n = 0 := by
    intro n
    unfold Automata.automaticComparisonSequence Automata.comparisonDifference
    split_ifs <;> simp
  have htwistedZero : ∀ X twist n,
      windowTwistedSequence X (fun _ k =>
        Automata.automaticComparisonSequence frames hq input position output k) twist n = 0 := by
    intro X twist n
    unfold windowTwistedSequence
    simp [hzeroSeq n]
  let parameters : WindowTransferParameters :=
    { cutoffPower := 1 / 4
      cutoffPower_pos := by norm_num
      cutoffPower_le := le_rfl
      scalePower := 1
      scalePower_pos := by norm_num
      errorPower := 1
      errorPower_pos := by norm_num
      retainedPower := 1
      retainedPower_pos := by norm_num
      constant := 1
      constant_ge_one := le_rfl
      configurationCap := 0
      termCap := 0
      threshold := 3
      threshold_ge_three := le_rfl }
  refine ⟨0, Fin.elim0, parameters, ?_, ?_⟩
  · intro X hX twist htwist interval multiplier hm hmUpper
    have hXpos : 0 < X := by dsimp only [parameters] at hX; linarith
    refine ⟨{
      pieceCount := 0
      pieceCount_le := le_rfl
      templateIndex := Fin.elim0
      configuration := fun piece => Fin.elim0 piece
      substitution := fun piece => Fin.elim0 piece
      translation_error := ?_ }⟩
    have htypeI : Arithmetic.typeISum (windowTwistedSequence X (fun _ n =>
        Automata.automaticComparisonSequence frames hq input position output n) twist)
        interval multiplier = 0 := by
      unfold Arithmetic.typeISum
      simp [htwistedZero]
    simp only [htypeI, mul_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_zero]
    dsimp only [parameters]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg hXpos.le _)
  · intro X hX interval M Y hM hY hMU hYU hXY hYX
    have hXpos : 0 < X := by dsimp only [parameters] at hX; linarith
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      dsimp only [parameters]
      exact mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) (Real.rpow_nonneg hXpos.le _)
    intro twist htwist first hfirst second hsecond _
    refine ⟨{
      pieceCount := 0
      pieceCount_le := le_rfl
      templateIndex := Fin.elim0
      configuration := fun piece => Fin.elim0 piece
      substitution := fun piece => Fin.elim0 piece
      translation_error := ?_ }⟩
    have hcorr : Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
        (Arithmetic.productCutoffKernel (windowTwistedSequence X (fun _ n =>
          Automata.automaticComparisonSequence frames hq input position output n) twist)
          (interval.indices : Set ℕ)) first second = 0 := by
      unfold Arithmetic.rowCorrelation Arithmetic.productCutoffKernel
      simp [htwistedZero]
    simp only [hcorr, mul_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_zero]
    dsimp only [parameters]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg hXpos.le _)

end
end GelfondSarnak.AutomataComparison

