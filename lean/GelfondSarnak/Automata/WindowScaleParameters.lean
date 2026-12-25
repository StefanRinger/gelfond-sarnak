import GelfondSarnak.Automata.HeterogeneousIteration

/-!
# The actual scale choices for the centered automaton window

The small parameter is fixed by the main machine and the number of foreign
machines. A single reset length, high padding, proximity scale and block
length are then chosen in that order. Every field below is actual finite
geometric or reset data. The original bad sets and their moment budgets
are consequences of these choices, as is the uniform operator gap.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- Actual geometric data selected in the order required by the original
window proof. No window estimate or analytic conclusion is a field. -/
structure WindowScaleParameters (hq : 2 ≤ q) (a : ℕ) where
  resetLength : ℕ
  resetLength_pos : 0 < resetLength
  reset_bound : ∀ o, resetProbability q (Ff o).word.length resetLength ≤
    F.controlDelta (Fintype.card O + 1)
  paddingLength : ℕ
  reset_lt_padding : resetLength < paddingLength
  padding_bound : 4 < F.controlDelta (Fintype.card O + 1) *
    (q ^ (paddingLength - resetLength) : ℕ)
  geometry : F.ControlGeometry a
    (F.controlDelta (Fintype.card O + 1) / (4 * (q ^ resetLength : ℕ)))
  blockLength : ℕ
  blockLength_lower : paddingLength + resetLength ≤ blockLength
  block_lengths : geometry.CommonBlockLengths hq paddingLength resetLength
    (F.controlDelta (Fintype.card O + 1)) geometry.middleBudget blockLength

/-- Paper: b:finite-window. All common scale parameters are constructed
from the actual main and foreign reset frames, without an additional
control-family or window hypothesis. -/
theorem exists_windowScaleParameters (hq : 2 ≤ q) (a : ℕ) :
    Nonempty (F.WindowScaleParameters Ff hq a) := by
  have hdelta : 0 < F.controlDelta (Fintype.card O + 1) :=
    F.controlDelta_pos (by omega)
  obtain ⟨L, hL, hreset⟩ := exists_common_reset_length (by omega : 1 ≤ q)
    (fun o => (Ff o).word.length)
    (fun o => List.length_pos_iff.mpr (Ff o).word_nonempty)
    (F.controlDelta (Fintype.card O + 1)) hdelta
  obtain ⟨m, hLm, hpadding⟩ := exists_common_high_padding hq L
    (F.controlDelta (Fintype.card O + 1)) hdelta
  obtain ⟨geometry⟩ := F.exists_controlGeometry hq a
    (F.controlDelta (Fintype.card O + 1) / (4 * (q ^ L : ℕ)))
  let b := geometry.commonBlockThreshold hq m L
    (F.controlDelta (Fintype.card O + 1)) geometry.middleBudget hdelta
  exact ⟨{
    resetLength := L
    resetLength_pos := hL
    reset_bound := fun o => (hreset L le_rfl o).le
    paddingLength := m
    reset_lt_padding := hLm
    padding_bound := hpadding
    geometry := geometry
    blockLength := b
    blockLength_lower := geometry.commonBlockThreshold_lower hq m L
      (F.controlDelta (Fintype.card O + 1)) geometry.middleBudget hdelta
    block_lengths := geometry.commonBlockThreshold_spec hq m L
      (F.controlDelta (Fintype.card O + 1)) geometry.middleBudget hdelta b le_rfl }⟩

namespace WindowScaleParameters

variable {F Ff} {hq : 2 ≤ q} {a : ℕ}
  (scales : F.WindowScaleParameters Ff hq a)

/-- The original proximity scale, chosen after the common reset length. -/
def epsilon : ℝ :=
  F.controlDelta (Fintype.card O + 1) / (4 * (q ^ scales.resetLength : ℕ))

/-- Paper: b:finite-window. The chosen proximity scale is strictly
positive, including when there are no foreign machines. -/
theorem epsilon_pos : 0 < scales.epsilon := by
  have hdelta := F.controlDelta_pos (by omega : 0 < Fintype.card O + 1)
  have hqpow : (0 : ℝ) < (q ^ scales.resetLength : ℕ) := by
    exact_mod_cast (pow_pos (by omega : 0 < q) scales.resetLength)
  exact div_pos hdelta (mul_pos (by norm_num) hqpow)

/-- Paper: b:finite-window. The actual proximity scale fits the
original middle-band protection margin. -/
theorem epsilon_reset_budget :
    scales.epsilon * (q ^ scales.resetLength : ℕ) ≤
      F.controlDelta (Fintype.card O + 1) := by
  have hdelta := F.controlDelta_pos (by omega : 0 < Fintype.card O + 1)
  have hqpow : (0 : ℝ) < (q ^ scales.resetLength : ℕ) := by
    exact_mod_cast (pow_pos (by omega : 0 < q) scales.resetLength)
  have heq : scales.epsilon * (q ^ scales.resetLength : ℕ) =
      F.controlDelta (Fintype.card O + 1) / 4 := by
    unfold epsilon
    field_simp
  rw [heq]
  linarith

/-- Paper: b:finite-window. The selected complete block has positive
length and contains the entire reset and high-padding sections. -/
theorem blockLength_pos : 0 < scales.blockLength := by
  have h := scales.blockLength_lower
  have hL := scales.resetLength_pos
  omega

/-- The literal original high and middle exceptional set for one foreign
machine, with all numerical offsets retained. -/
def badSet (o : O) : Finset (Fin (q ^ scales.blockLength)) :=
  originalResetBadSet
    (scales.geometry.originalTests hq scales.blockLength scales.paddingLength
      scales.resetLength (F.controlDelta (Fintype.card O + 1))
      scales.geometry.middleBudget scales.block_lengths)
    (by omega) (Ff o).resetDigits

/-- Paper: b:finite-window. Each original foreign-offset exceptional
set satisfies the exact single-offset exponential-moment budget. -/
theorem badSet_fraction (o : O) :
    ((scales.badSet o).card : ℝ) / (q ^ scales.blockLength : ℕ) ≤
      1 / (8 * ((Fintype.card O + 1 : ℕ) : ℝ)) := by
  exact scales.geometry.originalTests_moment_budget hq (by omega)
    scales.blockLength scales.paddingLength scales.resetLength
    scales.geometry.middleBudget scales.block_lengths (Ff o).resetDigits
    (scales.reset_bound o)

/-- Paper: b:finite-window. The original block-good predicate is
exactly simultaneous avoidance of the chosen original bad sets. -/
theorem originalBlockGood_iff (offset : O → Fin (q ^ scales.blockLength)) :
    scales.geometry.originalBlockGood Ff hq scales.blockLength
      scales.paddingLength scales.resetLength
      (F.controlDelta (Fintype.card O + 1)) scales.block_lengths offset ↔
      ∀ o, offset o ∉ scales.badSet o := by
  simp only [ControlGeometry.originalBlockGood, badSet, originalResetBadSet,
    Finset.mem_filter, Finset.mem_univ, true_and, not_not]

/-- Paper: b:finite-window. The actual common block has one positive
loss capped by the reciprocal of the total number of machines, uniformly
in every incoming configuration and every list of original offsets. -/
theorem uniform_backward_decay (ha : 1 ≤ a) :
    ∃ g : ℝ, 0 < g ∧ ((Fintype.card O + 1 : ℕ) : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      ∀ (offsets : List (O → Fin (q ^ scales.blockLength)))
        (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a),
        (∀ state, ‖row state‖ ≤ 1) → ∀ state,
          ‖backwardRowIterate (scales.geometry.actualBlockUnitary Ff hq scales.blockLength)
            (fun offset state =>
              F.framedConfigurationStep Ff hq scales.blockLength state offset)
            offsets row state‖ ≤
          Real.exp (-g * (backwardGoodBlockCount
            (fun offset => ∀ o, offset o ∉ scales.badSet o) offsets : ℝ)) := by
  have hs : (0 : ℝ) < ((Fintype.card O + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨g, hg, hcap, hg1, hdecay⟩ :=
    scales.geometry.actual_uniform_backward_decay Ff hq ha scales.epsilon_pos
      scales.blockLength scales.paddingLength scales.resetLength
      scales.reset_lt_padding.le (F.controlDelta (Fintype.card O + 1))
      (F.controlDelta_pos (by omega)) scales.block_lengths
      scales.epsilon_reset_budget scales.padding_bound
      (1 / ((Fintype.card O + 1 : ℕ) : ℝ)) (one_div_pos.mpr hs)
  refine ⟨g, hg, ?_, hg1, ?_⟩
  · have h := (le_div_iff₀ hs).mp hcap
    simpa only [mul_comm] using h
  · intro offsets row hrow state
    have hpred : scales.geometry.originalBlockGood Ff hq scales.blockLength
        scales.paddingLength scales.resetLength (F.controlDelta (Fintype.card O + 1))
        scales.block_lengths = (fun offset => ∀ o, offset o ∉ scales.badSet o) := by
      funext offset
      exact propext (scales.originalBlockGood_iff offset)
    simpa only [hpred] using hdecay offsets row hrow state

end WindowScaleParameters
end
end GelfondSarnak.Automata.ResetFrame
